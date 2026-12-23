/-
Stability of spectral flows of regular operators when the inner product moves.
-/
import Canon.Lemmas.SpectralFlow.RegularHomotopy
import Canon.Lemmas.SpectralFlow.Conjugation

/-!
# Nearby families on nearby inner product spaces

The operators of a metric are symmetric for the inner product of that metric only. A family of
regular operators is compared here with families on other inner product spaces, through linear
equivalences that nearly keep the norm. If these pull the operators back to nearly the same ones
and the kernels at the ends keep their dimensions, the spectral flows agree; no square root of the
change of inner product is needed.

## Main results

* `SpectralFlow.RegularOperator.exists_pos_eigenCount_eq_nearby`: stability of a window.
* `SpectralFlow.eventually_isSpectralFlow_nearby`: local constancy of the spectral flow.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

universe u

variable {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The equivalence `U` and its inverse stretch norms by a factor of at most `1 + ε`. -/
def IsNearIsometry {S' : Type u} [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
    (U : S ≃ₗ[ℝ] S') (ε : ℝ) : Prop :=
  ∀ v, ‖U v‖ ≤ (1 + ε) * ‖v‖ ∧ ‖v‖ ≤ (1 + ε) * ‖U v‖

namespace RegularOperator

variable {T : End ℝ S}

/-- A number off the spectrum of a regular operator is off that of every operator, on any space,
whose pullback is relatively close to it. -/
theorem exists_pos_eigenspace_eq_bot_nearby (hT : RegularOperator T) {x : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) :
    ∃ ε, 0 < ε ∧ ∀ (S' : Type u) [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
      (U : S ≃ₗ[ℝ] S') (T' : End ℝ S'),
      (∀ v, ‖U.symm (T' (U v)) - T v‖ ≤ ε * (‖v‖ + ‖T v‖)) →
        eigenspace (T'.toPMap ⊤) x = ⊥ := by
  obtain ⟨ε, hε, h⟩ := hT.exists_pos_eigenspace_eq_bot hx
  refine ⟨ε, hε, fun S' _ _ U T' hd => ?_⟩
  have h' := h (U.symm.toLinearMap ∘ₗ T' ∘ₗ U.toLinearMap) hd
  refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
  have hv : U.symm w ∈
      eigenspace ((U.symm.toLinearMap ∘ₗ T' ∘ₗ U.toLinearMap).toPMap ⊤) x := by
    rw [mem_eigenspace_toPMap_iff]
    simp [mem_eigenspace_toPMap_iff.mp hw]
  rw [h', Submodule.mem_bot] at hv
  simpa using congrArg U hv

/-- **Stability of a window.** If the ends of a window are off the spectrum of a regular operator,
a regular operator on a nearly isometric space whose pullback is relatively close to it has as
many eigenvalues in the window. -/
theorem exists_pos_eigenCount_eq_nearby (hT : RegularOperator T) {x y : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) (hy : eigenspace (T.toPMap ⊤) y = ⊥) :
    ∃ ε, 0 < ε ∧ ∀ (S' : Type u) [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
      (U : S ≃ₗ[ℝ] S') (T' : End ℝ S'), RegularOperator T' → IsNearIsometry U ε →
      (∀ v, ‖U.symm (T' (U v)) - T v‖ ≤ ε * (‖v‖ + ‖T v‖)) →
        eigenCount (T'.toPMap ⊤) (Set.Icc x y) = eigenCount (T.toPMap ⊤) (Set.Icc x y) := by
  rcases lt_or_ge y x with hxy | hxy
  · refine ⟨1, one_pos, fun S' _ _ U T' _ _ _ => ?_⟩
    rw [eigenCount, eigenCount, spectralSubspace, spectralSubspace,
      Set.Icc_eq_empty (not_le.mpr hxy), iSup_emptyset, iSup_emptyset, finrank_bot, finrank_bot]
  rcases hxy.eq_or_lt with rfl | hlt
  · obtain ⟨ε, hε, h⟩ := hT.exists_pos_eigenspace_eq_bot_nearby hx
    refine ⟨ε, hε, fun S' _ _ U T' _ _ hd => ?_⟩
    rw [eigenCount, eigenCount, spectralSubspace, spectralSubspace, Set.Icc_self, iSup_singleton,
      iSup_singleton, h S' U T' hd, hx, finrank_bot, finrank_bot]
  obtain ⟨c, r, hr, rfl, rfl⟩ : ∃ c r, 0 < r ∧ x = c - r ∧ y = c + r :=
    ⟨(x + y) / 2, (y - x) / 2, by linarith, by ring, by ring⟩
  clear hlt hxy
  have := hT.finiteDimensional_spectralSubspace (c - r) (c + r)
  set W := spectralSubspace (T.toPMap ⊤) (Set.Icc (c - r) (c + r)) with hW
  have hF := finite_setOf_eigenspace_ne_bot (T.toPMap ⊤) (Set.Icc (c - r) (c + r))
  obtain ⟨ρ, hρ0, hρr, hρ⟩ : ∃ ρ, 0 ≤ ρ ∧ ρ < r ∧
      ∀ μ ∈ Set.Icc (c - r) (c + r), eigenspace (T.toPMap ⊤) μ ≠ ⊥ → |μ - c| ≤ ρ := by
    obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image (insert c hF.toFinset) (fun μ => |μ - c|)
      (Finset.insert_nonempty _ _)
    refine ⟨|μ₀ - c|, abs_nonneg _, ?_, fun μ hμ hne =>
      hmax μ (Finset.mem_insert_of_mem (hF.mem_toFinset.mpr ⟨hμ, hne⟩))⟩
    rcases Finset.mem_insert.mp hμ₀ with rfl | h
    · simpa using hr
    · obtain ⟨⟨h1, h2⟩, hne⟩ := hF.mem_toFinset.mp h
      rw [abs_lt]
      exact ⟨by linarith [h1.lt_of_ne fun h => hne (h ▸ hx)],
        by linarith [h2.lt_of_ne fun h => hne (h ▸ hy)]⟩
  obtain ⟨m, hm, hm0, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal c r
  obtain ⟨D, hD⟩ : ∃ D, D = 8 * (1 + |c| + r + m) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (r - ρ) (m - r) / D) 1 := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ lt_min (div_pos (lt_min (by linarith) (by linarith)) hDpos) one_pos
  have hε1 : ε ≤ 1 := hε ▸ min_le_right _ _
  have hεD : ε * D ≤ r - ρ ∧ ε * D ≤ m - r := by
    have h : ε * D ≤ min (r - ρ) (m - r) :=
      (le_div_iff₀ hDpos).mp (hε ▸ min_le_left _ _)
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  refine ⟨ε, hε0, fun S' _ _ U T' hT' hU hd => ?_⟩
  have hTv : ∀ v, ‖T v‖ ≤ ‖T v - c • v‖ + |c| * ‖v‖ := fun v => by
    simpa [norm_smul] using norm_le_norm_sub_add (T v) (c • v)
  have hd' : ∀ v, ‖(U.symm (T' (U v)) - c • v) - (T v - c • v)‖ ≤
      ε * ((1 + |c|) * ‖v‖ + ‖T v - c • v‖) := fun v => by
    rw [sub_sub_sub_cancel_right]
    exact (hd v).trans (mul_le_mul_of_nonneg_left (by linarith [hTv v]) hε0.le)
  have hpush : ∀ v, T' (U v) - c • U v = U (U.symm (T' (U v)) - c • v) := fun v => by simp
  have := hT'.finiteDimensional_spectralSubspace (c - r) (c + r)
  set W' := spectralSubspace (T'.toPMap ⊤) (Set.Icc (c - r) (c + r)) with hW'
  have hle : ∀ v ∈ W'.map (U.symm : S' →ₗ[ℝ] S), v ∈ Wᗮ → v = 0 := fun v hv hvo => by
    obtain ⟨w, hw, rfl⟩ := hv
    by_contra hv0
    set v := U.symm w with hvdef
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 := norm_sub_smul_le_of_mem_spectralSubspace hT'.isSymmetric (c := c) (ρ := r)
      (fun μ hμ _ => abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩) hw
    rw [show w = U v by simp [hvdef], abs_of_pos hr, hpush v] at h1
    have h2 := hb v hvo
    have h3 := norm_sub_norm_le (T v - c • v) (U.symm (T' (U v)) - c • v)
    have h4 := hd' v
    rw [norm_sub_rev] at h4
    have h5 : ‖U.symm (T' (U v)) - c • v‖ ≤ (1 + ε) * (r * ((1 + ε) * ‖v‖)) :=
      (hU _).2.trans (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left (hU v).1 hr.le)) (by linarith))
    have h6 : (1 + ε) * (r * ((1 + ε) * ‖v‖)) ≤ (1 + 3 * ε) * (r * ‖v‖) := by
      nlinarith [mul_pos hr hn, mul_le_mul_of_nonneg_left hε1 hε0.le]
    have h7 : ε * (8 * (1 + |c| + r + m)) * ‖v‖ ≤ (m - r) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (hD ▸ hεD.2) hn.le
    have h8 : (1 - ε) * (m * ‖v‖) ≤ (1 - ε) * ‖T v - c • v‖ :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith [mul_pos hε0 hn, mul_pos (mul_pos hε0 hn) hr, mul_nonneg (mul_pos hε0 hn).le hm0,
      mul_nonneg (mul_pos hε0 hn).le (abs_nonneg c)]
  have hge : ∀ w ∈ W.map (U : S →ₗ[ℝ] S'), w ∈ W'ᗮ → w = 0 := fun w hw hwo => by
    obtain ⟨v, hv, rfl⟩ := hw
    by_contra hv0
    have hn' : 0 < ‖U v‖ := norm_pos_iff.mpr hv0
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hv0 (by simp [h])
    obtain ⟨m', hm', -, hb'⟩ := hT'.exists_lt_norm_sub_of_orthogonal c r
    have h1 := norm_sub_smul_le_of_mem_spectralSubspace hT.isSymmetric hρ hv
    rw [abs_of_nonneg hρ0] at h1
    have h2 : m' * ‖U v‖ ≤ (1 + ε) * ‖U.symm (T' (U v)) - c • v‖ := by
      refine (hb' _ hwo).trans ?_
      change ‖T' (U v) - c • U v‖ ≤ _
      rw [hpush v]
      exact (hU _).1
    have h3 := norm_sub_norm_le (U.symm (T' (U v)) - c • v) (T v - c • v)
    have h4 := hd' v
    have h5 : r * ‖U v‖ < m' * ‖U v‖ := mul_lt_mul_of_pos_right hm' hn'
    have h6 : r * ‖v‖ ≤ (1 + ε) * (r * ‖U v‖) := by nlinarith [(hU v).2]
    have h7 : ‖U.symm (T' (U v)) - c • v‖ ≤ (ρ + ε * (1 + |c| + ρ)) * ‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hε0.le]
    have h8 : r * ‖v‖ < (1 + ε) * ((1 + ε) * ((ρ + ε * (1 + |c| + ρ)) * ‖v‖)) :=
      h6.trans_lt (mul_lt_mul_of_pos_left ((h5.trans_le h2).trans_le
        (mul_le_mul_of_nonneg_left h7 (by linarith))) (by linarith))
    have h9 : (1 + ε) * ((1 + ε) * ((ρ + ε * (1 + |c| + ρ)) * ‖v‖)) ≤
        (1 + 3 * ε) * ((ρ + ε * (1 + |c| + ρ)) * ‖v‖) := by
      have : 0 ≤ (ρ + ε * (1 + |c| + ρ)) * ‖v‖ := by positivity
      nlinarith [mul_nonneg (mul_nonneg hε0.le (sub_nonneg.mpr hε1)) this]
    have h10 : ε * (8 * (1 + |c| + r + m)) * ‖v‖ ≤ (r - ρ) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (hD ▸ hεD.1) hn.le
    have h11 : (1 + 3 * ε) * ((ρ + ε * (1 + |c| + ρ)) * ‖v‖) ≤
        (ρ + ε * (4 + 4 * |c| + 7 * ρ)) * ‖v‖ := by
      nlinarith [mul_nonneg (mul_nonneg hε0.le (sub_nonneg.mpr hε1))
        (mul_nonneg (show 0 ≤ 1 + |c| + ρ by positivity) hn.le)]
    nlinarith [mul_pos hε0 hn, mul_le_mul_of_nonneg_left hρr.le (mul_pos hε0 hn).le,
      mul_nonneg (mul_pos hε0 hn).le hm0, mul_nonneg (mul_pos hε0 hn).le (abs_nonneg c)]
  refine le_antisymm ?_ ?_
  · have h := (finrank_le_of_forall_mem_orthogonal_eq_zero hle).2
    rwa [LinearEquiv.finrank_map_eq] at h
  · have h := (finrank_le_of_forall_mem_orthogonal_eq_zero hge).2
    rwa [LinearEquiv.finrank_map_eq] at h

end RegularOperator

/-- The spectral flow of a family of regular operators is the sum of the changes of the windows
from just below zero, when no eigenvalue lies just below zero at the ends. -/
theorem isSpectralFlow_sum_windows {T : ℝ → End ℝ S} {k : ℕ} {t a : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hreg : ∀ j ≤ k, RegularOperator (T (t j)))
    (hgap : ∀ j < k, t j ≤ t (j + 1) ∧
      IsGapLevel (fun s => (T s).toPMap ⊤) (t j) (t (j + 1)) (a j))
    (h0 : eigenCount ((T (t 0)).toPMap ⊤) (Set.Ico (-δ) 0) = 0)
    (hk : eigenCount ((T (t k)).toPMap ⊤) (Set.Ico (-δ) 0) = 0) :
    IsSpectralFlow (fun s => (T s).toPMap ⊤) (t 0) (t k)
      (∑ j ∈ Finset.range k, ((eigenCount ((T (t (j + 1))).toPMap ⊤) (Set.Icc (-δ) (a j)) : ℤ) -
        eigenCount ((T (t j)).toPMap ⊤) (Set.Icc (-δ) (a j)))) := by
  refine ⟨k, t, a, rfl, rfl, hgap, ?_⟩
  have h2 := Finset.sum_range_sub
    (fun j => (eigenCount ((T (t j)).toPMap ⊤) (Set.Ico (-δ) 0) : ℤ)) k
  simp only [h0, hk, sub_self] at h2
  rw [← sub_zero (∑ j ∈ Finset.range k, ((eigenCount ((T (t (j + 1))).toPMap ⊤)
    (Set.Icc (-δ) (a j)) : ℤ) - eigenCount ((T (t j)).toPMap ⊤) (Set.Icc (-δ) (a j)))), ← h2,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [(hreg _ hjk).eigenCount_Icc_neg_eq_add hδ (hgap j hjk).2.1.le,
    (hreg _ hjk.le).eigenCount_Icc_neg_eq_add hδ (hgap j hjk).2.1.le]
  push_cast
  ring

variable {ι : Type*} {l : Filter ι} {S' : ι → Type u} [∀ i, NormedAddCommGroup (S' i)]
  [∀ i, InnerProductSpace ℝ (S' i)]

/-- **Local constancy of the spectral flow.** Let the regular families `T' i` on the spaces `S' i`
be pulled back by near isometries, along `l`, towards the family `T`, locally uniformly in the
parameter, and keep the dimensions of the kernels at the ends. Then eventually they have the
spectral flow of `T`. -/
theorem eventually_isSpectralFlow_nearby {α β : ℝ} (hαβ : α ≤ β) {T : ℝ → End ℝ S}
    (hreg : ∀ t ∈ Set.Icc α β, RegularOperator (T t))
    (hcont : ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc α β] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖))
    (U : ∀ i, S ≃ₗ[ℝ] S' i) (T' : ∀ i, ℝ → End ℝ (S' i))
    (hreg' : ∀ᶠ i in l, ∀ t ∈ Set.Icc α β, RegularOperator (T' i t))
    (hcont' : ∀ᶠ i in l, ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc α β] t,
      ∀ v, ‖T' i s v - T' i t v‖ ≤ ε * (‖v‖ + ‖T' i t v‖))
    (hU : ∀ ε > (0 : ℝ), ∀ᶠ i in l, IsNearIsometry (U i) ε)
    (hclose : ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ), ∃ N ∈ 𝓝[Set.Icc α β] t, ∀ᶠ i in l, ∀ s ∈ N,
      ∀ v, ‖(U i).symm (T' i s (U i v)) - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖))
    (hker : ∀ᶠ i in l,
      eigenCount ((T' i α).toPMap ⊤) {0} = eigenCount ((T α).toPMap ⊤) {0} ∧
      eigenCount ((T' i β).toPMap ⊤) {0} = eigenCount ((T β).toPMap ⊤) {0})
    {n : ℤ} (h : IsSpectralFlow (fun t => (T t).toPMap ⊤) α β n) :
    ∀ᶠ i in l, IsSpectralFlow (fun t => (T' i t).toPMap ⊤) α β n := by
  have key : ∀ t : Set.Icc α β, ∃ O : Set ℝ, ∃ a, IsOpen O ∧ (t : ℝ) ∈ O ∧ 0 < a ∧
      (∀ s ∈ O ∩ Set.Icc α β,
        eigenspace ((T s).toPMap ⊤) a = ⊥ ∧ eigenspace ((T s).toPMap ⊤) (-a) = ⊥) ∧
      ∀ᶠ i in l, ∀ s ∈ O ∩ Set.Icc α β,
        eigenspace ((T' i s).toPMap ⊤) a = ⊥ ∧ eigenspace ((T' i s).toPMap ⊤) (-a) = ⊥ := by
    rintro ⟨t, ht⟩
    have hr := hreg t ht
    have := hr.finiteDimensional_spectralSubspace (-1) 1
    obtain ⟨a, ha, -, h1, h2, -⟩ := exists_pos_le_forall_eigenspace_eq_bot
      ((T t).toPMap ⊤) ((T t).toPMap ⊤) (one_pos (α := ℝ))
    obtain ⟨e₁, he₁, p₁⟩ := hr.exists_pos_eigenspace_eq_bot h1
    obtain ⟨e₂, he₂, p₂⟩ := hr.exists_pos_eigenspace_eq_bot h2
    obtain ⟨e₃, he₃, p₃⟩ := hr.exists_pos_eigenspace_eq_bot_nearby h1
    obtain ⟨e₄, he₄, p₄⟩ := hr.exists_pos_eigenspace_eq_bot_nearby h2
    obtain ⟨N₃, hN₃, q₃⟩ := hclose t ht e₃ he₃
    obtain ⟨N₄, hN₄, q₄⟩ := hclose t ht e₄ he₄
    obtain ⟨O, hO, htO, hsub⟩ := mem_nhdsWithin.mp
      (inter_mem (inter_mem (hcont t ht e₁ he₁) (hcont t ht e₂ he₂)) (inter_mem hN₃ hN₄))
    refine ⟨O, a, hO, htO, ha, fun s hs => ⟨p₁ _ (hsub hs).1.1, p₂ _ (hsub hs).1.2⟩, ?_⟩
    filter_upwards [q₃, q₄] with i hi₃ hi₄ s hs
    exact ⟨p₃ (S' i) (U i) _ (hi₃ s (hsub hs).2.1), p₄ (S' i) (U i) _ (hi₄ s (hsub hs).2.2)⟩
  choose O a hO hmem ha hgap hgap' using key
  obtain ⟨t, ht0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' O i) (fun i => (hO i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  choose c hc using hsub
  have htk : (t k : ℝ) = β := by rw [hk k le_rfl]
  have hIcc : ∀ j, Set.Icc (t j : ℝ) (t (j + 1) : ℝ) ⊆ O (c j) ∩ Set.Icc α β := fun j s hs => by
    have hsI : s ∈ Set.Icc α β := ⟨(t j).2.1.trans hs.1, hs.2.trans (t (j + 1)).2.2⟩
    exact ⟨hc j (show (⟨s, hsI⟩ : Set.Icc α β) ∈ Set.Icc (t j) (t (j + 1)) from hs), hsI⟩
  have hsmall := (eventually_all_finset (Finset.range (k + 1))).mpr fun j _ =>
    (hreg (t j) (t j).2).eventually_forall_eigenspace_eq_bot
  obtain ⟨δ, hδoff, hδ⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  have hδle : -δ ≤ δ := by linarith
  have hoff : ∀ j ≤ k, eigenspace ((T (t j)).toPMap ⊤) δ = ⊥ ∧
      eigenspace ((T (t j)).toPMap ⊤) (-δ) = ⊥ := fun j hj =>
    ⟨hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) δ ⟨hδle, le_rfl⟩ hδ0.ne',
      hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (-δ) ⟨le_rfl, hδle⟩
        (neg_ne_zero.mpr hδ0.ne')⟩
  -- windows at the nodes
  have hwin : ∀ j ≤ k, ∀ y, eigenspace ((T (t j)).toPMap ⊤) y = ⊥ → ∀ᶠ i in l,
      eigenCount ((T' i (t j)).toPMap ⊤) (Set.Icc (-δ) y) =
        eigenCount ((T (t j)).toPMap ⊤) (Set.Icc (-δ) y) := fun j hj y hy => by
    obtain ⟨e, he, p⟩ :=
      (hreg _ (t j).2).exists_pos_eigenCount_eq_nearby (hoff j hj).2 hy
    obtain ⟨N, hN, q⟩ := hclose _ (t j).2 e he
    filter_upwards [q, hU e he, hreg'] with i hi hiU hir
    exact p (S' i) (U i) _ (hir _ (t j).2) hiU (hi _ (mem_of_mem_nhdsWithin (t j).2 hN))
  have hnone : ∀ j ≤ k, eigenCount ((T (t j)).toPMap ⊤) (Set.Icc (-δ) δ) =
      eigenCount ((T (t j)).toPMap ⊤) {0} := fun j hj =>
    congrArg (fun W : Submodule ℝ S => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (Set.singleton_subset_iff.mpr ⟨by linarith, hδ0.le⟩) fun μ hμ hne =>
        hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) μ hμ hne)
  have hbase : ∀ j ≤ k, eigenCount ((T (t j)).toPMap ⊤) (Set.Ico (-δ) 0) = 0 := fun j hj =>
    eigenCount_Ico_neg_eq_zero (hreg _ (t j).2) hδ0.le (hnone j hj).le
  have hgl : ∀ j, IsGapLevel (fun s => (T s).toPMap ⊤) (t j : ℝ) (t (j + 1) : ℝ) (a (c j)) :=
    fun j => isGapLevel_of_regularOperator (ha _) (fun s hs => hreg s (hIcc j hs).2)
      (fun s hs ε hε => (hcont s (hIcc j hs).2 ε hε).filter_mono
        (nhdsWithin_mono _ fun r hr => (hIcc j hr).2))
      fun s hs => hgap _ s (hIcc j hs)
  have hn := h.unique (show IsSpectralFlow (fun s => (T s).toPMap ⊤) α β _ by
    simpa only [ht0, htk] using isSpectralFlow_sum_windows (t := fun j => (t j : ℝ))
      (a := fun j => a (c j)) hδ0.le (fun j _ => hreg _ (t j).2)
      (fun j _ => ⟨hmono j.le_succ, hgl j⟩) (hbase 0 k.zero_le) (hbase k le_rfl))
  have hnodes : ∀ᶠ i in l, ∀ j ∈ Finset.range k,
      eigenCount ((T' i (t (j + 1))).toPMap ⊤) (Set.Icc (-δ) (a (c j))) =
          eigenCount ((T (t (j + 1))).toPMap ⊤) (Set.Icc (-δ) (a (c j))) ∧
        eigenCount ((T' i (t j)).toPMap ⊤) (Set.Icc (-δ) (a (c j))) =
          eigenCount ((T (t j)).toPMap ⊤) (Set.Icc (-δ) (a (c j))) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    exact (hwin (j + 1) hjk _ (hgap _ _ (hIcc j ⟨hmono j.le_succ, le_rfl⟩)).1).and
      (hwin j hjk.le _ (hgap _ _ (hIcc j ⟨le_rfl, hmono j.le_succ⟩)).1)
  have hend : ∀ j ≤ k, (∀ᶠ i in l,
      eigenCount ((T' i (t j)).toPMap ⊤) {0} = eigenCount ((T (t j)).toPMap ⊤) {0}) →
      ∀ᶠ i in l, eigenCount ((T' i (t j)).toPMap ⊤) (Set.Ico (-δ) 0) = 0 := fun j hj hz => by
    filter_upwards [hz, hwin j hj δ (hoff j hj).1, hreg'] with i hi hw hir
    exact eigenCount_Ico_neg_eq_zero (hir _ (t j).2) hδ0.le (by rw [hw, hnone j hj, hi])
  have hgaps : ∀ᶠ i in l, ∀ j ∈ Finset.range k, ∀ s ∈ O (c j) ∩ Set.Icc α β,
      eigenspace ((T' i s).toPMap ⊤) (a (c j)) = ⊥ ∧
        eigenspace ((T' i s).toPMap ⊤) (-a (c j)) = ⊥ :=
    (eventually_all_finset _).mpr fun j _ => hgap' (c j)
  filter_upwards [hnodes, hgaps, hreg', hcont',
    hend 0 k.zero_le (by simpa only [ht0] using hker.mono fun i hi => hi.1),
    hend k le_rfl (by simpa only [htk] using hker.mono fun i hi => hi.2)]
    with i hin hig hir hic hi0 hik
  have hfl := isSpectralFlow_sum_windows (T := T' i) (t := fun j => (t j : ℝ))
    (a := fun j => a (c j)) hδ0.le (fun j _ => hir _ (t j).2)
    (fun j hj => ⟨hmono j.le_succ, isGapLevel_of_regularOperator (ha _)
      (fun s hs => hir s (hIcc j hs).2)
      (fun s hs ε hε => (hic s (hIcc j hs).2 ε hε).filter_mono
        (nhdsWithin_mono _ fun r hr => (hIcc j hr).2))
      fun s hs => hig j (Finset.mem_range.mpr hj) s (hIcc j hs)⟩) hi0 hik
  rw [hn]
  simp only [ht0, htk] at hfl
  convert hfl using 1
  exact Finset.sum_congr rfl fun j hj => by rw [(hin j hj).1, (hin j hj).2]

end SpectralFlow

end
