/-
Copies of sutured pieces with narrow annuli, and isotopies of their boundary.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.Transfer
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Narrowing

/-!
# Copies with narrow annuli

A sutured manifold that is a copy of a piece is one with annuli as narrow as wanted, and the suture
function is then larger on the rest of the boundary than on the annuli.  An isotopy of the boundary
extends to the manifold.

## Main results

* `Links5.SuturedCut.exists_narrowCopy`
* `Links5.SuturedCut.exists_boundaryExtension`
-/

open scoped Manifold ContDiff
open Set Function Sutured

noncomputable section

namespace Links5.SuturedCut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- **Narrow copies.**  The annuli, `R₊` and `R₋` are where the suture function `s` is small,
positive and negative. -/
theorem exists_narrowCopy {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {oN : Manifold.Orientation (𝓡 3) N} {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
    {h s : N → ℝ} {e : M → N} (he : γ.IsSideCopy oN h s e) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (e' : M → N) (δ : ℝ), 0 < δ ∧ δ < δ₀ ∧ γ.IsSideCopy oN h s e' ∧
      (∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, s (e' (γ.collar i (z, t))) = δ * t) ∧
      e' '' γ.annuli = {y | h y = 0 ∧ |s y| ≤ δ} ∧
      e' '' γ.rPlus = {y | h y = 0 ∧ δ ≤ s y} ∧ e' '' γ.rMinus = {y | h y = 0 ∧ s y ≤ -δ} ∧
      e' '' γ.rPlus = closure {y | h y = 0 ∧ δ < s y} ∧
      e' '' γ.rMinus = closure {y | h y = 0 ∧ s y < -δ} := by
  obtain ⟨w, hw, hwA, hwP, hwM⟩ := he.exists_width
  obtain ⟨lam, hlam, hlam1, hlamδ⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ w * lam < δ₀ := by
    refine ⟨min (1 / 2) (δ₀ / (2 * w)), lt_min (by norm_num) (div_pos hδ₀ (by linarith [hw.1])),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc w * min (1 / 2) (δ₀ / (2 * w)) ≤ w * (δ₀ / (2 * w)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hw.1.le
      _ = δ₀ / 2 := by field_simp [hw.1.ne']
      _ < δ₀ := by linarith
  obtain ⟨Φ, hΦo, hA, hP, hM⟩ := FarFloer.Sutured.TautFlow.exists_narrowing γ ⟨hlam, hlam1.le⟩
  have he' := FarFloer.Sutured.TautFlow.isSideCopy_comp_narrowing he ⟨hlam, hlam1.le⟩ hΦo hA hP hM
  set δ : ℝ := w * lam with hδ
  have hδ0 : 0 < δ := mul_pos hw.1 hlam
  have hwδ : δ < w := by nlinarith [hw.1]
  set e' : M → N := e ∘ Φ with he'def
  have hs : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, s (e' (γ.collar i (z, t))) = δ * t := fun i z t ht => by
    simp only [he'def, comp_apply, hA i z t ht]
    rw [hwA i z _ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩]
    ring
  have hinj : ∀ {i z t x}, t ∈ Icc (-1 : ℝ) 1 → Φ x = γ.collar i (z, lam * t) →
      x = γ.collar i (z, t) := fun {i z t x} ht hx => Φ.injective (hx.trans (hA i z t ht).symm)
  -- off the annuli the sign is beyond the width
  have hplus : ∀ x ∈ γ.rPlus, δ < s (e' x) ∨ s (e' x) = δ ∧ ∃ i z, x = γ.collar i (z, 1) := by
    intro x hx
    rcases hP x hx with h' | ⟨i, z, t, ht, h'⟩
    · exact Or.inl (hwδ.trans_le (hwP _ h'))
    · have hst : s (e' x) = w * t := by
        simp only [he'def, comp_apply, h']
        exact hwA i z t ⟨by linarith [ht.1], ht.2⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · exact Or.inr ⟨hst, i, z, hinj (by norm_num) (by rw [h', mul_one])⟩
      · exact Or.inl (by rw [hst]; exact mul_lt_mul_of_pos_left hlt hw.1)
  have hminus : ∀ x ∈ γ.rMinus,
      s (e' x) < -δ ∨ s (e' x) = -δ ∧ ∃ i z, x = γ.collar i (z, -1) := by
    intro x hx
    rcases hM x hx with h' | ⟨i, z, t, ht, h'⟩
    · exact Or.inl ((hwM _ h').trans_lt (neg_lt_neg hwδ))
    · have hst : s (e' x) = w * t := by
        simp only [he'def, comp_apply, h']
        exact hwA i z t ⟨ht.1, by linarith [ht.2]⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact Or.inr ⟨by rw [hst, hδ, mul_neg], i, z, hinj (by norm_num) (by rw [h', mul_neg_one])⟩
      · exact Or.inl (by rw [hst, hδ, ← mul_neg]; exact mul_lt_mul_of_pos_left hlt hw.1)
  have hbd : ∀ y, h y = 0 → ∃ x, e' x = y ∧ (x ∈ γ.rPlus ∨ x ∈ γ.rMinus ∨
      ∃ i z, ∃ t ∈ Icc (-1 : ℝ) 1, x = γ.collar i (z, t)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := he'.image_boundary.superset hy
    refine ⟨x, rfl, ?_⟩
    rw [γ.boundary_eq, he.tori_eq, union_empty] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (Or.inr ⟨i, z, t, Ioo_subset_Icc_self ht, rfl⟩)
  have hzero : ∀ x ∈ (𝓡∂ 3).boundary M, h (e' x) = 0 := fun x hx =>
    he'.image_boundary.subset (mem_image_of_mem e' hx)
  have hc : ∀ i p, h (e' (γ.collar i p)) = 0 := fun i p =>
    hzero _ (γ.collar_subset i (mem_range_self p))
  have hPb : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
  have hMb : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))
  have hcont : ∀ i z, Continuous fun t : ℝ => e' (γ.collar i (z, t)) := fun i z =>
    he'.contMDiff.continuous.comp ((γ.collar i).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hsep : ∀ {i j z z' t t'}, γ.collar i (z, t) = γ.collar j (z', t') → t = t' := by
    intro i j z z' t t' hij
    obtain rfl : i = j := by
      by_contra hne
      exact (γ.collar_disjoint hne).ne_of_mem (mem_range_self _) (mem_range_self _) hij
    exact congrArg Prod.snd ((γ.collar_isEmbedding i).injective hij)
  have hpos : e' '' γ.rPlus = {y | h y = 0 ∧ δ ≤ s y} := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨hzero x (hPb hx), ?_⟩) fun y hy => ?_
    · exact (hplus x hx).elim le_of_lt fun h' => h'.1.ge
    · obtain ⟨x, rfl, hx | hx | ⟨i, z, t, ht, rfl⟩⟩ := hbd y hy.1
      · exact mem_image_of_mem _ hx
      · have := hy.2
        exact absurd ((hminus x hx).elim le_of_lt fun h' => h'.1.le) (by linarith)
      · refine mem_image_of_mem _ ((γ.mem_rPlus_iff i (z, t)).2 ?_)
        have := hy.2
        rw [hs i z t ht] at this
        exact le_of_mul_le_mul_left (by rwa [mul_one]) hδ0
  have hneg : e' '' γ.rMinus = {y | h y = 0 ∧ s y ≤ -δ} := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨hzero x (hMb hx), ?_⟩) fun y hy => ?_
    · exact (hminus x hx).elim le_of_lt fun h' => h'.1.le
    · obtain ⟨x, rfl, hx | hx | ⟨i, z, t, ht, rfl⟩⟩ := hbd y hy.1
      · have := hy.2
        exact absurd ((hplus x hx).elim le_of_lt fun h' => h'.1.ge) (by linarith)
      · exact mem_image_of_mem _ hx
      · refine mem_image_of_mem _ ((γ.mem_rMinus_iff i (z, t)).2 ?_)
        have := hy.2
        rw [hs i z t ht] at this
        exact le_of_mul_le_mul_left (by rwa [mul_neg_one]) hδ0
  refine ⟨e', δ, hδ0, hlamδ, he', hs, ?_, hpos, hneg, ?_, ?_⟩
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
      refine ⟨hc i _, ?_⟩
      rw [hs i z t ht, abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le (abs_le.2 ht)
    · have hann : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, e' (γ.collar i (z, t)) ∈ e' '' γ.annuli :=
        fun i z t ht => mem_image_of_mem _ (mem_iUnion.2 ⟨i, (z, t), ht, rfl⟩)
      obtain ⟨x, rfl, hx | hx | ⟨i, z, t, ht, rfl⟩⟩ := hbd y hy.1
      · rcases hplus x hx with h' | ⟨-, i, z, rfl⟩
        · exact absurd (abs_le.1 hy.2).2 (not_le.2 h')
        · exact hann i z 1 (by norm_num)
      · rcases hminus x hx with h' | ⟨-, i, z, rfl⟩
        · exact absurd (abs_le.1 hy.2).1 (not_le.2 h')
        · exact hann i z (-1) (by norm_num)
      · exact hann i z t ht
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) (closure_minimal
      (fun y hy => hpos.superset ⟨hy.1, hy.2.le⟩)
      (γ.isClosed_rPlus.isCompact.image he'.contMDiff.continuous).isClosed)
    rcases hplus x hx with h' | ⟨-, i, z, rfl⟩
    · exact subset_closure ⟨hzero x (hPb hx), h'⟩
    · refine mem_closure_of_tendsto (((hcont i z).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))) (eventually_mem_nhdsWithin.mono fun t ht => ⟨hc i _, ?_⟩)
      refine (hplus _ ((γ.mem_rPlus_iff i (z, t)).2 (le_of_lt ht))).resolve_right ?_
      rintro ⟨-, j, z', hj⟩
      exact (ne_of_gt ht) (hsep hj)
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) (closure_minimal
      (fun y hy => hneg.superset ⟨hy.1, hy.2.le⟩)
      (γ.isClosed_rMinus.isCompact.image he'.contMDiff.continuous).isClosed)
    rcases hminus x hx with h' | ⟨-, i, z, rfl⟩
    · exact subset_closure ⟨hzero x (hMb hx), h'⟩
    · refine mem_closure_of_tendsto (((hcont i z).tendsto (-1)).mono_left
        (nhdsWithin_le_nhds (s := Iio (-1)))) (eventually_mem_nhdsWithin.mono
          fun t ht => ⟨hc i _, ?_⟩)
      refine (hminus _ ((γ.mem_rMinus_iff i (z, t)).2 (le_of_lt ht))).resolve_right ?_
      rintro ⟨-, j, z', hj⟩
      exact (ne_of_lt ht) (hsep hj)

/-- **Isotopies of the boundary extend**, with rest on a given compact set in the interior. -/
theorem exists_boundaryExtension {G : unitInterval → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M}
    (hG : Continuous fun p : unitInterval × (𝓡∂ 3).boundary M => G p.1 p.2)
    (hGb : ∀ s, Bijective (G s)) (hG0 : ∀ x, G 0 x = x) {K : Set M} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ 3).interior M) :
    ∃ T : M ≃ₜ M, (∀ b : (𝓡∂ 3).boundary M, T b = G 1 b) ∧ ∀ x ∈ K, T x = x := by
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hc0⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      Topology.IsOpenEmbedding c ∧ ∀ b, c (Manifold.halfLineMk 0, b) = b := by
    obtain ⟨c, -, h₁, h₂, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
    exact ⟨c, h₁, h₂⟩
  obtain ⟨δ, hδ, hKδ⟩ := Manifold.exists_pos_disjoint_image_halfLineCoord_le hc.continuous
    hc.injective hK fun b hb => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKi hb)
      (by rw [hc0]; exact b.2)
  obtain ⟨T, hTc, hTout⟩ := Manifold.exists_homeomorph_collarInsertion hc hc (Homeomorph.refl M) G
    hG hGb (fun b => by rw [hG0]; rfl) (div_pos hδ (by norm_num : (0 : ℝ) < 3))
  refine ⟨T, fun b => ?_, fun x hx => ?_⟩
  · have hb := hTc (Manifold.halfLineMk 0, b) (by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      positivity)
    rwa [hc0 b, hc0 (G 1 b)] at hb
  · have hx' : x ∉ c '' {q | Manifold.halfLineCoord q.1 ≤ 3 * (δ / 3)} := fun h => by
      rw [mul_div_cancel₀ δ (by norm_num : (3 : ℝ) ≠ 0)] at h
      exact disjoint_left.1 hKδ hx h
    exact hTout x hx' hx'

end Links5.SuturedCut

end
