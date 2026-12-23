/-
Homotopy invariance of the spectral flow of families of regular operators.
-/
import Canon.Lemmas.SpectralFlow.RegularFamily
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Homotopy invariance of the spectral flow

A family of regular operators over a rectangle, continuous for relative bounds, gives for every
value of the first parameter a spectral flow in the second. Near a given value one partition
serves for all, and the counts on it can be read from windows whose left end lies just below zero
and off the spectrum. What is left at the two ends counts small negative eigenvalues; there are
none as long as the multiplicity of zero at the ends stays the same.

## Main results

* `SpectralFlow.RegularOperator.eigenCount_Icc_neg_eq_add`: moving the end of a window below zero.
* `SpectralFlow.isSpectralFlow_of_homotopy`: the spectral flow is invariant under homotopies
  along which the kernels at the ends keep their dimension.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace RegularOperator

variable {T : End ℝ S}

/-- A window from `-δ` to `a` holds the negative eigenvalues from `-δ` on and the non-negative
ones up to `a`. -/
theorem eigenCount_Icc_neg_eq_add (hT : RegularOperator T) {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    eigenCount (T.toPMap ⊤) (Set.Icc (-δ) a) =
      eigenCount (T.toPMap ⊤) (Set.Ico (-δ) 0) + eigenCount (T.toPMap ⊤) (Set.Icc 0 a) := by
  have := hT.finiteDimensional_spectralSubspace (-δ) a
  have h0 : -δ ≤ 0 := neg_nonpos.mpr hδ
  have h1 : Set.Ico (-δ) 0 ⊆ Set.Icc (-δ) a := fun x hx => ⟨hx.1, hx.2.le.trans ha⟩
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (T.toPMap ⊤) h1)
  have := hT.finiteDimensional_spectralSubspace 0 a
  rw [← Set.Ico_union_Icc_eq_Icc h0 ha, eigenCount_union]
  exact Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx.2)

/-- Just off zero a regular operator has no eigenvalues. -/
theorem eventually_forall_eigenspace_eq_bot (hT : RegularOperator T) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ μ ∈ Set.Icc (-δ) δ, μ ≠ 0 → eigenspace (T.toPMap ⊤) μ = ⊥ := by
  have := hT.finiteDimensional_spectralSubspace (-1) 1
  have hF := finite_setOf_eigenspace_ne_bot (T.toPMap ⊤) (Set.Icc (-1) 1)
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ {μ ∈ Set.Icc (-1 : ℝ) 1 | eigenspace (T.toPMap ⊤) μ ≠ ⊥}, μ = 0 ∨ δ < |μ| := by
    refine hF.eventually_all.mpr fun μ _ => ?_
    rcases eq_or_ne μ 0 with rfl | hμ
    · exact Eventually.of_forall fun δ => Or.inl rfl
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.mpr hμ))] with δ hδ
      exact Or.inr hδ
  filter_upwards [h, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with δ hδ hδ1 μ hμ hμ0
  by_contra hne
  rcases hδ μ ⟨⟨by linarith [hμ.1, Set.mem_Iio.mp hδ1], by linarith [hμ.2, Set.mem_Iio.mp hδ1]⟩,
    hne⟩ with h | h
  · exact hμ0 h
  · exact absurd (abs_le.mpr ⟨hμ.1, hμ.2⟩) (not_le.mpr h)

end RegularOperator

/-- Along a family of regular operators the negative eigenvalues near zero stay away as long as
the window about zero holds no more than the kernel. -/
theorem eigenCount_Ico_neg_eq_zero {T : End ℝ S} (hT : RegularOperator T) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : eigenCount (T.toPMap ⊤) (Set.Icc (-δ) δ) ≤ eigenCount (T.toPMap ⊤) {0}) :
    eigenCount (T.toPMap ⊤) (Set.Ico (-δ) 0) = 0 := by
  have := hT.finiteDimensional_spectralSubspace 0 δ
  have hle : eigenCount (T.toPMap ⊤) {0} ≤ eigenCount (T.toPMap ⊤) (Set.Icc 0 δ) :=
    Submodule.finrank_mono (spectralSubspace_mono _ (Set.singleton_subset_iff.mpr ⟨le_rfl, hδ⟩))
  rw [hT.eigenCount_Icc_neg_eq_add hδ hδ] at h
  omega

/-- If the ends of a window are not eigenvalues of `T`, regular operators that tend to `T` for
relative bounds eventually have as many eigenvalues in the window. -/
theorem RegularOperator.eventually_eigenCount_eq {ι : Type*} {l : Filter ι} {T : End ℝ S}
    {R : ι → End ℝ S} (hT : RegularOperator T) (hR : ∀ᶠ i in l, RegularOperator (R i))
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ v, ‖R i v - T v‖ ≤ ε * (‖v‖ + ‖T v‖)) {x y : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) (hy : eigenspace (T.toPMap ⊤) y = ⊥) :
    ∀ᶠ i in l,
      eigenCount ((R i).toPMap ⊤) (Set.Icc x y) = eigenCount (T.toPMap ⊤) (Set.Icc x y) := by
  obtain ⟨ε, hε, h⟩ := hT.exists_pos_eigenCount_eq hx hy
  filter_upwards [hc ε hε, hR] with i hi hiR
  exact h _ hiR hi

/-- Regular operators that tend to `T` and have as large a kernel eventually have no small
negative eigenvalues. -/
theorem RegularOperator.eventually_eigenCount_Ico_neg_eq_zero {ι : Type*} {l : Filter ι}
    {T : End ℝ S} {R : ι → End ℝ S} (hT : RegularOperator T)
    (hR : ∀ᶠ i in l, RegularOperator (R i))
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ v, ‖R i v - T v‖ ≤ ε * (‖v‖ + ‖T v‖))
    (hker : ∀ᶠ i in l, eigenCount ((R i).toPMap ⊤) {0} = eigenCount (T.toPMap ⊤) {0}) {δ : ℝ}
    (hδ : 0 < δ) (hoff : ∀ μ ∈ Set.Icc (-δ) δ, μ ≠ 0 → eigenspace (T.toPMap ⊤) μ = ⊥) :
    ∀ᶠ i in l, eigenCount ((R i).toPMap ⊤) (Set.Ico (-δ) 0) = 0 := by
  have h1 : eigenCount (T.toPMap ⊤) (Set.Icc (-δ) δ) = eigenCount (T.toPMap ⊤) {0} :=
    congrArg (fun W : Submodule ℝ S => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (Set.singleton_subset_iff.mpr ⟨by linarith, hδ.le⟩) fun μ hμ hne => hoff μ hμ hne)
  filter_upwards [hT.eventually_eigenCount_eq hR hc
      (hoff (-δ) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hδ.ne'))
      (hoff δ ⟨by linarith, le_rfl⟩ hδ.ne'), hker, hR] with i hi hik hiR
  exact eigenCount_Ico_neg_eq_zero hiR hδ.le (by rw [hi, h1, hik])

section Homotopy

variable {T : ℝ → ℝ → End ℝ S} {D : ℝ → ℝ → (V →ₗ.[ℝ] V)} {α β γ ν : ℝ}

/-- Near a point of the rectangle some level is, with either sign, off the spectrum. -/
theorem exists_nhds_eigenspace_eq_bot
    (hreg : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, RegularOperator (T u t))
    (hcont : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ),
      ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u, t),
        ∀ v, ‖T q.1 q.2 v - T u t v‖ ≤ ε * (‖v‖ + ‖T u t v‖))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc γ ν) (t : Set.Icc α β) :
    ∃ P U : Set ℝ, ∃ a, IsOpen U ∧ (t : ℝ) ∈ U ∧
      P ∈ 𝓝[Set.Icc γ ν] u₀ ∧ 0 < a ∧ ∀ u ∈ P ∩ Set.Icc γ ν, ∀ s ∈ U ∩ Set.Icc α β,
        eigenspace ((T u s).toPMap ⊤) a = ⊥ ∧ eigenspace ((T u s).toPMap ⊤) (-a) = ⊥ := by
  obtain ⟨t, ht⟩ := t
  have hr := hreg u₀ hu₀ t ht
  have := hr.finiteDimensional_spectralSubspace (-1) 1
  obtain ⟨a, ha, -, h1, h2, -⟩ := exists_pos_le_forall_eigenspace_eq_bot
    ((T u₀ t).toPMap ⊤) ((T u₀ t).toPMap ⊤) (one_pos (α := ℝ))
  obtain ⟨ε, hε, hp⟩ := hr.exists_pos_eigenspace_eq_bot h1
  obtain ⟨δ, hδ, hn⟩ := hr.exists_pos_eigenspace_eq_bot h2
  have h : ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u₀, t),
      eigenspace ((T q.1 q.2).toPMap ⊤) a = ⊥ ∧ eigenspace ((T q.1 q.2).toPMap ⊤) (-a) = ⊥ := by
    filter_upwards [hcont u₀ hu₀ t ht ε hε, hcont u₀ hu₀ t ht δ hδ] with q hq hq'
    exact ⟨hp (T q.1 q.2) hq, hn (T q.1 q.2) hq'⟩
  rw [nhdsWithin_prod_eq] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.mp h
  obtain ⟨U, hU, htU, hUQ⟩ := mem_nhdsWithin.mp hQ
  refine ⟨P, U, a, hU, htU, hP, ha, fun u hu s hs => ?_⟩
  have hmem : (u, s) ∈ P ×ˢ Q := Set.mk_mem_prod hu.1 (hUQ hs)
  have hus := hPQ hmem
  simp only [Set.mem_ofPred_eq] at hus
  exact hus

/-- Near each value of the deformation parameter the spectral flows agree, if the kernels at both
ends keep their dimension. -/
theorem eventually_isSpectralFlow_of_homotopy (hαβ : α ≤ β) (e : S →ₗ[ℝ] V)
    (he : Function.Injective e)
    (hD : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, ∀ μ,
      eigenspace (D u t) μ = (eigenspace ((T u t).toPMap ⊤) μ).map e)
    (hreg : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, RegularOperator (T u t))
    (hcont : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ),
      ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u, t),
        ∀ v, ‖T q.1 q.2 v - T u t v‖ ≤ ε * (‖v‖ + ‖T u t v‖))
    (hends : ∀ u ∈ Set.Icc γ ν, eigenCount (D u α) {0} = eigenCount (D γ α) {0} ∧
      eigenCount (D u β) {0} = eigenCount (D γ β) {0})
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc γ ν) :
    ∃ n, ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀, IsSpectralFlow (D u) α β n := by
  have key := exists_nhds_eigenspace_eq_bot hreg hcont hu₀
  choose P U a hU hmem hP ha hgap using key
  obtain ⟨t, ht0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  choose i hi using hsub
  have htk : (t k : ℝ) = β := by rw [hk k le_rfl]
  have hsmall := (eventually_all_finset (Finset.range (k + 1))).mpr fun j _ =>
    (hreg u₀ hu₀ (t j) (t j).2).eventually_forall_eigenspace_eq_bot
  obtain ⟨δ, hδoff, hδ⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  set count : ℝ → ℝ → Set ℝ → ℤ := fun u s w => (eigenCount ((T u s).toPMap ⊤) w : ℤ) with hcount
  refine ⟨∑ j ∈ Finset.range k, (count u₀ (t (j + 1)) (Set.Icc (-δ) (a (i j))) -
    count u₀ (t j) (Set.Icc (-δ) (a (i j)))), ?_⟩
  have hcu : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀,
      ∀ v, ‖T u (t j) v - T u₀ (t j) v‖ ≤ ε * (‖v‖ + ‖T u₀ (t j) v‖) := fun j ε hε => by
    have hin : Tendsto (fun u : ℝ => (u, (t j : ℝ))) (𝓝[Set.Icc γ ν] u₀)
        (𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u₀, (t j : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by fun_prop : Continuous fun u : ℝ => (u, (t j : ℝ))).continuousWithinAt)
        (eventually_mem_nhdsWithin.mono fun u hu => ⟨hu, (t j).2⟩)
    exact hin.eventually (hcont u₀ hu₀ (t j) (t j).2 ε hε)
  have hru : ∀ j : ℕ, ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀, RegularOperator (T u (t j)) := fun j =>
    eventually_mem_nhdsWithin.mono fun u hu => hreg u hu _ (t j).2
  have hline : ∀ j : ℕ, ∀ x y : ℝ, eigenspace ((T u₀ (t j)).toPMap ⊤) x = ⊥ →
      eigenspace ((T u₀ (t j)).toPMap ⊤) y = ⊥ → ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀,
        count u (t j) (Set.Icc x y) = count u₀ (t j) (Set.Icc x y) := fun j x y hx hy =>
    ((hreg u₀ hu₀ _ (t j).2).eventually_eigenCount_eq (hru j) (hcu j) hx hy).mono
      fun u hu => congrArg Nat.cast hu
  have hoff : ∀ j ≤ k, eigenspace ((T u₀ (t j)).toPMap ⊤) δ = ⊥ ∧
      eigenspace ((T u₀ (t j)).toPMap ⊤) (-δ) = ⊥ := fun j hj =>
    ⟨hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) δ ⟨by linarith, le_rfl⟩ hδ0.ne',
      hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (-δ) ⟨le_rfl, by linarith⟩
        (neg_ne_zero.mpr hδ0.ne')⟩
  have hPall : ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀, ∀ j ∈ Finset.range k, u ∈ P (i j) :=
    (eventually_all_finset _).mpr fun j _ => hP (i j)
  have hseg : ∀ j < k, ∀ u ∈ Set.Icc γ ν, u ∈ P (i j) → ∀ s : ℝ,
      (t j : ℝ) ≤ s → s ≤ (t (j + 1) : ℝ) →
        eigenspace ((T u s).toPMap ⊤) (a (i j)) = ⊥ ∧
          eigenspace ((T u s).toPMap ⊤) (-a (i j)) = ⊥ := by
    intro j _ u hu hPu s hs hs'
    have hsI : s ∈ Set.Icc α β := ⟨(t j).2.1.trans hs, hs'.trans (t (j + 1)).2.2⟩
    exact hgap _ u ⟨hPu, hu⟩ s
      ⟨hi j (show (⟨s, hsI⟩ : Set.Icc α β) ∈ Set.Icc (t j) (t (j + 1)) from ⟨hs, hs'⟩), hsI⟩
  have hnode : ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀, ∀ j ∈ Finset.range k,
      count u (t (j + 1)) (Set.Icc (-δ) (a (i j))) =
        count u₀ (t (j + 1)) (Set.Icc (-δ) (a (i j))) ∧
      count u (t j) (Set.Icc (-δ) (a (i j))) = count u₀ (t j) (Set.Icc (-δ) (a (i j))) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hP0 : u₀ ∈ P (i j) := mem_of_mem_nhdsWithin hu₀ (hP _)
    exact (hline (j + 1) _ _ (hoff _ hjk).2
      (hseg j hjk u₀ hu₀ hP0 _ (hmono j.le_succ) le_rfl).1).and
      (hline j _ _ (hoff _ hjk.le).2 (hseg j hjk u₀ hu₀ hP0 _ le_rfl (hmono j.le_succ)).1)
  have hT0 : ∀ u ∈ Set.Icc γ ν, eigenCount ((T u α).toPMap ⊤) {0} =
        eigenCount ((T u₀ α).toPMap ⊤) {0} ∧
      eigenCount ((T u β).toPMap ⊤) {0} = eigenCount ((T u₀ β).toPMap ⊤) {0} := fun u hu => by
    refine ⟨?_, ?_⟩ <;>
      rw [← eigenCount_eq_of_forall_eigenspace e he (fun μ _ => hD u hu _ (by simp [hαβ]) μ),
        ← eigenCount_eq_of_forall_eigenspace e he (fun μ _ => hD u₀ hu₀ _ (by simp [hαβ]) μ)]
    · exact (hends u hu).1.trans (hends u₀ hu₀).1.symm
    · exact (hends u hu).2.trans (hends u₀ hu₀).2.symm
  have hend : ∀ j ≤ k, (∀ u ∈ Set.Icc γ ν, eigenCount ((T u (t j)).toPMap ⊤) {0} =
        eigenCount ((T u₀ (t j)).toPMap ⊤) {0}) →
      ∀ᶠ u in 𝓝[Set.Icc γ ν] u₀, count u (t j) (Set.Ico (-δ) 0) = 0 := by
    intro j hj hz
    refine ((hreg u₀ hu₀ _ (t j).2).eventually_eigenCount_Ico_neg_eq_zero (hru j) (hcu j)
      (eventually_mem_nhdsWithin.mono hz) hδ0
      (hδoff j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))).mono fun u hu => ?_
    exact Int.natCast_eq_zero.mpr hu
  filter_upwards [self_mem_nhdsWithin, hPall, hnode,
    hend 0 k.zero_le (fun u hu => by simpa only [ht0] using (hT0 u hu).1),
    hend k le_rfl (fun u hu => by simpa only [htk] using (hT0 u hu).2)] with u hu hPu hn h0 hβ
  refine ⟨k, fun j => (t j : ℝ), fun j => a (i j), by simp [ht0], htk, fun j hj => ?_, ?_⟩
  · have hIcc : Set.Icc (t j : ℝ) (t (j + 1) : ℝ) ⊆ Set.Icc α β :=
      Set.Icc_subset_Icc (t j).2.1 (t (j + 1)).2.2
    refine ⟨hmono j.le_succ, IsGapLevel.of_eigenspace_eq_map e he
      (fun s hs μ _ => hD u hu s (hIcc hs) μ) (isGapLevel_of_regularOperator (ha _)
        (fun s hs => hreg u hu s (hIcc hs)) (fun s hs ε hε => ?_)
        fun s hs => hseg j hj u hu (hPu j (Finset.mem_range.mpr hj)) s hs.1 hs.2)⟩
    have hin : Tendsto (fun r : ℝ => (u, r)) (𝓝[Set.Icc (t j : ℝ) (t (j + 1) : ℝ)] s)
        (𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u, s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by fun_prop : Continuous fun r : ℝ => (u, r)).continuousWithinAt)
        (eventually_mem_nhdsWithin.mono fun r hr => ⟨hu, hIcc hr⟩)
    exact hin.eventually (hcont u hu s (hIcc hs) ε hε)
  · have htel : ∀ j ∈ Finset.range k,
        (eigenCount (D u (t (j + 1))) (Set.Icc 0 (a (i j))) : ℤ) -
          (eigenCount (D u (t j)) (Set.Icc 0 (a (i j))) : ℤ) =
        (count u₀ (t (j + 1)) (Set.Icc (-δ) (a (i j))) -
          count u₀ (t j) (Set.Icc (-δ) (a (i j)))) -
        (count u (t (j + 1)) (Set.Ico (-δ) 0) - count u (t j) (Set.Ico (-δ) 0)) := by
      intro j hj
      rw [← (hn j hj).1, ← (hn j hj).2,
        eigenCount_eq_of_forall_eigenspace e he fun μ _ => hD u hu _ (t (j + 1)).2 μ,
        eigenCount_eq_of_forall_eigenspace e he fun μ _ => hD u hu _ (t j).2 μ]
      simp only [hcount, (hreg u hu _ (t (j + 1)).2).eigenCount_Icc_neg_eq_add hδ0.le (ha _).le,
        (hreg u hu _ (t j).2).eigenCount_Icc_neg_eq_add hδ0.le (ha _).le, Nat.cast_add]
      ring
    have h2 := Finset.sum_range_sub (fun j => count u (t j) (Set.Ico (-δ) 0)) k
    simp only [h0, hβ, sub_self, Finset.sum_sub_distrib] at h2
    rw [Finset.sum_congr rfl htel]
    simp only [Finset.sum_sub_distrib]
    linarith

/-- **Homotopy invariance of the spectral flow.** Let `D u` be families of partially defined
operators whose eigenspaces come from regular operators continuous in both parameters for
relative bounds. If the multiplicity of zero at each end does not depend on `u`, all the families
have the same spectral flow. -/
theorem isSpectralFlow_of_homotopy (hαβ : α ≤ β) (e : S →ₗ[ℝ] V)
    (he : Function.Injective e)
    (hD : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, ∀ μ,
      eigenspace (D u t) μ = (eigenspace ((T u t).toPMap ⊤) μ).map e)
    (hreg : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, RegularOperator (T u t))
    (hcont : ∀ u ∈ Set.Icc γ ν, ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ),
      ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc γ ν ×ˢ Set.Icc α β] (u, t),
        ∀ v, ‖T q.1 q.2 v - T u t v‖ ≤ ε * (‖v‖ + ‖T u t v‖))
    (hends : ∀ u ∈ Set.Icc γ ν, eigenCount (D u α) {0} = eigenCount (D γ α) {0} ∧
      eigenCount (D u β) {0} = eigenCount (D γ β) {0})
    {u u' : ℝ} (hu : u ∈ Set.Icc γ ν) (hu' : u' ∈ Set.Icc γ ν) {n : ℤ}
    (h : IsSpectralFlow (D u) α β n) : IsSpectralFlow (D u') α β n := by
  classical
  have hloc := fun w (hw : w ∈ Set.Icc γ ν) =>
    eventually_isSpectralFlow_of_homotopy hαβ e he hD hreg hcont hends hw
  have hex : ∀ w ∈ Set.Icc γ ν, ∃ m, IsSpectralFlow (D w) α β m := fun w hw => by
    obtain ⟨m, hm⟩ := hloc w hw
    exact ⟨m, (hm.self_of_nhdsWithin hw)⟩
  set F : ℝ → ℤ := fun w => if hw : w ∈ Set.Icc γ ν then (hex w hw).choose else 0 with hF
  have hFs : ∀ w ∈ Set.Icc γ ν, IsSpectralFlow (D w) α β (F w) := fun w hw => by
    simp only [hF, dif_pos hw]
    exact (hex w hw).choose_spec
  have hFc : ContinuousOn F (Set.Icc γ ν) := fun w hw => by
    obtain ⟨m, hm⟩ := hloc w hw
    refine (continuousWithinAt_const (b := m)).congr_of_eventuallyEq ?_
      ((hFs w hw).unique (hm.self_of_nhdsWithin hw))
    filter_upwards [hm, self_mem_nhdsWithin] with x hx hxI
    exact (hFs x hxI).unique hx
  rw [← (hFs u hu).unique h, isPreconnected_Icc.constant hFc hu hu']
  exact hFs u' hu'

end Homotopy

end SpectralFlow
