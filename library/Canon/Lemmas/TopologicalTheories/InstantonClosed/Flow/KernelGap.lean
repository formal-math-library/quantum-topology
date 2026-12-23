/-
A gap beside zero along a compact family of operators whose kernels have one dimension.
-/
import Canon.Lemmas.SpectralFlow.RegularHomotopy

/-!
# A gap beside zero along a family

Along a family of regular operators, continuous for relative bounds, the number of eigenvalues in
a window about zero is constant near each point.  So where the kernels all have the same dimension
no eigenvalue tends to zero, and over a compact set one window holds the kernels alone.

## Main results

* `SpectralFlow.exists_pos_forall_eigenspace_eq_bot_of_eigenCount_eq`: the gap.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {X : Type*} [TopologicalSpace X]
  {K : Set X} {T : X → End ℝ S}

/-- An operator whose window about zero holds no more than the kernel has no other eigenvalue in
it. -/
theorem RegularOperator.eigenspace_eq_bot_of_eigenCount_le {T : End ℝ S} (hT : RegularOperator T)
    {c μ : ℝ} (hμ : μ ∈ Icc (-c) c) (h0 : μ ≠ 0)
    (h : eigenCount (T.toPMap ⊤) (Icc (-c) c) ≤ eigenCount (T.toPMap ⊤) {0}) :
    eigenspace (T.toPMap ⊤) μ = ⊥ := by
  have hc : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.1, hμ.2]⟩
  have := hT.finiteDimensional_spectralSubspace (-c) c
  have := Submodule.finiteDimensional_of_le
    (spectralSubspace_mono (T.toPMap ⊤) (singleton_subset_iff.2 hμ))
  have := Submodule.finiteDimensional_of_le
    (spectralSubspace_mono (T.toPMap ⊤) (singleton_subset_iff.2 hc))
  have hle : eigenCount (T.toPMap ⊤) ({0} ∪ {μ}) ≤ eigenCount (T.toPMap ⊤) (Icc (-c) c) :=
    Submodule.finrank_mono (spectralSubspace_mono _
      (union_subset (singleton_subset_iff.2 hc) (singleton_subset_iff.2 hμ)))
  rw [eigenCount_union _ (disjoint_singleton.2 h0.symm)] at hle
  have hz : eigenCount (T.toPMap ⊤) {μ} = 0 := by omega
  simpa [eigenCount, spectralSubspace] using Submodule.finrank_eq_zero.1 hz

/-- **A gap beside zero.**  Over a compact set, a continuous family of regular operators whose
kernels all have one dimension has no eigenvalues in a punctured window about zero. -/
theorem exists_pos_forall_eigenspace_eq_bot_of_eigenCount_eq (hK : IsCompact K)
    (hT : ∀ x ∈ K, RegularOperator (T x))
    (hcont : ∀ x ∈ K, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[K] x, ∀ v,
      ‖T y v - T x v‖ ≤ ε * (‖v‖ + ‖T x v‖))
    {k : ℕ} (hker : ∀ x ∈ K, eigenCount ((T x).toPMap ⊤) {0} = k) :
    ∃ c > 0, ∀ x ∈ K, ∀ μ ∈ Icc (-c) c, μ ≠ 0 → eigenspace ((T x).toPMap ⊤) μ = ⊥ := by
  refine hK.induction_on (p := fun s => ∃ c > 0, ∀ x ∈ s, ∀ μ ∈ Icc (-c) c, μ ≠ 0 →
      eigenspace ((T x).toPMap ⊤) μ = ⊥) ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨c, hc, h⟩ ⟨d, hd, h'⟩ => ⟨min c d, lt_min hc hd, fun x hx μ hμ => hx.elim
      (fun hx => h x hx μ ⟨(neg_le_neg (min_le_left c d)).trans hμ.1, hμ.2.trans (min_le_left c d)⟩)
      fun hx => h' x hx μ ⟨(neg_le_neg (min_le_right c d)).trans hμ.1,
        hμ.2.trans (min_le_right c d)⟩⟩) fun x hx => ?_
  obtain ⟨c, hoff, hc⟩ :=
    ((hT x hx).eventually_forall_eigenspace_eq_bot.and self_mem_nhdsWithin).exists
  replace hc : 0 < c := hc
  have hwin : eigenCount ((T x).toPMap ⊤) (Icc (-c) c) = k := by
    rw [← hker x hx]
    exact congrArg (fun W : Submodule ℝ S => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (singleton_subset_iff.2 ⟨by linarith, hc.le⟩) fun μ hμ hne => hoff μ hμ hne)
  have hev := (hT x hx).eventually_eigenCount_eq (l := 𝓝[K] x) (R := T)
    (eventually_mem_nhdsWithin.mono hT) (hcont x hx)
    (hoff (-c) ⟨le_rfl, by linarith⟩ (neg_ne_zero.2 hc.ne')) (hoff c ⟨by linarith, le_rfl⟩ hc.ne')
  refine ⟨{y | y ∈ K ∧ eigenCount ((T y).toPMap ⊤) (Icc (-c) c) = k},
    (eventually_mem_nhdsWithin.and hev).mono fun y hy => ⟨hy.1, hy.2.trans hwin⟩,
    c, hc, fun y hy μ hμ h0 => ?_⟩
  exact (hT y hy.1).eigenspace_eq_bot_of_eigenCount_le hμ h0 (by rw [hy.2, hker y hy.1])

end SpectralFlow
