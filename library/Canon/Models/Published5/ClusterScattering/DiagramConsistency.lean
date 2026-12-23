import Canon.Models.Published5.ClusterScattering.Stability

open Filter Topology Cluster MeasureTheory
open scoped ContDiff

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- Almost every translate of a point lies on no rational hyperplane. -/
theorem ae_intPairing_add_ne_zero (x : ι → ℝ) :
    ∀ᵐ c : ι → ℝ, ∀ n : ι → ℤ, n ≠ 0 → intPairing n (x + c) ≠ 0 := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun hn => ?_
  filter_upwards [ae_notMem_of_surjective volume (pairingMap n) (pairingMap_surjective hn)
    (Real.volume_singleton (a := -intPairing n x))] with c hc h
  rw [intPairing_add_right] at h
  exact hc (eq_neg_of_add_eq_zero_right h)

/-- Almost every translate of a smooth immersion is generic for all rational hyperplanes. -/
theorem ae_isGenericPath_add {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (himm : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0) :
    ∀ᵐ c : ι → ℝ, IsGenericPath (rationalHyperplanes ι) fun t => γ t + c := by
  filter_upwards [ae_intPairing_add_ne_zero (γ 0), ae_intPairing_add_ne_zero (γ 1),
    ae_isGeneral_add (U := Set.univ) fun t _ =>
      (hγ.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt] with c h0 h1 h
  exact isGenericPath_rationalHyperplanes_iff.2 ⟨hγ.add contDiff_const,
    fun t ht => by rw [deriv_add_const]; exact himm t ht, h0, h1, fun t _ => (h t trivial).1,
    fun t _ n hn h' => by
      rw [deriv_add_const]
      exact (h t trivial).2 n hn h'⟩

/-- **Consistency of a scattering diagram.**  A scattering diagram is consistent if and only if its
family of wall functions is. -/
theorem isQuantumConsistent_diagramFamily_iff [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) {𝔇 : ScatteringDiagram B k} {q : kˣ} :
    (diagramFamily hB hI 𝔇).IsQuantumConsistent q ↔ 𝔇.IsQuantumConsistent q := by
  refine ⟨fun h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m => ?_, isQuantumConsistent_diagramFamily hB hI⟩
  obtain ⟨c, ⟨hc, hc'⟩, ⟨l₁, hl₁, he₁⟩, ⟨l₂, hl₂, he₂⟩⟩ := (Measure.dense_of_ae
    ((ae_isGenericPath_add hγ.1 hγ.2.1).and
      (ae_isGenericPath_add hγ'.1 hγ'.2.1))).inter_nhds_nonempty
    ((eventually_exists_isCrossingList hγ hl q).and (eventually_exists_isCrossingList hγ' hl' q))
  obtain ⟨L₁, hL₁⟩ := hc.exists_isCrossingList (diagramFamily hB hI 𝔇) ν.degree
  obtain ⟨L₂, hL₂⟩ := hc'.exists_isCrossingList (diagramFamily hB hI 𝔇) ν.degree
  rw [← he₁, ← he₂, agreeTo_pathOrderedProduct hB hI 𝔇 q hc hl₁ hL₁ m ν le_rfl,
    agreeTo_pathOrderedProduct hB hI 𝔇 q hc' hl₂ hL₂ m ν le_rfl]
  exact h _ _ hc hc' (by simp only [h0]) (by simp only [h1]) ν L₁ L₂ hL₁ hL₂ m

end Published5.Scattering
