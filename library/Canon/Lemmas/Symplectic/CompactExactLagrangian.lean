import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The primitive on a compact exact Lagrangian submanifold

On a compact exact Lagrangian submanifold the Liouville form is the differential of a function.  It
is the same to ask for a smooth function on the submanifold and for one on the whole space.

## Main results

* `HigherBord.exists_contDiff_eqOn`: a smooth function on a closed submanifold extends to the space.
* `EmbeddedKahler.exists_primitive_iff_contDiffOn`: the primitive may be a function on the
  submanifold.
* `EmbeddedKahler.isCompactExactLagrangian_iff_contDiffOn`: compact exact Lagrangian submanifolds,
  with a function on the submanifold.
-/

open Filter Set

open scoped ContDiff Manifold Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A smooth function on a closed submanifold extends to the whole space.** -/
theorem exists_contDiff_eqOn {L : Set E} (hL : IsSubmanifold d L) (hc : IsClosed L) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f L) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f L := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    𝓘(ℝ, E)
    (t := fun y => {v | y ∈ L → v = f y}) (fun y => by
      by_cases hy : y ∈ L
      · simp [hy]
      · simp [hy, convex_univ]) fun y => by
    by_cases hy : y ∈ L
    · obtain ⟨A, s, O, T, hO, hT, hyO, hs, hA, hsT⟩ := exists_flatChart hL hy
      refine ⟨O ∩ A ⁻¹' T, inter_mem (hO.mem_nhds hyO)
        ((hT.preimage A.continuous).mem_nhds (hA y ⟨hy, hyO⟩).1), f ∘ s ∘ A, ?_, fun z hz hzL => ?_⟩
      · have h : ContDiffOn ℝ ∞ (f ∘ s) T := hf.comp hs fun z hz => (hsT z hz).1.1
        exact (h.comp A.contDiff.contDiffOn fun z hz => hz.2).contMDiffOn
      · exact congrArg f (hA z ⟨hzL, hz.1⟩).2
    · exact ⟨Lᶜ, hc.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
        fun z hz hzL => absurd hzL hz⟩
  exact ⟨g, g.contMDiff.contDiff, fun y hy => hg y hy⟩

end HigherBord

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The primitive of the Liouville form on a compact submanifold may be a function on the
submanifold itself**: it extends to the whole space. -/
theorem exists_primitive_iff_contDiffOn [FiniteDimensional ℂ E] {d : ℕ} {L : Set E}
    (hL : HigherBord.IsSubmanifold d L) (hc : IsCompact L) :
    (∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = liouvilleForm y v) ↔
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f L ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, fderivWithin ℝ f L y v = liouvilleForm y v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have key {f g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiffOn ℝ ∞ f L) (h : EqOn g f L) {y v : E}
      (hy : y ∈ L) (hv : v ∈ tangent L y) : fderiv ℝ g y v = fderivWithin ℝ f L y v := by
    have h₁ := ((hf y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt.congr h (h hy)
    have h₂ : tangent L y ≤ LinearMap.eqLocus (fderiv ℝ g y).toLinearMap
        (fderivWithin ℝ f L y).toLinearMap := Submodule.span_le.2
      ((hg.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.unique_on h₁)
    exact h₂ hv
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf.contDiffOn, fun y hy v hv =>
      (key hf hf.contDiffOn (fun _ _ => rfl) hy hv).symm.trans (h y hy v hv)⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨g, hg, hgf⟩ := HigherBord.exists_contDiff_eqOn hL hc.isClosed hf
    exact ⟨g, hg, fun y hy v hv => (key hg hf hgf hy hv).trans (h y hy v hv)⟩

/-- **A compact exact Lagrangian submanifold `L` of `Y` is a compact submanifold of half the
dimension on which the symplectic form vanishes and the Liouville form is the differential of a
smooth function on `L` itself**: no function on the surrounding space is needed. -/
theorem isCompactExactLagrangian_iff_contDiffOn [FiniteDimensional ℂ E] {Y L : Set E} :
    IsCompactExactLagrangian Y L ↔ IsSymplecticSubmanifold Y ∧ L ⊆ Y ∧ IsCompact L ∧
      (∃ d : ℕ, HigherBord.IsSubmanifold d L ∧
        ∀ y ∈ L, Module.finrank ℝ (tangent Y y) = 2 * d) ∧
      (∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) ∧
      ∃ f : E → ℝ, ContDiffOn ℝ ∞ f L ∧
        ∀ y ∈ L, ∀ v ∈ tangent L y, fderivWithin ℝ f L y v = liouvilleForm y v := by
  refine ⟨fun h => ?_, fun ⟨hY, hs, hc, ⟨d, hd, hn⟩, h0, hf⟩ =>
    ⟨hY, hs, hc, ⟨d, hd, hn⟩, h0, (exists_primitive_iff_contDiffOn hd hc).2 hf⟩⟩
  obtain ⟨d, hd, hn⟩ := h.exists_isSubmanifold
  exact ⟨h.isSymplecticSubmanifold, h.subset, h.isCompact, ⟨d, hd, hn⟩, h.symplecticForm_eq_zero,
    (exists_primitive_iff_contDiffOn hd h.isCompact).1 h.exists_primitive⟩

end EmbeddedKahler
