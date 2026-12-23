/-
The Wheeling map of series and the logarithm.
-/
import Canon.Jacobi.CompletedWheeling
import Canon.Jacobi.WheelingEquiv
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Wheeling.ModuleStrand
import Canon.Lemmas.Jacobi.Wheeling.WheelSites
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The Wheeling map and the logarithm

The Wheeling map `χ ∘ ∂_Ω` is a homomorphism of algebras that keeps the degree, so on series it
carries the logarithm for the disjoint union to the logarithm for the connected sum.

## Main results

* `SkeinStructure.LoopExpansion.exists_algEquiv_completedWheeling`: **the Wheeling theorem**.
* `SkeinStructure.LoopExpansion.completedWheeling_log`: it commutes with the logarithm.
* `SkeinStructure.LoopExpansion.completedWheeling_injective`: it is injective.
-/

open Jacobi Jacobi.TangleSpace

noncomputable section

namespace SkeinStructure.LoopExpansion

variable (k : Type*) [Field k] [CharZero k]

/-- On series the Wheeling map is the extension of a homomorphism of algebras. -/
private theorem exists_completedWheeling_eq_map : ∃ (φ : OpenSpace k →ₐ[k] ClosedSpace k)
    (hφ : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      φ a ∈ degreePart k (fun _ : Unit => SiteKind.circle) d),
    ∀ x, completedWheeling k x = GradedCompletion.map φ hφ x := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  let f : OpenSpace k →ₗ[k] ClosedSpace k :=
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
      wheelingMap k () (Or.inl rfl)
  have hf : ∀ x y, f (x * y) = f x * f y :=
    (wheeling_of_isWheelMap wheelKinds_variable injective_wheelVariable wheelKinds_zero
      (TangleSpace.isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
        wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours)).2
  have h1 : f 1 = 1 := by
    simp only [f, LinearMap.comp_apply]
    rw [wheelingMap_one, symmetrizationAt_one]
  let φ : OpenSpace k →ₐ[k] ClosedSpace k := AlgHom.ofLinearMap f h1 hf
  have hφ : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      φ a ∈ degreePart k (fun _ : Unit => SiteKind.circle) d := fun d a ha =>
    symmetrizationAt_mem_degreePart_of_mem (Or.inr ⟨Or.inl rfl, rfl⟩)
      (fun t ht => absurd (Subsingleton.elim t ()) ht) d _
      (wheelingMap_mem_degreePart k () (Or.inl rfl) ha)
  refine ⟨φ, hφ, fun x => GradedCompletion.ext fun d => ?_⟩
  rw [GradedCompletion.component_map, completedWheeling, LinearMap.comp_apply,
    completedSymmetrization, GradedCompletion.component_mapL, GradedCompletion.component_mapL]
  rfl

/-- **The Wheeling theorem** for series: the Wheeling map is an isomorphism from the algebra of
series of open diagrams, with the disjoint union, to the algebra of series of diagrams on a circle,
with the connected sum. -/
theorem exists_algEquiv_completedWheeling :
    ∃ e : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk) ≃ₐ[k]
      GradedCompletion (degreePart k fun _ : Unit => SiteKind.circle),
      ∀ x, completedWheeling k x = e x := by
  obtain ⟨φ, hφ, e⟩ := exists_completedWheeling_eq_map k
  refine ⟨.ofBijective (GradedCompletion.map φ hφ) ?_, e⟩
  rw [← funext e]
  exact (completedSymmetrization_bijective k).comp (wheelingEquiv k).bijective

/-- The Wheeling map carries the logarithm for the disjoint union to the logarithm for the
connected sum. -/
theorem completedWheeling_log
    (g : GradedCompletion (degreePart k fun _ : Unit => SiteKind.asterisk)) :
    completedWheeling k (GradedCompletion.log g) =
      GradedCompletion.log (completedWheeling k g) := by
  obtain ⟨φ, hφ, e⟩ := exists_completedWheeling_eq_map k
  rw [e, e, GradedCompletion.map_log]

/-- The Wheeling map of series is injective. -/
theorem completedWheeling_injective : Function.Injective (completedWheeling k) :=
  (completedSymmetrization_bijective k).1.comp (wheelingEquiv k).injective

end SkeinStructure.LoopExpansion

end
