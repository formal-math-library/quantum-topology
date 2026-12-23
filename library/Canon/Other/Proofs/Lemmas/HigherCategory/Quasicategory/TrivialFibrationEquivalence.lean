import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Trivial fibrations and homotopies of edges

A trivial fibration onto a quasicategory is a categorical equivalence of quasicategories.
Invertibly homotopic maps into a quasicategory take an edge to equivalences at the same time, so
categorical equivalences reflect equivalence edges; so do the two ends of an edge of paths.

## Main results

* `SSet.quasicategory_of_rlp`, `SSet.isCategoricalEquivalence_of_rlp`
* `SSet.IsCategoricalEquivalence_o.isEquivalenceEdge_app_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The source of a trivial fibration onto a quasicategory is one. -/
theorem quasicategory_of_rlp [Quasicategory Y] {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : Quasicategory X where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ p)
    have : Mono (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι := inferInstance
    have := hp _ this
    have sq : CommSq σ₀ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p τ := ⟨hτ⟩
    exact ⟨sq.lift, sq.fac_left.symm⟩

/-- A trivial fibration is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_rlp {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : IsCategoricalEquivalence_o p := by
  obtain ⟨s, hs⟩ := exists_hom_of_rlp hp (𝟙 Y)
  refine ⟨s, ?_, ?_⟩
  · obtain ⟨η, hη⟩ := exists_homotopy_of_rlp hp (f := 𝟙 X) (g := p ≫ s) (Homotopy.constant p)
      (Category.id_comp p) (by rw [Category.assoc, hs, Category.comp_id])
    exact ⟨η, (Homotopy.isInvertible_constant p).of_rlp hp hη⟩
  · rw [hs]
    exact ⟨Homotopy.constant _, Homotopy.isInvertible_constant _⟩

/-- The end of an invertible homotopy takes an edge to an equivalence if the start does. -/
theorem Homotopy.IsInvertible.isEquivalenceEdge_of_start [Quasicategory Y] {f g : X ⟶ Y}
    {H : Homotopy f g} (hH : H.IsInvertible) {e : X _⦋1⦌}
    (he : IsEquivalenceEdge_o (Edge.mk' (f.app _ e))) :
    IsEquivalenceEdge_o (Edge.mk' (g.app _ e)) := by
  have := hH.cylinder.isEquivalenceEdge_atTime_one e (by rwa [H.atTime_zero_cylinder])
  rwa [H.atTime_one_cylinder] at this

/-- Invertibly homotopic maps take an edge to equivalences at the same time. -/
theorem Homotopy.IsInvertible.isEquivalenceEdge_iff [Quasicategory Y] {f g : X ⟶ Y}
    {H : Homotopy f g} (hH : H.IsInvertible) (e : X _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) ↔ IsEquivalenceEdge_o (Edge.mk' (g.app _ e)) :=
  ⟨hH.isEquivalenceEdge_of_start, fun he ↦
    hH.exists_reverse.elim fun _ hH' ↦ hH'.isEquivalenceEdge_of_start he⟩

/-- A categorical equivalence reflects equivalence edges. -/
theorem IsCategoricalEquivalence_o.isEquivalenceEdge_app_iff [Quasicategory X] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) (e : X _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ e)) ↔ IsEquivalenceEdge_o (Edge.mk' e) := by
  refine ⟨fun h ↦ ?_, fun h ↦ isEquivalenceEdge_mk'_app h f⟩
  obtain ⟨g, ⟨η, hη⟩, -⟩ := hf
  exact (hη.isEquivalenceEdge_iff e).2 (isEquivalenceEdge_mk'_app h g)

/-- The start of an edge of invertible paths maps to an equivalence exactly when its end is one. -/
theorem isEquivalenceEdge_pathEnd_iff [Quasicategory Y] {f : X ⟶ Y}
    (s : (pathSpace_o f) _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (f.app _ s.start)) ↔
      IsEquivalenceEdge_o (Edge.mk' ((pathEnd f).app _ s)) := by
  obtain ⟨H, hH, -⟩ := exists_homotopy_pathSpace (yonedaEquiv.symm s)
  have key := hH.isEquivalenceEdge_iff (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have e : (yonedaEquiv.symm s).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = s :=
    yonedaEquiv.apply_symm_apply s
  have e' : ∀ {Z : SSet.{u}} (q : pathSpace_o f ⟶ Z),
      (yonedaEquiv.symm s ≫ q).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = q.app _ s :=
    fun q ↦ congrArg (q.app _) e
  rw [e', e'] at key
  exact key

end SSet
