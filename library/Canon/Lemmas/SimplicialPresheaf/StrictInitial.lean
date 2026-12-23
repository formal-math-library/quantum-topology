import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Lemmas.SSet.KanHomotopy

/-!
# The initial simplicial presheaf is strict

A map of simplicial presheaves to the initial one is an isomorphism, the map from the initial one
is an objectwise monomorphism, and a colimit of initial objects is initial. Isomorphisms are weak equivalences of every
localisation.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace CategoryTheory.SimplicialPresheaf

variable {J : Type} [SmallCategory J]

/-- A map to the initial presheaf of simplicial sets is an isomorphism. -/
theorem isIso_to_initial {X : J ⥤ SSet.{0}} (f : X ⟶ ⊥_ _) : IsIso f := by
  have h : ∀ j, IsIso (f.app j) := fun j => by
    have h' : ∀ n, IsIso ((f.app j).app n) := fun n => by
      have := DiscretePresheaf.isEmpty_initial_obj (J := J) j n
      refine (isIso_iff_bijective _).2 ⟨fun a => this.elim ((f.app j).app n a), fun b => this.elim b⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The map from the initial presheaf is a cofibration. -/
theorem injectiveCofibrations_initial_to (X : J ⥤ SSet.{0}) :
    injectiveCofibrations J (initial.to X) := fun j =>
  have h : ∀ n, Mono (((initial.to X).app j).app n) := fun n => by
    have := DiscretePresheaf.isEmpty_initial_obj (J := J) j n
    exact (mono_iff_injective _).2 fun a => this.elim a
  NatTrans.mono_of_mono_app _

/-- A colimit of a diagram of initial objects is initial. -/
theorem isIso_desc_of_initial {I : Type} [SmallCategory I] {Q : I ⥤ J ⥤ SSet.{0}}
    (hQ : ∀ i, IsInitial (Q.obj i)) (c : Cocone Q) (hc : IsInitial c.pt) :
    IsIso (colimit.desc Q c) :=
  isIso_of_isInitial
    (IsInitial.ofUniqueHom (fun Z => colimit.desc _ ⟨Z, { app := fun i => (hQ i).to Z
                                                          naturality := fun i _ _ =>
                                                            (hQ i).hom_ext _ _ }⟩)
      fun _ _ => colimit.hom_ext fun i => (hQ i).hom_ext _ _) hc _

/-- Isomorphisms are weak equivalences of every localisation. -/
theorem localWeakEquivalences_isIso (S : MorphismProperty (J ⥤ SSet.{0})) {X Y : J ⥤ SSet.{0}}
    (f : X ⟶ Y) [IsIso f] : localWeakEquivalences S f := fun Z _ => by
  have : IsIso (mappingSpacePrecomp f Z) :=
    ⟨mappingSpacePrecomp (inv f) Z,
      by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.inv_hom_id,
        SSet.KanHomotopy.mappingSpacePrecomp_id],
      by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.hom_inv_id,
        SSet.KanHomotopy.mappingSpacePrecomp_id]⟩
  exact DiscretePresheaf.weakEquivalences_of_isIso _

end CategoryTheory.SimplicialPresheaf

end
