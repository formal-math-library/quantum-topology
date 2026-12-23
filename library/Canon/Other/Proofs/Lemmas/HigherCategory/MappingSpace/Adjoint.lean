import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Right adjoints of restrictions

A right adjoint of the restriction of diagrams of simplicial sets along a functor preserves
injective fibrancy and injective fibrations, and the mapping spaces into its values are those out
of the restrictions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {I J : Type} [SmallCategory I] [SmallCategory J] {F : I ⥤ J}
  {G : (I ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u})}
  (adj : (Functor.whiskeringLeft I J SSet.{u}).obj F ⊣ G)

theorem mono_whiskerLeft {A B : J ⥤ SSet.{u}} (i : A ⟶ B) (hi : Mono i) :
    Mono (Functor.whiskerLeft F i) := by
  have : ∀ x, Mono ((Functor.whiskerLeft F i).app x) := fun x ↦ inferInstanceAs (Mono (i.app _))
  exact NatTrans.mono_of_mono_app _

include adj in
/-- A right adjoint of a restriction preserves injective fibrancy. -/
theorem IsInjectivelyFibrant.of_adjunction {A : I ⥤ SSet.{u}} (hA : IsInjectivelyFibrant A) :
    IsInjectivelyFibrant (G.obj A) := fun P Q i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hA (Functor.whiskerLeft F i) (mono_whiskerLeft i hi) (fun _ ↦ hw _)
    ((adj.homEquiv _ _).symm u)
  exact ⟨adj.homEquiv _ _ v, (adj.homEquiv _ _).symm.injective
    ((adj.homEquiv_naturality_left_symm _ _).trans
      ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

include adj in
/-- A right adjoint of a restriction preserves injective fibrations. -/
theorem IsInjectiveFibration.map_of_adjunction {A B : I ⥤ SSet.{u}} {p : A ⟶ B}
    (hp : IsInjectiveFibration p) : IsInjectiveFibration (G.map p) := fun _ _ i hi hw ↦
  (adj.hasLiftingProperty_iff i p).1
    (hp (Functor.whiskerLeft F i) (mono_whiskerLeft i hi) fun _ ↦ hw _)

namespace mapSpace

/-- The mapping space into a value of a right adjoint of a restriction is the mapping space out of
the restriction. -/
noncomputable def adjointIso (W : J ⥤ SSet.{u}) (A : I ⥤ SSet.{u}) :
    mapSpace W (G.obj A) ≅ mapSpace (F ⋙ W) A :=
  NatIso.ofComponents
    (fun l ↦ (adj.homEquiv (W ⋙ tensorRight (SSet.stdSimplex.obj l.unop)) A).symm.toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ adj.homEquiv_naturality_left_symm _ φ

/-- The identification of mapping spaces is natural in the target. -/
theorem postcomp_adjointIso (W : J ⥤ SSet.{u}) {A B : I ⥤ SSet.{u}} (p : A ⟶ B) :
    postcomp W (G.map p) ≫ (adjointIso adj W B).hom =
      (adjointIso adj W A).hom ≫ postcomp (F ⋙ W) p :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
    adj.homEquiv_naturality_right_symm φ p

include adj in
/-- Composition with the image of a map is a weak equivalence exactly when composition with the
map is one out of the restriction. -/
theorem isWeakEquivalence_postcomp_map_iff (W : J ⥤ SSet.{u}) {A B : I ⥤ SSet.{u}} (p : A ⟶ B) :
    IsWeakEquivalence (postcomp W (G.map p)) ↔ IsWeakEquivalence (postcomp (F ⋙ W) p) := by
  rw [← IsWeakEquivalence.comp_iff_left (f := postcomp W (G.map p))
    (IsWeakEquivalence.of_isIso (adjointIso adj W B).hom), postcomp_adjointIso]
  exact IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)

end mapSpace

end Canon
