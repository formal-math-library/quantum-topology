import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Directions of exponentials of multi-simplicial spaces

Spreading a discrete simplicial space along a direction and multiplying by a corepresentable gives
the spreading, at other indices, of its product with a standard simplex. So if every direction of
an injectively fibrant multi-simplicial space restricts invertibly along the products of a map
with standard simplices, every direction of each of its exponentials restricts invertibly along
the map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- A map of multi-simplicial spaces bijective on all simplices is an isomorphism. -/
theorem isIso_of_bijective {X Y : MultiSimplicialSpace.{u} n} (φ : X ⟶ Y)
    (h : ∀ b m, Function.Bijective ((φ.app b).app m)) : IsIso φ := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun m ↦ (isIso_iff_bijective _).2 (h b m)

/-- Spreading at any indices is spreading at vanishing ones times a corepresentable. -/
def alongFromZero (k : MultiSimplex n) (S : SimplicialSpace.{u}) :
    (alongDirection i (fun _ ↦ ⦋0⦌)).obj S ⊗
        mapSpace.uliftCorep (op (Function.update k i ⦋0⦌)) ⟶ (alongDirection i k).obj S where
  app b :=
    { app := fun m ↦ ↾fun p ↦
        ((⟨fun j ↦ p.2.down.unop j.1 ≫ eqToHom (Function.update_of_ne j.2 _ _)⟩, p.1.2) :
          ULift.{u} (OtherCoordinates i k b.unop) × _)
      naturality := fun _ _ _ ↦ rfl }
  naturality {b b'} u := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨⟨g, s⟩, h⟩
    exact Prod.ext (ULift.ext _ _ (funext fun j ↦ Category.assoc _ _ _)) rfl

/-- The splitting of a spreading is an isomorphism. -/
theorem isIso_alongFromZero (k : MultiSimplex n) (S : SimplicialSpace.{u}) :
    IsIso (alongFromZero i k S) := by
  refine isIso_of_bijective _ fun b m ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨g, s⟩, ⟨h⟩⟩ ⟨⟨g', s'⟩, ⟨h'⟩⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)) e₂)
      (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j ↦ ?_)))
    rcases eq_or_ne j i with hj | hj
    · have : Subsingleton (b.unop j ⟶ Function.update k i ⦋0⦌ j) := by
        rw [hj, Function.update_self]
        infer_instance
      exact Subsingleton.elim _ _
    · exact (cancel_mono (eqToHom (Function.update_of_ne hj ⦋0⦌ k))).1
        (congrFun (congrArg ULift.down e₁) ⟨j, hj⟩)
  · rintro ⟨⟨g⟩, s⟩
    refine ⟨((⟨fun j ↦ SimplexCategory.const _ _ 0⟩, s), ⟨Quiver.Hom.op fun j ↦
      if hj : j = i then SimplexCategory.const _ ⦋0⦌ 0 ≫
        eqToHom (by rw [hj, Function.update_self]) else
        g ⟨j, hj⟩ ≫ eqToHom (Function.update_of_ne hj _ _).symm⟩),
      Prod.ext (ULift.ext _ _ (funext fun j ↦ ?_)) rfl⟩
    change (if hj : (j : Fin n) = i then _ else _) ≫ _ = g j
    rw [dif_neg j.2, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A discrete simplicial space spread at vanishing indices, times a corepresentable, is the
spreading of the product with a standard simplex. -/
def alongCorep (l : MultiSimplex n) (K : SSet.{u}) :
    (alongDirection i (fun _ ↦ ⦋0⦌)).obj (discreteSpace K) ⊗ mapSpace.uliftCorep (op l) ⟶
      (alongDirection i l).obj (discreteSpace (SSet.stdSimplex.{u}.obj (l i) ⊗ K)) where
  app b :=
    { app := fun m ↦ ↾fun p ↦
        ((⟨fun j ↦ p.2.down.unop j.1⟩,
            (SSet.stdSimplex.objEquiv.symm (p.2.down.unop i), p.1.2)) :
          ULift.{u} (OtherCoordinates i l b.unop) × _)
      naturality := fun _ _ _ ↦ rfl }
  naturality {b b'} u := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨⟨g, s⟩, h⟩
    rfl

/-- This comparison is an isomorphism. -/
theorem isIso_alongCorep (l : MultiSimplex n) (K : SSet.{u}) : IsIso (alongCorep i l K) := by
  refine isIso_of_bijective _ fun b m ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨g, s⟩, ⟨h⟩⟩ ⟨⟨g', s'⟩, ⟨h'⟩⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 e₂
    refine Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)) e₄)
      (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j ↦ ?_)))
    rcases eq_or_ne j i with rfl | hj
    · exact SSet.stdSimplex.objEquiv.symm.injective e₃
    · exact congrFun (congrArg ULift.down e₁) ⟨j, hj⟩
  · rintro ⟨⟨g⟩, t, s⟩
    refine ⟨((⟨fun j ↦ SimplexCategory.const _ _ 0⟩, s), ⟨Quiver.Hom.op fun j ↦
      if hj : j = i then eqToHom (by rw [hj]) ≫ SSet.stdSimplex.objEquiv t ≫
        eqToHom (by rw [hj]) else g ⟨j, hj⟩⟩), Prod.ext (ULift.ext _ _ (funext fun j ↦ dif_neg j.2))
      (Prod.ext (SSet.stdSimplex.objEquiv.injective ?_) rfl)⟩
    change (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm
      (if hj : i = i then _ else _))) = _
    rw [Equiv.apply_symm_apply, dif_pos rfl]
    simp

/-- Restriction along a spread map times a corepresentable is a weak equivalence exactly when,
in the direction, restriction along the product with a standard simplex is a trivial fibration. -/
theorem isWeakEquivalence_precomp_alongCorep_iff {Z : MultiSimplicialSpace.{u} n}
    (hZ : IsInjectivelyFibrant Z) {K L : SSet.{u}} (c : K ⟶ L) [Mono c] (l : MultiSimplex n) :
    IsWeakEquivalence (mapSpace.precomp
        ((alongDirection i (fun _ ↦ ⦋0⦌)).map (discreteSpaceMap c) ▷
          mapSpace.uliftCorep (op l)) Z) ↔
      (Z.direction i l).restrictionEquivalences (SSet.stdSimplex.{u}.obj (l i) ◁ c) := by
  let g := (alongDirection i l).map (discreteSpaceMap (SSet.stdSimplex.{u}.obj (l i) ◁ c))
  have := isIso_alongCorep i l K
  have := isIso_alongCorep i l L
  have e : (alongDirection i (fun _ ↦ ⦋0⦌)).map (discreteSpaceMap c) ▷ mapSpace.uliftCorep (op l) =
      alongCorep i l K ≫ g ≫ inv (alongCorep i l L) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    refine NatTrans.ext (funext fun b ↦ SSet.hom_ext fun m ↦ ?_)
    ext x
    rfl
  have : Mono (SSet.stdSimplex.{u}.obj (l i) ◁ c) :=
    ⟨fun u v w ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using w =≫ fst _ _)
      ((cancel_mono c).1 (by simpa using w =≫ snd _ _))⟩
  have := mono_discreteSpaceMap (SSet.stdSimplex.{u}.obj (l i) ◁ c)
  have := mono_alongDirection_map (i := i) (k := l)
    (discreteSpaceMap (SSet.stdSimplex.{u}.obj (l i) ◁ c))
  have := mapSpace.fibration_precomp g hZ
  have := mapSpace.kanComplex (X := (alongDirection i l).obj
    (discreteSpace (SSet.stdSimplex.{u}.obj (l i) ⊗ K))) hZ
  have h₁ : IsWeakEquivalence (mapSpace.precomp (alongCorep i l K) Z) :=
    IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (asIso (alongCorep i l K)) Z).inv
  have h₂ : IsWeakEquivalence (mapSpace.precomp (inv (alongCorep i l L)) Z) :=
    IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (asIso (alongCorep i l L)) Z).hom
  rw [e, mapSpace.precomp_comp, mapSpace.precomp_comp, IsWeakEquivalence.comp_iff_left h₁,
    IsWeakEquivalence.comp_iff_right h₂]
  exact ⟨fun h ↦ (rlp_precomp_alongDirection _ Z _).1 h.rlp_of_fibration,
    fun h ↦ .of_rlp ((rlp_precomp_alongDirection _ Z _).2 h)⟩

/-- If every direction restricts invertibly along the products of a map with simplices, the
directions of exponentials restrict invertibly along the map. -/
theorem restrictionEquivalences_direction_diagramExp {Z : MultiSimplicialSpace.{u} n}
    (hZ : IsInjectivelyFibrant Z) {K L : SSet.{u}} (c : K ⟶ L) [Mono c]
    (h : ∀ l : MultiSimplex n,
      (Z.direction i l).restrictionEquivalences (SSet.stdSimplex.{u}.obj (l i) ◁ c))
    (W : MultiSimplicialSpace.{u} n) (k : MultiSimplex n) :
    (MultiSimplicialSpace.direction (diagramExp W Z) i k).restrictionEquivalences c := by
  let k₀ : MultiSimplex n := fun _ ↦ ⦋0⦌
  have : Mono (discreteSpaceMap c) := mono_discreteSpaceMap c
  have hW := isInjectivelyFibrant_diagramExp W hZ
  intro A B j hj
  refine (hasLiftingProperty_precomp_alongDirection (discreteSpaceMap c) j _).1 ?_
  have := mono_alongDirection_map (i := i) (k := k) (discreteSpaceMap c)
  have := mapSpace.fibration_precomp ((alongDirection i k).map (discreteSpaceMap c)) hW
  have := mapSpace.kanComplex (X := (alongDirection i k).obj (discreteSpace K)) hW
  refine IsWeakEquivalence.rlp_of_fibration ?_ j hj
  rw [mapSpace.isWeakEquivalence_precomp_diagramExp_iff]
  -- from the indices vanishing off the direction
  let f₀ := (alongDirection i k₀).map (discreteSpaceMap c)
  have h₀ : ∀ V, IsWeakEquivalence (mapSpace.precomp (f₀ ▷ V) Z) :=
    mapSpace.isWeakEquivalence_precomp_whiskerRight hZ fun ⟨l⟩ ↦
      (isWeakEquivalence_precomp_alongCorep_iff i hZ c l).2 (h l)
  -- arbitrary indices
  let f := (alongDirection i k).map (discreteSpaceMap c)
  let C := mapSpace.uliftCorep (op (Function.update k i ⦋0⦌))
  let e : ∀ T : SSet.{u}, W ⊗ (alongDirection i k).obj (discreteSpace T) ≅
      (alongDirection i k₀).obj (discreteSpace T) ⊗ (C ⊗ W) := fun T ↦
    haveI := isIso_alongFromZero i k (discreteSpace T)
    β_ _ _ ≪≫ whiskerRightIso (asIso (alongFromZero i k (discreteSpace T))).symm W ≪≫ α_ _ _ _
  have he : f₀ ▷ (C ⊗ W) = (e K).inv ≫ (W ◁ f) ≫ (e L).hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    refine NatTrans.ext (funext fun b ↦ SSet.hom_ext fun m ↦ ?_)
    simp only [e, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, asIso_hom, Category.assoc]
    ext ⟨x, y, z⟩
    rfl
  have := h₀ (C ⊗ W)
  rw [he, mapSpace.precomp_comp, mapSpace.precomp_comp] at this
  have h₁ : IsWeakEquivalence (mapSpace.precomp (e K).inv Z) :=
    IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e K) Z).hom
  have h₂ : IsWeakEquivalence (mapSpace.precomp (e L).hom Z) :=
    IsWeakEquivalence.of_isIso (mapSpace.isoOfIso (e L) Z).inv
  exact (IsWeakEquivalence.comp_iff_right h₂).1 ((IsWeakEquivalence.comp_iff_left h₁).1 this)

end Canon.MultiSimplicialSpace
