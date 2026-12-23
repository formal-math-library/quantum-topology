import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstChains
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses

/-!
# Chains with a frame over the identity of a colour

Chains with a frame over the identity of a colour of Hecke kind are the points of the
Beilinson–Drinfeld Grassmannian.

## Main definitions and results

* `SatakeTheory.LocalHecke.firstGrassmannian`: chains with a frame as points of the Grassmannian.
* `SatakeTheory.LocalHecke.isPointEquivalence_firstGrassmannian`: it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsProj)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (n : ℕ)

/-- An identity has no order. -/
theorem isParallel_identity : IsParallel (FactorisationOperation.identity (heckeColour.{u} n)) where
  isHecke := rfl
  not_precedes _ _ h := h.choose_spec.elim

/-- A chain with a frame over the identity of a colour as a point of the Grassmannian. -/
def firstPoint (b : (firstChains hL (isParallel_identity n)).obj) :
    (grassmannianGerbe k H X n).obj :=
  ⟨⟨b.1.1, b.1.2, b.2.1, b.2.2⟩, Grassmannian.hasBaseChanges_point hH _⟩

/-- The morphisms of these points. -/
def firstHom {b c : (firstChains hL (isParallel_identity n)).obj} (φ : b ⟶ c) :
    firstPoint hL hH n b ⟶ firstPoint hL hH n c :=
  ObjectProperty.homMk ⟨φ.1.1, fiber_map_fst (RootedChainPoint.toBase k H X) φ.1,
    pullSection_eq_iff.1 φ.2⟩

/-- The functor of these points. -/
def firstFunctor : (firstChains hL (isParallel_identity n)).obj ⥤
    (grassmannianGerbe k H X n).obj where
  obj := firstPoint hL hH n
  map := firstHom hL hH n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Chains with a frame over the identity of a colour** are points of the Grassmannian. -/
def firstGrassmannian : (firstChains hL (isParallel_identity n)).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X n).toBasedCategory :=
  ⟨firstFunctor hL hH n, rfl⟩

/-- Forgetting the frame. -/
theorem firstGrassmannian_comp_grassmannianChains :
    (firstGrassmannian hL hH n).comp (grassmannianChains hL n) = elementsProj _ _ := rfl

/-- **Chains with a frame over an identity** are all points of the Grassmannian. -/
theorem isPointEquivalence_firstGrassmannian :
    IsPointEquivalence (firstGrassmannian hL hH n) where
  bijective_map a b := by
    refine ⟨fun f g h => CategoryOfElements.ext _ _ _ (Subtype.ext
      (congrArg (fun φ => φ.hom.hom) h)), fun φ => ?_⟩
    let ψ : a.1 ⟶ b.1 := ⟨φ.hom.hom, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2 (φ.hom.operation_eq.trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩
    exact ⟨CategoryOfElements.homMk a b ψ (pullSection_eq_iff.2 φ.hom.frame_eq), rfl⟩
  reachesPoints c := ⟨⟨⟨c.obj.point, c.obj.operation_eq⟩, ⟨c.obj.frame, c.obj.frame_proj⟩⟩, 𝟙 c,
    IsHomLift.id rfl⟩

end SatakeTheory.LocalHecke

end
