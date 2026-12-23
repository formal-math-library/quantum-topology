import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.PointPairs
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.AffineFamilies
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# 2-fibre products over affine schemes

Points of an affine scheme have no automorphisms.  So a 2-fibre product over an affine scheme is a
strict one: maps to it are pairs of maps with the same composite.  A group that acts on one of the
factors over the affine scheme acts on the product.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairOfEq`, `SatakeTheory.MainEquivalence.fiberProduct_ext`: maps to the
  product.
* `SatakeTheory.MainEquivalence.moveFirst`, `SatakeTheory.MainEquivalence.deRhamMap_moveFirst_comp`: the
  action.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open SatakeTheory.OneLabel (based_ext)

namespace SatakeTheory.MainEquivalence

section Affine

variable {k : Type u} [CommRing k] {S R : CommAlgCat.{u} k} {X : ClassicalPrestack k}

/-- Maps of points of an affine scheme are determined by the maps of algebras. -/
theorem hom_ext_affineBase {A B : CommAlgCat.{u} k} {f : A ⟶ B} {a b : (affineBase S).obj}
    {m m' : a ⟶ b} (h : (affineBase S).p.IsHomLift f m) (h' : (affineBase S).p.IsHomLift f m') :
    m = m' :=
  (affineBase S).p.map_injective
    ((IsHomLift.fac' _ f m).trans (IsHomLift.fac' _ f m').symm)

/-- Maps to an affine scheme with a transformation are equal. -/
theorem eq_of_hom_affineBase {F G : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (α : F ⟶ G) : F = G := by
  refine ext_of_fromBase fun a => ?_
  obtain ⟨f, hf⟩ := exists_hom_basePoint F a
  refine (fromBase_eq G (f ≫ α.app a) ?_).symm
  have := α.isHomLift' a
  exact IsHomLift.comp_lift_id_right' (affineBase S).p (fromBase F a) f (X.p.obj a) (α.app a)

/-- Maps of affine schemes are given by maps of algebras. -/
theorem affineMap_injective
    {f f' : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (h : affineMap f = affineMap f') : f = f' :=
  ext_of_fromBase fun a => (fromBase_comp_affine (BasedFunctor.id _) f a).trans
    ((congrArg (· ≫ _) h).trans (fromBase_comp_affine (BasedFunctor.id _) f' a).symm)

/-- Every map of algebras is a map of affine schemes. -/
theorem exists_affineMap_eq (g : S ⟶ R) :
    ∃ f : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory, affineMap f = g := by
  obtain ⟨f, hf⟩ := exists_fromBase_eq (fun a => g ≫ fromBase (BasedFunctor.id _) a) fun {a b} m =>
    (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (fromBase_comp_map (BasedFunctor.id _) m))
  exact ⟨f, (hf (basePoint R)).trans (Category.comp_id g)⟩

end Affine

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {U T V : ClassicalPrestack k}
  {φ : T.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

variable (φ π) in
/-- The two maps from a 2-fibre product to an affine base are equal. -/
theorem fiberProduct_condition :
    (fiberProductFst φ π).comp φ = (fiberProductSnd φ π).comp π :=
  eq_of_hom_affineBase (LanglandsTheory.Hecke.pairTransformation φ π)

/-- **Maps with equal composites** are a map to the 2-fibre product. -/
def pairOfEq {A : U.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {B : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : A.comp φ = B.comp π) :
    U.toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory :=
  pairLift A B (eqToHom h)

/-- The first component of the map. -/
theorem pairOfEq_comp_fst {A : U.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {B : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : A.comp φ = B.comp π) :
    (pairOfEq h).comp (fiberProductFst φ π) = A :=
  rfl

/-- The second component of the map. -/
theorem pairOfEq_comp_snd {A : U.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {B : U.toBasedCategory ⥤ᵇ V.toBasedCategory} (h : A.comp φ = B.comp π) :
    (pairOfEq h).comp (fiberProductSnd φ π) = B :=
  rfl

/-- Points of a 2-fibre product over an affine base are pairs of points. -/
theorem fiberProductPoint_ext_affine {P Q : FiberProductPoint φ π} (h : P.fst = Q.fst)
    (h' : P.snd = Q.snd) : P = Q := by
  obtain ⟨a, b, i, hi⟩ := P
  obtain ⟨a', b', j, hj⟩ := Q
  obtain rfl : a = a' := h
  obtain rfl : b = b' := h'
  obtain rfl : i = j := Iso.ext (hom_ext_affineBase hi hj)
  rfl

/-- **Maps to a 2-fibre product over an affine base** are determined by their components. -/
theorem fiberProduct_ext {F G : U.toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory}
    (h : F.comp (fiberProductFst φ π) = G.comp (fiberProductFst φ π))
    (h' : F.comp (fiberProductSnd φ π) = G.comp (fiberProductSnd φ π)) : F = G := by
  have h₁ := congrArg BasedFunctor.toFunctor h
  have h₂ := congrArg BasedFunctor.toFunctor h'
  have hobj (u) : F.obj u = G.obj u :=
    fiberProductPoint_ext_affine (Functor.congr_obj h₁ u) (Functor.congr_obj h₂ u)
  refine based_ext (Functor.hext hobj fun u v m => ?_)
  have a : (F.map m).fst ≍ (G.map m).fst := Functor.hcongr_hom h₁ m
  have b : (F.map m).snd ≍ (G.map m).snd := Functor.hcongr_hom h₂ m
  revert a b
  generalize F.map m = f
  generalize G.map m = g
  revert f g
  rw [hobj u, hobj v]
  exact fun f g a b => heq_of_eq (FiberProductPoint.Hom.ext (eq_of_heq a) (eq_of_heq b))

variable (π) in
/-- A map of the first factor over the base, as a map of the 2-fibre product. -/
def moveFirst {a : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : a.comp φ = φ) :
    (fiberProduct φ π).toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory :=
  pairOfEq (A := (fiberProductFst φ π).comp a) (B := fiberProductSnd φ π)
    ((congrArg (fiberProductFst φ π).comp h).trans (fiberProduct_condition φ π))

/-- Its first component. -/
theorem moveFirst_comp_fst {a : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : a.comp φ = φ) :
    (moveFirst π h).comp (fiberProductFst φ π) = (fiberProductFst φ π).comp a :=
  rfl

/-- It is over the second factor. -/
theorem moveFirst_comp_snd {a : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : a.comp φ = φ) :
    (moveFirst π h).comp (fiberProductSnd φ π) = fiberProductSnd φ π :=
  rfl

/-- Such maps compose. -/
theorem moveFirst_comp {a b c : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (ha : a.comp φ = φ)
    (hb : b.comp φ = φ) (hc : c.comp φ = φ) (h : a.comp b = c) :
    (moveFirst π ha).comp (moveFirst π hb) = moveFirst π hc :=
  fiberProduct_ext (congrArg (fiberProductFst φ π).comp h) rfl

/-- Maps of the first factor commute with maps of the second one over the base. -/
theorem deRhamMap_moveFirst_pairOfEq {W : ClassicalPrestack k}
    {f : V.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {ψ : W.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (h : (fiberProductFst φ π).comp φ = ((fiberProductSnd φ π).comp f).comp ψ)
    {a : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (ha : a.comp φ = φ) :
    deRhamMap (moveFirst π ha) ≫ deRhamMap (pairOfEq h) =
      deRhamMap (pairOfEq h) ≫ deRhamMap (moveFirst ψ ha) := by
  have e : (moveFirst π ha).comp (pairOfEq h) = (pairOfEq h).comp (moveFirst ψ ha) :=
    fiberProduct_ext rfl rfl
  exact (LanglandsTheory.deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap e).trans
    (LanglandsTheory.deRhamMap_comp_eq _ _).symm)

variable {H : Type*} [Group H] {a : H → (T.toBasedCategory ⥤ᵇ T.toBasedCategory)}

/-- **The action of a group** on the first factor, on the de Rham prestack of the product. -/
theorem deRhamMap_moveFirst_comp (ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ))
    (hφ : ∀ σ, (a σ).comp φ = φ) (π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)
    (σ τ : H) : deRhamMap (moveFirst π (hφ σ)) ≫ deRhamMap (moveFirst π (hφ τ)) =
      deRhamMap (moveFirst π (hφ (σ * τ))) :=
  (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (moveFirst_comp _ _ _ (ha σ τ)))

variable (π) in
/-- The action is over the second factor. -/
theorem deRhamMap_moveFirst_snd {b : T.toBasedCategory ⥤ᵇ T.toBasedCategory} (hb : b.comp φ = φ) :
    deRhamMap (moveFirst π hb) ≫ deRhamMap (fiberProductSnd φ π) =
      deRhamMap (fiberProductSnd φ π) :=
  LanglandsTheory.deRhamMap_comp_eq _ _

end SatakeTheory.MainEquivalence

end
