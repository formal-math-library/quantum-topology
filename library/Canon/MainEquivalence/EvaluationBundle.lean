import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.EvaluationRank
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.MainEquivalence.StackBundle
import Mathlib.RingTheory.PicardGroup

/-!
# Associated bundles on a divisor as vector bundles on the stack of bundles

The sections of the vector bundle of a comatrix over a finite closed subscheme of the chart at
infinity are a vector bundle on the stack of bundles on a curve.  The root of a line is one of rank
one on the gerbe of square roots.

## Main definitions

* `LanglandsStatement.evaluationBundle`: the sections over a closed subscheme.
* `LanglandsStatement.rootBundle`: the root.
* `LanglandsStatement.StackBundle.onGerbe`: the inverse image to the gerbe of square roots.
-/

universe u

open AlgebraicGeometry CategoryTheory TensorProduct DerivedGeometry ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

noncomputable section

namespace LanglandsStatement

namespace StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ} (V : StackBundle X r)

/-- The inverse image of a vector bundle to the gerbe of square roots of a line. -/
def onGerbe (L : StackLine X) : StackBundle (squareRootGerbe L) r where
  module P := V.module (SquareRootPoint.point P)
  finite P := V.finite (SquareRootPoint.point P)
  projective P := V.projective (SquareRootPoint.point P)
  rankAtStalk_eq P := V.rankAtStalk_eq (SquareRootPoint.point P)
  map m := V.map (SquareRootPoint.Hom.point m)
  span_range_map m := V.span_range_map (SquareRootPoint.Hom.point m)
  map_id P := V.map_id (SquareRootPoint.point P)
  map_comp m n := V.map_comp (SquareRootPoint.Hom.point m) (SquareRootPoint.Hom.point n)

end StackBundle

/-- The map of the roots along a morphism of points of the gerbe of square roots. -/
def SquareRootPoint.Hom.rootMap {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {L : StackLine X} {P Q : SquareRootPoint L} (m : P ⟶ Q) :
    P.root →ₛₗ[(X.p.map (SquareRootPoint.Hom.point m)).hom.toRingHom] Q.root :=
  { SquareRootPoint.Hom.root m with map_smul' := SquareRootPoint.Hom.root_smul m }

/-- Invertible modules have rank one. -/
theorem rankAtStalk_eq_one {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (_ : Module.Invertible R M) (q : PrimeSpectrum R) : Module.rankAtStalk (R := R) M q = 1 := by
  simp [Module.rankAtStalk, Module.Invertible.finrank_eq_one]

/-- The root on the gerbe of square roots of a line, as a vector bundle of rank one. -/
def rootBundle {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X) :
    StackBundle (squareRootGerbe L) 1 where
  module P := SquareRootPoint.root P
  finite P :=
    have := SquareRootPoint.invertible P
    (inferInstance : Module.Finite (X.p.obj (SquareRootPoint.point P)) (SquareRootPoint.root P))
  projective P :=
    have := SquareRootPoint.invertible P
    (inferInstance : Module.Projective (X.p.obj (SquareRootPoint.point P)) (SquareRootPoint.root P))
  rankAtStalk_eq P q := rankAtStalk_eq_one (SquareRootPoint.invertible P) q
  map m := SquareRootPoint.Hom.rootMap m
  span_range_map m := SquareRootPoint.Hom.span_range_root m
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}
  {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A]
  [Algebra k A] {f : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)}
  {P' : AffineTorsor k H (R' ⊗[k] A)}

/-- The image of a change of parameters spans the sections over a closed subscheme. -/
theorem span_range_evalModule_map
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P')
    (hc : FDComod.IsComatrix (k := k) c) (I : Ideal A) :
    Submodule.span R' (Set.range (EvalModule.map (c := c) (I := I) g)) = ⊤ := by
  let _ : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  obtain ⟨e, he⟩ := EvalModule.exists_baseChangeEquiv (R := R) (R' := R') g hc I
  refine top_unique fun y _ ↦ ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x => exact he s x ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add x y hx hy => exact e.map_add x y ▸ Submodule.add_mem _ (hx trivial) (hy trivial)

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {n : ℕ} {c : Fin n → Fin n → H}

/-- **The sections of an associated bundle over a finite closed subscheme** of the chart at
infinity, as a vector bundle on the stack of bundles. -/
def evaluationBundle (hc : FDComod.IsComatrix (k := k) c) (I : Ideal C.toTwoChartCurve.A₁)
    [Module.Finite k (C.toTwoChartCurve.A₁ ⧸ I)] :
    StackBundle (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))
      (n * Module.finrank k (C.toTwoChartCurve.A₁ ⧸ I)) where
  module b := ModuleCat.of (BunPoint.algebra b) (EvalModule (restriction C b).family.P₁ c I)
  finite b := (EvalModule.finite_projective _ hc I).1
  projective b := (EvalModule.finite_projective _ hc I).2
  rankAtStalk_eq b q := EvalModule.rankAtStalk_eq _ hc I q
  map {b d} f := EvalModule.map ((restriction C b).hom (restriction C d) f).hom₁
  span_range_map {b d} f :=
    span_range_evalModule_map ((restriction C b).hom (restriction C d) f).hom₁ hc I
  map_id b x := by
    obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ c I x
    refine congrArg (EvalModule.mk _ c I) (Subtype.ext (funext fun j ↦ ?_))
    exact congrArg (fun φ : TwoChartTorsor.Hom _ _ _ ↦ φ.map₁ ((v : Fin n → _) j))
      (restriction C b).hom_id
  map_comp {a b d} f g x := by
    obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ c I x
    refine congrArg (EvalModule.mk _ c I) (Subtype.ext (funext fun j ↦ ?_))
    exact congrArg (fun φ : TwoChartTorsor.Hom _ _ _ ↦ φ.map₁ ((v : Fin n → _) j))
      ((restriction C a).hom_comp (restriction C b) (restriction C d) f g)

end LanglandsStatement

end
