import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ActionLaws
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EntryPoint

/-!
# Actions of dual representations at a point

A Satake map lets the representations of the dual group act on half-twisted crystals at a point of
the curve.

## Main definition

* `SatakeTheory.MainEquivalence.IsDualAction`: the action of the dual of a representation.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The functor `W` is the action of the dual of `V` at `x`. -/
inductive IsDualAction (hS : IsSatakeMap P Pd η S) (x : point k ⟶ schemeDeRham X)
    (V : FDComod.{u, u} k Hd) (W : HoHalfTwisted L ⥤ HoHalfTwisted L) : Prop
  | of_hoActionAtPoint (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (hl : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (b : _)
    (hb : IsColourValue hS.1 hl b) (z : point k ⟶ tuplesDeRham X (Labels.{u} 0))
    (p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)) (O : _) (V' : FDComod.{u, u} k Hd)
    (v : SheafClasses BG) (hx : ∀ j, z ≫ entryPoint X j = x)
    (hz : ∀ B : ClassicalPrestack k, ClassicalPrestack.deRhamMap (withConstant p B) ≫
      Tori.tuplePart B _ = toPoint _ ≫ z) (hV : Nonempty (ExactPairing V V'))
    (hv : IsRepresentationClass η (degreeZero V') v)
    (hO : sheafClass O = pullbackClass (entryValue X BG ⟨0⟩) v) (hW : W = hoActionAtPoint b p O) :
    IsDualAction hS x V W

end SatakeTheory.MainEquivalence
