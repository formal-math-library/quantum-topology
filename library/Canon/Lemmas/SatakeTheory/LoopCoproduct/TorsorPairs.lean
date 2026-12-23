/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartData
import Canon.Lemmas.LanglandsSatake.Fibre.LinePointFibre
import Canon.Lemmas.LanglandsSatake.Fibre.TorsorFamilyConstant
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairRestriction

/-!
# The torsor of the family times a constant factor

The torsor of loops and arcs moved along the line has source charts over the cells. So the constant
complex on its product with a closed subset of a second variety has the classes of its fibre at any
rational point of the line.

## Main definitions

* `SatakeTheory.LoopCoproduct.torsorPartOpen`: the complement of a part of the torsor.

## Main results

* `SatakeTheory.LoopCoproduct.nonempty_fullyFaithful_star_line`
* `SatakeTheory.LoopCoproduct.bijective_star_map_torsorPairs`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake
open scoped Polynomial
open Polynomial (X)
open LanglandsStatement.MatrixRealisation (cellOpen)
open AlgebraicGeometry (JetAlgebra)

noncomputable section

namespace SatakeTheory.LoopCoproduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q)

/-- **Inverse images along the projections from products with the line** are fully faithful. -/
theorem nonempty_fullyFaithful_star_line [Algebra.Smooth k k[X]] (V : SmoothVariety k) :
    Nonempty (I.operations.star (prodVarietyFst V (parameterVariety k k[X]))).FullyFaithful := by
  obtain ⟨q, H⟩ := exists_isPullback_polynomialLine V
  obtain ⟨f, hf⟩ := exists_iso_pullbackVariety_line H
  let p := pullbackSnd (toPoint affineLineVariety) (toPoint V)
  obtain ⟨ff⟩ := nonempty_fullyFaithful_holPull_affineLineProduct Q V
  obtain ⟨e⟩ := Q.nonempty_shift_holStar_iso_holPull affineLineVariety V 1
    (Q.nonempty_projectionDual _ _ nonempty_holDual_derivedInverseImage_iso)
  have := I.operations.isEquivalence_star f.hom
  have hs : (I.operations.star p).FullyFaithful :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (Hol.{w} V) (-(2 * (1 : ℕ)) : ℤ))).comp
      (ff.ofIso e.symm)).ofIso (Functor.isoWhiskerRight
        (shiftFunctorCompIsoId (Hol.{w} V) (-(2 * (1 : ℕ)) : ℤ) _ (by simp)) (Q.holStar p))
  exact ⟨(hs.comp (.ofFullyFaithful _)).ofIso ((I.operations.starComp f.hom p).some ≪≫
    eqToIso (congrArg I.operations.star hf))⟩

attribute [local instance] smooth_line smooth_coordinates

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))] (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The complement of the part of the torsor over the complement of `V`. -/
def torsorPartOpen (V : (ambientVariety ρ N).obj.left.Opens) :
    (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens :=
  torsorFreeOpen ρ N a ⊔ familyOpen (rootLatticeMap ρ a hf hfa) (rootInclusionMap ρ a hf hfa)
    (prodVarietyFst _ _) V

include hG F in
/-- **Restriction to a fibre of the constant complexes on the torsor** times a closed subset. -/
theorem bijective_star_map_torsorPairs (V₁ : (ambientVariety ρ N).obj.left.Opens)
    {W : SmoothVariety k} (V₂ : W.obj.left.Opens) {s : point ⟶ parameterVariety k k[X]}
    (i : prodVariety (graphVariety ρ a (N + a)) W ⟶
      prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])) W)
    (hi₁ : i ≫ prodVarietyFst _ W ≫ prodVarietyFst _ _ = prodVarietyFst _ W)
    (hi₂ : i ≫ prodVarietyFst _ W ≫ prodVarietySnd _ _ = toPoint _ ≫ s)
    (hi₃ : i ≫ prodVarietySnd _ W = prodVarietySnd _ W) {B : Hol.{w} (point (k := k))}
    {K : Hol.{w} (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])) W)}
    {t : (I.operations.star (toPoint _)).obj B ⟶ K}
    (ht : IsClosedPart I.operations (toSchemeHom (prodVarietyFst (prodVariety
        (graphVariety ρ a (N + a)) (parameterVariety k k[X])) W) ⁻¹ᵁ
          torsorPartOpen ρ a hf hfa V₁ ⊔ toSchemeHom (prodVarietySnd (prodVariety
            (graphVariety ρ a (N + a)) (parameterVariety k k[X])) W) ⁻¹ᵁ V₂) t)
    (B' : Hol.{w} (point (k := k))) :
    Function.Bijective fun f : (I.operations.star (toPoint _)).obj B' ⟶ K =>
      (I.operations.star i).map f := by
  have : Finite {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} :=
    (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).to_subtype
  exact bijective_star_map_of_pairCharts I.operations (FrameRows.rootLatticeMap_snd hf hfa)
    (FrameRows.rootInclusionMap_snd hf hfa)
    (mem_sup_familyOpen V₁ (mem_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa))
    (fun l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} => cellOpen F l.1 N)
    (fun v => (mem_loopFreeOpen_or_exists hG ρ F v).imp_left Or.inl)
    (fun l => enlargeChart V₁ (familyTorsorChart hG ρ F a hf hfa l.2)) V₂
    (nonempty_fullyFaithful_star_line I) i hi₁ hi₂ hi₃ ht ⟨B', ⟨Iso.refl _⟩⟩

end SatakeTheory.LoopCoproduct

end
