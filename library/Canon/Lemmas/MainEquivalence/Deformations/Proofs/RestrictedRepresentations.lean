import Canon.Lemmas.MainEquivalence.Deformations.MonoidalProducts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RepresentationFunctor

/-!
# Restriction of representations as complexes

Representations of an affine group scheme, as complexes in degree zero, are a braided functor to
complexes of representations.  This functor is natural in the group: along a homomorphism it takes
restriction of representations to restriction of complexes, as a monoidal functor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictRep`: restriction of representations.
* `SatakeTheory.MainEquivalence.restrictRepColours`: restriction of complexes in degree zero, a
  monoidal isomorphism.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory InfinityCat.Operators DerivedGeometry
  DerivedGeometry.ComoduleTuple SatakeTheory.CoarseFunctor
open LanglandsTheory.UnitAssociative (steps)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- Restriction of representations. -/
abbrev restrictRep : FDComod.{u, u} k H ⥤ FDComod.{u, u} k H' := FDComod.corestrict π.toCoalgHom

/-- Restriction of complexes in degree zero. -/
def restrictRepColours : repColours k H ⋙ restrictColours π ≅ restrictRep π ⋙ repColours k H' :=
  NatIso.ofComponents (fun V => Iso.refl (repColour ((restrictRep π).obj V))) fun f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl

/-- The restriction of a map of tuples over steps. -/
def restrictStep {X Y : StepTuple k H} (f : X ⟶ Y) :
    (⟨(ComoduleTuple.restrict π).obj X.tuple⟩ : StepTuple k H') ⟶
      ⟨(ComoduleTuple.restrict π).obj Y.tuple⟩ where
  operation := f.operation
  map := (ComoduleTuple.restrict π).map f.map
  index_eq := f.index_eq

/-- The restriction of a pair of representations is the pair of the restrictions. -/
theorem exists_restrict_pair (V W : FDComod.{u, u} k H) :
    ∃ e : (⟨(ComoduleTuple.restrict π).obj (vectorTuple ![V, W])⟩ : StepTuple k H') ⟶
        StepTuple.ofReps ![(restrictRep π).obj V, (restrictRep π).obj W],
      e ≫ StepTuple.first _ _ = restrictStep π (StepTuple.first V W) ∧
      e ≫ StepTuple.second _ _ = restrictStep π (StepTuple.second V W) ∧
      e ≫ StepTuple.mul _ _ ≫ StepTuple.mapRep (FDComod.corestrictμIso π V W).hom =
        restrictStep π (StepTuple.mul V W) := by
  let x : (⟨(ComoduleTuple.restrict π).obj (vectorTuple ![V, W])⟩ : StepTuple k H') ⟶
    StepTuple.ofRep ((restrictRep π).obj V) := restrictStep π (StepTuple.first V W)
  let y : (⟨(ComoduleTuple.restrict π).obj (vectorTuple ![V, W])⟩ : StepTuple k H') ⟶
    StepTuple.ofRep ((restrictRep π).obj W) := restrictStep π (StepTuple.second V W)
  have hx : x.operation = 𝟙 (steps.{u + 1} 2) ≫ singleStep 0 := (Category.id_comp _).symm
  have hy : y.operation = 𝟙 (steps.{u + 1} 2) ≫ singleStep 1 := (Category.id_comp _).symm
  obtain ⟨e, he, h₁, h₂⟩ := StepTuple.exists_toPair (𝟙 (steps.{u + 1} 2)) x y hx hy
  let U := fun a => (restrictRep π).obj (![V, W] a)
  refine ⟨e, h₁, h₂, StepTuple.hom_ext_value (U := U) ?_ fun v => ?_⟩
  · exact (congrArg (· ≫ convolveSteps 1 ≫ 𝟙 _) he).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · rw [← Category.assoc]
    refine (StepTuple.value_comp_mapRep (U := U) _ _ v).trans ?_
    refine (congrArg _ (StepTuple.value_comp_mul (U := U) e v)).trans ?_
    exact congrArg (FDComod.Hom.toLinearMap (FDComod.corestrictμIso π V W).hom)
      (congrArg₂ (· ⊗ₜ[k] ·) (congrArg (fun t => StepTuple.value (V := U) t v) h₁)
        (congrArg (fun t => StepTuple.value (V := U) t v) h₂))

/-- Restriction of representations as complexes is monoidal. -/
instance : NatTrans.IsMonoidal (restrictRepColours π).hom := isMonoidal_of_products _ fun V W => by
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_restrict_pair π V W
  let V' := (restrictRep π).obj V
  let W' := (restrictRep π).obj W
  let P := (isColourPair_projHom V W).map (hP' := isOperatorCategory_toFinPtd k H')
    (restrictOperators π)
  let P' := isColourPair_projHom V' W'
  let q : repColour (V' ⊗ W') ⟶ repColour ((restrictRep π).obj (V ⊗ W)) :=
    (repColours k H').map (FDComod.corestrictμIso π V W).hom
  have hq : IsColourPair.IsUnion (hP := isOperatorCategory_toFinPtd k H') (x := repColour V')
      (y := repColour W') (z := repColour ((restrictRep π).obj (V ⊗ W)))
      (projHom (fun a => degreeZero (![V', W'] a)) 0)
      (projHom (fun a => degreeZero (![V', W'] a)) 1) (multiply V' W' ≫ q.1) :=
    (selection_comp_colourHom _ q).trans isUnion_multiply
  have hq' : (tensorRepColour V' W').hom ≫ q = P'.desc (multiply V' W' ≫ q.1) hq :=
    colourHom_ext P'.isUniversalArrow_join ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q.1) (join_tensorRepColour V' W')).trans (P'.join_desc hq).symm))
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, μ_repColours, μ_repColours]
  have l := (isColourPair_projHom V W).μ_map_desc (hP' := isOperatorCategory_toFinPtd k H')
    (restrictOperators π) isUnion_multiply
  have r := P.desc_naturality P' (isUnion_multiply.map (restrictOperators π)) hq (e := e.map)
    (r := 𝟙 _) (s := 𝟙 _) (q := 𝟙 _)
    ((congrArg StepTuple.Hom.map h₁).trans (Category.comp_id _).symm)
    ((congrArg StepTuple.Hom.map h₂).trans (Category.comp_id _).symm)
    ((congrArg StepTuple.Hom.map h₃).trans (Category.comp_id _).symm)
  refine (Category.comp_id _).trans ?_
  refine l.trans ((Category.comp_id _).symm.trans (r.symm.trans ?_))
  exact congrArg (_ ≫ ·) hq'.symm

end SatakeTheory.MainEquivalence

end
