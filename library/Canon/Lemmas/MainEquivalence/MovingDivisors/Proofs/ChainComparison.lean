import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledCovers

/-!
# Pairs of bundles over an extension of the base and their chains

Two bundles with roots over an `R`-algebra that agree on the base change to `R` of a part of a curve
are a modification with roots at points over `R`.  It is the modification of their chain, as bundles
that agree on the part.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_labelledPairs_chains`: the comparison.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}
  {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {x : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {ζ : PairLabels (extendPairs L hq v) l}
  (hζ : ∀ y j, ζ.point y j =
    testHom (labelBase (extendPairs L hq v) (pairsToBase L) y) ≫ x j)

include hζ in
/-- The points of a pair come from the base. -/
theorem point_eq_of_labelBase (y : (rootedPairsOff L p' (q ≫ v)).obj) (j : Fin ρ.tgt.size) :
    ζ.point y j = testHom (y.fst.point.snd.2 ≫ y.fst.point.iso.inv) ≫ x j :=
  (hζ y j).trans (congrArg (fun g => testHom g ≫ x j)
    ((Category.comp_id _).trans (base_eq_fromBase y).symm))

/-- The points over the base are those of the pairs. -/
def pairsToTuples : ((fiberProductFst (restrictRoots L p' (q ≫ v)) (restrictRoots L p' _)).comp
    ((squareRootGerbeProj _).comp (fiberProductSnd _ _))).comp
      (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => x i.down) ⟶ ζ.tuples where
  app y := ⟨y.fst.point.iso.inv, funext fun i => Eq.trans
    ((congrArg (· ≫ x i.down) (PuncturedDiscData.testHom_comp y.fst.point.snd.2
      y.fst.point.iso.inv)).trans (Category.assoc _ _ _)).symm
        (point_eq_of_labelBase hq hζ y i.down).symm⟩
  naturality y y' φ := CategoryOfElements.ext _ _ _ ((Iso.comp_inv_eq _).2
    (((Iso.eq_inv_comp _).2 φ.fst.point.w.symm).trans (Category.assoc _ _ _).symm))
  isHomLift' y := by
    have h := y.fst.point.isHomLift
    have h' : (base k).p.IsHomLift (𝟙 y.fst.point.fst.algebra) y.fst.point.iso.inv :=
      @IsHomLift.lift_id_inv _ _ _ _ (base k).p _ _ _ y.fst.point.iso h
    exact IsHomLift.of_fac' _ _ _ (FiberProductPoint.base_eq y.fst.point) rfl
      (IsHomLift.fac' (base k).p (𝟙 y.fst.point.fst.algebra) y.fst.point.iso.inv)

variable [IsSmoothProjectiveCurve X.hom] (d : graphsComplement (fun i => x (l i)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun i => x (l i)) [IsAlgClosed k]
  [Mono (lift v p)] {h : IsStep l}

omit [Mono (lift v p)] in
/-- The map of the modified bundles is that of the second ones. -/
theorem map_comp_chainEnds_iso {y : (rootedPairsOff L p' (q ≫ v)).obj}
    {m : (partModifications (hopfGroup k H) d hd).obj ((forgetRoots L p' (q ≫ v)).obj y) ⟶
      (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj (ζ.fitted h y).chain)}
    (ht : toModified d hd (agreement y) ≫ (heckeModified X (hopfGroup k H) ι).map m =
      (ζ.fitted h y).second.point) :
    (heckeModified X (hopfGroup k H) ι).map m ≫
        ((chainEnds L h).obj (ζ.fitted h y).chain).fst.iso.hom =
      ((rootedPairsModification L d hd).obj y).fst.iso.hom ≫ (ζ.fitted h y).second.point := by
  have i : IsIso (toModified d hd (agreement y)) :=
    isIso_of_isIso_map (Z := bunStack X (hopfGroup k H)) (toModified d hd (agreement y))
      (inferInstanceAs (IsIso ((partialBundles p' (hopfGroup k H)).p.map (agreement y))))
  exact (Category.comp_id _).trans ((IsIso.eq_inv_comp (toModified d hd (agreement y))).2 ht)

include hζ in
/-- **Pairs over an extension of the base are their chains.** -/
theorem nonempty_labelledPairs_chains :
    Nonempty (labelledPairs L d hd ⟶ (ζ.chains h).comp (chainRoots L h)) := by
  have e (y) := FittedChain.exists_hom hq d hd (ζ.fitted h y) (point_eq_of_labelBase hq hζ y)
  choose m h₁ h₂ h₃ using e
  let τ := pairsToTuples hq hζ ≫ ζ.chainsTuples h
  let t (y) : (labelledPairs L d hd).obj y ⟶ (chainRoots L h).obj (ζ.fitted h y).chain :=
    ⟨⟨⟨m y, (ζ.fitted h y).second, map_comp_chainEnds_iso hq d hd (h₃ y)⟩, (ζ.fitted h y).first,
      (Category.comp_id _).trans ((h₂ y).trans (Category.id_comp _).symm)⟩, τ.toNatTrans.app y,
      (Category.comp_id _).trans (CategoryOfElements.ext _ _ _ ((h₁ y).trans
        (Iso.hom_inv_id_assoc y.fst.point.iso (eqToHom (ζ.fitted h y).algebra_eq)).symm))⟩
  exact ⟨{
    app := t
    naturality := fun _ _ μ => FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext
      (FiberProductPoint.Hom.ext (modificationMap_naturality hq (m := m) h₂ h₃ μ)
        ((ζ.chainsFinish h).toNatTrans.naturality μ)) ((ζ.chainsStart h).toNatTrans.naturality μ))
          (τ.toNatTrans.naturality μ)
    isHomLift' := fun y => IsHomLift.of_fac' _ _ _ rfl
      (((ζ.chains h).comp (chainRoots L h)).w_obj y) ((h₁ y).trans (by simp)) }⟩

end SatakeTheory.MainEquivalence

end
