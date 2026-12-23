import Canon.Lemmas.MainEquivalence.MovingDivisors.ExtendedModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FittedChains

/-!
# The chains of pairs of bundles over an extension of the base

Two bundles over an `R`-algebra that agree on the base change to `R` of a part of a curve are a
modification at points over `R`.  Their chain as bundles that agree on the part is this
modification.

## Main results

* `SatakeTheory.MainEquivalence.agreement_extendPairs`: the isomorphisms of the restrictions.
* `SatakeTheory.MainEquivalence.FittedChain.exists_hom`: the modification of a pair is that of its
  chain.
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

/-- Squares with inverse sides. -/
theorem map_inv_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b : C} {a' b' : D}
    (t : a ≅ b) (t' : a' ≅ b') {e : F.obj a ⟶ a'} {e' : F.obj b ⟶ b'} {i : a' ⟶ F.obj a}
    (hi : e ≫ i = 𝟙 _) (h : t'.hom = i ≫ F.map t.hom ≫ e') :
    F.map t.inv ≫ e = e' ≫ t'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, h, reassoc_of% hi, ← F.map_comp_assoc, t.inv_hom_id,
    F.map_id, Category.id_comp]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}

/-- **The isomorphisms of the restrictions agree.** -/
theorem agreement_extendPairs [IsSmoothProjectiveCurve X.hom]
    (y : (rootedPairsOff L p' (q ≫ v)).obj) :
    PartialBundle.extendMap hq (agreement y) ≫
        PartialBundle.extendRestriction hq v y.fst.point.fst (Category.assoc _ _ _).symm =
      PartialBundle.extendRestriction hq v y.snd.point.fst (Category.assoc _ _ _).symm ≫
        agreement ((extendPairs L hq v).obj y) :=
  map_inv_comp_eq (extendBase hq (hopfGroup k H)).toFunctor
    ((forgetRoots L p' (q ≫ v)).obj y).iso
    ((forgetRoots L p v).obj ((extendPairs L hq v).obj y)).iso
    (i := (inv (extendRoots L hq v)).toNatTrans.app y.fst)
    (congrArg (fun t => t.toNatTrans.app y.fst) (IsIso.hom_inv_id (extendRoots L hq v))) rfl

variable [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}}
  {l : ι → Fin ρ.tgt.size} {x : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (d : graphsComplement (fun i => x (l i)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun i => x (l i))

/-- **The modification of a pair is that of its chain.** -/
theorem FittedChain.exists_hom [Mono (lift v p)] {h : IsStep l}
    {y : (rootedPairsOff L p' (q ≫ v)).obj}
    {x' : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)}
    (F : FittedChain h ((extendPairs L hq v).obj y) x')
    (hx : ∀ j, x' j = testHom (y.fst.point.snd.2 ≫ y.fst.point.iso.inv) ≫ x j) :
    ∃ m : (partModifications (hopfGroup k H) d hd).obj ((forgetRoots L p' (q ≫ v)).obj y) ⟶
        (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj F.chain),
      HeckePoint.Hom.map m = eqToHom F.algebra_eq ∧
        (heckeSource X (hopfGroup k H) ι).map m = F.first.point ∧
        toModified d hd (agreement y) ≫ (heckeModified X (hopfGroup k H) ι).map m =
          F.second.point := by
  obtain rfl : x' = fun j => testHom (y.fst.point.snd.2 ≫ y.fst.point.iso.inv) ≫ x j := funext hx
  obtain ⟨g, hg, hs, ht⟩ := exists_hom_offPoint hq d hd (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm (agreement_extendPairs hq y) F.part_comp
  have h₁ : (heckeSource X (hopfGroup k H) ι).map g = 𝟙 y.fst.point.fst := BunPoint.Hom.ext hg hs
  have h₂ : toModified d hd (agreement y) ≫ (heckeModified X (hopfGroup k H) ι).map g =
      toOffModified ((extendPairs L hq v).obj y) :=
    BunPoint.Hom.ext ((congrArg ((agreement y).map ≫ ·) hg).trans ((Category.comp_id _).trans
      (map_eq_of_extendMap hq (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
        (agreement_extendPairs hq y)).symm)) ht
  refine ⟨g ≫ F.point, ?_, ?_, ?_⟩
  · exact (congrArg₂ (· ≫ ·) hg F.map_point).trans (Category.id_comp _)
  · exact ((heckeSource X (hopfGroup k H) ι).map_comp g F.point).trans
      ((congrArg₂ (· ≫ ·) h₁ F.first_point.symm).trans (Category.id_comp _))
  · refine (congrArg (toModified d hd (agreement y) ≫ ·)
      ((heckeModified X (hopfGroup k H) ι).map_comp g F.point)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) h₂ F.modified_eq.symm).trans
      F.second_point.symm)

end SatakeTheory.MainEquivalence

end
