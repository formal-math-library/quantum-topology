import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MovedChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains
import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine

/-!
# Pairs of bundles over an extension of the base, with points

Over an extension of the base on which the complement of the inverse image of a part of the curve is
covered by the graphs of points, pairs of bundles that agree on the part have these points.  Maps of
the extension that permute the points move the pairs.

## Main definitions and results

* `SatakeTheory.MainEquivalence.extensionLabels`: the points.
* `SatakeTheory.MainEquivalence.extensionMove`: the moves.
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

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

omit [IsSeparated X.hom] in
/-- The structure of the algebra of a pair over the base. -/
theorem base_eq_fromBase (y : (rootedPairsOff L p v).obj) :
    y.fst.point.snd.2 ≫ y.fst.point.iso.inv = fromBase (pairsToBase L) y := by
  refine congrArg (y.fst.point.snd.2 ≫ ·) ?_
  have h := y.fst.point.isHomLift
  have h' : (base k).p.IsHomLift (𝟙 y.fst.point.fst.algebra) y.fst.point.iso.inv :=
    @IsHomLift.lift_id_inv _ _ _ _ (base k).p _ _ _ y.fst.point.iso h
  exact (@IsHomLift.fac' _ _ _ _ (base k).p _ _ _ _ (𝟙 y.fst.point.fst.algebra)
    y.fst.point.iso.inv h').trans (by simp)

variable {f : S ⟶ R} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {κ : Type u} [Fintype κ]
  {z : κ → ((algSpec (.of k)).obj (op R) ⟶ X)} (d : graphsComplement z ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι z)

include hq hd in
/-- **Points off the inverse image of a part** are points off the part. -/
theorem exists_off_of_extension {A : CommAlgCat.{u} k} (g : R ⟶ A) {f' : S ⟶ A} (hf : f ≫ g = f') :
    ∃ o : graphsComplement (fun i => testHom g ≫ z i) ⟶ familyPullback p f',
      o ≫ familyPullbackToCurve v f' = graphsComplementι _ := by
  subst hf
  have h := offToPart_toCurve d hd g
  refine ⟨Limits.pullback.lift (offToPart d hd g ≫ Limits.pullback.fst _ _ ≫ q)
    (offToPart d hd g ≫ Limits.pullback.snd _ _) ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hq.w, Category.assoc, Limits.pullback.condition_assoc,
      ← Functor.map_comp, ← op_comp]
  · refine Eq.trans ?_ h
    ext1
    · simp [familyPullbackToCurve]
    · simp [familyPullbackToCurve]

section Labels

variable {D : ClassicalPrestack k} {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
  {Φ : D.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  (hΦ : Φ.comp φ = β.comp (pairsToBase L))

variable (β Φ) in
/-- The algebra of a pair over that of the points. -/
def labelBase (a : D.obj) : R ⟶ (β.obj a).fst.point.fst.algebra :=
  fromBase Φ a ≫ eqToHom (β.w_obj a).symm

omit [IsSeparated X.hom] in
theorem labelBase_map {a b : D.obj} (m : a ⟶ b) :
    labelBase β Φ a ≫ BunPoint.Hom.map (β.map m).fst.point.fst = labelBase β Φ b := by
  have e : (rootedPairsOff L p v).p.map (β.map m) = _ := CategoryTheory.Functor.congr_hom β.w m
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun n => fromBase Φ a ≫ eqToHom _ ≫ n) e).trans ?_)
  rw [labelBase, ← fromBase_comp_map Φ m]
  simp

omit [IsSeparated X.hom] in
include hΦ in
theorem comp_labelBase (a : D.obj) : affineMap φ ≫ labelBase β Φ a =
    (β.obj a).fst.point.snd.2 ≫ (β.obj a).fst.point.iso.inv := by
  rw [base_eq_fromBase, labelBase, ← Category.assoc, ← fromBase_comp_affine, hΦ, fromBase_comp]
  simp

variable {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  (d : graphsComplement (fun i => z (l i)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun i => z (l i))

include hq hd in
/-- **Points over an extension of the base** as points of pairs. -/
def extensionLabels : PairLabels β l where
  point a j := testHom (labelBase β Φ a) ≫ z j
  point_map m j := by
    rw [← labelBase_map m, PuncturedDiscData.testHom_comp, Category.assoc]
  off a := exists_off_of_extension hq d hd (labelBase β Φ a) (comp_labelBase hΦ a)

/-- **Maps of the extension that permute the points** move the pairs. -/
def extensionMove {s : D.toBasedCategory ⥤ᵇ D.toBasedCategory} (hs : s.comp β = β)
    {b : (affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    (hb : s.comp Φ = Φ.comp b) {w : ρ ⟶ ρ}
    (hw : ∀ j, (algSpec (.of k)).map (affineMap b).op ≫ z j = z (ModuleOperation.labelMap w j)) :
    (extensionLabels hΦ hq d hd).Move (extensionLabels hΦ hq d hd) w where
  map := s
  comp_eq a := (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor hs) a).symm
  map_eq m := by
    have h := CategoryTheory.Functor.congr_hom (congrArg BasedFunctor.toFunctor hs) m
    refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) h).symm
    simp
  point_eq a j := by
    have e := CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor hs) a
    have h₁ : (rootedPairsOff L p v).p.map (eqToHom e.symm) = _ := eqToHom_map _ _
    have h₂ : labelBase β Φ (s.obj a) =
        affineMap b ≫ labelBase β Φ a ≫ (rootedPairsOff L p v).p.map (eqToHom e.symm) := by
      have h₃ := fromBase_comp s Φ a
      rw [hb, fromBase_comp_affine] at h₃
      rw [h₁, labelBase, labelBase, Category.assoc, eqToHom_trans, ← Category.assoc, h₃]
      simp
    refine (congrArg (fun g => testHom g ≫ z j) h₂).trans ?_
    rw [PuncturedDiscData.testHom_comp, PuncturedDiscData.testHom_comp, Category.assoc,
      Category.assoc]
    exact congrArg (fun y => _ ≫ _ ≫ y) (hw j)

end Labels

end SatakeTheory.MainEquivalence

end
