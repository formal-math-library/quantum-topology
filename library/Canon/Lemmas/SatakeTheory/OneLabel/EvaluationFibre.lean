import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre

/-!
# Evaluation of a mapping object at an initial triple

A simplex of the mapping object of `N` and `W` over a point `s` is a map to `W` out of the
triples over `s`.  When the constant triple of a point `z` of `N` over `s` is left anodyne in
these, evaluation at `z` is a weak equivalence from the fibre of the mapping object at `s`
to that of `W`.

## Main definitions and results

* `SatakeTheory.OneLabel.evalFibre`: evaluation at a point on the fibres.
* `SatakeTheory.OneLabel.isWeakEquivalence_evalFibre`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.OneLabel

/-- A map into a space, as a map out of the product with the point. -/
theorem comp_lift_point {A B : SSet.{u}} (g : A ⟶ B) :
    g ≫ lift (SSet.stdSimplex.isTerminalObj₀.from B) (𝟙 B) =
      lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ (Δ[0] ◁ g) :=
  CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

variable {S : SSet.{u}} {N W : Over S} {s : S _⦋0⦌} {z : N.left _⦋0⦌}
  (hz : N.hom.app _ z = s)

include hz in
/-- The constant map at the point lies over the constant map at its image. -/
theorem const_comp_hom {K : SSet.{u}} :
    (SSet.const z : K ⟶ N.left) ≫ N.hom = SSet.const s := by
  rw [SSet.const_comp, hz]

/-- The pair of the point of the base and the point of `N` over it. -/
def markedPair : (Δ[0] : SSet.{u}) ⟶ pullback (SSet.const s : Δ[0] ⟶ S) N.hom :=
  pullback.lift (𝟙 _) (SSet.const z) (by rw [Category.id_comp, const_comp_hom hz])

/-- A point of the mapping object over `s`, with the point of `N`. -/
def fibrePair : pullback (mappingFibration N W).hom (SSet.const (X := Δ[0]) s) ⟶
    pullback (mappingFibration N W).hom N.hom :=
  pullback.lift (pullback.fst _ _) (SSet.const z) (by
    rw [const_comp_hom hz, pullback.condition, SSet.comp_const])

/-- **Evaluation at a point**, from the fibre of the mapping object at `s` to that of `W`. -/
def evalFibre : pullback (mappingFibration N W).hom (SSet.const (X := Δ[0]) s) ⟶
    pullback W.hom (SSet.const (X := Δ[0]) s) :=
  pullback.lift (fibrePair hz ≫ (eval N W).left) (pullback.snd _ _) (by
    rw [Category.assoc, Over.w (eval N W), SSet.comp_const]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (const_comp_hom hz))

/-- The marked pair lies over `s`. -/
theorem markedPair_hom : markedPair hz ≫ pullback.snd (SSet.const s : Δ[0] ⟶ S) N.hom ≫ N.hom =
    SSet.const s :=
  (pullback.lift_snd_assoc _ _ _ _).trans (const_comp_hom hz)

/-- A restriction of maps out of the point, read at the point. -/
theorem precomp_evalPoint {A B X T : SSet.{u}} {p : B ⟶ T} {g : (Δ[0] : SSet.{u}) ⟶ T}
    {r : X ⟶ T} (i : Δ[0] ⟶ B) (hi : i ≫ p = g) (P : A ⟶ mapOver p r) :
    P ≫ mapOver.precomp i hi r ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        mapOver.ev g r =
      lift (SSet.stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ (i ▷ A) ≫ (B ◁ P) ≫
        mapOver.ev p r := by
  rw [reassoc_of% comp_lift_point (mapOver.precomp i hi r), reassoc_of% comp_lift_point P,
    mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc]

/-- Composition with evaluation at the marked pair, read at the point. -/
theorem pairsEval_markedPair :
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (markedPair hz ▷ mapOver (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (mappingFibration N W).hom) ≫
        pairsEval (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) N (mappingFibration N W) =
      (mapOver.pointIso (mappingFibration N W).hom s).hom ≫ fibrePair hz := by
  apply pullback.hom_ext
  · simp only [pairsEval, fibrePair, mapOver.pointIso, markedPair, Category.assoc,
      lift_whiskerRight_assoc, Over.mk_hom]
    repeat' first
      | rfl
      | erw [pullback.lift_fst]
      | erw [pullback.lift_fst_assoc]
      | erw [lift_whiskerRight_assoc]
      | simp only [Category.assoc]
  · simp only [pairsEval, fibrePair, mapOver.pointIso, markedPair, Category.assoc,
      lift_whiskerRight_assoc, Over.mk_hom]
    repeat' first
      | rfl
      | erw [pullback.lift_snd]
      | erw [pullback.lift_snd_assoc]
      | erw [lift_fst_assoc]
      | erw [SSet.comp_const]
      | simp only [Category.assoc]

/-- A point of the fibre of the mapping object, read on maps out of the triples and restricted to
the triple of `z`, is its value at `z`. -/
theorem pointIso_inv_pairsComp :
    pairsComp (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
        (uncurry (𝟙 (mappingFibration N W))) ≫
      mapOver.precomp (markedPair hz) (markedPair_hom hz) W.hom ≫
      (mapOver.pointIso W.hom s).hom =
      (mapOver.pointIso (mappingFibration N W).hom s).hom ≫ evalFibre hz := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [evalFibre, Category.assoc, pullback.lift_fst]
  rw [← reassoc_of% pairsEval_markedPair hz (W := W)]
  simp only [mapOver.pointIso, pullback.lift_fst]
  refine (precomp_evalPoint _ _ _).trans ?_
  refine congrArg (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·) ?_
  refine congrArg ((markedPair hz ▷ _) ≫ ·) ?_
  refine (mapOver.whiskerLeft_curry_ev _ _ _ _).trans ?_
  refine congrArg (pairsEval _ N (mappingFibration N W) ≫ ·) ?_
  simp only [uncurry, Over.comp_left, Over.homMk_left, Over.id_left]
  refine (congrArg (· ≫ (eval N W).left) ?_).trans (Category.id_comp _)
  apply pullback.hom_ext <;> simp

/-- **Evaluation at the point of a left anodyne triple is a weak equivalence** on fibres. -/
theorem isWeakEquivalence_evalFibre (hW : SSet.leftFibrations W.hom)
    (h : SSet.leftAnodyne (markedPair hz ≫ constTriple (SSet.const s : Δ[0] ⟶ S) N.hom)) :
    HigherCat.IsWeakEquivalence (evalFibre (W := W) hz) := by
  let q : (Δ[0] : SSet.{u}) ⟶ S := SSet.const s
  let v : (Δ[0] : SSet.{u}) ⟶ arrowTriples q N.hom := markedPair hz ≫ constTriple q N.hom
  have hv : v ≫ arrowTriples.hom q N.hom = SSet.const s :=
    (Category.assoc _ _ _).trans ((congrArg (markedPair hz ≫ ·) (constTriple_hom q N.hom)).trans
      (markedPair_hom hz))
  have : Mono v := by
    have : ∀ m, Mono (v.app m) := fun m => (mono_iff_injective _).2
      fun a b _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have hR : mapOver.precomp (constTriple q N.hom) (constTriple_hom q N.hom) W.hom ≫
      mapOver.precomp (markedPair hz) (markedPair_hom hz) W.hom = mapOver.precomp v hv W.hom :=
    precomp_comp _ _ _ _ _
  have hP := postcomp_curriedMap_precomp_constTriple (Over.mk q) (𝟙 (mappingFibration N W))
  have he := mapOver.postcomp_id (Over.mk q).hom (𝟙 (mappingFibration N W) : _).left
    (Over.w (𝟙 (mappingFibration N W))) rfl
  rw [he] at hP
  erw [Category.id_comp] at hP
  have hC := ((HigherCat.isWeakEquivalence_of_isIso (curriedMap (Over.mk q) N W)).comp
    (hW.isWeakEquivalence_precomp v h hv)).comp
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso W.hom s).hom)
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso (mappingFibration N W).hom s).hom) ?_
  rw [← pointIso_inv_pairsComp hz, ← hP]
  rw [← hR] at hC
  simp only [Category.assoc] at hC ⊢
  exact hC

end SatakeTheory.OneLabel

end
