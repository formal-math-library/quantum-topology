import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ReversedPoints
import Canon.Lemmas.MainEquivalence.Commutators.ReversedFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RepresentationReading
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.ReverseSheaves
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor

/-!
# Readings of representations do not see the orders of operations

Sheaves on the spaces of tuples with a point of `W` at each label have an involution that turns the
orders of operations round.  They pull back to representations, which are read as tuples of sheaves
on the prestack spread over the tuples.  The points of this prestack have the same values at the
labels for all orders, so the readings do not see the involution.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valuedReversal`: the involution of the homotopy category.
* `SatakeTheory.MainEquivalence.pullChange`: the pullback to representations over colours with labels.
* `SatakeTheory.MainEquivalence.read_reverseChange`: the readings do not see the involution.
-/

universe u w

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement AlgebraicGeometry DerivedGeometry SatakeTheory.CoarseFunctor
open FactorisationOperad (toFinPtd)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (isCoCartesianFibration_representationFamily)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Objects over colours with labels, with the arrows turned round. -/
@[simps obj]
def reverseChange {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    (τ : OrderReversal P) (ι : Type) :
    BaseChange (CommonLabels.forget.{w} ι) P ⥤ BaseChange (CommonLabels.forget.{w} ι) P where
  obj x := x
  map f := ⟨(reverseCommon ι).map f.base, τ.map f.total, τ.isHomLift_map f.isHomLift⟩
  map_id x := BaseChange.Hom.ext rfl (τ.map_eq _
    ((congrArg reverseHom (P.map_id x.total)).trans (P.map_id x.total).symm))
  map_comp _ _ := BaseChange.Hom.ext ((reverseCommon ι).map_comp _ _) (τ.map_comp _ _)

section Homotopy

variable {X : SSet.{w}} {q : X ⟶ nerve FactorisationOperad.{w}} {r : X ⟶ X}
  (hr : r ≫ q = q ≫ nerveMap reverseOrders) (hinv : r ≫ r = 𝟙 X)
  (hfix : ∀ {d : SimplexCategoryᵒᵖ} (x : X.obj d),
    (nerveMap reverseOrders).app d (q.app d x) = q.app d x → r.app d x = x)

/-- The functor of the involution of a family. -/
theorem reverseFunctor_eq_mapHo : reverseFunctor hfix = mapHo r := by
  refine HomotopyCategory.functor_ext
    (fun v => congrArg HomotopyCategory.mk (app_vertex_eq hfix v).symm) fun v w e => ?_
  exact (reverseFunctor_map hfix (Edge.ofTruncated e)).trans
    (TwoCells.eqToHom_homMk_eqToHom ((Edge.ofTruncated e).map r).toTruncated
      (reverseEdge hfix (Edge.ofTruncated e)).toTruncated rfl _ _).symm

variable [Quasicategory X] (hq : IsCoCartesianFibration q) (ι : Type)

/-- The involution of the base change of a family. -/
def reversePullback : pullback (nerveMap (CommonLabels.forget.{w} ι)) q ⟶
    pullback (nerveMap (CommonLabels.forget.{w} ι)) q :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (reverseCommon ι)) (pullback.snd _ _ ≫ r)
    ((Category.assoc _ _ _).trans ((congrArg (· ≫ nerveMap reverseOrders)
      pullback.condition).trans ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·)
        hr.symm).trans (Category.assoc _ _ _).symm))))

/-- It is that of the homotopy category. -/
theorem reverseChange_baseChangeHo :
    reverseChange (familyReversal hr hinv hfix) ι ⋙ baseChangeHo _ hq =
      baseChangeHo _ hq ⋙ mapHo (reversePullback hr ι) := by
  refine comp_baseChangeHo _ hq ?_ ?_
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hq ⋙ ·)
      ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
        (pullback.lift_fst _ _ _)).trans (indexFunctor_comp_nerveMap _ _)))).symm
    exact congrArg (· ⋙ reverseCommon ι) (baseChangeHo_comp_index _ hq).symm
  · refine Eq.trans ?_ (congrArg (baseChangeHo _ hq ⋙ ·) ((mapHo_comp _ _).symm.trans
      ((congrArg mapHo (pullback.lift_snd _ _ _)).trans (mapHo_comp _ _)))).symm
    refine Eq.trans ?_ (congrArg (· ⋙ mapHo r) (baseChangeHo_comp_mapHo _ hq)).symm
    exact congrArg (BaseChange.toTotal _ _ ⋙ ·) (reverseFunctor_eq_mapHo hfix)

end Homotopy

section Values

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)

/-- The values at the labels of the points of a spread prestack. -/
def valuedPoints : nerve (InfinityCat.Operation (CommonLabels.forget.{u + 1} (Fin (n + 1)) ⋙
      toFinPtd)) ⊗ (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    pullback (valuedTuples.toAlgebras X W) (toAnimated k) :=
  commonPoints X W n ≫
    dgPointsOverMap (evaluateLabels X W).left (evaluateLabels_toAlgebras X W)

/-- They keep the operations. -/
theorem valuedPoints_toOperation :
    valuedPoints X W n ≫ pullback.fst _ _ ≫ valuedTuples.toOperation X W =
      fst _ _ ≫ nerveMap (InfinityCat.Operation.along _ toFinPtd) := by
  refine Eq.trans ?_ (commonPoints_toOperation X W n)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, evaluateLabels_toOperation]

/-- They keep the dg algebras. -/
theorem valuedPoints_algebra :
    valuedPoints X W n ≫ pullback.snd _ _ = snd _ _ ≫ spreadAlgebras X W n := by
  refine Eq.trans ?_ (commonPoints_algebra X W n)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

/-- The values at the labels do not see the orders of operations. -/
theorem reverseAlong_valuedPoints : nerveMap (reverseAlong (Fin (n + 1))) ▷ _ ≫
    valuedPoints X W n ≫ dgPointsOverMap (reverseValued X W) (reverseValued_toAlgebras X W) =
      valuedPoints X W n := by
  let A := nerveMap (CommonLabels.toOperation.{u} n)
  have h : nerveMap (reverseAlong (Fin (n + 1))) ≫ A = A ≫ nerveMap (reverseLabelled n) := rfl
  have h' : (nerveMap (reverseAlong (Fin (n + 1))) ▷
      (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) ≫ A ▷ _ =
        A ▷ _ ≫ nerveMap (reverseLabelled n) ▷ _ := by
    rw [← comp_whiskerRight, h, comp_whiskerRight]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Category.assoc _ _ _))).trans ?_
  refine ((reassoc_of% h') _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (A ▷ _ ≫ ·) (reverseLabelled_points X W n)

/-- Sheaves on the tuples with a point at each label, as tuples of sheaves. -/
def readValues : pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) ⟶
      constantFamily (spreadAlgebras X W n) (moduleFamilyProj k) :=
  familyReading (moduleFamilyProj k) (valuedPoints X W n) (valuedPoints_toOperation X W n)
    (valuedPoints_algebra X W n)

/-- **These readings do not see the orders of operations.** -/
theorem reversePullback_readValues :
    reversePullback (reverseSheaves_proj (reverseValued_toOperation X W)
      (reverseValued_toAlgebras X W)) (Fin (n + 1)) ≫ readValues X W n = readValues X W n :=
  reverse_familyReading _ _ _ _ _ (reverseAlong_valuedPoints X W n)

variable [CharZero k]

/-- The pullback along the values at the labels, at common labels. -/
def pullbackValues : pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)) ⟶
      pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1))))
        (representationFamily.proj X W) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullFromValues X W)
    (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·)
      (pullFromValues_proj X W)).symm.trans (Category.assoc _ _ _).symm))

/-- The reading of the pullback. -/
theorem pullbackValues_readTuples : pullbackValues X W n ≫ readTuples X W n = readValues X W n :=
  pullback_familyReading _ (commonPoints_toOperation X W n) (commonPoints_algebra X W n) _ _
    (pullback.lift_snd _ _ _) _ _

/-- Objects over colours with labels, pulled back along the values at the labels. -/
def pullChange : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W)
        (valuedTuples.toAlgebras X W))) ⥤
    BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
      (indexFunctor (representationFamily.proj X W)) :=
  BaseChange.lift _ _ (BaseChange.toBase _ _) (BaseChange.toTotal _ _ ⋙ mapHo (pullFromValues X W))
    fun f => by
      have : (mapHo (pullFromValues X W) ⋙ indexFunctor (representationFamily.proj X W)).IsHomLift
          ((CommonLabels.forget _).map ((BaseChange.toBase _ _).map f)) f.total :=
        (pullFromValues_comp_indexFunctor X W).symm ▸ f.isHomLift
      exact isHomLift_map_of_comp (mapHo (pullFromValues X W)) _ _ f.total

/-- Their readings. -/
theorem pullChange_read : pullChange X W n ⋙
    baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙ mapHo (readTuples X W n) =
      baseChangeHo _ (isCoCartesianFibration_valuedSheaves X W) ⋙ mapHo (readValues X W n) := by
  have hV := isCoCartesianFibration_valuedSheaves X W
  have h : pullChange X W n ⋙ baseChangeHo _ (isCoCartesianFibration_representationFamily X W) =
      baseChangeHo _ hV ⋙ mapHo (pullbackValues X W n) := by
    refine comp_baseChangeHo _ _ ?_ ?_
    · exact (baseChangeHo_comp_index _ hV).symm.trans (congrArg (baseChangeHo _ hV ⋙ ·)
        ((SegalFibration.mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor
          (pullback.lift_fst _ _ _))).symm)
    · refine (congrArg (· ⋙ mapHo (pullFromValues X W)) (baseChangeHo_comp_mapHo _ hV)).symm.trans
        (congrArg (baseChangeHo _ hV ⋙ ·) ((mapHo_comp _ _).symm.trans ((congrArg mapHo
          (pullback.lift_snd _ _ _).symm).trans (mapHo_comp _ _))))
  refine (congrArg (· ⋙ mapHo (readTuples X W n)) h).trans ?_
  exact congrArg (baseChangeHo _ hV ⋙ ·) ((mapHo_comp _ _).symm.trans
    (congrArg mapHo (pullbackValues_readTuples X W n)))

/-- The involution of the sheaves on the tuples with a point at each label. -/
def valuedReversal : OrderReversal (indexFunctor
    (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))) :=
  have := quasicategory_valuedSheaves X W
  familyReversal (reverseSheaves_proj (reverseValued_toOperation X W)
    (reverseValued_toAlgebras X W)) (reverseSheaves_comp_self _ _ (reverseValued_comp_self X W))
    (reverseSheaves_app_eq _ _ fun {m} _ h => reverseValued_app_eq (n := m.unop.len) h)

variable {X W n}

/-- **Readings of pulled back objects do not see the orders of operations.** -/
theorem read_reverseChange {x y : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1)))
    (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)))}
    (f : x ⟶ y) : (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
      mapHo (readTuples X W n)).map ((pullChange X W n).map
        ((reverseChange (valuedReversal X W) (Fin (n + 1))).map f)) =
      (baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
        mapHo (readTuples X W n)).map ((pullChange X W n).map f) := by
  have := quasicategory_valuedSheaves X W
  have hV := isCoCartesianFibration_valuedSheaves X W
  have h : reverseChange (valuedReversal X W) (Fin (n + 1)) ⋙ pullChange X W n ⋙
      baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
        mapHo (readTuples X W n) = pullChange X W n ⋙
      baseChangeHo _ (isCoCartesianFibration_representationFamily X W) ⋙
        mapHo (readTuples X W n) := by
    rw [pullChange_read]
    refine (congrArg (· ⋙ mapHo (readValues X W n)) (reverseChange_baseChangeHo
      (reverseSheaves_proj (reverseValued_toOperation X W) (reverseValued_toAlgebras X W))
      (reverseSheaves_comp_self _ _ (reverseValued_comp_self X W))
      (reverseSheaves_app_eq _ _ fun {m} _ h => reverseValued_app_eq (n := m.unop.len) h) hV
      (Fin (n + 1)))).trans ?_
    exact congrArg (baseChangeHo _ hV ⋙ ·) ((mapHo_comp _ _).symm.trans
      (congrArg mapHo (reversePullback_readValues X W n)))
  exact (Functor.congr_hom h f).trans ((Category.id_comp _).trans (Category.comp_id _))

end Values

end SatakeTheory.MainEquivalence
