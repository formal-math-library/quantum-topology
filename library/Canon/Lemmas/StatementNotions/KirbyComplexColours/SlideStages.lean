/-
An isomorphism of values at the stages gives one of the total complexes at the stages.
-/
import Canon.Lemmas.StatementNotions.KirbyComplexColours.DegreeProjections
import Canon.Lemmas.StatementNotions.KirbyComplexColours.InsertStages
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TowerColimit

/-!
# Total complexes with a sequence at one place

Let two functors `Φ`, `Φ'` additive in each variable have, with a sequence at the place `i`,
isomorphic formal colimits at the stages, naturally in formal sums at the other places.  The
differential and the projections to the degrees act through the other places alone, so the
degreewise formal colimits of the total complexes with the sequence in degree zero at `i` are
isomorphic, naturally in the complexes at the other places.

## Main results

* `FoamCat.KirbyComplexes.nonempty_iso_towerColimit_stageTowers`.
-/

noncomputable section

universe u u'

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod

attribute [local instance] FoamCat.Indization.preadditive
  FoamCat.KirbyComplexes.yonedaMatAdditive

namespace FoamCat.KirbyComplexes

variable {C : Type u} [Category.{0} C] [Preadditive C] {E : Type u'} [Category.{0} E]
  [Preadditive E]

/-- The formal sum of all terms of a complex. -/
abbrev flatMat : Strict C ⥤ Mat_ C := flat C ⋙ toMat

/-- A summand of the differential, as a natural endomorphism of the sum of the terms. -/
def koszulNat {r : ℕ} (j k : Fin r) : flatMat (C := C) ⟶ flatMat where
  app Y := (koszulAt Y j k).hom
  naturality _ _ f :=
    (congrArg InducedCategory.Hom.hom (flatMap_comp_koszulAt f j k) :)

/-- A projection to a degree, as a natural endomorphism of the sum of the terms. -/
def degreeNat (c : ℤ) : flatMat (C := C) ⟶ flatMat where
  app Y := (degreeProj Y c).hom
  naturality _ _ f :=
    (congrArg InducedCategory.Hom.hom (flatMap_comp_degreeProj f c) :)

section TotalStrict

variable {r : ℕ} {Φ : (Fin r → C) ⥤ E} (hΦ : AdditiveInEach Φ)

/-- The total complex as a bounded complex. -/
def totalStrict : (Fin r → Strict C) ⥤ Strict E where
  obj X := ⟨(HomotopyCategory.quotient _ _).obj (totalComplex hΦ X), isBounded_totalComplex hΦ X⟩
  map f := InducedCategory.homMk (totalMap hΦ f)
  map_id X := InducedCategory.hom_ext ((totalChain hΦ).map_id X)
  map_comp f g := InducedCategory.hom_ext ((totalChain hΦ).map_comp f g)

end TotalStrict

variable {n : ℕ} (i : Fin (n + 1)) (S : ℕ ⥤ Mat_ C)
  {Φ : (Fin (n + 1) → C) ⥤ E} (hΦ : AdditiveInEach Φ)

/-- The total complexes with the stages in degree zero at the place `i`. -/
abbrev stageTowers : (Fin n → Strict C) ⥤ ℕ ⥤ Strict E :=
  insertStages i (S ⋙ zeroComplex C) ⋙ (Functor.whiskeringRight ℕ _ _).obj (totalStrict hΦ)

/-- The values of `Φ` at the stages, formally at their colimit. -/
abbrev stageValues : (Fin n → Mat_ C) ⥤ Ind (Mat_ E) :=
  stageColim i S (tupleMatrix hΦ ⋙ Ind.yoneda)

/-- The formal sums of the terms of the entries. -/
abbrev flatMats : (Fin n → Strict C) ⥤ (Fin n → Mat_ C) :=
  Functor.pi fun _ : Fin n => flatMat (C := C)

variable (X : Fin n → Strict C) (l : ℕ)

/-- The tuple at a stage. -/
abbrev stageTuple : Fin (n + 1) → Strict C :=
  ((insertStages i (S ⋙ zeroComplex C)).obj X).obj l

/-- The comparison of the tuple of formal sums at a stage. -/
def stageFlatIso :
    (fun j => flatMat.obj (stageTuple i S X l j)) ≅
      ((insertStages i S).obj (flatMats.obj X)).obj l :=
  ((insertStagesIso i flatMat (S := S ⋙ zeroComplex C) (S' := S)
    (Functor.isoWhiskerLeft S (flatZeroIso C))).app X).app l

/-- The comparison of the whole sums at a stage. -/
def stageTheta :
    (bigTotal hΦ).obj (stageTuple i S X l) ≅
      (tupleMatrix hΦ).obj (((insertStages i S).obj (flatMats.obj X)).obj l) :=
  (tupleMatrix hΦ).mapIso (stageFlatIso i S X l)

/-- It commutes with the transition maps. -/
theorem bigTotal_map_comp_stageTheta {l l' : ℕ} (g : l ⟶ l') :
    (bigTotal hΦ).map (((insertStages i (S ⋙ zeroComplex C)).obj X).map g) ≫
        (stageTheta i S hΦ X l').hom =
      (stageTheta i S hΦ X l).hom ≫
        (tupleMatrix hΦ).map (((insertStages i S).obj (flatMats.obj X)).map g) :=
  ((tupleMatrix hΦ).map_comp _ _).symm.trans ((congrArg (tupleMatrix hΦ).map
    (((insertStagesIso i flatMat (S := S ⋙ zeroComplex C) (S' := S)
      (Functor.isoWhiskerLeft S (flatZeroIso C))).app X).hom.naturality g)).trans
        ((tupleMatrix hΦ).map_comp _ _))

/-- It commutes with maps of the other entries. -/
theorem bigTotal_map_comp_stageTheta' {X Y : Fin n → Strict C} (f : X ⟶ Y) :
    (bigTotal hΦ).map (((insertStages i (S ⋙ zeroComplex C)).map f).app l) ≫
        (stageTheta i S hΦ Y l).hom =
      (stageTheta i S hΦ X l).hom ≫
        (tupleMatrix hΦ).map (((insertStages i S).map (flatMats.map f)).app l) :=
  ((tupleMatrix hΦ).map_comp _ _).symm.trans ((congrArg (tupleMatrix hΦ).map
    (congrArg (fun α => α.app l) ((insertStagesIso i flatMat (S := S ⋙ zeroComplex C) (S' := S)
      (Functor.isoWhiskerLeft S (flatZeroIso C))).hom.naturality f))).trans
        ((tupleMatrix hΦ).map_comp _ _))

/-- Natural endomorphisms of the entries act through the others if trivial in degree zero. -/
theorem tupleMatrix_map_comp_stageTheta (ν : Fin (n + 1) → (flatMat (C := C) ⟶ flatMat))
    (hν : (ν i).app ((zeroComplex C).obj (S.obj l)) = 𝟙 _) :
    (tupleMatrix hΦ).map ((fun j => (ν j).app (stageTuple i S X l j)) :
        (fun j => flatMat.obj (stageTuple i S X l j)) ⟶ _) ≫ (stageTheta i S hΦ X l).hom =
      (stageTheta i S hΦ X l).hom ≫ (tupleMatrix hΦ).map (((insertStages i S).map
        ((fun m => (ν (finSuccAboveEquiv i m).1).app (X m)) :
          flatMats.obj X ⟶ flatMats.obj X)).app l) := by
  refine ((tupleMatrix hΦ).map_comp _ _).symm.trans ((congrArg (tupleMatrix hΦ).map ?_).trans
    ((tupleMatrix hΦ).map_comp _ _))
  funext j
  refine (app_comp_insertPiece i flatMat ν X
    ((Functor.isoWhiskerLeft S (flatZeroIso C)).app l) hν j).trans (congrArg (_ ≫ ·) ?_)
  exact congrFun (congrArg (fun t : S.obj l ⟶ S.obj l => (insertAt i).map
    (((fun m => (ν (finSuccAboveEquiv i m).1).app (X m)) :
      flatMats.obj X ⟶ flatMats.obj X) ×ₘ t)) (S.map_id l).symm) j

/-- The summand of the differential at the `k`th other place, on the other entries. -/
def othersKoszul (k : Fin n) : flatMats.obj X ⟶ flatMats.obj X := fun m =>
  (koszulNat (finSuccAboveEquiv i m).1 (i.succAbove k)).app (X m)

/-- The projections to given degrees, on the other entries. -/
def othersProj (c : Fin (n + 1) → ℤ) : flatMats.obj X ⟶ flatMats.obj X := fun m =>
  (degreeNat (c (finSuccAboveEquiv i m).1)).app (X m)

/-- The degrees of the entries for the total degree `p`, with zero at the place `i`. -/
def degreeTuples (p : ℤ) : Finset (Fin (n + 1) → ℤ) :=
  ((Fintype.piFinset fun m => (finite_support (X m)).toFinset).image
    (Fin.insertNth (α := fun _ => ℤ) i 0)).filter fun c => ∑ j, c j = p

/-- The differential at a stage. -/
theorem totalDiff_comp_stageTheta :
    totalDiff hΦ (stageTuple i S X l) ≫ (stageTheta i S hΦ X l).hom =
      (stageTheta i S hΦ X l).hom ≫
        ∑ k, (tupleMatrix hΦ).map (((insertStages i S).map (othersKoszul i X k)).app l) := by
  have hzero : (gradedTuple hΦ).map (koszul (stageTuple i S X l) i) = 0 :=
    (additiveInEach_tupleMatrix hΦ).map_eq_zero _ i
      (app_insertAt_self i flatMat (koszulNat i i) X (by
        show (koszulAt _ i i).hom = 0
        rw [koszulAt_self]
        exact differential_zeroComplex _))
  rw [totalDiff, Fin.sum_univ_succAbove _ i, hzero, zero_add, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine tupleMatrix_map_comp_stageTheta i S hΦ X l (fun j => koszulNat j (i.succAbove k)) ?_
  show (koszulAt _ i (i.succAbove k)).hom = _
  rcases lt_or_gt_of_ne (Fin.succAbove_ne i k).symm with h | h
  · rw [koszulAt_of_lt h, degreeSign_zeroComplex]
    rfl
  · rw [koszulAt_of_gt h]
    rfl

/-- The projection to a total degree at a stage. -/
theorem levelProj_comp_levelIncl_comp_stageTheta (p : ℤ) :
    levelProj hΦ (stageTuple i S X l) p ≫ levelIncl hΦ (stageTuple i S X l) p ≫
        (stageTheta i S hΦ X l).hom =
      (stageTheta i S hΦ X l).hom ≫ ∑ c ∈ degreeTuples i X p,
        (tupleMatrix hΦ).map (((insertStages i S).map (othersProj i X c)).app l) := by
  classical
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (stageTheta i S hΦ X l).hom)
    (levelProj_comp_levelIncl hΦ (stageTuple i S X l) p (degreeTuples i X p)
      (fun c hc => (Finset.mem_filter.1 hc).2) fun s hs => ?_)).trans
        ((Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun c hc => ?_).trans
          (Preadditive.comp_sum _ _ _).symm))))
  rotate_left
  · refine tupleMatrix_map_comp_stageTheta i S hΦ X l (fun j => degreeNat (c j)) ?_
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
    show (degreeProj _ _).hom = _
    rw [Fin.insertNth_apply_same, degreeProj_zeroComplex]
    rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨fun m => ((s (i.succAbove m)).1 : ℤ), Fintype.mem_piFinset.2 fun m => ?_, ?_⟩, hs⟩
    · refine (finite_support (X m)).mem_toFinset.2 ?_
      have h := not_isZero_of_iso
        (insertAtOther i (Fin.succAbove_ne i m) X ((S ⋙ zeroComplex C).obj l)) (s (i.succAbove m))
      rwa [show otherIndex i (Fin.succAbove_ne i m) = m from
        (finSuccAboveEquiv i).symm_apply_apply m] at h
    · funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩
      · rw [Fin.insertNth_apply_same]
        exact (degree_eq_zero_of_iso _ (insertAtSelf j rfl X ((S ⋙ zeroComplex C).obj l))
          (s j)).symm
      · rw [Fin.insertNth_apply_succAbove]

section Colimit

/-- A square under the embedding, followed by a compatible pair of maps. -/
theorem yoneda_comp_square {a b c d : Mat_ E} {W : Ind (Mat_ E)} {f : a ⟶ b} {g : b ⟶ d}
    {u : a ⟶ c} {v : c ⟶ d} (h : f ≫ g = u ≫ v) {w : Ind.yoneda.obj d ⟶ W}
    {w' : Ind.yoneda.obj c ⟶ W} (hw : Ind.yoneda.map v ≫ w = w') :
    Ind.yoneda.map f ≫ Ind.yoneda.map g ≫ w = Ind.yoneda.map u ≫ w' := by
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, hw]

/-- A triangle under the embedding. -/
theorem yoneda_comp_triangle {a b d : Mat_ E} {W : Ind (Mat_ E)} {f : a ⟶ b} {g : b ⟶ d}
    {v : a ⟶ d} (h : f ≫ g = v) (w : Ind.yoneda.obj d ⟶ W) :
    Ind.yoneda.map f ≫ Ind.yoneda.map g ≫ w = Ind.yoneda.map v ≫ w := by
  rw [← Functor.map_comp_assoc, h]

variable (p : ℤ)

/-- A stage inclusion into the values. -/
abbrev valuesι : Ind.yoneda.obj
    ((tupleMatrix hΦ).obj (((insertStages i S).obj (flatMats.obj X)).obj l)) ⟶
      (stageValues i S hΦ).obj (flatMats.obj X) :=
  colimit.ι ((insertStages i S).obj (flatMats.obj X) ⋙ tupleMatrix hΦ ⋙ Ind.yoneda) l

/-- The values at a map of the other entries, at a stage. -/
theorem valuesι_map {X Y : Fin n → Strict C} (g : flatMats.obj X ⟶ flatMats.obj Y) :
    Ind.yoneda.map ((tupleMatrix hΦ).map (((insertStages i S).map g).app l)) ≫
        valuesι i S hΦ Y l = valuesι i S hΦ X l ≫ (stageValues i S hΦ).map g :=
  (ι_colimMap (Functor.whiskerRight ((insertStages i S).map g) (tupleMatrix hΦ ⋙ Ind.yoneda))
    l).symm

/-- The values at finitely many maps of the other entries, at a stage. -/
theorem valuesι_sum {β : Type*} (s : Finset β) (g : β → (flatMats.obj X ⟶ flatMats.obj X)) :
    Ind.yoneda.map (∑ b ∈ s, (tupleMatrix hΦ).map (((insertStages i S).map (g b)).app l)) ≫
        valuesι i S hΦ X l =
      valuesι i S hΦ X l ≫ ∑ b ∈ s, (stageValues i S hΦ).map (g b) := by
  rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun b _ => valuesι_map i S hΦ l (g b)

/-- A stage inclusion into a degree of a tower. -/
abbrev towerι : Ind.yoneda.obj (level Φ (stageTuple i S X l) p) ⟶
    ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).X p :=
  stageιX ((stageTowers i S hΦ).obj X) l p

/-- The degree `p` of a tower included in the values. -/
def towerToValues :
    ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).X p ⟶
      (stageValues i S hΦ).obj (flatMats.obj X) :=
  (isColimitStageιX ((stageTowers i S hΦ).obj X) p).desc
    { pt := (stageValues i S hΦ).obj (flatMats.obj X)
      ι :=
        { app := fun l => Ind.yoneda.map
            (levelIncl hΦ (stageTuple i S X l) p ≫ (stageTheta i S hΦ X l).hom) ≫
              valuesι i S hΦ X l
          naturality := fun l l' g => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine yoneda_comp_square (f := levelIncl hΦ (stageTuple i S X l) p ≫
              (bigTotal hΦ).map (((insertStages i (S ⋙ zeroComplex C)).obj X).map g) ≫
                levelProj hΦ (stageTuple i S X l') p) (v := (tupleMatrix hΦ).map
                  (((insertStages i S).obj (flatMats.obj X)).map g)) ?_ (colimit.w
                    ((insertStages i S).obj (flatMats.obj X) ⋙ tupleMatrix hΦ ⋙ Ind.yoneda) g)
            show ((_ ≫ _ ≫ _) ≫ _ ≫ _) = (_ ≫ _) ≫ _
            simp only [Category.assoc]
            rw [(isHomogeneous_bigTotal hΦ _).levelIncl_comp_assoc (add_zero p),
              bigTotal_map_comp_stageTheta i S hΦ X g] } }

/-- Its stages. -/
theorem stageιX_towerToValues :
    towerι i S hΦ X l p ≫ towerToValues i S hΦ X p =
      Ind.yoneda.map (levelIncl hΦ (stageTuple i S X l) p ≫ (stageTheta i S hΦ X l).hom) ≫
        valuesι i S hΦ X l :=
  (isColimitStageιX ((stageTowers i S hΦ).obj X) p).fac _ l

/-- The values projected to the degree `p` of a tower. -/
def valuesToTower :
    (stageValues i S hΦ).obj (flatMats.obj X) ⟶
      ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).X p :=
  colimit.desc ((insertStages i S).obj (flatMats.obj X) ⋙ tupleMatrix hΦ ⋙ Ind.yoneda)
    { pt := ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).X p
      ι :=
        { app := fun l => Ind.yoneda.map
            ((stageTheta i S hΦ X l).inv ≫ levelProj hΦ (stageTuple i S X l) p) ≫
              towerι i S hΦ X l p
          naturality := fun l l' g => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine yoneda_comp_square (f := (tupleMatrix hΦ).map
              (((insertStages i S).obj (flatMats.obj X)).map g))
              (v := levelIncl hΦ (stageTuple i S X l) p ≫
                (bigTotal hΦ).map (((insertStages i (S ⋙ zeroComplex C)).obj X).map g) ≫
                  levelProj hΦ (stageTuple i S X l') p) ?_
              (map_stageιX ((stageTowers i S hΦ).obj X) g p)
            rw [Category.assoc, (isHomogeneous_bigTotal hΦ _).comp_levelProj (add_zero p),
              ← cancel_epi (stageTheta i S hΦ X l).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
              ← bigTotal_map_comp_stageTheta i S hΦ X g, Category.assoc, Iso.hom_inv_id_assoc] } }

/-- Its stages. -/
theorem valuesι_valuesToTower :
    valuesι i S hΦ X l ≫ valuesToTower i S hΦ X p =
      Ind.yoneda.map ((stageTheta i S hΦ X l).inv ≫ levelProj hΦ (stageTuple i S X l) p) ≫
        towerι i S hΦ X l p :=
  colimit.ι_desc _ l

/-- The differential on the values. -/
abbrev valuesDiff :
    (stageValues i S hΦ).obj (flatMats.obj X) ⟶ (stageValues i S hΦ).obj (flatMats.obj X) :=
  ∑ k, (stageValues i S hΦ).map (othersKoszul i X k)

/-- The projection of the values to a degree. -/
abbrev valuesProj :
    (stageValues i S hΦ).obj (flatMats.obj X) ⟶ (stageValues i S hΦ).obj (flatMats.obj X) :=
  ∑ c ∈ degreeTuples i X p, (stageValues i S hΦ).map (othersProj i X c)

/-- The degree `p` is a direct summand of the values. -/
theorem towerToValues_valuesToTower :
    towerToValues i S hΦ X p ≫ valuesToTower i S hΦ X p = 𝟙 _ := by
  refine (isColimitStageιX ((stageTowers i S hΦ).obj X) p).hom_ext fun l => ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  show towerι i S hΦ X l p ≫ _ ≫ _ = towerι i S hΦ X l p
  rw [← Category.assoc, stageιX_towerToValues, Category.assoc, valuesι_valuesToTower]
  refine (yoneda_comp_triangle (v := 𝟙 _) ?_ _).trans
    ((congrArg (· ≫ _) (Ind.yoneda.map_id _)).trans (Category.id_comp _))
  rw [Category.assoc, Iso.hom_inv_id_assoc, levelIncl_levelProj]

/-- The summand is cut out by the projection. -/
theorem valuesToTower_towerToValues :
    valuesToTower i S hΦ X p ≫ towerToValues i S hΦ X p = valuesProj i S hΦ X p := by
  refine colimit.hom_ext fun l => ?_
  show valuesι i S hΦ X l ≫ _ ≫ _ = valuesι i S hΦ X l ≫ _
  rw [← Category.assoc, valuesι_valuesToTower, Category.assoc, stageιX_towerToValues]
  refine (yoneda_comp_triangle ?_ _).trans
    (valuesι_sum i S hΦ X l (degreeTuples i X p) (othersProj i X))
  rw [Category.assoc, levelProj_comp_levelIncl_comp_stageTheta, Iso.inv_hom_id_assoc]

/-- The differential of a tower is that of the values. -/
theorem d_towerToValues :
    ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).d p (p + 1) ≫
        towerToValues i S hΦ X (p + 1) =
      towerToValues i S hΦ X p ≫ valuesDiff i S hΦ X := by
  refine (isColimitStageιX ((stageTowers i S hΦ).obj X) p).hom_ext fun l => ?_
  show towerι i S hΦ X l p ≫ _ ≫ _ = towerι i S hΦ X l p ≫ _ ≫ _
  have hd : towerι i S hΦ X l p ≫
      ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).d p (p + 1) =
      Ind.yoneda.map (levelIncl hΦ (stageTuple i S X l) p ≫ totalDiff hΦ (stageTuple i S X l) ≫
        levelProj hΦ (stageTuple i S X l) (p + 1)) ≫
          towerι i S hΦ X l (p + 1) :=
    (stageι ((stageTowers i S hΦ).obj X) l).comm p (p + 1)
  rw [← Category.assoc, hd, Category.assoc, stageιX_towerToValues,
    ← Category.assoc (towerι i S hΦ X l p), stageιX_towerToValues]
  refine (yoneda_comp_square (u := levelIncl hΦ (stageTuple i S X l) p ≫
    (stageTheta i S hΦ X l).hom) ?_ (valuesι_sum i S hΦ X l Finset.univ (othersKoszul i X))).trans
      (Category.assoc _ _ _).symm
  simp only [Category.assoc]
  rw [(isHomogeneous_totalDiff hΦ _).levelIncl_comp_assoc rfl, totalDiff_comp_stageTheta]

/-- A chain map on a tower is its matrix on the values. -/
theorem map_towerToValues {X Y : Fin n → Strict C} (f : X ⟶ Y) :
    ((towerColimit E).map ((stageTowers i S hΦ).map f)).f p ≫ towerToValues i S hΦ Y p =
      towerToValues i S hΦ X p ≫ (stageValues i S hΦ).map (flatMats.map f) := by
  refine (isColimitStageιX ((stageTowers i S hΦ).obj X) p).hom_ext fun l => ?_
  show towerι i S hΦ X l p ≫ _ ≫ _ = towerι i S hΦ X l p ≫ _ ≫ _
  have hf : towerι i S hΦ X l p ≫
      ((towerColimit E).map ((stageTowers i S hΦ).map f)).f p =
      Ind.yoneda.map (levelIncl hΦ (stageTuple i S X l) p ≫
        (bigTotal hΦ).map (((insertStages i (S ⋙ zeroComplex C)).map f).app l) ≫
          levelProj hΦ (stageTuple i S Y l) p) ≫
            towerι i S hΦ Y l p :=
    HomologicalComplex.congr_hom
      (ι_colimMap (Functor.whiskerRight ((stageTowers i S hΦ).map f) (indComplex E)) l) p
  rw [← Category.assoc, hf, Category.assoc, stageιX_towerToValues,
    ← Category.assoc (towerι i S hΦ X l p), stageιX_towerToValues]
  refine (yoneda_comp_square (u := levelIncl hΦ (stageTuple i S X l) p ≫
    (stageTheta i S hΦ X l).hom) ?_ (valuesι_map i S hΦ l (flatMats.map f))).trans
      (Category.assoc _ _ _).symm
  simp only [Category.assoc]
  rw [(isHomogeneous_bigTotal hΦ _).levelIncl_comp_assoc (add_zero p),
    bigTotal_map_comp_stageTheta']

end Colimit

section Comparison

variable {Φ' : (Fin (n + 1) → C) ⥤ E} (hΦ' : AdditiveInEach Φ')
  (η : stageValues i S hΦ ≅ stageValues i S hΦ') (p : ℤ)

/-- The isomorphism commutes with the projection to a degree. -/
theorem valuesProj_comp :
    valuesProj i S hΦ X p ≫ η.hom.app (flatMats.obj X) =
      η.hom.app (flatMats.obj X) ≫ valuesProj i S hΦ' X p := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun c _ => η.hom.naturality _

/-- The isomorphism commutes with the differential. -/
theorem valuesDiff_comp :
    valuesDiff i S hΦ X ≫ η.hom.app (flatMats.obj X) =
      η.hom.app (flatMats.obj X) ≫ valuesDiff i S hΦ' X := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun k _ => η.hom.naturality _

/-- Including absorbs the projection. -/
theorem towerToValues_comp_valuesProj :
    towerToValues i S hΦ X p ≫ valuesProj i S hΦ X p = towerToValues i S hΦ X p := by
  rw [← valuesToTower_towerToValues, ← Category.assoc, towerToValues_valuesToTower,
    Category.id_comp]

/-- The comparison of the two towers in one degree. -/
def towerIsoX :
    ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).X p ≅
      ((towerColimit E).obj ((stageTowers i S hΦ').obj X)).X p where
  hom := towerToValues i S hΦ X p ≫ η.hom.app (flatMats.obj X) ≫ valuesToTower i S hΦ' X p
  inv := towerToValues i S hΦ' X p ≫ η.inv.app (flatMats.obj X) ≫ valuesToTower i S hΦ X p
  hom_inv_id := by
    simp only [Category.assoc]
    rw [← Category.assoc (valuesToTower i S hΦ' X p), valuesToTower_towerToValues,
      ← reassoc_of% (valuesProj_comp i S hΦ X hΦ' η p), Iso.hom_inv_id_app_assoc,
      ← Category.assoc (towerToValues i S hΦ X p), towerToValues_comp_valuesProj,
      towerToValues_valuesToTower]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← Category.assoc (valuesToTower i S hΦ X p), valuesToTower_towerToValues,
      reassoc_of% (valuesProj_comp i S hΦ X hΦ' η p), Iso.inv_hom_id_app_assoc,
      ← Category.assoc (towerToValues i S hΦ' X p), towerToValues_comp_valuesProj,
      towerToValues_valuesToTower]

/-- It commutes with the differentials. -/
theorem towerIsoX_comm :
    (towerIsoX i S hΦ X hΦ' η p).hom ≫
        ((towerColimit E).obj ((stageTowers i S hΦ').obj X)).d p (p + 1) =
      ((towerColimit E).obj ((stageTowers i S hΦ).obj X)).d p (p + 1) ≫
        (towerIsoX i S hΦ X hΦ' η (p + 1)).hom := by
  rw [← Category.comp_id (((towerColimit E).obj ((stageTowers i S hΦ').obj X)).d p (p + 1)),
    ← towerToValues_valuesToTower i S hΦ' X (p + 1)]
  simp only [towerIsoX, Category.assoc]
  rw [← Category.assoc (((towerColimit E).obj ((stageTowers i S hΦ').obj X)).d p (p + 1)),
    ← Category.assoc (((towerColimit E).obj ((stageTowers i S hΦ).obj X)).d p (p + 1)),
    d_towerToValues i S hΦ' X p, d_towerToValues i S hΦ X p, Category.assoc, Category.assoc,
    ← Category.assoc (valuesToTower i S hΦ' X p), valuesToTower_towerToValues,
    ← reassoc_of% (valuesProj_comp i S hΦ X hΦ' η p),
    ← reassoc_of% (valuesDiff_comp i S hΦ X hΦ' η),
    ← Category.assoc (towerToValues i S hΦ X p), towerToValues_comp_valuesProj]

/-- It is natural. -/
theorem towerIsoX_naturality {X Y : Fin n → Strict C} (f : X ⟶ Y) :
    ((towerColimit E).map ((stageTowers i S hΦ).map f)).f p ≫
        (towerIsoX i S hΦ Y hΦ' η p).hom =
      (towerIsoX i S hΦ X hΦ' η p).hom ≫
        ((towerColimit E).map ((stageTowers i S hΦ').map f)).f p := by
  rw [← Category.comp_id (((towerColimit E).map ((stageTowers i S hΦ').map f)).f p),
    ← towerToValues_valuesToTower i S hΦ' Y p]
  simp only [towerIsoX, Category.assoc]
  rw [← Category.assoc (((towerColimit E).map ((stageTowers i S hΦ').map f)).f p),
    ← Category.assoc (((towerColimit E).map ((stageTowers i S hΦ).map f)).f p),
    map_towerToValues i S hΦ' p f, map_towerToValues i S hΦ p f, Category.assoc, Category.assoc,
    ← Category.assoc (valuesToTower i S hΦ' X p), valuesToTower_towerToValues,
    ← reassoc_of% (valuesProj_comp i S hΦ X hΦ' η p),
    ← Category.assoc (towerToValues i S hΦ X p) (valuesProj i S hΦ X p),
    towerToValues_comp_valuesProj, η.hom.naturality_assoc]

include η in
/-- **Isomorphic values at the stages give isomorphic degreewise colimits of total complexes.** -/
theorem nonempty_iso_towerColimit_stageTowers :
    Nonempty (stageTowers i S hΦ ⋙ towerColimit E ≅ stageTowers i S hΦ' ⋙ towerColimit E) :=
  ⟨NatIso.ofComponents
    (fun X => HomologicalComplex.Hom.isoOfComponents (towerIsoX i S hΦ X hΦ' η) fun a b h => by
      obtain rfl : a + 1 = b := h
      exact towerIsoX_comm i S hΦ X hΦ' η a)
    fun {X Y} f => HomologicalComplex.hom_ext _ _ fun p =>
      towerIsoX_naturality i S hΦ hΦ' η p f⟩

end Comparison

end FoamCat.KirbyComplexes

end
