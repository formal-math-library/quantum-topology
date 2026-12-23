import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellLayer
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellStageForms
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.AnimatedDG.LinearSuspension.CellFamilies

/-!
# Adjoining cells preserves Moore equivalences

Let `φ : A → Z₀(R ⊗ Ω(Δ^•))` be a Moore equivalence, let `A'` adjoin a family of `n`-cells freely to
`A` and `R'` as many generators of degree `n` to `R`, each cell going to a form with coefficients in
`R` minus its generator times the class. Adjoining the cells of a finite set one at a time and
passing to the union, the extension of `φ` is a Moore equivalence.

* `DerivedGeometry.IsMooreEquivalence.of_cells`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat
open DerivedGeometry.CellCoordinates

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A map is a Moore equivalence when its composite after a bijection is one. -/
theorem IsMooreEquivalence.of_bijective_comp {A B C : SimplicialObject AddCommGrpCat.{u}}
    {μ : A ⟶ B} {g : B ⟶ C} (hμ : ∀ d, Function.Bijective (μ.app d))
    (h : IsMooreEquivalence (μ ≫ g)) : IsMooreEquivalence g where
  injective n b hb hn := by
    obtain ⟨a, rfl⟩ := (hμ _).2 b
    exact (h.injective a (HasNoFaces.of_map (fun d => (hμ d).1) hb) hn).map μ
  surjective n c hc :=
    let ⟨a, ha, h'⟩ := h.surjective c hc
    ⟨μ.app _ a, ha.map μ, h'⟩

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k}

theorem mapForms_mapForms (i : R ⟶ S) (i' : S ⟶ T) {d : SimplexCategoryᵒᵖ}
    (x : (Level R d).obj.carrier) :
    mapForms i' d (mapForms i d x) = mapForms (i ≫ i') d x := by
  induction x using level_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h p q a w _ _ => rfl

theorem map_mapForms (i : R ⟶ S) {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (x : (Level R d).obj.carrier) :
    ((tensorForms S).map g).hom.toAlgHom (mapForms i d x) =
      mapForms i d' (((tensorForms R).map g).hom.toAlgHom x) :=
  (congrArg (fun f : (tensorForms R).obj d ⟶ (tensorForms S).obj d' => f.hom.toAlgHom x)
    ((tensorFormsHom i).naturality g)).symm

/-- A bijective map is bijective on the cycles of degree zero of the forms. -/
theorem bijective_cycleAlgebraMap_app {i : R ⟶ S} (hi : Function.Bijective i.hom.toAlgHom)
    (d : SimplexCategoryᵒᵖ) : Function.Bijective ((cycleAlgebraMap i).app d).hom := by
  have hinj : Function.Injective (mapForms i d) :=
    mapForms_injective (LinearEquiv.ofBijective i.hom.toAlgHom.toLinearMap hi).symm.toLinearMap
      (fun a => (LinearEquiv.ofBijective i.hom.toAlgHom.toLinearMap hi).symm_apply_apply a) d
  refine ⟨zeroCyclesMap_injective_of_mapForms d hinj, fun w => ?_⟩
  obtain ⟨_, h⟩ := exists_mapForms_eq_of_exhausted (I := PUnit.{1}) (fun _ => i)
    (fun a => ⟨PUnit.unit, fun _ _ => hi.2 a⟩) (show (cycleAlgebra S).obj d from w).1
  exact exists_zeroCyclesMap_eq hinj w (h PUnit.unit le_rfl)

variable [Algebra ℚ k] {n : ℕ} {J : Type u} {z : J → R.obj.carrier}
  {hz : ∀ j, z j ∈ R.obj.deg ((n : ℤ) - 1)} {hdz : ∀ j, R.obj.d (z j) = 0}
  {A A' : SimplicialObject (CommAlgCat.{u} k)} {ι : A ⟶ A'} {x : J → A' _⦋n⦌}
  {φ : A ⟶ cycleAlgebra R} {φ' : A' ⟶ cycleAlgebra (allCells z hz hdz).total}
  (hbase : ∀ d a, ((φ'.app d).hom ((ι.app d).hom a)).1 =
    mapForms (allCells z hz hdz).incl d ((φ.app d).hom a).1)
  (hval : ∀ j, ∃ w ∈ (Level R (op ⦋n⦌)).obj.deg 0, ((φ'.app _).hom (x j)).1 =
    mapForms (allCells z hz hdz).incl _ w - classTerm _ n ((allCells z hz hdz).gen j))

include hbase hval in
/-- The forms of a finite stage of cells contain the values on its polynomials. -/
theorem exists_mapForms_finiteStageIncl (F : Finset J) (d : SimplexCategoryᵒᵖ)
    (a : (familyStage ι x F).obj d) :
    ∃ u, mapForms (finiteStageIncl z hz hdz F) d u =
      ((φ'.app d).hom (((familyStageIncl ι x F).app d).hom a)).1 := by
  let val : A'.obj d →ₐ[k] (Level (allCells z hz hdz).total d).obj.carrier :=
    (zeroCycles _).val.comp (φ'.app d).hom
  refine range_familyStageIncl_le
    (S := (mapForms (finiteStageIncl z hz hdz F) d).range.comap val) (fun b => ?_)
    (fun j hj θ => ?_) ⟨a, rfl⟩
  · refine ⟨mapForms (finiteStageBase z hz hdz F) d ((φ.app d).hom b).1, ?_⟩
    exact (mapForms_mapForms _ _ _).trans
      ((by rw [finiteStageBase_incl] : _ = _).trans (hbase d b).symm)
  · obtain ⟨w, -, hw⟩ := hval j
    refine ⟨((tensorForms (finiteStage z hz hdz F)).map θ.op).hom.toAlgHom
      (mapForms (finiteStageBase z hz hdz F) _ w -
        classTerm _ n ((finiteCells z hz hdz F).gen ⟨j, hj⟩)), ?_⟩
    refine (map_mapForms (finiteStageIncl z hz hdz F) θ.op _).symm.trans
      (Eq.trans (congrArg _ ?_) (congrArg Subtype.val
        (NatTrans.naturality_apply φ' θ.op (x j))).symm)
    rw [map_sub, mapForms_mapForms, finiteStageBase_incl]
    refine Eq.trans (congrArg _ ?_) hw.symm
    refine (tensorFormsHom_classTerm (finiteStageIncl z hz hdz F) n _).trans ?_
    rw [finiteStageIncl_gen]

/-- The map from the polynomials in finitely many cells to the cycles of the finite stage. -/
abbrev finiteStageMap (F : Finset J) :
    familyStage ι x F ⟶ cycleAlgebra (finiteStage z hz hdz F) :=
  cyclesLift (injective_mapForms_finiteStageIncl z hz hdz F) (familyStageIncl ι x F ≫ φ')
    (exists_mapForms_finiteStageIncl hbase hval F)

theorem mapForms_finiteStageMap (F : Finset J) (d : SimplexCategoryᵒᵖ)
    (a : (familyStage ι x F).obj d) :
    mapForms (finiteStageIncl z hz hdz F) d (((finiteStageMap hbase hval F).app d).hom a).1 =
      ((φ'.app d).hom (((familyStageIncl ι x F).app d).hom a)).1 :=
  mapForms_cyclesLift _ _ _ d a

variable (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0)
  (hx : ∀ j, HasFacesFrom ι (x j)) (hev : ∀ d, Function.Bijective (familyEval ι x d))
  (hφ : IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k)))

include hR hx hev hφ in
/-- Finitely many cells preserve the equivalence. -/
theorem isMooreEquivalence_finiteStageMap (F : Finset J) :
    IsMooreEquivalence
      (Functor.whiskerRight (finiteStageMap hbase hval F) (additiveGroupFunctor k)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine IsMooreEquivalence.of_bijective_comp
      (μ := Functor.whiskerRight (familyStageBase ι x ∅) (additiveGroupFunctor k))
      (fun d => bijective_familyStageBase_empty hev) ?_
    have h : Functor.whiskerRight φ (additiveGroupFunctor k) ≫
        Functor.whiskerRight (cycleAlgebraMap (finiteStageBase z hz hdz ∅))
          (additiveGroupFunctor k) =
        Functor.whiskerRight (familyStageBase ι x ∅) (additiveGroupFunctor k) ≫
          Functor.whiskerRight (finiteStageMap hbase hval ∅) (additiveGroupFunctor k) := by
      refine NatTrans.ext (funext fun d => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
        Subtype.ext (injective_mapForms_finiteStageIncl z hz hdz ∅ d ?_)))
      refine Eq.trans ?_ (mapForms_finiteStageMap hbase hval ∅ d _).symm
      refine (mapForms_mapForms _ _ _).trans (Eq.trans ?_ (hbase d a).symm)
      rw [finiteStageBase_incl]
      rfl
    exact h ▸ hφ.comp (.of_bijective (bijective_cycleAlgebraMap_app
      (bijective_finiteStageBase_empty z hz hdz)))
  | @insert j F hj ih =>
    let s := Finset.subset_insert j F
    let hm := Finset.mem_insert_self j F
    refine IsMooreEquivalence.of_cell (c := finiteStageCoordinates z hz hdz F hj)
      (exists_familyStageStep_eq hx j) (bijective_cellEval_familyStage hx hev hj)
      (fun p hp a ha _ => ⟨0, zero_mem _,
        (map_zero _).trans (finiteStage_eq_zero_of_neg z hz hdz hR F p hp a ha).symm⟩)
      ⟨fun d a => injective_mapForms_finiteStageIncl z hz hdz _ d ?_, ?_⟩ ih
    · refine (mapForms_finiteStageMap hbase hval _ d _).trans (Eq.trans ?_
        (mapForms_mapForms _ _ _).symm)
      rw [finiteStageStep_incl, mapForms_finiteStageMap]
      exact congrArg (fun b => ((φ'.app d).hom b).1) (coe_familyStageStep_app ι x s a)
    · obtain ⟨w, hw0, hw⟩ := hval j
      refine ⟨mapForms (finiteStageBase z hz hdz F) _ w,
        ((tensorFormsHom (finiteStageBase z hz hdz F)).app _).hom.map_mem hw0,
        injective_mapForms_finiteStageIncl z hz hdz _ _
          ((mapForms_finiteStageMap hbase hval _ _ _).trans (hw.trans ?_))⟩
      rw [map_add, map_mul, mapForms_mapForms, mapForms_mapForms, mapForms_mapForms,
        finiteStageStep_incl, finiteStageBase_incl, mapForms_simplexClass,
        classTerm_eq_constants_mul, sub_eq_neg_add, ← neg_mul, ← map_neg,
        ← finiteStageIncl_coordinates_gen z hz hdz F hj]
      rfl

include hbase hval hR hx hev hφ in
/-- **Adjoining cells of one dimension.** If `φ` is a Moore equivalence, so is its extension over
freely adjoined cells that go to forms with coefficients in `R` minus the adjoined generators times
the class of the simplex. -/
theorem IsMooreEquivalence.of_cells :
    IsMooreEquivalence (Functor.whiskerRight φ' (additiveGroupFunctor k)) := by
  classical
  refine IsMooreEquivalence.of_union
    (fun F : Finset J => Functor.whiskerRight (finiteStageMap hbase hval F)
      (additiveGroupFunctor k))
    (fun F => Functor.whiskerRight (familyStageIncl ι x F) (additiveGroupFunctor k))
    (fun F => Functor.whiskerRight (cycleAlgebraMap (finiteStageIncl z hz hdz F))
      (additiveGroupFunctor k))
    (fun F d => injective_familyStageIncl ι x F d)
    (fun F d => zeroCyclesMap_injective_of_mapForms d
      (injective_mapForms_finiteStageIncl z hz hdz F d))
    (fun F => NatTrans.ext (funext fun d => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
      Subtype.ext (mapForms_finiteStageMap hbase hval F d a))))
    (fun d a => ?_) (fun d w => ?_) (isMooreEquivalence_finiteStageMap hbase hval hR hx hev hφ)
  · obtain ⟨F, hF⟩ := eventually_mem_range_familyStageIncl hev (show A'.obj d from a)
    exact ⟨F, fun G hG => hF G hG⟩
  · obtain ⟨F, hF⟩ := exists_mapForms_finiteStageIncl_eq z hz hdz
      (show (cycleAlgebra (allCells z hz hdz).total).obj d from w).1
    exact ⟨F, fun G hG => exists_zeroCyclesMap_eq
      (injective_mapForms_finiteStageIncl z hz hdz G d) _ (hF G hG)⟩

end SatakeTheory.RankOne.DerivedGeometry

end
