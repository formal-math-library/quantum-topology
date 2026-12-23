import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Elements
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Suffix

/-!
# The values a section prescribes on a cell

A section on the simplices with suffix of length at most `n` prescribes, for a simplex `ρ` whose
first vertex lacks the property, the values on the boundary of the joins with `ρ` and on the
joins which are degenerate along `ρ`.

## Main definitions

* `Canon.RelativeExtension.cellBoundary`
* `Canon.RelativeExtension.cellPart`
* `Canon.RelativeExtension.Cell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}}
  {P : X _⦋0⦌ → Prop} {n : ℕ}

theorem short_join {ρ : X _⦋n⦌} {a : SimplexCategoryᵒᵖ}
    (κ : (overSimplex P ρ : SSet.{u}).obj a) :
    Short P (n + 1) (m := op (joinObj n a.unop)) κ.1 := fun i hi ↦ by
  have h : (i : ℕ) < a.unop.len + 1 := by
    change (i : ℕ) + (n + 1) ≤ a.unop.len + n + 1 at hi
    omega
  rw [show i = left ⟨i, h⟩ from rfl]
  exact κ.2.2 ⟨i, h⟩

theorem short_top (ρ : X _⦋n⦌) : Short P (n + 1) (m := op ⦋n⦌) ρ := fun i hi ↦ by
  change (i : ℕ) + (n + 1) ≤ n at hi
  omega

theorem missed_of_missesRight {a b : SimplexCategory} {y : b ⟶ joinObj n a}
    (h : MissesRight y) : Missed n y :=
  h.elim fun i hi ↦ ⟨right i, show a.len + n + 1 ≤ a.len + 1 + i + n by omega, hi⟩

theorem missed_of_notSurjective {b : SimplexCategory} {s : b ⟶ ⦋n⦌}
    (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) : Missed n s :=
  h.imp fun i hi ↦ ⟨show n ≤ (i : ℕ) + n by omega, hi⟩

theorem missesRight_rightMap {a : SimplexCategory} (j : Fin n) :
    MissesRight (rightMap (collapseAt j) a) :=
  ⟨j.succ, fun z ↦ by
    show rightFun (collapseAt j) z ≠ right j.succ
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := n) z
    · rw [rightFun_left]
      exact left_ne_right _ _
    · rw [rightFun_right]
      refine fun e ↦ absurd (right_injective e) ?_
      by_cases h : i = j.succ
      · rw [h, collapseAt_succ]
        exact (Fin.castSucc_lt_succ (i := j)).ne
      · rwa [collapseAt_of_ne h]⟩

theorem collapseAt_ne_succ (j : Fin n) : ∃ i, ∀ l, (collapseAt j).toOrderHom l ≠ i :=
  ⟨j.succ, fun l ↦ by
    by_cases h : l = j.succ
    · rw [h, collapseAt_succ]
      exact (Fin.castSucc_lt_succ (i := j)).ne
    · rwa [collapseAt_of_ne h]⟩

variable (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ) (ρ : X _⦋n⦌)

/-- The value at a face of a simplex. -/
noncomputable def topValue {b : SimplexCategory} (s : b ⟶ ⦋n⦌)
    (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) : (F.obj (lastObj p ρ)).obj (op b) :=
  missValue Φ (topEl p ρ) (short_top ρ) s (missed_of_notSurjective h)

theorem topValue_comp {b b' : SimplexCategory} (g : b' ⟶ b) (s : b ⟶ ⦋n⦌)
    (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) :
    topValue Φ ρ (g ≫ s) (h.imp fun _ hi l ↦ hi (g.toOrderHom l)) =
      (F.obj (lastObj p ρ)).map g.op (topValue Φ ρ s h) :=
  missValue_comp _ g

/-- The values at faces of joins with a simplex. -/
noncomputable def cellBoundary :
    Boundary (overSimplex P ρ : SSet.{u}) (F.obj (lastObj p ρ)) n where
  val κ y h := missValue Φ (joinEl p P ρ κ) (short_join κ) y (missed_of_missesRight h)
  val_comp _ _ h g := missValue_comp (missed_of_missesRight h) g
  val_map {_ _ _} f κ _ h :=
    missValue_map (joinMap n f) (map_joinEl ρ f.op κ) (missed_of_missesRight h)
      (missed_of_missesRight (h.comp_joinMap f))

theorem cellBoundary_rightIncl {a b : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a))
    (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) (h' : MissesRight (s ≫ rightIncl n a)) :
    (cellBoundary Φ ρ).val κ (s ≫ rightIncl n a) h' = topValue Φ ρ s h :=
  (missValue_map (hx := short_top ρ) (hx' := short_join κ) (rightIncl n a) (rightIncl_joinEl ρ κ)
    (missed_of_notSurjective h)
    (missed_of_missesRight h')).symm

theorem cellBoundary_val_rightMap {a b : SimplexCategory}
    (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) {j : Fin n}
    (hj : X.map (rightMap (collapseAt j) a).op κ.1 = κ.1) (y : b ⟶ joinObj n a)
    (h : MissesRight y) : (cellBoundary Φ ρ).val κ y h =
      (F.obj (lastObj p ρ)).map y.op
        ((cellBoundary Φ ρ).val κ (rightMap (collapseAt j) a) (missesRight_rightMap j)) :=
  (missValue_map (hx := short_join κ) (hx' := short_join κ) (rightMap (collapseAt j) a)
    (map_rightMap_joinEl ρ κ j hj)
    (missed_of_missesRight h) ((missed_of_missesRight (missesRight_rightMap j)).comp y)).trans
    (missValue_comp (missed_of_missesRight (missesRight_rightMap j)) y)

theorem cellBoundary_eq_of_fixed {a : SimplexCategory}
    (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) {i j : Fin n}
    (hi : X.map (rightMap (collapseAt i) a).op κ.1 = κ.1)
    (hj : X.map (rightMap (collapseAt j) a).op κ.1 = κ.1) :
    (cellBoundary Φ ρ).val κ (rightMap (collapseAt i) a) (missesRight_rightMap i) =
      (cellBoundary Φ ρ).val κ (rightMap (collapseAt j) a) (missesRight_rightMap j) :=
  missValue_eq_of_fixed (hx := short_join κ) (map_rightMap_joinEl ρ κ i hi)
    (map_rightMap_joinEl ρ κ j hj) (missed_of_missesRight (missesRight_rightMap i))
    (missed_of_missesRight (missesRight_rightMap j))
    (rightMap_braid i j a)

theorem topValue_eq_of_fixed {i j : Fin n} (hi : X.map (collapseAt i).op ρ = ρ)
    (hj : X.map (collapseAt j).op ρ = ρ) :
    topValue Φ ρ (collapseAt i) (collapseAt_ne_succ i) =
      topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j) :=
  missValue_eq_of_fixed (map_collapseAt_topEl ρ i hi) (map_collapseAt_topEl ρ j hj) _ _
    (collapseAt_braid i j)

theorem topValue_eq_map {b : SimplexCategory} {j : Fin n} (hj : X.map (collapseAt j).op ρ = ρ)
    (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) : topValue Φ ρ s h =
      (F.obj (lastObj p ρ)).map s.op (topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j)) :=
  (missValue_map (collapseAt j) (map_collapseAt_topEl ρ j hj) (missed_of_notSurjective h)
    ((missed_of_notSurjective (collapseAt_ne_succ j)).comp s)).trans (missValue_comp _ s)

/-- The steps along which a simplex is degenerate. -/
noncomputable def degenerateSteps : Finset (Fin n) :=
  open scoped Classical in Finset.univ.filter fun j ↦ X.map (collapseAt j).op ρ = ρ

theorem mem_degenerateSteps {j : Fin n} :
    j ∈ degenerateSteps ρ ↔ X.map (collapseAt j).op ρ = ρ := by
  classical simp [degenerateSteps]

/-- The values at joins degenerate along a simplex. -/
noncomputable def cellPart :
    (degeneratePart P ρ (degenerateSteps ρ) : SSet.{u}) ⟶
      joinShift n (F.obj (lastObj p ρ)) where
  app a := ↾fun κ ↦
    (cellBoundary Φ ρ).val (a := a.unop) κ.1 _
      (missesRight_rightMap (mem_degeneratePart.1 κ.2).choose)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    show (cellBoundary Φ ρ).val (a := b.unop) ((overSimplex P ρ : SSet.{u}).map g κ.1) _
        (missesRight_rightMap _) =
      (F.obj (lastObj p ρ)).map (joinMap n g.unop).op
        ((cellBoundary Φ ρ).val (a := a.unop) κ.1 _ (missesRight_rightMap _))
    obtain ⟨-, hi⟩ := (mem_degeneratePart.1 κ.2).choose_spec
    set i := (mem_degeneratePart.1 κ.2).choose
    let κ' := (degeneratePart P ρ (degenerateSteps ρ) : SSet.{u}).map g κ
    obtain ⟨-, hj⟩ := (mem_degeneratePart.1 κ'.2).choose_spec
    have hgi : X.map (rightMap (collapseAt i) b.unop).op κ'.1.1 = κ'.1.1 := by
      show X.map _ (X.map (joinMap n g.unop).op κ.1.1) = X.map (joinMap n g.unop).op κ.1.1
      refine (map_op_map_op _ (joinMap n g.unop) _).trans ?_
      rw [rightMap_joinMap]
      refine (map_op_map_op (joinMap n g.unop) (rightMap (collapseAt i) a.unop) _).symm.trans ?_
      rw [hi]
    refine (cellBoundary_eq_of_fixed Φ ρ κ'.1 hj hgi).trans ?_
    refine ((cellBoundary Φ ρ).val_map g.unop κ.1 _ _).trans ?_
    refine Eq.trans ?_ ((cellBoundary Φ ρ).val_comp (a := a.unop) κ.1 _
      (missesRight_rightMap i) (joinMap n g.unop))
    exact (cellBoundary Φ ρ).val_congr _ (rightMap_joinMap _ g.unop) _ _

theorem cellPart_app {a : SimplexCategory}
    (κ : (degeneratePart P ρ (degenerateSteps ρ) : SSet.{u}).obj (op a)) {j : Fin n}
    (hj : X.map (rightMap (collapseAt j) a).op κ.1.1 = κ.1.1) :
    (cellPart Φ ρ).app (op a) κ =
      (cellBoundary Φ ρ).val κ.1 (rightMap (collapseAt j) a) (missesRight_rightMap j) :=
  cellBoundary_eq_of_fixed Φ ρ κ.1 (mem_degeneratePart.1 κ.2).choose_spec.2 hj

theorem cellPart_boundary {a b : SimplexCategory}
    (κ : (degeneratePart P ρ (degenerateSteps ρ) : SSet.{u}).obj (op a)) (y : b ⟶ joinObj n a)
    (h : MissesRight y) : (cellBoundary Φ ρ).val κ.1 y h =
      (F.obj (lastObj p ρ)).map y.op ((cellPart Φ ρ).app (op a) κ) :=
  cellBoundary_val_rightMap Φ ρ κ.1 (mem_degeneratePart.1 κ.2).choose_spec.2 y h

theorem mem_degeneratePart_of_fixed {a : SimplexCategory}
    {κ : (overSimplex P ρ : SSet.{u}).obj (op a)} {j : Fin n}
    (hj : X.map (rightMap (collapseAt j) a).op κ.1 = κ.1) :
    κ ∈ (degeneratePart P ρ (degenerateSteps ρ)).obj (op a) :=
  mem_degeneratePart.2 ⟨j, (mem_degenerateSteps ρ).2 (map_collapseAt_of_fixed ρ κ j hj), hj⟩

/-- Values on the joins with a simplex and on the simplex extending those prescribed by a
section. -/
structure Cell where
  /-- The values on the joins. -/
  fill : (overSimplex P ρ : SSet.{u}) ⟶ joinShift n (F.obj (lastObj p ρ))
  /-- The value at the simplex. -/
  apex : (F.obj (lastObj p ρ)) _⦋n⦌
  fill_right {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) :
    (F.obj (lastObj p ρ)).map (rightIncl n a).op (fill.app (op a) κ) = apex
  fill_boundary {a b : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a))
    (y : b ⟶ joinObj n a) (h : MissesRight y) :
      (F.obj (lastObj p ρ)).map y.op (fill.app (op a) κ) = (cellBoundary Φ ρ).val κ y h
  fill_fixed {a : SimplexCategory} (κ : (overSimplex P ρ : SSet.{u}).obj (op a)) {j : Fin n}
    (_ : X.map (rightMap (collapseAt j) a).op κ.1 = κ.1) :
      fill.app (op a) κ =
        (cellBoundary Φ ρ).val κ (rightMap (collapseAt j) a) (missesRight_rightMap j)
  apex_boundary {b : SimplexCategory} (s : b ⟶ ⦋n⦌) (h : ∃ i, ∀ l, s.toOrderHom l ≠ i) :
    (F.obj (lastObj p ρ)).map s.op apex = topValue Φ ρ s h
  apex_fixed {j : Fin n} (_ : X.map (collapseAt j).op ρ = ρ) :
    apex = topValue Φ ρ (collapseAt j) (collapseAt_ne_succ j)

end Canon.RelativeExtension
