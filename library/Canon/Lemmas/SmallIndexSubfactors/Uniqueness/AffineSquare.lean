import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineCorner
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Option

/-!
# The square of `ℤ/4 < AGL(1,5)`

Both graphs are a chain up to the depth `2` with three vertices at the depth `3`, each with a leaf
at the depth `4`; the odd vertices of the two graphs are labelled so that all four graphs of the
square are the same. A biunitary family of values has an invariant matrix of size three, the
corner, which determines it up to a gauge. The family is rigid among those whose corner satisfies
the condition of `IsAffineCorner`.

## Main definitions

* `SmallIndexSubfactors.affineGraded`: the square.
* `SmallIndexSubfactors.affineCorner`: the invariant.

## Main results

* `SmallIndexSubfactors.affine_gaugeEq_of_corner`: equal corners give gauge equivalent values.
* `SmallIndexSubfactors.affineGraded_rigid_of_turn`: rigidity under the condition on the corner.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- The edges of the graph of `ℤ/4 < AGL(1,5)` between its even and its odd vertices. -/
def affineAdj : Fin 5 → Fin 4 → Bool := fun x y =>
  (![[0], [0, 1, 2, 3], [1], [2], [3]] x : List (Fin 4)).contains y

/-- The square of `ℤ/4 < AGL(1,5)`. -/
noncomputable def affineSquare : Square (Fin 5) (Fin 4) (Fin 4) (Fin 5) where
  top := affineAdj
  left := affineAdj
  right y u := affineAdj u y
  bottom z u := affineAdj u z
  wX := ![1, 4, 1, 1, 1]
  wY _ := √5
  wZ _ := √5
  wU := ![1, 4, 1, 1, 1]

/-- The square of `ℤ/4 < AGL(1,5)` with depths and bases. -/
noncomputable abbrev affineGraded : GradedSquare (Fin 5) (Fin 4) (Fin 4) (Fin 5) where
  toSquare := affineSquare
  dX := ![0, 2, 4, 4, 4]
  dY := ![1, 3, 3, 3]
  dZ := ![1, 3, 3, 3]
  dU := ![0, 2, 4, 4, 4]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos x := by fin_cases x <;> simp [affineSquare]
  wY_pos _ := by simp [affineSquare]
  wZ_pos _ := by simp [affineSquare]
  wU_pos u := by fin_cases u <;> simp [affineSquare]

/-- A permutation of the three branches on the odd vertices. -/
def affineOddPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv 3).trans ((Equiv.optionCongr π).trans (finSuccEquiv 3).symm)

/-- A permutation of the three branches on the even vertices. -/
def affineEvenPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  (finSuccEquiv 4).trans ((Equiv.optionCongr (affineOddPerm π)).trans (finSuccEquiv 4).symm)

/-- The edges are kept by a permutation of the branches. -/
theorem affineAdj_perm : ∀ (π : Equiv.Perm (Fin 3)) (x : Fin 5) (y : Fin 4),
    affineAdj (affineEvenPerm π x) (affineOddPerm π y) = affineAdj x y := by
  decide +kernel

/-- The depths of the even vertices are kept. -/
theorem affineDepth_evenPerm : ∀ (π : Equiv.Perm (Fin 3)) (x : Fin 5),
    (![0, 2, 4, 4, 4] : Fin 5 → ℕ) (affineEvenPerm π x) = (![0, 2, 4, 4, 4] : Fin 5 → ℕ) x := by
  decide +kernel

/-- A permutation of the three branches is a symmetry of the square. -/
noncomputable def affineSymm (π : Equiv.Perm (Fin 3)) : affineGraded.Symmetry where
  σX := affineEvenPerm π
  σY := affineOddPerm π
  σZ := affineOddPerm π
  σU := affineEvenPerm π
  top_eq x y := affineAdj_perm π x y
  left_eq x z := affineAdj_perm π x z
  right_eq y u := affineAdj_perm π u y
  bottom_eq z u := affineAdj_perm π u z
  dX_eq := affineDepth_evenPerm π
  dY_eq := by revert π; decide +kernel
  dZ_eq := by revert π; decide +kernel
  dU_eq := affineDepth_evenPerm π
  wX_eq x := by
    have h : ∀ v, (![1, 4, 1, 1, 1] : Fin 5 → ℝ) v =
        if (![0, 2, 4, 4, 4] : Fin 5 → ℕ) v = 2 then 4 else 1 := by
      intro v; fin_cases v <;> simp
    change (![1, 4, 1, 1, 1] : Fin 5 → ℝ) _ = (![1, 4, 1, 1, 1] : Fin 5 → ℝ) _
    rw [h, h]
    exact congrArg (fun n => if n = 2 then (4 : ℝ) else 1) (affineDepth_evenPerm π x)
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq x := by
    have h : ∀ v, (![1, 4, 1, 1, 1] : Fin 5 → ℝ) v =
        if (![0, 2, 4, 4, 4] : Fin 5 → ℕ) v = 2 then 4 else 1 := by
      intro v; fin_cases v <;> simp
    change (![1, 4, 1, 1, 1] : Fin 5 → ℝ) _ = (![1, 4, 1, 1, 1] : Fin 5 → ℝ) _
    rw [h, h]
    exact congrArg (fun n => if n = 2 then (4 : ℝ) else 1) (affineDepth_evenPerm π x)
  x₀_eq := by revert π; decide +kernel
  u₀_eq := by revert π; decide +kernel

/-- The invariant matrix of size three of values on the square. -/
noncomputable def affineCorner (W : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 5)) (i j : Fin 3) : ℂ :=
  64 / 5 * (W 1 1 i.succ j.succ * conj (W 1 1 0 j.succ) * conj (W 1 1 i.succ 0) *
    (W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0)))

variable {W : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 5)}

/-- The corner is invariant under gauge. -/
theorem affineCorner_act (g : Edge (Fin 5) (Fin 4) (Fin 4) (Fin 5) → Circle) :
    affineCorner (act g W) = affineCorner W := by
  funext i j
  have h : (phase g 1 1 i.succ j.succ : ℂ) * conj (phase g 1 1 0 j.succ : ℂ) *
      conj (phase g 1 1 i.succ 0 : ℂ) *
      ((phase g 0 1 0 0 : ℂ) * (phase g 1 0 0 0 : ℂ) * conj (phase g 0 0 0 0 : ℂ)) = 1 := by
    simp only [phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  simp only [affineCorner, act, map_mul]
  linear_combination (64 / 5 * (W 1 1 i.succ j.succ * conj (W 1 1 0 j.succ) *
    conj (W 1 1 i.succ 0) * (W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0)))) * h

/-- The corner after a permutation of the branches. -/
theorem affineCorner_comp (π : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    affineCorner ((affineSymm π).comp W) i j = affineCorner W (π i) (π j) := by
  have h0 : affineOddPerm π 0 = 0 := by simp [affineOddPerm]
  have hs : ∀ l, affineOddPerm π l.succ = (π l).succ := by simp [affineOddPerm]
  have e0 : affineEvenPerm π 0 = 0 := by simp [affineEvenPerm]
  have e1 : affineEvenPerm π 1 = 1 := by
    change affineEvenPerm π (0 : Fin 4).succ = (0 : Fin 4).succ
    simp only [affineEvenPerm, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
      Option.map_some, h0, finSuccEquiv_symm_some]
  simp only [affineCorner, GradedSquare.Symmetry.comp, affineSymm, h0, hs, e0, e1]

/-- The leaf of a branch. -/
def affineLeaf (i : Fin 3) : Fin 5 := i.succ.succ

section Values

variable (hW : affineSquare.IsBiunitary W)
include hW

/-- The absolute values in the corner of size four. -/
theorem affine_norm_corner (z y : Fin 4) :
    W 1 1 z y * conj (W 1 1 z y) = if z = y then (1 / 16 : ℂ) else 5 / 16 := by
  have h := hW.sum_norm_sq_X z y 1 (by revert z; decide) (by revert y; decide)
  have n1 : ∀ {x u z' y'}, affineSquare.left x z' = true → affineSquare.bottom z' u = true →
      (∀ w, affineSquare.IsCell x u z' w → w = y') → ‖W x u z' y'‖ = 1 := hW.norm_eq_one
  rw [Complex.mul_conj']
  have s5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have key : ‖W 1 1 z y‖ ^ 2 = if z = y then (1 / 16 : ℝ) else 5 / 16 := by
    fin_cases z <;> fin_cases y <;>
      simp (disch := decide) [affineSquare, Fin.sum_univ_five, hW.eq_zero, s5] at h ⊢
    all_goals try linarith
    · rw [n1 (x := 0) (u := 1) (z' := 0) (y' := 0) (by decide) (by decide) (by decide)] at h
      linarith
    · rw [n1 (x := 2) (u := 1) (z' := 1) (y' := 1) (by decide) (by decide) (by decide)] at h
      linarith
    · rw [n1 (x := 3) (u := 1) (z' := 2) (y' := 2) (by decide) (by decide) (by decide)] at h
      linarith
    · rw [n1 (x := 4) (u := 1) (z' := 3) (y' := 3) (by decide) (by decide) (by decide)] at h
      linarith
  rw [← Complex.ofReal_pow, key]
  split_ifs <;> norm_num

/-- A cell alone in its matrix has absolute value one. -/
theorem affine_mul_conj_of_single {x u : Fin 5} {z y : Fin 4} (hl : affineSquare.left x z = true)
    (hb : affineSquare.bottom z u = true) (h : ∀ w, affineSquare.IsCell x u z w → w = y) :
    W x u z y * conj (W x u z y) = 1 := by
  rw [Complex.mul_conj', hW.norm_eq_one hl hb h]
  norm_num

/-- The cells next to the bases fix the entry at the base of the corner. -/
theorem affine_base_mul :
    W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0) * conj (W 1 1 0 0) = -1 / 4 := by
  have h := hW.sum_U 0 0 0 1 (by decide) (by decide) (by decide) (by decide)
  simp (disch := decide) [affineSquare, Fin.sum_univ_five, hW.eq_zero] at h
  have a := affine_mul_conj_of_single hW (x := 1) (u := 0) (z := 0) (y := 0) (by decide)
    (by decide) (by decide)
  have b := affine_mul_conj_of_single hW (x := 0) (u := 0) (z := 0) (y := 0) (by decide)
    (by decide) (by decide)
  linear_combination (W 1 0 0 0 * conj (W 0 0 0 0) / 4) * h -
    (1 / 4 * (W 0 0 0 0 * conj (W 0 0 0 0))) * a - (1 / 4 : ℂ) * b

/-- The phase of the corner has absolute value one. -/
theorem affine_phase_mul_conj :
    W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0) * conj (W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0)) =
      1 := by
  have a := affine_mul_conj_of_single hW (x := 1) (u := 0) (z := 0) (y := 0) (by decide)
    (by decide) (by decide)
  have b := affine_mul_conj_of_single hW (x := 0) (u := 0) (z := 0) (y := 0) (by decide)
    (by decide) (by decide)
  have c := affine_mul_conj_of_single hW (x := 0) (u := 1) (z := 0) (y := 0) (by decide)
    (by decide) (by decide)
  simp only [map_mul, Complex.conj_conj]
  linear_combination (W 1 0 0 0 * conj (W 1 0 0 0) * (W 0 0 0 0 * conj (W 0 0 0 0))) * c +
    W 0 0 0 0 * conj (W 0 0 0 0) * a + b

/-- The absolute values of the corner come from those of the corner of size four. -/
theorem affineCorner_mul_conj (i j : Fin 3) :
    affineCorner W i j * conj (affineCorner W i j) =
      16 * (W 1 1 i.succ j.succ * conj (W 1 1 i.succ j.succ)) := by
  have e2 := affine_norm_corner hW 0 j.succ
  have e3 := affine_norm_corner hW i.succ 0
  rw [if_neg (Fin.succ_ne_zero j).symm] at e2
  rw [if_neg (Fin.succ_ne_zero i)] at e3
  have hκ := affine_phase_mul_conj hW
  simp only [map_mul, Complex.conj_conj] at hκ
  calc _ = 4096 / 25 * (W 1 1 i.succ j.succ * conj (W 1 1 i.succ j.succ)) *
        (W 1 1 0 j.succ * conj (W 1 1 0 j.succ)) * (W 1 1 i.succ 0 * conj (W 1 1 i.succ 0)) *
        (W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0) *
          (conj (W 0 1 0 0) * conj (W 1 0 0 0) * W 0 0 0 0)) := by
        simp only [affineCorner, map_mul, map_div₀, map_ofNat, Complex.conj_conj]; ring
    _ = _ := by rw [e2, e3, hκ]; ring

/-- The corner satisfies the linear and quadratic conditions. -/
theorem isAffineShape_affineCorner : IsAffineShape (affineCorner W) := by
  have hn := affine_norm_corner hW
  set κ := W 0 1 0 0 * W 1 0 0 0 * conj (W 0 0 0 0) with hκ
  have hκ1 : κ * conj κ = 1 := affine_phase_mul_conj hW
  have hbase : κ * conj (W 1 1 0 0) = -1 / 4 := affine_base_mul hW
  have hne : ∀ i : Fin 3, (i.succ : Fin 4) ≠ 0 := Fin.succ_ne_zero
  have hrows : ∀ z z' : Fin 4, ∑ y, W 1 1 z y * conj (W 1 1 z' y) = if z = z' then 1 else 0 :=
    fun z z' => hW.sum_Y 1 1 z z' (by revert z; decide) (by revert z; decide)
      (by revert z'; decide) (by revert z'; decide)
  have hcols : ∀ y y' : Fin 4, ∑ z, W 1 1 z y * conj (W 1 1 z y') = if y = y' then 1 else 0 :=
    fun y y' => hW.sum_Z 1 1 y y' (by revert y; decide) (by revert y; decide)
      (by revert y'; decide) (by revert y'; decide)
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, fun j => ?_, fun i l hil => ?_⟩
  · rw [affineCorner_mul_conj hW, hn, if_pos rfl]; norm_num
  · rw [affineCorner_mul_conj hW, hn, if_neg ((Fin.succ_injective _).ne hij)]; norm_num
  · have h := hrows i.succ 0
    rw [Fin.sum_univ_succ, if_neg (hne i)] at h
    have e := hn i.succ 0
    rw [if_neg (hne i)] at e
    simp only [Fin.sum_univ_three, affineCorner, ← hκ] at h ⊢
    linear_combination (64 / 5 * conj (W 1 1 i.succ 0) * κ) * h -
      (64 / 5 * (κ * conj (W 1 1 0 0))) * e - 4 * hbase
  · have h := hcols j.succ 0
    rw [Fin.sum_univ_succ, if_neg (hne j)] at h
    have e := hn 0 j.succ
    rw [if_neg (hne j).symm] at e
    simp only [Fin.sum_univ_three, affineCorner, ← hκ] at h ⊢
    linear_combination (64 / 5 * conj (W 1 1 0 j.succ) * κ) * h -
      (64 / 5 * (κ * conj (W 1 1 0 0))) * e - 4 * hbase
  · have h := hrows i.succ l.succ
    rw [Fin.sum_univ_succ, if_neg ((Fin.succ_injective _).ne hil)] at h
    have ei := hn i.succ 0
    have el := hn l.succ 0
    rw [if_neg (hne i)] at ei
    rw [if_neg (hne l)] at el
    have h0 : ∀ m : Fin 3, W 1 1 0 m.succ * conj (W 1 1 0 m.succ) = 5 / 16 := fun m => by
      rw [hn, if_neg (hne m).symm]
    calc ∑ j, affineCorner W i j * conj (affineCorner W l j)
        = ∑ j : Fin 3, 4096 / 25 * (κ * conj κ) * (W 1 1 0 j.succ * conj (W 1 1 0 j.succ)) *
            conj (W 1 1 i.succ 0) * W 1 1 l.succ 0 *
            (W 1 1 i.succ j.succ * conj (W 1 1 l.succ j.succ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [affineCorner, hκ, map_mul, map_div₀, map_ofNat, Complex.conj_conj]
          ring
      _ = 256 / 5 * conj (W 1 1 i.succ 0) * W 1 1 l.succ 0 *
            ∑ j : Fin 3, W 1 1 i.succ j.succ * conj (W 1 1 l.succ j.succ) := by
          simp only [hκ1, h0, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = -5 := by
          rw [eq_neg_of_add_eq_zero_right h]
          linear_combination (-(256 / 5) * (W 1 1 l.succ 0 * conj (W 1 1 l.succ 0))) * ei - 16 * el

end Values

/-- Fifteen cells, each with an edge that is on none of the later ones. -/
def affineTree :
    List ((Fin 5 × Fin 5 × Fin 4 × Fin 4) × Edge (Fin 5) (Fin 4) (Fin 4) (Fin 5)) :=
  [((1, 2, 1, 1), .inl (.inr (1, 2))), ((1, 3, 2, 2), .inl (.inr (2, 3))),
    ((1, 4, 3, 3), .inl (.inr (3, 4))), ((2, 1, 1, 1), .inl (.inl (2, 1))),
    ((3, 1, 2, 2), .inl (.inl (3, 2))), ((4, 1, 3, 3), .inl (.inl (4, 3))),
    ((1, 1, 0, 1), .inl (.inl (1, 1))), ((1, 1, 0, 2), .inl (.inl (1, 2))),
    ((1, 1, 0, 3), .inl (.inl (1, 3))), ((1, 1, 1, 0), .inr (.inl (1, 1))),
    ((1, 1, 2, 0), .inr (.inl (1, 2))), ((1, 1, 3, 0), .inr (.inl (1, 3))),
    ((1, 0, 0, 0), .inl (.inl (1, 0))), ((0, 0, 0, 0), .inl (.inr (0, 0))),
    ((0, 1, 0, 0), .inl (.inr (0, 1)))]

/-- The cells of the square outside the tree are in the corner or join the two leaves of a
branch. -/
theorem affine_cell_cases : ∀ x u z y, affineSquare.IsCell x u z y →
    (x, u, z, y) ∈ affineTree.map Prod.fst ∨ (x, u, z, y) = (1, 1, 0, 0) ∨
      (∃ i j : Fin 3, (x, u, z, y) = (1, 1, i.succ, j.succ)) ∨
      ∃ i : Fin 3, (x, u, z, y) = (affineLeaf i, affineLeaf i, i.succ, i.succ) := by
  decide +kernel

/-- The values that a normalised family takes outside the tree. -/
theorem affine_normal_values (hW : affineSquare.IsBiunitary W) (hn : ∀ p ∈ affineTree,
    W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 1 1 0 0 = -1 / 4) ∧ (∀ i j, W 1 1 i.succ j.succ = affineCorner W i j / 4) ∧
      (∀ i, W (affineLeaf i) (affineLeaf i) i.succ i.succ = -(conj (affineCorner W i i))) ∧
      ∀ p ∈ affineTree, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 =
        if p.1.1 = 1 ∧ p.1.2.1 = 1 then ((√5 / 4 : ℝ) : ℂ) else 1 := by
  have htree : ∀ p ∈ affineTree, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 =
      if p.1.1 = 1 ∧ p.1.2.1 = 1 then ((√5 / 4 : ℝ) : ℂ) else 1 := by
    intro p hp
    rw [hn p hp]
    have hc : ∀ p ∈ affineTree, affineSquare.left p.1.1 p.1.2.2.1 = true ∧
        affineSquare.bottom p.1.2.2.1 p.1.2.1 = true ∧
        ((p.1.1 = 1 ∧ p.1.2.1 = 1) → p.1.2.2.1 ≠ p.1.2.2.2) ∧
        (¬(p.1.1 = 1 ∧ p.1.2.1 = 1) →
          ∀ w, affineSquare.IsCell p.1.1 p.1.2.1 p.1.2.2.1 w → w = p.1.2.2.2) := by
      decide +kernel
    obtain ⟨hl, hb, h1, h2⟩ := hc p hp
    by_cases hc' : p.1.1 = 1 ∧ p.1.2.1 = 1
    · rw [if_pos hc']
      have h := affine_norm_corner hW p.1.2.2.1 p.1.2.2.2
      rw [if_neg (h1 hc'), Complex.mul_conj'] at h
      obtain ⟨e1, e2⟩ := hc'
      rw [e1, e2]
      refine congrArg _ (norm_eq_of_sq_eq (by positivity) ?_)
      have h' : ‖W 1 1 p.1.2.2.1 p.1.2.2.2‖ ^ 2 = (5 / 16 : ℝ) := by
        have := congrArg Complex.re h
        simpa [← Complex.ofReal_pow] using this
      rw [h', div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [if_neg hc', hW.norm_eq_one hl hb (h2 hc'), Complex.ofReal_one]
  simp only [affineTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at htree
  simp only [show ((2 : Fin 5) = 1) = False by decide, show ((3 : Fin 5) = 1) = False by decide,
    show ((4 : Fin 5) = 1) = False by decide, show ((0 : Fin 5) = 1) = False by decide,
    and_false, and_self, if_true, if_false] at htree
  obtain ⟨a1, a2, a3, b1, b2, b3, r1, r2, r3, c1, c2, c3, t1000, t0000, t0100⟩ := htree
  have hr : ∀ j : Fin 3, W 1 1 0 j.succ = ((√5 / 4 : ℝ) : ℂ) :=
    fun j => by fin_cases j <;> assumption
  have hc : ∀ i : Fin 3, W 1 1 i.succ 0 = ((√5 / 4 : ℝ) : ℂ) :=
    fun i => by fin_cases i <;> assumption
  have h00 : W 1 1 0 0 = -1 / 4 := by
    have h := affine_base_mul hW
    rw [t0100, t1000, t0000, map_one, one_mul, one_mul, one_mul] at h
    have := congrArg conj h
    simpa [map_ofNat] using this
  have hM : ∀ i j, W 1 1 i.succ j.succ = affineCorner W i j / 4 := fun i j => by
    rw [affineCorner, hr, hc, t0100, t1000, t0000, Complex.conj_ofReal, map_one]
    have s5 : ((√5 / 4 : ℝ) : ℂ) * ((√5 / 4 : ℝ) : ℂ) = 5 / 16 := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      norm_num
    linear_combination (-(16 / 5) * W 1 1 i.succ j.succ) * s5
  have hsum : ∀ i : Fin 3,
      4 * (W 1 1 i.succ i.succ * conj (W (affineLeaf i) 1 i.succ i.succ)) +
        W 1 (affineLeaf i) i.succ i.succ *
          conj (W (affineLeaf i) (affineLeaf i) i.succ i.succ) = 0 := by
    intro i
    have h := hW.sum_U i.succ i.succ 1 (affineLeaf i) (by revert i; decide) (by revert i; decide)
      (by revert i; decide) (by revert i; decide)
    fin_cases i <;>
      simp (disch := decide) [affineSquare, affineLeaf, Fin.sum_univ_five, hW.eq_zero] at h ⊢ <;>
      linear_combination h
  have hleaf : ∀ i, W (affineLeaf i) (affineLeaf i) i.succ i.succ =
      -(conj (affineCorner W i i)) := by
    intro i
    have h := hsum i
    rw [show W (affineLeaf i) 1 i.succ i.succ = 1 by fin_cases i <;> assumption,
      show W 1 (affineLeaf i) i.succ i.succ = 1 by fin_cases i <;> assumption, hM, map_one] at h
    have := congrArg conj h
    simp only [map_add, map_mul, map_ofNat, map_div₀, Complex.conj_conj, map_zero, mul_one,
      one_mul] at this
    linear_combination this
  refine ⟨h00, hM, hleaf, ?_⟩
  simp [affineTree, a1, a2, a3, b1, b2, b3, r1, r2, r3, c1, c2, c3, t1000, t0000, t0100]

/-- **The corner determines the values up to gauge.** -/
theorem affine_gaugeEq_of_corner {W W' : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 5)}
    (hW : affineSquare.IsBiunitary W) (hW' : affineSquare.IsBiunitary W')
    (h : affineCorner W = affineCorner W') : GaugeEq W W' := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W affineTree (by decide +kernel) (by decide +kernel)
  obtain ⟨g', hg'⟩ := exists_act_eq_norm W' affineTree (by decide +kernel) (by decide +kernel)
  obtain ⟨a, b, c, t⟩ := affine_normal_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  obtain ⟨a', b', c', t'⟩ := affine_normal_values (hW'.act g') fun p hp => by rw [hg' p hp]; simp
  have he : act g W = act g' W' := by
    funext x u z y
    by_cases hc : affineSquare.IsCell x u z y
    · rcases affine_cell_cases x u z y hc with hm | heq | ⟨i, j, heq⟩ | ⟨i, heq⟩
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
        have e1 := t p hp
        rw [← t' p hp, hpe] at e1
        exact e1
      all_goals
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      · rw [a, a']
      · rw [b, b', affineCorner_act, affineCorner_act, h]
      · rw [c, c', affineCorner_act, affineCorner_act, h]
    · rw [(hW.act g).eq_zero x u z y hc, (hW'.act g').eq_zero x u z y hc]
  exact GaugeEq.trans ⟨g, he⟩ (GaugeEq.symm ⟨g', rfl⟩)

/-- A relabelling of biunitary values is biunitary. -/
theorem GradedSquare.Symmetry.isBiunitary_comp {X Y Z U : Type} [Fintype X] [Fintype Y]
    [Fintype Z] [Fintype U] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq U]
    {S : GradedSquare X Y Z U} (σ : S.Symmetry) {W : Cells X Y Z U}
    (hW : S.toSquare.IsBiunitary W) : S.toSquare.IsBiunitary (σ.comp W) := by
  refine ⟨fun x u z y hc => hW.eq_zero _ _ _ _ ?_, fun x u z z' h₁ h₂ h₃ h₄ => ?_,
    fun x u y y' h₁ h₂ h₃ h₄ => ?_, fun z y x x' h₁ h₂ h₃ h₄ => ?_,
    fun z y u u' h₁ h₂ h₃ h₄ => ?_⟩
  · rwa [Square.IsCell, σ.left_eq, σ.bottom_eq, σ.top_eq, σ.right_eq]
  · have h := hW.sum_Y _ _ _ _ ((σ.left_eq _ _).trans h₁) ((σ.bottom_eq _ _).trans h₂)
      ((σ.left_eq _ _).trans h₃) ((σ.bottom_eq _ _).trans h₄)
    rw [← Equiv.sum_comp σ.σY] at h
    simpa [Symmetry.comp] using h
  · have h := hW.sum_Z _ _ _ _ ((σ.top_eq _ _).trans h₁) ((σ.right_eq _ _).trans h₂)
      ((σ.top_eq _ _).trans h₃) ((σ.right_eq _ _).trans h₄)
    rw [← Equiv.sum_comp σ.σZ] at h
    simpa [Symmetry.comp] using h
  · have h := hW.sum_U _ _ _ _ ((σ.left_eq _ _).trans h₁) ((σ.top_eq _ _).trans h₂)
      ((σ.left_eq _ _).trans h₃) ((σ.top_eq _ _).trans h₄)
    rw [← Equiv.sum_comp σ.σU] at h
    simpa [Symmetry.comp, σ.wU_eq, σ.wX_eq, σ.wY_eq, σ.wZ_eq] using h
  · have h := hW.sum_X _ _ _ _ ((σ.bottom_eq _ _).trans h₁) ((σ.right_eq _ _).trans h₂)
      ((σ.bottom_eq _ _).trans h₃) ((σ.right_eq _ _).trans h₄)
    rw [← Equiv.sum_comp σ.σX] at h
    simpa [Symmetry.comp, σ.wU_eq, σ.wX_eq, σ.wY_eq, σ.wZ_eq] using h

/-- **Rigidity under the condition on the corner.** -/
theorem affineGraded_rigid_of_turn {W W' : Cells (Fin 5) (Fin 4) (Fin 4) (Fin 5)}
    (hW : affineSquare.IsBiunitary W) (hW' : affineSquare.IsBiunitary W')
    (h : ∀ i, ∃ n : ℤ, 3 * ∑ a, ∑ b,
      affineCorner W i a * affineCorner W b a * affineCorner W b i = 1 + 64 * (n : ℂ))
    (h' : ∀ i, ∃ n : ℤ, 3 * ∑ a, ∑ b,
      affineCorner W' i a * affineCorner W' b a * affineCorner W' b i = 1 + 64 * (n : ℂ)) :
    ∃ σ : affineGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨π, hπ⟩ := IsAffineCorner.exists_perm_eq ⟨isAffineShape_affineCorner hW, h⟩
  obtain ⟨ρ, hρ⟩ := IsAffineCorner.exists_perm_eq ⟨isAffineShape_affineCorner hW', h'⟩
  refine ⟨affineSymm (π * ρ⁻¹),
    affine_gaugeEq_of_corner ((affineSymm (π * ρ⁻¹)).isBiunitary_comp hW) hW'
      (funext fun i => funext fun j => ?_)⟩
  rw [affineCorner_comp]
  have e := hρ (ρ⁻¹ i) (ρ⁻¹ j)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at e
  rw [e, ← hπ]
  rfl

end SmallIndexSubfactors
