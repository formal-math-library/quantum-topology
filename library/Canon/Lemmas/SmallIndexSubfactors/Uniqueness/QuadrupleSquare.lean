import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleCorner
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquarePair
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The pair of graphs `2221` carries two λ-lattices at most

The square of the pair of two quadruple points with arms `2, 2, 2, 1` in which the two leaves at
depth four are dual to each other.  A biunitary family of values has an invariant whose imaginary
part is not zero, and two families with the same sign of it differ by a gauge and a symmetry.

## Main definitions

* `SmallIndexSubfactors.q2221Graded`: the square.
* `SmallIndexSubfactors.q2221Chirality`: the invariant.

## Main results

* `SmallIndexSubfactors.q2221Chirality_im_ne_zero`: the invariant of a biunitary family is not
  real.
* `SmallIndexSubfactors.q2221_gaugeEq_of_sign`.
* `SmallIndexSubfactors.q2221_isomorphic_of_three`: of three λ-lattices with these graphs two are
  isomorphic.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The modulus of `2221`. -/
def q2221Modulus : ℝ := √((5 + √21) / 2)

/-- The modulus is positive, its square is above four and it is a root of `X⁴ - 5 X² + 1`. -/
theorem q2221Modulus_spec : 0 < q2221Modulus ∧ 4 < q2221Modulus ^ 2 ∧
    q2221Modulus ^ 4 - 5 * q2221Modulus ^ 2 + 1 = 0 := by
  have h21 : √21 * √21 = (21 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : (3 : ℝ) < √21 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hd : q2221Modulus ^ 2 = (5 + √21) / 2 := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt_pos.2 (by positivity), by linarith, ?_⟩
  rw [show q2221Modulus ^ 4 = (q2221Modulus ^ 2) ^ 2 by ring, hd]
  linear_combination h21 / 4

/-- The weight `d² - 1` of the central vertex. -/
def q2221Centre : ℝ := q2221Modulus ^ 2 - 1

/-- The weight of the centre is positive. -/
theorem q2221Centre_pos : 0 < q2221Centre := by
  have := q2221Modulus_spec.2.1
  unfold q2221Centre
  linarith

/-- The short branch is lighter than the long ones. -/
theorem q2221_short_ne : q2221Centre / q2221Modulus ≠ q2221Modulus := by
  intro h
  rw [div_eq_iff q2221Modulus_spec.1.ne', q2221Centre] at h
  linarith [sq q2221Modulus]

/-- The edges from the centre and the ends to the odd vertices. -/
def q2221Top : Fin 4 → Fin 4 → Bool := fun x y =>
  (![[0], [0, 1, 2, 3], [1], [2]] x : List (Fin 4)).contains y

/-- The same edges after duality, which exchanges the two ends. -/
def q2221Side : Fin 4 → Fin 4 → Bool := fun x z =>
  (![[0], [0, 1, 2, 3], [2], [1]] x : List (Fin 4)).contains z

/-- The square of `2221`. -/
def q2221Square : Square (Fin 4) (Fin 4) (Fin 4) (Fin 4) where
  top := q2221Top
  left := q2221Side
  right y u := q2221Side u y
  bottom z u := q2221Top u z
  wX := ![1, q2221Centre, 1, 1]
  wY := ![q2221Modulus, q2221Modulus, q2221Modulus, q2221Centre / q2221Modulus]
  wZ := ![q2221Modulus, q2221Modulus, q2221Modulus, q2221Centre / q2221Modulus]
  wU := ![1, q2221Centre, 1, 1]

/-- The square with depths and bases. -/
abbrev q2221Graded : GradedSquare (Fin 4) (Fin 4) (Fin 4) (Fin 4) where
  toSquare := q2221Square
  dX := ![0, 2, 4, 4]
  dY := ![1, 3, 3, 3]
  dZ := ![1, 3, 3, 3]
  dU := ![0, 2, 4, 4]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := show ∀ x y, q2221Top x y = true → _ by decide
  dist_bottom := show ∀ z u, q2221Top u z = true → _ by decide
  dist_left := show ∀ x z, q2221Side x z = true → _ by decide
  dist_right := show ∀ y u, q2221Side u y = true → _ by decide
  wX_pos x := by
    have := q2221Centre_pos
    fin_cases x <;> simp [q2221Square, this]
  wY_pos y := by
    have := q2221Centre_pos
    have := q2221Modulus_spec.1
    fin_cases y <;> simp [q2221Square] <;> positivity
  wZ_pos z := by
    have := q2221Centre_pos
    have := q2221Modulus_spec.1
    fin_cases z <;> simp [q2221Square] <;> positivity
  wU_pos u := by
    have := q2221Centre_pos
    fin_cases u <;> simp [q2221Square, this]

/-- The exchange of the two arms with an end. -/
def q2221Exchange : q2221Graded.Symmetry where
  σX := Equiv.swap 2 3
  σY := Equiv.swap 1 2
  σZ := Equiv.swap 1 2
  σU := Equiv.swap 2 3
  top_eq := show ∀ x y, q2221Top (Equiv.swap 2 3 x) (Equiv.swap 1 2 y) = q2221Top x y by decide
  left_eq := show ∀ x z, q2221Side (Equiv.swap 2 3 x) (Equiv.swap 1 2 z) = q2221Side x z by decide
  right_eq := show ∀ y u, q2221Side (Equiv.swap 2 3 u) (Equiv.swap 1 2 y) = q2221Side u y by decide
  bottom_eq := show ∀ z u, q2221Top (Equiv.swap 2 3 u) (Equiv.swap 1 2 z) = q2221Top u z by decide
  dX_eq := by decide
  dY_eq := by decide
  dZ_eq := by decide
  dU_eq := by decide
  wX_eq x := by fin_cases x <;> simp [q2221Square, Equiv.swap_apply_def]
  wY_eq y := by fin_cases y <;> simp [q2221Square, Equiv.swap_apply_def]
  wZ_eq z := by fin_cases z <;> simp [q2221Square, Equiv.swap_apply_def]
  wU_eq u := by fin_cases u <;> simp [q2221Square, Equiv.swap_apply_def]
  x₀_eq := by decide
  u₀_eq := by decide

/-- Thirteen cells, each with an edge that is on none of the later ones. -/
def q2221Tree : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × Edge (Fin 4) (Fin 4) (Fin 4) (Fin 4)) :=
  [((0, 0, 0, 0), .inl (.inr (0, 0))), ((0, 1, 0, 0), .inl (.inl (0, 0))),
    ((2, 3, 2, 1), .inl (.inr (2, 3))), ((2, 1, 2, 1), .inl (.inl (2, 1))),
    ((3, 2, 1, 2), .inl (.inr (1, 2))), ((3, 1, 1, 2), .inl (.inl (3, 2))),
    ((1, 1, 3, 0), .inl (.inl (1, 0))), ((1, 1, 3, 1), .inl (.inl (1, 1))),
    ((1, 1, 3, 2), .inl (.inl (1, 2))), ((1, 1, 3, 3), .inl (.inr (3, 1))),
    ((1, 1, 0, 3), .inl (.inr (0, 1))), ((1, 1, 1, 3), .inl (.inr (1, 1))),
    ((1, 1, 2, 3), .inl (.inl (1, 3)))]
/-- The diagonal phase in terms of the two others. -/
def q2221Diag (a b : ℂ) : ℂ :=
  -(q2221Centre / q2221Modulus) - q2221Modulus * (a + b)

/-- The normal form of the values, with the two phases `a` and `b`. -/
def q2221Values (a b : ℂ) : List ((Fin 4 × Fin 4 × Fin 4 × Fin 4) × ℂ) :=
  let e := q2221Diag a b
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), -e), ((1, 2, 1, 2), -e),
    ((1, 3, 2, 1), -e), ((2, 1, 2, 1), 1), ((2, 3, 2, 1), 1), ((3, 1, 1, 2), 1),
    ((3, 2, 1, 2), 1), ((1, 1, 0, 0), e / q2221Centre),
    ((1, 1, 0, 1), q2221Modulus * b / q2221Centre),
    ((1, 1, 0, 2), q2221Modulus * a / q2221Centre), ((1, 1, 0, 3), 1 / (√q2221Centre : ℝ)),
    ((1, 1, 1, 0), q2221Modulus * b / q2221Centre),
    ((1, 1, 1, 1), q2221Modulus * a / q2221Centre), ((1, 1, 1, 2), e / q2221Centre),
    ((1, 1, 1, 3), 1 / (√q2221Centre : ℝ)), ((1, 1, 2, 0), q2221Modulus * a / q2221Centre),
    ((1, 1, 2, 1), e / q2221Centre), ((1, 1, 2, 2), q2221Modulus * b / q2221Centre),
    ((1, 1, 2, 3), 1 / (√q2221Centre : ℝ)), ((1, 1, 3, 0), 1 / (√q2221Centre : ℝ)),
    ((1, 1, 3, 1), 1 / (√q2221Centre : ℝ)), ((1, 1, 3, 2), 1 / (√q2221Centre : ℝ)),
    ((1, 1, 3, 3), 1 / q2221Modulus)]

variable {W : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)}

/-- The absolute values in the corner. -/
private theorem q2221_norms (hW : q2221Square.IsBiunitary W) :
    ‖W 1 1 0 0‖ = 1 / q2221Centre ∧ ‖W 1 1 1 2‖ = 1 / q2221Centre ∧
    ‖W 1 1 2 1‖ = 1 / q2221Centre ∧ ‖W 1 1 3 3‖ = 1 / q2221Modulus ∧
    (∀ z y, z < 3 → y < 3 → (z, y) ∉ ([(0, 0), (1, 2), (2, 1)] : List (Fin 4 × Fin 4)) →
      ‖W 1 1 z y‖ = q2221Modulus / q2221Centre) ∧
    (∀ z y, z ≠ y → (z = 3 ∨ y = 3) → ‖W 1 1 z y‖ = 1 / √q2221Centre) := by
  obtain ⟨hd, -, hD⟩ := q2221Modulus_spec
  have hg := q2221Centre_pos
  have hgd : q2221Centre = q2221Modulus ^ 2 - 1 := rfl
  have n1 : ∀ {x u z y}, q2221Square.left x z = true → q2221Square.bottom z u = true →
      (∀ y', q2221Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have hs : √q2221Centre ^ 2 = q2221Centre := Real.sq_sqrt hg.le
  have diag : ∀ z y u x, (z, y, u, x) ∈
      ([(0, 0, 0, 0), (1, 2, 2, 3), (2, 1, 3, 2)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) →
      ‖W 1 1 z y‖ = 1 / q2221Centre := by
    intro z y u x h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals
      refine norm_eq_of_sq_eq (by positivity) ?_
      field_simp
    · have h := hW.sum_norm_sq_U 0 0 1 (by decide) (by decide)
      have a : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
      simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, a] at h
      field_simp at h ⊢
      linarith
    · have h := hW.sum_norm_sq_U 1 2 1 (by decide) (by decide)
      have a : ‖W 1 2 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
      simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, a] at h
      field_simp at h ⊢
      linarith
    · have h := hW.sum_norm_sq_U 2 1 1 (by decide) (by decide)
      have a : ‖W 1 3 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
      simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, a] at h
      field_simp at h ⊢
      linarith
  have single : ∀ z y : Fin 4, (∀ u, q2221Square.IsCell 1 u z y → u = 1) →
      q2221Centre * ‖W 1 1 z y‖ ^ 2 =
        q2221Square.wY y * q2221Square.wZ z / q2221Centre := by
    intro z y hu
    have h := hW.sum_norm_sq_U z y 1 ((show ∀ z, q2221Side 1 z = true by decide) z)
      ((show ∀ y, q2221Top 1 y = true by decide) y)
    rw [Finset.sum_eq_single 1 (fun u _ hne => by
      rw [hW.eq_zero 1 u z y fun hc => hne (hu u hc)]; simp) (by simp)] at h
    simpa [q2221Square] using h
  refine ⟨diag 0 0 0 0 (by simp), diag 1 2 2 3 (by simp), diag 2 1 3 2 (by simp), ?_,
    fun z y hz hy hne => ?_, fun z y hne h3 => ?_⟩
  · refine norm_eq_of_sq_eq (by positivity) ?_
    have h := single 3 3 (by decide)
    simp [q2221Square] at h
    field_simp at h ⊢
    linarith
  · refine norm_eq_of_sq_eq (by positivity) ?_
    have h := single z y
      ((show ∀ z y : Fin 4, z < 3 → y < 3 →
        (z, y) ∉ ([(0, 0), (1, 2), (2, 1)] : List (Fin 4 × Fin 4)) →
        ∀ u, q2221Square.IsCell 1 u z y → u = 1 by decide) z y hz hy hne)
    have hw : q2221Square.wY y = q2221Modulus ∧ q2221Square.wZ z = q2221Modulus := by
      fin_cases z <;> fin_cases y <;> simp at hz hy <;> simp [q2221Square]
    rw [hw.1, hw.2] at h
    field_simp at h ⊢
    linarith
  · refine norm_eq_of_sq_eq (by positivity) ?_
    have h := single z y
      ((show ∀ z y : Fin 4, z ≠ y → (z = 3 ∨ y = 3) →
        ∀ u, q2221Square.IsCell 1 u z y → u = 1 by decide) z y hne h3)
    have hw : q2221Square.wY y * q2221Square.wZ z = q2221Centre := by
      rcases h3 with rfl | rfl
      · fin_cases y <;> simp at hne <;> simp [q2221Square] <;> field_simp
      · fin_cases z <;> simp at hne <;> simp [q2221Square] <;> field_simp
    rw [hw, div_self hg.ne'] at h
    rw [div_pow, one_pow, hs, eq_div_iff hg.ne']
    linarith

/-- The values on `q2221Tree` of a normalised family. -/
private theorem q2221_tree_values (hW : q2221Square.IsBiunitary W) (hn : ∀ p ∈ q2221Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 2 3 2 1 = 1 ∧ W 2 1 2 1 = 1 ∧ W 3 2 1 2 = 1 ∧
      W 3 1 1 2 = 1) ∧ W 1 1 3 0 = 1 / (√q2221Centre : ℝ) ∧ W 1 1 3 1 = 1 / (√q2221Centre : ℝ) ∧
      W 1 1 3 2 = 1 / (√q2221Centre : ℝ) ∧ W 1 1 3 3 = 1 / q2221Modulus ∧
      W 1 1 0 3 = 1 / (√q2221Centre : ℝ) ∧ W 1 1 1 3 = 1 / (√q2221Centre : ℝ) ∧
      W 1 1 2 3 = 1 / (√q2221Centre : ℝ) := by
  obtain ⟨-, -, -, a1133, -, hedge⟩ := q2221_norms hW
  have n1 : ∀ {x u z y}, q2221Square.left x z = true → q2221Square.bottom z u = true →
      (∀ y', q2221Square.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2321 : ‖W 2 3 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2121 : ‖W 2 1 2 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3212 : ‖W 3 2 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3112 : ‖W 3 1 1 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [q2221Tree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hn
  obtain ⟨t0000, t0100, t2321, t2121, t3212, t3112, t1130, t1131, t1132, t1133, t1103, t1113,
    t1123⟩ := hn
  rw [a0000] at t0000
  rw [a0100] at t0100
  rw [a2321] at t2321
  rw [a2121] at t2121
  rw [a3212] at t3212
  rw [a3112] at t3112
  rw [a1133] at t1133
  rw [hedge 3 0 (by decide) (by decide)] at t1130
  rw [hedge 3 1 (by decide) (by decide)] at t1131
  rw [hedge 3 2 (by decide) (by decide)] at t1132
  rw [hedge 0 3 (by decide) (by decide)] at t1103
  rw [hedge 1 3 (by decide) (by decide)] at t1113
  rw [hedge 2 3 (by decide) (by decide)] at t1123
  push_cast at *
  exact ⟨⟨t0000, t0100, t2321, t2121, t3212, t3112⟩, t1130, t1131, t1132, t1133, t1103, t1113,
    t1123⟩

/-- **A normalised family has the values `q2221Values a b`.** -/
theorem q2221_eq_values (hW : q2221Square.IsBiunitary W) (hn : ∀ p ∈ q2221Tree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      (a + b).re = -3 / (2 * q2221Centre) ∧ (a + b).im ^ 2 = 1 / (4 * q2221Modulus ^ 2) ∧
      ∀ p ∈ q2221Values a b, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨⟨t0000, t0100, t2321, t2121, t3212, t3112⟩, t1130, t1131, t1132, t1133, t1103, t1113,
    t1123⟩ := q2221_tree_values hW hn
  obtain ⟨n0, n1, n2, -, nIn, -⟩ := q2221_norms hW
  obtain ⟨hd, hd4, hD⟩ := q2221Modulus_spec
  have hg := q2221Centre_pos
  set d := q2221Modulus
  set g := q2221Centre
  set r := √g
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  have hrr : (r : ℂ) * r = g := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hg.le]
  have inner : ∀ z y, z < 3 → y < 3 →
      (z, y) ∉ ([(0, 0), (1, 2), (2, 1)] : List (Fin 4 × Fin 4)) →
      ∃ p : ℂ, ‖p‖ = 1 ∧ W 1 1 z y = d * p / g := fun z y hz hy hzy =>
    ⟨g * W 1 1 z y / d, by
      simp [nIn z y hz hy hzy, abs_of_pos hg, abs_of_pos hd]
      field_simp, by field_simp⟩
  obtain ⟨a, ha, t1102⟩ := inner 0 2 (by decide) (by decide) (by decide)
  obtain ⟨b, hb, t1101⟩ := inner 0 1 (by decide) (by decide) (by decide)
  obtain ⟨c, hc, t1110⟩ := inner 1 0 (by decide) (by decide) (by decide)
  obtain ⟨h, hh, t1111⟩ := inner 1 1 (by decide) (by decide) (by decide)
  obtain ⟨k, hk, t1120⟩ := inner 2 0 (by decide) (by decide) (by decide)
  obtain ⟨l, hl, t1122⟩ := inner 2 2 (by decide) (by decide) (by decide)
  obtain ⟨e₀, he₀, t1100⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ W 1 1 0 0 = p / g :=
    ⟨g * W 1 1 0 0, by simp [n0, abs_of_pos hg]; field_simp, by field_simp⟩
  obtain ⟨e₁, he₁, t1112⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ W 1 1 1 2 = p / g :=
    ⟨g * W 1 1 1 2, by simp [n1, abs_of_pos hg]; field_simp, by field_simp⟩
  obtain ⟨e₂, he₂, t1121⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ W 1 1 2 1 = p / g :=
    ⟨g * W 1 1 2 1, by simp [n2, abs_of_pos hg]; field_simp, by field_simp⟩
  have r₀ : (d : ℂ) * e₀ + (d : ℂ) ^ 2 * (a + b) + g = 0 := by
    have h := hW.sum_Y 1 1 0 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1100, t1101, t1102, t1103, t1130, t1131, t1132,
      t1133] at h
    field_simp at h
    linear_combination h
  have r₁ : (d : ℂ) * e₁ + (d : ℂ) ^ 2 * (c + h) + g = 0 := by
    have h := hW.sum_Y 1 1 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1110, t1111, t1112, t1113, t1130, t1131, t1132,
      t1133] at h
    field_simp at h
    linear_combination h
  have r₂ : (d : ℂ) * e₂ + (d : ℂ) ^ 2 * (k + l) + g = 0 := by
    have h := hW.sum_Y 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1120, t1121, t1122, t1123, t1130, t1131, t1132,
      t1133] at h
    field_simp at h
    linear_combination h
  have c₀ : (d : ℂ) * e₀ + (d : ℂ) ^ 2 * (c + k) + g = 0 := by
    have h := hW.sum_Z 1 1 0 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1100, t1110, t1120, t1130, t1103, t1113, t1123,
      t1133] at h
    field_simp at h
    linear_combination h
  have c₁ : (d : ℂ) * e₁ + (d : ℂ) ^ 2 * (a + l) + g = 0 := by
    have h := hW.sum_Z 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1102, t1112, t1122, t1132, t1103, t1113, t1123,
      t1133] at h
    field_simp at h
    linear_combination h
  have c₂ : (d : ℂ) * e₂ + (d : ℂ) ^ 2 * (b + h) + g = 0 := by
    have h := hW.sum_Z 1 1 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1101, t1111, t1121, t1131, t1103, t1113, t1123,
      t1133] at h
    field_simp at h
    linear_combination h
  have ho : (d : ℂ) * (e₀ * conj c + a * conj e₁) + (d : ℂ) ^ 2 * (b * conj h) + g = 0 := by
    have h' := hW.sum_Y 1 1 0 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, t1100, t1101, t1102, t1103, t1110, t1111, t1112,
      t1113] at h'
    field_simp at h'
    apply mul_left_cancel₀ hgc
    linear_combination h' - (d : ℂ) * (e₀ * conj c + (d : ℂ) * b * conj h + a * conj e₁) * hrr
  obtain ⟨⟨eh, ek, ec, el, ee₁, ee₂⟩, hre, him⟩ :=
    quadruple_corner hd rfl hd4 hD he₀ he₁ he₂ ha hb hc hh hk hl r₀ c₀ r₁ c₁ r₂ c₂ ho
  subst h k c l e₁ e₂
  have t1000 : W 1 0 0 0 = -e₀ := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, t0000, t0100, t1100] at h
    rw [show q2221Centre = g from rfl] at h
    field_simp at h
    linear_combination h
  have t1321 : W 1 3 2 1 = -e₀ := by
    have h := hW.sum_U 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, t2321, t2121, t1121] at h
    rw [show q2221Centre = g from rfl] at h
    field_simp at h
    linear_combination h
  have t1212 : W 1 2 1 2 = -e₀ := by
    have h := hW.sum_U 1 2 1 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [q2221Square, Fin.sum_univ_four, hW.eq_zero, t3212, t3112, t1112] at h
    rw [show q2221Centre = g from rfl] at h
    field_simp at h
    linear_combination h
  have he : q2221Diag a b = e₀ := by
    change -((g : ℂ) / d) - d * (a + b) = e₀
    field_simp
    linear_combination -r₀
  refine ⟨a, b, ha, hb, hre, him, ?_⟩
  simp [q2221Values, he, d, g, r, t0000, t0100, t2321, t2121, t3212, t3112, t1130, t1131,
    t1132, t1133,
    t1103, t1113, t1123, t1100, t1101, t1102, t1110, t1111, t1112, t1120, t1121, t1122, t1000,
    t1212, t1321]

/-- The invariant: the two cross ratios of the corner in the first row, added. -/
def q2221Chirality (W : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)) : ℂ :=
  W 1 1 0 2 * W 1 1 3 3 * conj (W 1 1 0 3) * conj (W 1 1 3 2) +
    W 1 1 0 1 * W 1 1 3 3 * conj (W 1 1 0 3) * conj (W 1 1 3 1)

/-- No gauge changes the invariant. -/
private theorem q2221Chirality_act (g : Edge (Fin 4) (Fin 4) (Fin 4) (Fin 4) → Circle) :
    q2221Chirality (act g W) = q2221Chirality W := by
  have h1 : ∀ e, (g e : ℂ) * conj (g e : ℂ) = 1 := fun e => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have key : ∀ y, act g W 1 1 0 y * act g W 1 1 3 3 * conj (act g W 1 1 0 3) *
      conj (act g W 1 1 3 y) = W 1 1 0 y * W 1 1 3 3 * conj (W 1 1 0 3) * conj (W 1 1 3 y) := by
    intro y
    calc act g W 1 1 0 y * act g W 1 1 3 3 * conj (act g W 1 1 0 3) * conj (act g W 1 1 3 y)
        = (g (.inl (.inl (1, y))) : ℂ) * conj (g (.inl (.inl (1, y))) : ℂ) *
          (((g (.inr (.inr (y, 1))) : ℂ) * conj (g (.inr (.inr (y, 1))) : ℂ)) *
          (((g (.inl (.inl (1, 3))) : ℂ) * conj (g (.inl (.inl (1, 3))) : ℂ)) *
          (((g (.inr (.inr (3, 1))) : ℂ) * conj (g (.inr (.inr (3, 1))) : ℂ)) *
          (((g (.inl (.inr (0, 1))) : ℂ) * conj (g (.inl (.inr (0, 1))) : ℂ)) *
          (((g (.inr (.inl (1, 0))) : ℂ) * conj (g (.inr (.inl (1, 0))) : ℂ)) *
          (((g (.inl (.inr (3, 1))) : ℂ) * conj (g (.inl (.inr (3, 1))) : ℂ)) *
          (((g (.inr (.inl (1, 3))) : ℂ) * conj (g (.inr (.inl (1, 3))) : ℂ)) *
          (W 1 1 0 y * W 1 1 3 3 * conj (W 1 1 0 3) * conj (W 1 1 3 y))))))))) := by
          simp only [act, phase, Circle.coe_mul, map_mul]
          ring
      _ = _ := by simp only [h1, one_mul]
  simp only [q2221Chirality, key]

/-- A gauge makes a family normal; the invariant is a positive multiple of the sum of the
phases. -/
private theorem q2221_exists_normal (hW : q2221Square.IsBiunitary W) :
    ∃ g a b, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ (a + b).re = -3 / (2 * q2221Centre) ∧
      (a + b).im ^ 2 = 1 / (4 * q2221Modulus ^ 2) ∧
      (∀ p ∈ q2221Values a b, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ∃ k : ℝ, 0 < k ∧ (q2221Chirality W).im = k * (a + b).im := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W q2221Tree (by decide +kernel) (by decide +kernel)
  obtain ⟨a, b, ha, hb, hre, him, hv⟩ :=
    q2221_eq_values (hW.act g) fun p hp => by rw [hg p hp]; simp
  refine ⟨g, a, b, ha, hb, hre, him, hv, ?_⟩
  have := q2221Centre_pos
  have := q2221Modulus_spec.1
  simp only [q2221Values, List.forall_mem_cons] at hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e01, e02, e03, -, -, -, -, -, -, -, -, -, e31, e32, e33,
    -⟩ := hv
  rw [← q2221Chirality_act g, q2221Chirality, e01, e02, e03, e31, e32, e33]
  set k := q2221Modulus / q2221Centre * (1 / q2221Modulus) * (1 / √q2221Centre) ^ 2
  have hk : 0 < k := by positivity
  have he : (q2221Modulus : ℂ) * a / q2221Centre * (1 / q2221Modulus) *
      conj (1 / (√q2221Centre : ℂ)) * conj (1 / (√q2221Centre : ℂ)) +
      (q2221Modulus : ℂ) * b / q2221Centre * (1 / q2221Modulus) *
      conj (1 / (√q2221Centre : ℂ)) * conj (1 / (√q2221Centre : ℂ)) = (k : ℂ) * (a + b) := by
    simp only [k, map_div₀, map_one, Complex.conj_ofReal]
    push_cast
    ring
  exact ⟨k, hk, by rw [he, Complex.im_ofReal_mul]⟩

/-- **The invariant is not real.** -/
theorem q2221Chirality_im_ne_zero (hW : q2221Square.IsBiunitary W) :
    (q2221Chirality W).im ≠ 0 := by
  obtain ⟨g, a, b, -, -, -, him, -, k, hk, hkim⟩ := q2221_exists_normal hW
  have hd := q2221Modulus_spec.1
  refine hkim ▸ mul_ne_zero hk.ne' fun h0 => ?_
  rw [h0] at him
  have : 0 < 1 / (4 * q2221Modulus ^ 2) := by positivity
  simp at him
  linarith

/-- **Two biunitary families with the same chirality differ by a gauge and a symmetry.** -/
theorem q2221_gaugeEq_of_sign {W W' : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)}
    (hW : q2221Square.IsBiunitary W) (hW' : q2221Square.IsBiunitary W')
    (h : 0 < (q2221Chirality W).im ↔ 0 < (q2221Chirality W').im) :
    ∃ σ : q2221Graded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨g, a, b, ha, hb, hre, him, hv, k, hk, hkim⟩ := q2221_exists_normal hW
  obtain ⟨g', a', b', ha', hb', hre', him', hv', k', hk', hkim'⟩ := q2221_exists_normal hW'
  have hs : 0 < (q2221Chirality W).im ↔ 0 < (a + b).im := by
    rw [hkim, mul_pos_iff_of_pos_left hk]
  have hs' : 0 < (q2221Chirality W').im ↔ 0 < (a' + b').im := by
    rw [hkim', mul_pos_iff_of_pos_left hk']
  have hd := q2221Modulus_spec.1
  have him0 : (a + b).im = (a' + b').im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (him.trans him'.symm) with h' | h'
    · exact h'
    · have hne : (a' + b').im ≠ 0 := fun h0 => by
        rw [h0] at him'
        have : 0 < 1 / (4 * q2221Modulus ^ 2) := by positivity
        simp at him'
        linarith
      rcases hne.lt_or_gt with h0 | h0
      · have := hs'.1 (h.1 (hs.2 (by linarith)))
        linarith
      · have := hs.1 (h.2 (hs'.2 h0))
        linarith
  have hsum : a + b = a' + b' := Complex.ext (hre.trans hre'.symm) him0
  have hne : a + b ≠ 0 := fun h0 => by
    rw [h0] at hre
    have := q2221Centre_pos
    have : 0 < 3 / (2 * q2221Centre) := by positivity
    rw [Complex.zero_re, neg_div] at hre
    linarith
  have hl : ∀ x y, (q2221Values x y).map Prod.fst = (q2221Values 0 0).map Prod.fst := fun _ _ => rfl
  have hcover : ∀ x u z y, q2221Square.IsCell x u z y →
      (x, u, z, y) ∈ (q2221Values a' b').map Prod.fst := by
    rw [hl]
    decide +kernel
  rcases eq_or_eq_swap_of_add_eq ha hb ha' hb' hsum hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine q2221Graded.exists_symmetry_gaugeEq (GaugeEq.trans ⟨g, ?_⟩ (GaugeEq.symm ⟨g', rfl⟩))
    exact (hW.act g).ext_mem (hW'.act g') _ hcover
      (List.forall_mem_map.2 fun p hp => (hv p hp).trans (hv' p hp).symm)
  · refine ⟨q2221Exchange, GaugeEq.trans ?_ (GaugeEq.symm ⟨g', rfl⟩)⟩
    refine GaugeEq.trans (q2221Exchange.gaugeEq_comp ⟨g, rfl⟩) ?_
    have heq : q2221Exchange.comp (act g W) = act g' W' := by
      refine q2221Exchange.comp_eq_of_mem (hW.act g) (hW'.act g') _ hcover
        (List.forall_mem_map.2 fun p hp => ?_)
      rw [hv' p hp]
      have hd : q2221Diag a b = q2221Diag b a := by
        unfold q2221Diag
        ring
      simp only [q2221Values, List.forall_mem_cons] at hv
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18,
        v19, v20, v21, v22, v23, v24, -⟩ := hv
      revert p
      simp [q2221Values, GradedSquare.Symmetry.comp, q2221Exchange, Equiv.swap_apply_def, hd, v0,
        v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
        v21, v22, v23, v24]
    rw [heq]
    exact GaugeEq.refl _

/-- Of three biunitary families two differ by a gauge and a symmetry. -/
theorem q2221_gaugeEq_of_three {W₁ W₂ W₃ : Cells (Fin 4) (Fin 4) (Fin 4) (Fin 4)}
    (h₁ : q2221Square.IsBiunitary W₁) (h₂ : q2221Square.IsBiunitary W₂)
    (h₃ : q2221Square.IsBiunitary W₃) :
    (∃ σ : q2221Graded.Symmetry, GaugeEq (σ.comp W₁) W₂) ∨
      (∃ σ : q2221Graded.Symmetry, GaugeEq (σ.comp W₁) W₃) ∨
        ∃ σ : q2221Graded.Symmetry, GaugeEq (σ.comp W₂) W₃ := by
  by_cases hp₁ : 0 < (q2221Chirality W₁).im <;> by_cases hp₂ : 0 < (q2221Chirality W₂).im <;>
    by_cases hp₃ : 0 < (q2221Chirality W₃).im
  all_goals first
    | exact .inl (q2221_gaugeEq_of_sign h₁ h₂ (iff_of_true ‹_› ‹_›))
    | exact .inl (q2221_gaugeEq_of_sign h₁ h₂ (iff_of_false ‹_› ‹_›))
    | exact .inr (.inl (q2221_gaugeEq_of_sign h₁ h₃ (iff_of_true ‹_› ‹_›)))
    | exact .inr (.inl (q2221_gaugeEq_of_sign h₁ h₃ (iff_of_false ‹_› ‹_›)))
    | exact .inr (.inr (q2221_gaugeEq_of_sign h₂ h₃ (iff_of_true ‹_› ‹_›)))
    | exact .inr (.inr (q2221_gaugeEq_of_sign h₂ h₃ (iff_of_false ‹_› ‹_›)))

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
  {L₁ : LambdaLattice 𝔄} {L₂ : LambdaLattice 𝔅} {L₃ : LambdaLattice ℭ}

/-- **Of three λ-lattices of one modulus with the graphs `2221` two are isomorphic.** -/
theorem q2221_isomorphic_of_three (hd₂ : L₁.modulus = L₂.modulus) (hd₃ : L₁.modulus = L₃.modulus)
    {f₁ : q2221Graded.topShape.V ≃ L₁.PrincipalVertex}
    {g₁ : q2221Graded.bottomShape.V ≃ L₁.dual.PrincipalVertex}
    {f₂ : q2221Graded.topShape.V ≃ L₂.PrincipalVertex}
    {g₂ : q2221Graded.bottomShape.V ≃ L₂.dual.PrincipalVertex}
    {f₃ : q2221Graded.topShape.V ≃ L₃.PrincipalVertex}
    {g₃ : q2221Graded.bottomShape.V ≃ L₃.dual.PrincipalVertex}
    (h₁ : IsShapeMatching L₁ q2221Graded.topShape q2221Graded.bottomShape q2221Graded.sideShape
      f₁ g₁)
    (h₂ : IsShapeMatching L₂ q2221Graded.topShape q2221Graded.bottomShape q2221Graded.sideShape
      f₂ g₂)
    (h₃ : IsShapeMatching L₃ q2221Graded.topShape q2221Graded.bottomShape q2221Graded.sideShape
      f₃ g₃) :
    L₁.Isomorphic L₂ ∨ L₁.Isomorphic L₃ ∨ L₂.Isomorphic L₃ := by
  obtain ⟨_, _, -, -, ⟨V₁⟩⟩ := h₁.exists_frames
  obtain ⟨_, _, -, -, ⟨V₂⟩⟩ := h₂.exists_frames
  obtain ⟨_, _, -, -, ⟨V₃⟩⟩ := h₃.exists_frames
  have hone : ∀ y y', q2221Graded.right y q2221Graded.u₀ → q2221Graded.right y' q2221Graded.u₀ →
      y = y' := show ∀ y y', q2221Side 0 y = true → q2221Side 0 y' = true → y = y' by decide
  rcases q2221_gaugeEq_of_three (q2221Graded.isBiunitary_values V₁)
      (q2221Graded.isBiunitary_values V₂) (q2221Graded.isBiunitary_values V₃) with
    ⟨σ, hσ⟩ | ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · exact .inl (q2221Graded.isomorphic_of_gaugeEq hd₂ hone V₁ V₂ σ hσ)
  · exact .inr (.inl (q2221Graded.isomorphic_of_gaugeEq hd₃ hone V₁ V₃ σ hσ))
  · exact .inr (.inr (q2221Graded.isomorphic_of_gaugeEq (hd₂.symm.trans hd₃) hone V₂ V₃ σ hσ))

end SmallIndexSubfactors
