import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.HubClicks
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineSquare
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ShapeMatching
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The graphs of the tensor product of `A₃` and `A₄` determine the lattice

All four graphs have even vertices `1, g, τ, g τ` of weights `1, 1, φ, φ` and two odd ones, the
first joined to all four and the second to the last two; duality fixes every vertex. After a gauge
the biunitary values form a family with two phases `p`, `q`, the cells between `g` and the two
heavy vertices. In a standard lattice the clicks of the branches have orthogonal supports, which
forces `p = ± 1` and `q = ± 1`, and the exchanges of the two heavy vertices of either row carry
all four choices to one another. So the lattice is unique.

## Main definitions

* `FarTopology.Subfactor.tensorGraded`: the square.

## Main results

* `FarTopology.Subfactor.tensor_gaugeEq`: two biunitary families satisfying the click equation
  differ by a gauge and a symmetry.
* `FarTopology.Subfactor.tensorGraded_isomorphic`: the uniqueness.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

/-- The edges of the graph. -/
def tensorTop : Fin 4 → Fin 2 → Bool := fun x y =>
  (![[0], [0], [0, 1], [0, 1]] x : List (Fin 2)).contains y

/-- The square with depths and bases. -/
abbrev tensorGraded : GradedSquare (Fin 4) (Fin 2) (Fin 2) (Fin 4) where
  top := tensorTop
  left := tensorTop
  right y u := tensorTop u y
  bottom z u := tensorTop u z
  wX := ![1, 1, 1 + twoDTwoInv, 1 + twoDTwoInv]
  wY := ![q4442Modulus, q4442Modulus * twoDTwoInv]
  wZ := ![q4442Modulus, q4442Modulus * twoDTwoInv]
  wU := ![1, 1, 1 + twoDTwoInv, 1 + twoDTwoInv]
  dX := ![0, 2, 2, 2]
  dY := ![1, 3]
  dZ := ![1, 3]
  dU := ![0, 2, 2, 2]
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
  wX_pos x := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd hi
    fin_cases y <;> simp <;> linarith
  wZ_pos z := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    obtain ⟨-, hd, -⟩ := q4442_relations
    have := mul_pos hd hi
    fin_cases z <;> simp <;> linarith
  wU_pos u := by
    obtain ⟨hi, -⟩ := twoDTwo_relations
    fin_cases u <;> simp <;> linarith

/-- The hubs of the square. -/
def tensorHub : Hub tensorGraded where
  y₀ := 0
  z₀ := 0
  wZ_z₀ := rfl
  top_y₀ := by decide
  left_z₀ := by decide
  bottom_z₀ := by decide

/-- The exchange of the two heavy vertices of the row `0`, of the row `1` or of both. -/
def tensorSymm (s t : Bool) : tensorGraded.Symmetry where
  σX := bif s then Equiv.swap 2 3 else Equiv.refl _
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := bif t then Equiv.swap 2 3 else Equiv.refl _
  top_eq := by cases s <;> decide
  left_eq := by cases s <;> decide
  right_eq := by cases t <;> decide
  bottom_eq := by cases t <;> decide
  dX_eq := by cases s <;> decide
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq := by cases t <;> decide
  wX_eq x := by cases s <;> fin_cases x <;> simp [Equiv.swap_apply_def]
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq u := by cases t <;> fin_cases u <;> simp [Equiv.swap_apply_def]
  x₀_eq := by cases s <;> decide
  u₀_eq := by cases t <;> decide

/-- The phase of `g` against the first heavy vertex of the row `1`, free of the gauge. -/
def tensorPhaseU (W : Cells (Fin 4) (Fin 2) (Fin 2) (Fin 4)) : ℂ :=
  W 1 2 0 0 * W 0 0 0 0 * conj (W 1 0 0 0) * conj (W 0 2 0 0)

/-- The phase of `g` against the first heavy vertex of the row `0`, free of the gauge. -/
def tensorPhaseX (W : Cells (Fin 4) (Fin 2) (Fin 2) (Fin 4)) : ℂ :=
  W 2 1 0 0 * W 0 0 0 0 * conj (W 0 1 0 0) * conj (W 2 0 0 0)

variable {W W' : Cells (Fin 4) (Fin 2) (Fin 2) (Fin 4)}

/-- The two phases are free of the gauge. -/
theorem tensorPhase_eq_of_gaugeEq (h : GaugeEq W W') :
    tensorPhaseU W' = tensorPhaseU W ∧ tensorPhaseX W' = tensorPhaseX W := by
  obtain ⟨g, rfl⟩ := h
  constructor <;>
    simp only [tensorPhaseU, tensorPhaseX, act, phase, Circle.coe_mul, map_mul,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv] <;>
    field_simp

/-- Thirteen cells, each with an edge that is on none of the later ones. -/
def tensorTree : List ((Fin 4 × Fin 4 × Fin 2 × Fin 2) × Edge (Fin 4) (Fin 2) (Fin 2) (Fin 4)) :=
  [((0, 1, 0, 0), .inr (.inr (0, 1))), ((1, 0, 0, 0), .inl (.inl (1, 0))),
    ((2, 2, 1, 0), .inl (.inr (1, 2))), ((0, 2, 0, 0), .inr (.inr (0, 2))),
    ((2, 2, 0, 1), .inr (.inr (1, 2))), ((3, 3, 1, 0), .inr (.inl (3, 1))),
    ((3, 0, 0, 0), .inl (.inl (3, 0))), ((3, 3, 0, 1), .inl (.inl (3, 1))),
    ((2, 3, 0, 1), .inl (.inl (2, 1))), ((0, 3, 0, 0), .inl (.inr (0, 3))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))), ((2, 0, 0, 0), .inr (.inl (2, 0))),
    ((2, 3, 1, 0), .inl (.inl (2, 0)))]

/-- The normal form of the values. -/
def tensorValues : List ((Fin 4 × Fin 4 × Fin 2 × Fin 2) × ℂ) :=
  let i : ℂ := twoDTwoInv
  let r : ℂ := twoDTwoRoot
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((0, 2, 0, 0), 1), ((0, 3, 0, 0), 1),
    ((1, 0, 0, 0), 1), ((1, 1, 0, 0), -1), ((1, 2, 0, 0), 1), ((1, 3, 0, 0), -1),
    ((2, 0, 0, 0), 1), ((2, 1, 0, 0), 1), ((3, 0, 0, 0), 1), ((3, 1, 0, 0), -1)] ++
  [((2, 2, 0, 0), -i), ((2, 2, 0, 1), r), ((2, 2, 1, 0), r), ((2, 2, 1, 1), i),
    ((2, 3, 0, 0), -i), ((2, 3, 0, 1), r), ((2, 3, 1, 0), r), ((2, 3, 1, 1), i),
    ((3, 2, 0, 0), -i), ((3, 2, 0, 1), -r), ((3, 2, 1, 0), -r), ((3, 2, 1, 1), i),
    ((3, 3, 0, 0), i), ((3, 3, 0, 1), r), ((3, 3, 1, 0), r), ((3, 3, 1, 1), -i)]

/-- The numbers of the square as complex numbers. -/
private theorem relations :
    0 < twoDTwoInv ∧ 0 < q4442Modulus ∧ (twoDTwoInv : ℂ) ^ 2 + twoDTwoInv = 1 ∧
    (q4442Modulus : ℂ) ^ 2 = 2 * (1 + (twoDTwoInv : ℂ)) ^ 2 ∧ (twoDTwoInv : ℂ) ≠ 0 ∧
    (1 + (twoDTwoInv : ℂ)) ≠ 0 ∧ (q4442Modulus : ℂ) ≠ 0 := by
  obtain ⟨hi, hi2, -, hd2, -⟩ := twoDTwo_relations
  obtain ⟨-, hd, -⟩ := q4442_relations
  refine ⟨hi, hd, by exact_mod_cast hi2, by exact_mod_cast hd2,
    Complex.ofReal_ne_zero.2 hi.ne', ?_, Complex.ofReal_ne_zero.2 hd.ne'⟩
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  linarith

/-- Between the heavy vertices of the two rows all four edges are present. -/
private theorem heavy_edges : ∀ a : Fin 4, a = 2 ∨ a = 3 → ∀ b : Fin 2, tensorTop a b = true := by
  decide

/-- The cells off the two hubs in the four blocks do not vanish. -/
private theorem off_ne_zero (hW : tensorGraded.toSquare.IsBiunitary W) {u : Fin 4}
    (hu : u = 2 ∨ u = 3) :
    W 2 u 0 1 ≠ 0 ∧ W 3 u 0 1 ≠ 0 ∧ W 2 u 1 0 ≠ 0 ∧ W 3 u 1 0 ≠ 0 := by
  obtain ⟨hi, hi2, -, hd2, -⟩ := twoDTwo_relations
  have key : ∀ z y, (z, y) ∈ ([(0, 1), (1, 0)] : List (Fin 2 × Fin 2)) → ∀ x, x = 2 ∨ x = 3 →
      W x u z y ≠ 0 := by
    intro z y hzy
    have hsum : (1 + twoDTwoInv) * (‖W 2 u z y‖ ^ 2 + ‖W 3 u z y‖ ^ 2) = 2 := by
      have h := hW.sum_norm_sq_X z y u (heavy_edges u hu z) (heavy_edges u hu y)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hzy
      rcases hu with rfl | rfl <;> rcases hzy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h <;>
        field_simp at h <;>
        refine mul_left_cancel₀ (show (1 + twoDTwoInv) ≠ 0 by linarith) ?_ <;>
        grind
    have hle : ∀ x, x = 2 ∨ x = 3 → ‖W x u z y‖ ^ 2 ≤ 1 := by
      intro x hx
      rw [← hW.sum_norm_sq_Y x u z (heavy_edges x hx z) (heavy_edges u hu z)]
      exact Finset.single_le_sum (f := fun y => ‖W x u z y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ y)
    intro x hx h0
    have h2 := hle 2 (.inl rfl)
    have h3 := hle 3 (.inr rfl)
    rcases hx with rfl | rfl <;> rw [h0, norm_zero] at hsum <;> nlinarith
  exact ⟨key 0 1 (by simp) 2 (.inl rfl), key 0 1 (by simp) 3 (.inr rfl),
    key 1 0 (by simp) 2 (.inl rfl), key 1 0 (by simp) 3 (.inr rfl)⟩

/-- The cells at the base and at `g` are one. -/
private def IsBorderNormal (W : Cells (Fin 4) (Fin 2) (Fin 2) (Fin 4)) : Prop :=
  W 0 0 0 0 = 1 ∧ W 0 1 0 0 = 1 ∧ W 0 2 0 0 = 1 ∧ W 0 3 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧
    W 2 0 0 0 = 1 ∧ W 3 0 0 0 = 1

/-- The cells through the vertex of weight one and the hub cells of the blocks in the two
phases. -/
private theorem border_values (hW : tensorGraded.toSquare.IsBiunitary W) (hn : IsBorderNormal W) :
    (W 1 1 0 0 = -1 ∧ W 1 3 0 0 = -W 1 2 0 0 ∧ W 3 1 0 0 = -W 2 1 0 0 ∧
      W 1 2 0 0 * conj (W 1 2 0 0) = 1 ∧ W 2 1 0 0 * conj (W 2 1 0 0) = 1) ∧
    (W 2 2 0 0 + W 2 3 0 0 = -(twoDTwoInv * (1 + W 2 1 0 0)) ∧
      W 2 2 0 0 - W 2 3 0 0 = -(twoDTwoInv * W 1 2 0 0 * (1 - W 2 1 0 0))) ∧
    W 3 2 0 0 + W 3 3 0 0 = -(twoDTwoInv * (1 - W 2 1 0 0)) ∧
      W 3 2 0 0 - W 3 3 0 0 = -(twoDTwoInv * W 1 2 0 0 * (1 + W 2 1 0 0)) := by
  obtain ⟨hi, hd, hi2, hd2, hi0, h10, hd0⟩ := relations
  obtain ⟨n00, n01, n02, n03, n10, n20, n30⟩ := hn
  have unit : ∀ x u, tensorGraded.IsCell x u 0 0 → (∀ y, tensorGraded.IsCell x u 0 y → y = 0) →
      W x u 0 0 * conj (W x u 0 0) = 1 := fun x u hc h => by
    simp only [Square.IsCell, Bool.and_eq_true] at hc
    rw [Complex.mul_conj', hW.norm_eq_one hc.1.1.1 hc.1.1.2 h]
    simp
  have a11 := unit 1 1 (by decide) (by decide)
  have a12 := unit 1 2 (by decide) (by decide)
  have a13 := unit 1 3 (by decide) (by decide)
  have a21 := unit 2 1 (by decide) (by decide)
  have a31 := unit 3 1 (by decide) (by decide)
  -- the two heavy vertices of the row `1` off the hubs
  have h01 : W 2 2 0 1 * conj (W 2 3 0 1) + W 3 2 0 1 * conj (W 3 3 0 1) = 0 := by
    have h := hW.sum_X 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h
    exact mul_left_cancel₀ h10 (by linear_combination h)
  have h10' : W 2 2 1 0 * conj (W 2 3 1 0) + W 3 2 1 0 * conj (W 3 3 1 0) = 0 := by
    have h := hW.sum_X 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h
    exact mul_left_cancel₀ h10 (by linear_combination h)
  have h11 : W 2 2 1 1 * conj (W 2 3 1 1) + W 3 2 1 1 * conj (W 3 3 1 1) = 0 := by
    have h := hW.sum_X 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero] at h
    exact mul_left_cancel₀ h10 (by linear_combination h)
  have blk : ∀ x u, (x = 2 ∨ x = 3) → (u = 2 ∨ u = 3) →
      W x u 0 0 * conj (W x u 1 0) + W x u 0 1 * conj (W x u 1 1) = 0 := by
    intro x u hx hu
    have h := hW.sum_Y x u 0 1 (heavy_edges x hx 0) (heavy_edges u hu 0) (heavy_edges x hx 1)
      (heavy_edges u hu 1)
    simpa [Fin.sum_univ_two] using h
  have h00 : W 2 2 0 0 * conj (W 2 3 0 0) + W 3 2 0 0 * conj (W 3 3 0 0) = 0 := by
    obtain ⟨u2, v2, u2', v2'⟩ := off_ne_zero hW (u := 2) (.inl rfl)
    obtain ⟨u3, v3, u3', v3'⟩ := off_ne_zero hW (u := 3) (.inr rfl)
    have b22 := blk 2 2 (.inl rfl) (.inl rfl)
    have b23 := congrArg conj (blk 2 3 (.inl rfl) (.inr rfl))
    have b32 := blk 3 2 (.inr rfl) (.inl rfl)
    have b33 := congrArg conj (blk 3 3 (.inr rfl) (.inr rfl))
    simp only [map_add, map_mul, map_zero, Complex.conj_conj] at b23 b33
    have hc := congrArg conj h11
    have hc' := congrArg conj h10'
    simp only [map_add, map_mul, map_zero, Complex.conj_conj] at hc hc'
    refine mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 u2') u3') ?_
    linear_combination (W 2 3 1 0 * conj (W 2 3 0 0)) * b22 -
      (W 2 2 0 1 * conj (W 2 2 1 1)) * b23 + (W 3 2 0 1 * conj (W 3 2 1 1)) * b33 -
      (W 3 3 1 0 * conj (W 3 3 0 0)) * b32 + (W 2 2 0 1 * conj (W 2 3 0 1)) * hc +
      (W 3 2 0 0 * conj (W 3 3 0 0)) * hc' - (conj (W 3 2 1 1) * W 3 3 1 1) * h01
  have p13 : W 1 3 0 0 = -W 1 2 0 0 := by
    have h := hW.sum_X 0 0 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, n02, n03] at h
    linear_combination W 1 3 0 0 * (h - (1 + (twoDTwoInv : ℂ)) * h00) - W 1 2 0 0 * a13
  have v11 : W 1 1 0 0 = -1 := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, n00, n01, n02, n03, n10, p13] at h
    linear_combination h
  have p31 : W 3 1 0 0 = -W 2 1 0 0 := by
    have h := hW.sum_X 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, n00, n01, n10, n20, n30, v11] at h
    exact mul_left_cancel₀ h10 (by linear_combination h)
  have row : ∀ x, x = 2 ∨ x = 3 →
      W x 2 0 0 + W x 3 0 0 = -(twoDTwoInv * (1 + W x 1 0 0)) ∧
        W x 2 0 0 - W x 3 0 0 = -(twoDTwoInv * W 1 2 0 0 * (1 - W x 1 0 0)) := by
    intro x hx
    have hx0 : W x 0 0 0 = 1 := by rcases hx with rfl | rfl <;> assumption
    have hne : x ≠ 0 ∧ x ≠ 1 := by rcases hx with rfl | rfl <;> decide
    constructor
    · have h := hW.sum_U 0 0 x 0 (heavy_edges x hx 0) (heavy_edges x hx 0) (by decide) (by decide)
      simp [Fin.sum_univ_four, n00, n01, n02, n03, hx0, hne.1] at h
      refine mul_left_cancel₀ h10 ?_
      linear_combination h + (1 + W x 1 0 0) * hi2
    · have h := hW.sum_U 0 0 x 1 (heavy_edges x hx 0) (heavy_edges x hx 0) (by decide) (by decide)
      simp [Fin.sum_univ_four, n10, v11, p13, hx0, hne.2] at h
      refine mul_left_cancel₀ h10 ?_
      linear_combination W 1 2 0 0 * h + W 1 2 0 0 * (1 - W x 1 0 0) * hi2 -
        (1 + (twoDTwoInv : ℂ)) * (W x 2 0 0 - W x 3 0 0) * a12
  obtain ⟨r2, r2'⟩ := row 2 (.inl rfl)
  obtain ⟨r3, r3'⟩ := row 3 (.inr rfl)
  rw [p31] at r3 r3'
  exact ⟨⟨v11, p13, p31, a12, a21⟩, ⟨r2, r2'⟩, by linear_combination r3,
    by linear_combination r3'⟩

/-- **The click equation leaves the two phases `± 1`.** -/
private theorem phases_sq (hW : tensorGraded.toSquare.IsBiunitary W) (hn : IsBorderNormal W)
    (ht : ∀ a b, a ≠ b → ∀ x x', tensorHub.turn W a b x x' = 0) :
    W 1 2 0 0 ^ 2 = 1 ∧ W 2 1 0 0 ^ 2 = 1 := by
  obtain ⟨hi, hd, hi2, hd2, hi0, h10, hd0⟩ := relations
  obtain ⟨⟨v11, p13, p31, pp, qq⟩, ⟨r2, r2'⟩, r3, r3'⟩ := border_values hW hn
  obtain ⟨n00, n01, n02, n03, n10, n20, n30⟩ := hn
  have z : ∀ u, W 0 u 0 1 = 0 ∧ W 1 u 0 1 = 0 := fun u =>
    ⟨hW.eq_zero _ _ _ _ (by revert u; decide), hW.eq_zero _ _ _ _ (by revert u; decide)⟩
  set p := W 1 2 0 0 with hp
  set q := W 2 1 0 0 with hq
  set i : ℂ := (twoDTwoInv : ℂ) with hidef
  have hT : 1 + (1 + i) * p ^ 2 ≠ 0 := fun h => by
    have h' := congrArg norm (show (1 + i) * p ^ 2 = -1 by linear_combination h)
    rw [norm_mul, norm_pow, norm_eq_one_of_mul_conj pp, one_pow, mul_one, norm_neg, norm_one,
      hidef, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h'
    linarith
  have key : ∀ b, b = 2 ∨ b = 3 →
      (1 + W 1 1 0 0 * W b 1 0 0 + (1 + i) * p * (W b 2 0 0 - W b 3 0 0)) = 0 := by
    intro b hb
    have h := ht 1 b (by rcases hb with rfl | rfl <;> decide) 1 0
    rcases hb with rfl | rfl <;>
    · simp [Hub.turn, Hub.overlap, tensorHub, Fin.sum_univ_four, Fin.sum_univ_two, (z _).1,
        (z _).2, n00, n01, n02, n03, n10, n20, n30, v11, p13, p31, ← hp, ← hq, ← hidef] at h ⊢
      field_simp at h
      refine (map_eq_zero conj).1 (mul_left_cancel₀ (mul_ne_zero h10 hT) ?_)
      simp only [map_add, map_sub, map_mul, map_one, map_neg, hidef, Complex.conj_ofReal,
        mul_zero]
      linear_combination h / 2
  have hp2 : p ^ 2 = 1 := by
    have k2 := key 2 (.inl rfl)
    have k3 := key 3 (.inr rfl)
    rw [v11, r2'] at k2
    rw [v11, p31, r3'] at k3
    linear_combination -(k2 + k3) / 2 - p ^ 2 * hi2
  refine ⟨hp2, ?_⟩
  have hval : W 2 2 0 0 * conj (W 2 2 0 0) = i ^ 2 ∧ W 2 3 0 0 * conj (W 2 3 0 0) = i ^ 2 := by
    have e2 : W 2 2 0 0 = -(i * ((1 + q) + p * (1 - q))) / 2 := by
      linear_combination (r2 + r2') / 2
    have e3 : W 2 3 0 0 = -(i * ((1 + q) - p * (1 - q))) / 2 := by
      linear_combination (r2 - r2') / 2
    rcases mul_eq_zero.1 (show (p - 1) * (p + 1) = 0 by linear_combination hp2) with hs | hs
    · rw [sub_eq_zero] at hs
      rw [e2, e3, hs]
      constructor <;>
        simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, hidef,
          Complex.conj_ofReal]
      · ring
      · linear_combination i ^ 2 * qq
    · rw [add_eq_zero_iff_eq_neg] at hs
      rw [e2, e3, hs]
      constructor <;>
        simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, hidef,
          Complex.conj_ofReal]
      · linear_combination i ^ 2 * qq
      · ring
  have hoff : ∀ u, u = 2 ∨ u = 3 → W 2 u 0 1 * conj (W 2 u 0 1) = i := by
    intro u hu
    have h := hW.sum_Y 2 u 0 0 (by decide) (heavy_edges u hu 0) (by decide) (heavy_edges u hu 0)
    rcases hu with rfl | rfl <;> simp [Fin.sum_univ_two, hval.1, hval.2] at h <;>
      linear_combination h - hi2
  have real : q = conj q := by
    have h := ht 2 3 (by decide) 2 2
    simp only [Hub.turn, Hub.overlap,
      show ∀ i j y, W 2 i 0 y * conj (W 2 j 0 y) * (W 2 j 0 y * conj (W 2 i 0 y)) =
        W 2 i 0 y * conj (W 2 i 0 y) * (W 2 j 0 y * conj (W 2 j 0 y)) from
          fun _ _ _ => by ring, tensorHub] at h
    have z2 : ∀ u, u = 0 ∨ u = 1 → W 2 u 0 1 = 0 := fun u hu =>
      hW.eq_zero _ _ _ _ (by rcases hu with rfl | rfl <;> decide)
    have ci : conj i = i := Complex.conj_ofReal _
    simp [Fin.sum_univ_four, Fin.sum_univ_two, (z _).1, z2 0 (.inl rfl), z2 1 (.inr rfl), ci,
      hoff 2 (.inl rfl), hoff 3 (.inr rfl), hval.1, hval.2, n00, n01, n02, n03, n20, n30, p31,
      ← hq, ← hidef] at h
    field_simp at h
    have s2 : conj (W 3 2 0 0) + conj (W 3 3 0 0) = -(i * (1 - conj q)) := by
      rw [← map_add, r3]
      simp [hidef]
    rw [show conj q ^ 2 * q = conj q by linear_combination conj q * qq,
      show conj q * q ^ 2 = q by linear_combination q * qq] at h
    refine mul_left_cancel₀ (pow_ne_zero 4 h10) ?_
    linear_combination h -
      (1 + i) ^ 4 * (i ^ 2 * (1 + i) * (1 + q) +
        i * (1 + i) * (W 2 2 0 0 + W 2 3 0 0) * (1 + i) * (i ^ 3 + 1)) * s2 -
      (1 + i) ^ 4 * (i * (1 + i) * (i - (1 + i) * (i ^ 3 + 1) * i) * (1 - conj q)) * r2 -
      (1 + i) ^ 4 * (1 - conj q) * (1 + q) * i ^ 3 * (i ^ 3 + i ^ 2 + i + 1) * hi2 +
      (1 + i) ^ 4 * qq
  linear_combination q * real + qq

/-- A normal family with both phases one has the values `tensorValues`. -/
private theorem eq_values (hW : tensorGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ tensorTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hb : IsBorderNormal W) (hp : W 1 2 0 0 = 1) (hq : W 2 1 0 0 = 1) :
    ∀ p ∈ tensorValues, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨hi, hd, hi2, hd2, hi0, h10, hd0⟩ := relations
  obtain ⟨-, hi2r, -, -, hr2, hr, -⟩ := twoDTwo_relations
  obtain ⟨⟨v11, p13, p31, -, -⟩, ⟨r2, r2'⟩, r3, r3'⟩ := border_values hW hb
  obtain ⟨n00, n01, n02, n03, n10, n20, n30⟩ := hb
  rw [hp] at p13 r2' r3'
  rw [hq] at p31 r2 r2' r3 r3'
  have a22 : W 2 2 0 0 = -(twoDTwoInv : ℂ) := by linear_combination (r2 + r2') / 2
  have a23 : W 2 3 0 0 = -(twoDTwoInv : ℂ) := by linear_combination (r2 - r2') / 2
  have a32 : W 3 2 0 0 = -(twoDTwoInv : ℂ) := by linear_combination (r3 + r3') / 2
  have a33 : W 3 3 0 0 = (twoDTwoInv : ℂ) := by linear_combination (r3 - r3') / 2
  have hrc : (twoDTwoRoot : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hr2c : (twoDTwoRoot : ℂ) ^ 2 = twoDTwoInv := by exact_mod_cast hr2
  have nrm : ∀ x u z y, (x, u, z, y) ∈ ([(2, 2, 1, 0), (2, 2, 0, 1), (2, 3, 1, 0), (2, 3, 0, 1),
      (3, 3, 1, 0), (3, 3, 0, 1)] : List (Fin 4 × Fin 4 × Fin 2 × Fin 2)) →
      ‖W x u z y‖ = twoDTwoRoot := by
    intro x u z y h
    refine norm_eq_of_sq_eq hr.le ?_
    rw [hr2]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    have hx : x = 2 ∨ x = 3 := by tauto
    have hu : u = 2 ∨ u = 3 := by tauto
    have hY := hW.sum_norm_sq_Y x u 0 (heavy_edges x hx 0) (heavy_edges u hu 0)
    have hZ := hW.sum_norm_sq_Z x u 0 (heavy_edges x hx 0) (heavy_edges u hu 0)
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [Fin.sum_univ_two, a22, a23, a33, abs_of_pos hi] at hY hZ <;> linarith
  simp only [tensorTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hn
  obtain ⟨-, -, t3, -, t5, t6, -, t8, t9, -, -, -, t13⟩ := hn
  rw [nrm _ _ _ _ (by simp)] at t3 t5 t6 t8 t9 t13
  have c11 : ∀ x u, W x u 0 1 = (twoDTwoRoot : ℂ) → W x u 1 0 = (twoDTwoRoot : ℂ) →
      tensorGraded.left x 1 → tensorGraded.bottom 1 u → tensorGraded.left x 0 →
      tensorGraded.bottom 0 u → W x u 1 1 = -conj (W x u 0 0) := by
    intro x u h1 h2 a b c e
    have h := hW.sum_Y x u 1 0 a b c e
    simp [Fin.sum_univ_two, h1, h2] at h
    exact mul_left_cancel₀ hrc (by linear_combination h)
  have e22 : W 2 2 1 1 = (twoDTwoInv : ℂ) := by
    rw [c11 2 2 t5 t3 (by decide) (by decide) (by decide) (by decide), a22]; simp
  have e23 : W 2 3 1 1 = (twoDTwoInv : ℂ) := by
    rw [c11 2 3 t9 t13 (by decide) (by decide) (by decide) (by decide), a23]; simp
  have e33 : W 3 3 1 1 = -(twoDTwoInv : ℂ) := by
    rw [c11 3 3 t8 t6 (by decide) (by decide) (by decide) (by decide), a33]; simp
  have f01 : W 3 2 0 1 = -(twoDTwoRoot : ℂ) := by
    have h := hW.sum_X 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t5, t8, t9] at h
    exact mul_left_cancel₀ (mul_ne_zero h10 hrc) (by linear_combination h)
  have f10 : W 3 2 1 0 = -(twoDTwoRoot : ℂ) := by
    have h := hW.sum_X 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t3, t6, t13] at h
    exact mul_left_cancel₀ (mul_ne_zero h10 hrc) (by linear_combination h)
  have e32 : W 3 2 1 1 = (twoDTwoInv : ℂ) := by
    have h := hW.sum_Y 3 2 1 0 (by decide) (by decide) (by decide) (by decide)
    simp [Fin.sum_univ_two, a32, f01, f10] at h
    exact mul_left_cancel₀ hrc (by linear_combination -h)
  simp only [tensorValues, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨n00, n01, n02, n03, n10, v11, hp, p13, n20, hq, n30, p31, a22, t5, t3, e22, a23, t9,
    t13, e23, a32, f01, f10, e32, a33, t8, t6, e33⟩

/-- Values on the tree made positive make the border one and the phases the two cells. -/
private theorem exists_normal (hW : tensorGraded.toSquare.IsBiunitary W) :
    ∃ g, (∀ p ∈ tensorTree, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 =
        (‖act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) ∧ IsBorderNormal (act g W) ∧
      tensorPhaseU W = act g W 1 2 0 0 ∧ tensorPhaseX W = act g W 2 1 0 0 := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W tensorTree (by decide +kernel) (by decide +kernel)
  have hn : ∀ p ∈ tensorTree, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 =
      (‖act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ) := fun p hp => by rw [hg p hp]; simp
  have hb : IsBorderNormal (act g W) := by
    have h := hn
    simp only [tensorTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at h
    obtain ⟨h01, h10, -, h02, -, -, h30, -, -, h03, h00, h20, -⟩ := h
    have one : ∀ x u, tensorGraded.IsCell x u 0 0 → (∀ y, tensorGraded.IsCell x u 0 y → y = 0) →
        ‖act g W x u 0 0‖ = 1 := fun x u hc h => by
      simp only [Square.IsCell, Bool.and_eq_true] at hc
      exact (hW.act g).norm_eq_one hc.1.1.1 hc.1.1.2 h
    rw [one _ _ (by decide) (by decide), Complex.ofReal_one] at h01 h10 h02 h30 h03 h00 h20
    exact ⟨h00, h01, h02, h03, h10, h20, h30⟩
  obtain ⟨hU, hX⟩ := tensorPhase_eq_of_gaugeEq (⟨g, rfl⟩ : GaugeEq W (act g W))
  obtain ⟨n00, n01, n02, -, n10, n20, -⟩ := id hb
  exact ⟨g, hn, hb, by simpa [tensorPhaseU, n00, n02, n10] using hU.symm,
    by simpa [tensorPhaseX, n00, n01, n20] using hX.symm⟩

/-- A family satisfying the click equation is carried by a symmetry and a gauge to the normal
values. -/
private theorem exists_symm_values (hW : tensorGraded.toSquare.IsBiunitary W)
    (ht : ∀ a b, a ≠ b → ∀ x x', tensorHub.turn W a b x x' = 0) :
    ∃ (s t : Bool) (N : Cells (Fin 4) (Fin 2) (Fin 2) (Fin 4)),
      GaugeEq ((tensorSymm s t).comp W) N ∧ tensorGraded.toSquare.IsBiunitary N ∧
        ∀ p ∈ tensorValues, N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2 := by
  obtain ⟨g, hn, hb, hU, hX⟩ := exists_normal hW
  have hsq := phases_sq (hW.act g) hb fun a b hab x x' => by
    rw [Hub.turn_act]
    exact ht a b hab x x'
  obtain ⟨⟨-, p13, p31, -⟩, -⟩ := border_values (hW.act g) hb
  obtain ⟨n00, n01, n02, n03, n10, n20, n30⟩ := hb
  rw [← hU, ← hX] at hsq
  obtain ⟨s, t, hsU, hsX⟩ : ∃ s t : Bool, tensorPhaseU ((tensorSymm s t).comp W) = 1 ∧
      tensorPhaseX ((tensorSymm s t).comp W) = 1 := by
    have e : ∀ s t, tensorPhaseU ((tensorSymm s t).comp W) =
          tensorPhaseU ((tensorSymm s t).comp (act g W)) ∧
        tensorPhaseX ((tensorSymm s t).comp W) =
          tensorPhaseX ((tensorSymm s t).comp (act g W)) := fun s t =>
      have h := tensorPhase_eq_of_gaugeEq
        ((tensorSymm s t).gaugeEq_comp (⟨g, rfl⟩ : GaugeEq W (act g W)))
      ⟨h.1.symm, h.2.symm⟩
    rcases sq_eq_one_iff.1 hsq.1 with hp | hp <;> rcases sq_eq_one_iff.1 hsq.2 with hq | hq <;>
      rw [hU] at hp <;> rw [hX] at hq
    · exact ⟨false, false,
        (e _ _).1.trans (by simp [tensorPhaseU, tensorSymm, GradedSquare.Symmetry.comp,
          n00, n02, n10, hp]),
        (e _ _).2.trans (by simp [tensorPhaseX, tensorSymm, GradedSquare.Symmetry.comp,
          n00, n01, n20, hq])⟩
    · exact ⟨true, false,
        (e _ _).1.trans (by simp [tensorPhaseU, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n02, n10, hp]),
        (e _ _).2.trans (by simp [tensorPhaseX, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n01, n30, p31, hq])⟩
    · exact ⟨false, true,
        (e _ _).1.trans (by simp [tensorPhaseU, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n03, n10, p13, hp]),
        (e _ _).2.trans (by simp [tensorPhaseX, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n01, n20, hq])⟩
    · exact ⟨true, true,
        (e _ _).1.trans (by simp [tensorPhaseU, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n03, n10, p13, hp]),
        (e _ _).2.trans (by simp [tensorPhaseX, tensorSymm, GradedSquare.Symmetry.comp,
          Equiv.swap_apply_def, n00, n01, n30, p31, hq])⟩
  have hσ := (tensorSymm s t).isBiunitary_comp hW
  obtain ⟨g', hn', hb', hU', hX'⟩ := exists_normal hσ
  exact ⟨s, t, _, ⟨g', rfl⟩, hσ.act g', eq_values (hσ.act g') hn' hb' (hU'.symm.trans hsU)
    (hX'.symm.trans hsX)⟩

/-- **Two families satisfying the click equation differ by a gauge and a symmetry.** -/
theorem tensor_gaugeEq (hW : tensorGraded.toSquare.IsBiunitary W)
    (hW' : tensorGraded.toSquare.IsBiunitary W')
    (ht : ∀ a b, a ≠ b → ∀ x x', tensorHub.turn W a b x x' = 0)
    (ht' : ∀ a b, a ≠ b → ∀ x x', tensorHub.turn W' a b x x' = 0) :
    ∃ σ : tensorGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨s, t, N, hg, hN, hv⟩ := exists_symm_values hW ht
  obtain ⟨s', t', N', hg', hN', hv'⟩ := exists_symm_values hW' ht'
  obtain rfl : N = N' := hN.ext_mem hN' (tensorValues.map Prod.fst) (by decide +kernel)
    (List.forall_mem_map.2 fun p hp => (hv p hp).trans (hv' p hp).symm)
  refine ⟨tensorSymm (xor s s') (xor t t'), ?_⟩
  have h := (tensorSymm s' t').gaugeEq_comp (hg.trans hg'.symm)
  convert h using 1
  · funext x u z y
    cases s <;> cases s' <;> cases t <;> cases t' <;>
      simp [tensorSymm, GradedSquare.Symmetry.comp]
  · funext x u z y
    cases s' <;> cases t' <;> simp [tensorSymm, GradedSquare.Symmetry.comp]

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [Ring 𝔅]
  [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- **Uniqueness for the tensor product.** Two standard λ-lattices whose graphs are matched with
the square are isomorphic. -/
theorem tensorGraded_isomorphic (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hd : L.modulus = q4442Modulus) (hd' : L'.modulus = q4442Modulus)
    {f : tensorGraded.topShape.V ≃ L.PrincipalVertex}
    {g : tensorGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : tensorGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : tensorGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L tensorGraded.topShape tensorGraded.bottomShape
      tensorGraded.sideShape f g)
    (h' : IsShapeMatching L' tensorGraded.topShape tensorGraded.bottomShape
      tensorGraded.sideShape f' g') : L.Isomorphic L' := by
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := h.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := h'.exists_frames
  have hm : L.modulus = tensorGraded.wY tensorHub.y₀ := hd
  have hm' : L'.modulus = tensorGraded.wY tensorHub.y₀ := hd'
  obtain ⟨σ, hσ⟩ := tensor_gaugeEq (tensorGraded.isBiunitary_values V)
    (tensorGraded.isBiunitary_values V') (fun _ _ hab => tensorHub.turn_values hm hst V hab)
    (fun _ _ hab => tensorHub.turn_values hm' hst' V' hab)
  exact tensorGraded.isomorphic_of_gaugeEq (hd.trans hd'.symm) (by decide) V V' σ hσ

end FarTopology.Subfactor

end
