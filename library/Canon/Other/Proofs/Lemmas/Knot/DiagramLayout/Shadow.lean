import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Lift
import Canon.Other.Proofs.Lemmas.Knot.DiagramLayout.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Crossed

/-!
# The shadow of a layout, rounded off

The polygon at `u = 1` over the plane curve, run through in proportion to the parameter of the
curve, has the curve as its shadow. Rounded off by a small width, this shadow is immersed and
meets itself just at the crossings, at right angles.

## Main definitions

* `Canon.UnorientedDiagram.Layout.liftTime`, `Canon.UnorientedDiagram.Layout.crossTime`,
  `Canon.UnorientedDiagram.Layout.flatten`.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_smoothed_shadow`.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace Canon.UnorientedDiagram.Layout

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} (P : D.Layout) (x₀ : Fin D.numCrossings × Fin 4)

/-- The projection to the plane of height zero. -/
def flatten : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => spacePoint (v 0, v 1) 0
      map_add' := fun v w => by ext i; fin_cases i <;> simp [spacePoint]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [spacePoint] }

/-- The time of a vertex: its place along the plane curve, in proportion. -/
def liftTime (k : ℕ) : ℝ := P.liftParam x₀ 1 k / (8 * D.numCrossings)

/-- The piece of the plane curve over which an edge lies. -/
def liftPiece (k : ℕ) : ℕ := 4 * (k / 8) + P.bridgePiece (visit x₀ (k / 8)) (k % 8)

/-- A piece of the plane curve as a vector. -/
def pieceVector (K : ℕ) : E :=
  spacePoint (P.piecePoint x₀ K 1) 0 - spacePoint (P.piecePoint x₀ K 0) 0

/-- The time at which the walk is at its `i`-th crossing. -/
def crossTime (i : ℕ) : ℝ :=
  ((4 * i + P.crossingSide (visit x₀ i) : ℕ) + P.crossFraction (visit x₀ i)) /
    (8 * D.numCrossings)

variable {P x₀}

/-- The flattened point over a point of the plane. -/
theorem flatten_spacePoint (p : ℝ × ℝ) (z : ℝ) :
    flatten (spacePoint p z) = spacePoint p 0 := by
  simp [flatten, spacePoint]

/-- The coordinates of a flattened point. -/
theorem flatten_apply (v : E) : flatten v 0 = v 0 ∧ flatten v 1 = v 1 ∧ flatten v 2 = 0 := by
  simp [flatten, spacePoint]

/-- A linear map carries the curve of a polygon to the curve of the image. -/
theorem flatten_curve (m : ℕ) (p : ℕ → E) (τ : ℕ → ℝ) (r : ℝ → ℝ) (t : ℝ) :
    Polygon.curve m (fun k => flatten (p k)) τ r t = flatten (Polygon.curve m p τ r t) := by
  simp [Polygon.curve, Polygon.hinged, Polygon.bend, Polygon.velocity, map_sum]

/-- A point of a piece, from its start. -/
theorem spacePoint_piecePoint (K : ℕ) (a : ℝ) :
    spacePoint (P.piecePoint x₀ K a) 0 =
      spacePoint (P.piecePoint x₀ K 0) 0 + a • P.pieceVector x₀ K := by
  rw [pieceVector, spacePoint_combine, piecePoint_combine]
  simp

/-- Pieces of different parity are at right angles. -/
theorem inner_pieceVector (K L : ℕ) (h : K % 2 ≠ L % 2) :
    ⟪P.pieceVector x₀ K, P.pieceVector x₀ L⟫ = 0 := by
  have axis : ∀ K, K % 2 = 0 ∧ (P.pieceVector x₀ K) 0 = 0 ∧ (P.pieceVector x₀ K) 2 = 0 ∨
      K % 2 = 1 ∧ (P.pieceVector x₀ K) 1 = 0 ∧ (P.pieceVector x₀ K) 2 = 0 := fun K => by
    obtain ⟨c1, c2, c3, c4⟩ := P.passageCorner_axis (visit x₀ (K / 4))
    simp only [pieceVector, spacePoint, piecePoint]
    rcases (show K % 4 = 0 ∨ K % 4 = 1 ∨ K % 4 = 2 ∨ K % 4 = 3 by omega) with e | e | e | e <;>
      rw [e]
    · exact .inl ⟨by omega, by simp [c1], by simp⟩
    · exact .inr ⟨by omega, by simp [c2], by simp⟩
    · exact .inl ⟨by omega, by simp [c3], by simp⟩
    · exact .inr ⟨by omega, by simp [c4], by simp⟩
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  rcases axis K with ⟨hK, a, b⟩ | ⟨hK, a, b⟩ <;> rcases axis L with ⟨hL, a', b'⟩ | ⟨hL, a', b'⟩ <;>
    first | omega | simp [a, b, a', b']

/-- An edge follows on the piece of the one before or on the next piece. -/
theorem liftPiece_succ (k : ℕ) :
    P.liftPiece x₀ (k + 1) = P.liftPiece x₀ k ∨
      P.liftPiece x₀ (k + 1) = P.liftPiece x₀ k + 1 := by
  have hg := P.crossingSide_le (visit x₀ (k / 8))
  simp only [liftPiece, bridgePiece]
  rcases (show k % 8 < 7 ∨ k % 8 = 7 by omega) with h | h
  · rw [show (k + 1) / 8 = k / 8 by omega, show (k + 1) % 8 = k % 8 + 1 by omega]
    split_ifs <;> omega
  · rw [show (k + 1) / 8 = k / 8 + 1 by omega, show (k + 1) % 8 = 0 by omega]
    have := P.crossingSide_le (visit x₀ (k / 8 + 1))
    split_ifs <;> omega

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- No piece of the curve is zero as a vector. -/
theorem pieceVector_ne_zero (K : ℕ) : P.pieceVector x₀ K ≠ 0 := fun h => by
  rw [pieceVector, sub_eq_zero, spacePoint_inj] at h
  exact one_ne_zero (hP.piecePoint_inj h.1)

/-- The piece through a crossing runs along its direction. -/
theorem pieceVector_crossing (i : ℕ) :
    P.pieceVector x₀ (4 * i + P.crossingSide (visit x₀ i)) =
      (P.crossRun (visit x₀ i) : ℝ) • spacePoint (toPlane (P.direction (visit x₀ i))) 0 := by
  obtain ⟨-, -, -, -, h4⟩ := hP.crossing_spec (visit x₀ i)
  have hg := P.crossingSide_le (visit x₀ i)
  simp only [pieceVector, piecePoint,
    show (4 * i + P.crossingSide (visit x₀ i)) / 4 = i by omega,
    show (4 * i + P.crossingSide (visit x₀ i)) % 4 = P.crossingSide (visit x₀ i) by omega, h4]
  ext j
  fin_cases j <;> simp [spacePoint, toPlane]

/-- The polygon at `u = 1` with its times. -/
theorem isTimed_liftVertex (hk : D.IsKnotDiagram) :
    Polygon.IsTimed (16 * D.numCrossings) (P.liftVertex x₀ 1) (P.liftTime x₀) := by
  have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
  have hg := P.crossingSide_le x₀
  have hzero : ∀ i, visit x₀ i = x₀ → P.liftParam x₀ 1 (8 * i) = 4 * i := fun i hi => by
    simp only [liftParam, show 8 * i / 8 = i by omega, show 8 * i % 8 = 0 by omega, hi]
    have e1 : P.bridgePiece x₀ 0 = 0 := by rw [bridgePiece]; split_ifs <;> omega
    have e2 : P.bridgeStart x₀ 1 0 = 0 := by
      rw [bridgeStart]; split_ifs with h
      · rw [Nat.zero_sub]; rfl
      · rfl
    simp [e1, e2]
  refine ⟨by omega, (hP.isEmbedded_liftVertex hk (by simp)).closed, ?_, ?_, fun k _ => ?_⟩
  · rw [liftTime, show (0 : ℕ) = 8 * 0 from rfl, hzero 0 rfl]
    simp
  · rw [liftTime, show 16 * D.numCrossings = 8 * (2 * D.numCrossings) by omega,
      hzero _ (hk.visit_two_mul x₀)]
    have : (D.numCrossings : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast
    field_simp
    norm_num
  · rw [liftTime, liftTime, (hP.lift_succ k).2, liftParam]
    have hd : (0 : ℝ) < 8 * D.numCrossings := by positivity
    refine div_lt_div_of_pos_right ?_ hd
    obtain ⟨-, -, -, h, h', -⟩ := hP.bridge_spec (u := 1) (by simp) (visit x₀ (k / 8)) (r := k % 8)
    have := lt_of_le_of_ne h fun e => one_ne_zero (h' e).1
    linarith

/-- The flattened polygon moves at one pace along the pieces. -/
theorem velocity_flatten {k : ℕ} (hk : k < 16 * D.numCrossings) :
    Polygon.velocity (16 * D.numCrossings) (fun k => flatten (P.liftVertex x₀ 1 k))
        (P.liftTime x₀) k =
      (8 * D.numCrossings : ℝ) • P.pieceVector x₀ (P.liftPiece x₀ k) := by
  obtain ⟨-, -, -, h, h', -⟩ := hP.bridge_spec (u := 1) (by simp) (visit x₀ (k / 8)) (r := k % 8)
  have hlt := lt_of_le_of_ne h fun e => one_ne_zero (h' e).1
  have hn : (0 : ℝ) < D.numCrossings := Nat.cast_pos.2 (by omega)
  rw [Polygon.velocity_of_lt hk]
  rw [(hP.lift_succ k).1, liftTime, liftTime, (hP.lift_succ k).2, liftParam, liftVertex,
    flatten_spacePoint, flatten_spacePoint]
  rw [spacePoint_piecePoint (a := P.bridgeEnd _ _ _), spacePoint_piecePoint
    (a := P.bridgeStart _ _ _), add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
  congr 1
  field_simp
  rw [add_sub_add_left_eq_sub, div_eq_iff (by linarith)]
  ring

/-- The flattened polygon is timed as the polygon. -/
theorem isTimed_flatten (hk : D.IsKnotDiagram) :
    Polygon.IsTimed (16 * D.numCrossings) (fun k => flatten (P.liftVertex x₀ 1 k))
      (P.liftTime x₀) :=
  have h := hP.isTimed_liftVertex (x₀ := x₀) hk
  ⟨h.pos, congrArg flatten h.closed, h.time_zero, h.time_last, h.time_lt⟩

/-- The flattened polygon runs along the plane curve. -/
theorem curve_flatten (hk : D.IsKnotDiagram) {k : ℕ} (hk' : k < 16 * D.numCrossings) {t : ℝ}
    (ht : P.liftTime x₀ k ≤ t) (ht' : t < P.liftTime x₀ (k + 1)) :
    Polygon.curve (16 * D.numCrossings) (fun k => flatten (P.liftVertex x₀ 1 k)) (P.liftTime x₀)
        (max · 0) t =
      spacePoint (P.piecePoint x₀ (P.liftPiece x₀ k)
        (8 * D.numCrossings * t - P.liftPiece x₀ k)) 0 ∧
    8 * D.numCrossings * t - P.liftPiece x₀ k ∈
      Set.Ico (P.bridgeStart (visit x₀ (k / 8)) 1 (k % 8))
        (P.bridgeEnd (visit x₀ (k / 8)) 1 (k % 8)) := by
  have hn : (0 : ℝ) < 8 * D.numCrossings := by
    have : 0 < D.numCrossings := by omega
    positivity
  constructor
  · rw [(hP.isTimed_flatten hk).curve_max_eq_of_mem hk' ht ht', hP.velocity_flatten hk', liftVertex,
      flatten_spacePoint, spacePoint_piecePoint, spacePoint_piecePoint (a := _ - _), add_assoc,
      smul_smul]
    simp only [liftPiece]
    rw [← add_smul]
    congr 2
    rw [liftTime, sub_mul, div_mul_cancel₀ _ hn.ne', liftParam]
    ring
  · rw [liftTime, div_le_iff₀ hn, liftParam] at ht
    rw [liftTime, lt_div_iff₀ hn, (hP.lift_succ k).2] at ht'
    rw [liftPiece]
    constructor <;> linarith

/-- The crossing times follow one another, and repeat after the period. -/
theorem crossTime_spec (hk : D.IsKnotDiagram) :
    StrictMono (P.crossTime x₀) ∧
      (∀ i, P.crossTime x₀ (i + 2 * D.numCrossings) = P.crossTime x₀ i + 1) ∧
      ∀ i < 2 * D.numCrossings, P.crossTime x₀ i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
  have hd : (0 : ℝ) < 8 * D.numCrossings := by positivity
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · have h1 := (hP.crossFraction_mem (visit x₀ i)).2
    have h2 := (hP.crossFraction_mem (visit x₀ (i + 1))).1
    have := P.crossingSide_le (visit x₀ i)
    have h3 : ((4 * i + P.crossingSide (visit x₀ i) : ℕ) : ℝ) + 2 ≤
        (4 * (i + 1) + P.crossingSide (visit x₀ (i + 1)) : ℕ) := by
      exact_mod_cast (show 4 * i + P.crossingSide (visit x₀ i) + 2 ≤
        4 * (i + 1) + P.crossingSide (visit x₀ (i + 1)) by omega)
    exact div_lt_div_of_pos_right (by linarith) hd
  · have e : visit x₀ (i + 2 * D.numCrossings) = visit x₀ i := by
      rw [visit_add, hk.visit_two_mul]
    rw [crossTime, crossTime, e]
    field_simp
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := hP.crossFraction_mem (visit x₀ i)
    have h0 : (0 : ℝ) ≤ (4 * i + P.crossingSide (visit x₀ i) : ℕ) := Nat.cast_nonneg _
    have := P.crossingSide_le (visit x₀ i)
    have h3 : ((4 * i + P.crossingSide (visit x₀ i) : ℕ) : ℝ) + 1 ≤ 8 * D.numCrossings := by
      exact_mod_cast (show 4 * i + P.crossingSide (visit x₀ i) + 1 ≤ 8 * D.numCrossings by omega)
    exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩

/-- A crossing time is the middle of the edge over the crossing. -/
theorem crossTime_eq (i : ℕ) :
    let k := 8 * i + P.crossingSide (visit x₀ i) + 2
    P.liftPiece x₀ k = 4 * i + P.crossingSide (visit x₀ i) ∧
      2 * P.crossTime x₀ i = P.liftTime x₀ k + P.liftTime x₀ (k + 1) ∧
      P.bridgeLevel (visit x₀ (k / 8)) (k % 8) = height (visit x₀ i) ∧
      P.bridgeLevel (visit x₀ (k / 8)) (k % 8 + 1) = height (visit x₀ i) := by
  intro k
  have hg := P.crossingSide_le (visit x₀ i)
  obtain ⟨-, h1, h2, -, -⟩ := hP.crossing_spec (visit x₀ i)
  have hk1 : k / 8 = i := by omega
  have hk2 : k % 8 = P.crossingSide (visit x₀ i) + 2 := by omega
  have e : P.bridgePiece (visit x₀ i) (P.crossingSide (visit x₀ i) + 2) =
      P.crossingSide (visit x₀ i) := by rw [bridgePiece]; split_ifs <;> omega
  refine ⟨by rw [liftPiece, hk1, hk2, e], ?_, ?_, ?_⟩
  · rw [liftTime, liftTime, (hP.lift_succ k).2, liftParam, hk1, hk2, e, bridgeStart, bridgeEnd,
      if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, crossTime, crossFraction]
    simp only [bridgeMark]
    have hr : (P.crossRun (visit x₀ i) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.2 (show P.crossRun (visit x₀ i) ≠ 0 by omega)
    field_simp
    ring
  · rw [hk1, hk2, bridgeLevel, if_pos (.inl rfl)]
  · rw [hk1, hk2, bridgeLevel, if_pos (.inr rfl)]

/-- **The shadow rounded off.** For all small widths the rounded shadow is immersed, its double
points are the crossing times of the two visits of each crossing, and there it runs along the
direction of the piece. -/
theorem exists_smoothed_shadow (hk : D.IsKnotDiagram) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀,
      let γ := Polygon.curve (16 * D.numCrossings) (fun k => flatten (P.liftVertex x₀ 1 k))
        (P.liftTime x₀) (Polygon.smoothedMax δ)
      (∀ k < 16 * D.numCrossings, 2 * δ < P.liftTime x₀ (k + 1) - P.liftTime x₀ k) ∧
      (∀ t, deriv γ t ≠ 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, γ s = γ t ↔ s = t ∨
        ∃ i < 2 * D.numCrossings, ∃ j < 2 * D.numCrossings, i ≠ j ∧
          (visit x₀ i).1 = (visit x₀ j).1 ∧ s = P.crossTime x₀ i ∧ t = P.crossTime x₀ j) ∧
      ∀ i < 2 * D.numCrossings, ∃ c > (0 : ℝ), HasDerivAt γ
        (c • spacePoint (toPlane (P.direction (visit x₀ i))) 0) (P.crossTime x₀ i) := by
  classical
  have hn : 0 < D.numCrossings := (Nat.zero_le _).trans_lt x₀.1.isLt
  have hd : (0 : ℝ) < 8 * D.numCrossings := by positivity
  set m := 16 * D.numCrossings
  set q := fun k => flatten (P.liftVertex x₀ 1 k)
  set τ := P.liftTime x₀
  set T := P.crossTime x₀
  have ht : Polygon.IsTimed m q τ := hP.isTimed_flatten hk
  obtain ⟨hmono, -, hT01⟩ := hP.crossTime_spec (x₀ := x₀) hk
  have hpiece : ∀ k < m, P.liftPiece x₀ k < 8 * D.numCrossings := fun k hk => by
    have := bridgePiece_le (P := P) (x := visit x₀ (k / 8)) (Nat.mod_lt k (show 0 < 8 by norm_num))
    simp only [liftPiece]
    omega
  set edge : ℕ → ℕ := fun i => 8 * i + P.crossingSide (visit x₀ i) + 2
  have hedge : ∀ i < 2 * D.numCrossings,
      edge i < m ∧ τ (edge i) < T i ∧ T i < τ (edge i + 1) ∧
        Polygon.velocity m q τ (edge i) =
          (8 * D.numCrossings : ℝ) • P.pieceVector x₀ (4 * i + P.crossingSide (visit x₀ i)) := by
    intro i hi
    have hg := P.crossingSide_le (visit x₀ i)
    have hlt : edge i < m := by simp only [edge, m]; omega
    obtain ⟨e1, e2, -, -⟩ := hP.crossTime_eq (x₀ := x₀) i
    have := ht.time_lt (edge i) hlt
    simp only [edge, τ, T] at this ⊢
    exact ⟨hlt, by linarith, by linarith, by rw [hP.velocity_flatten hlt, e1]⟩
  have hcurve : ∀ i < 2 * D.numCrossings, Polygon.curve m q τ (max · 0) (T i) =
      spacePoint (toPlane (P.crossingPoint (visit x₀ i).1)) 0 := by
    intro i hi
    obtain ⟨hlt, h1, h2, -⟩ := hedge i hi
    rw [(hP.curve_flatten hk hlt h1.le h2).1, (hP.crossTime_eq (x₀ := x₀) i).1,
      ← hP.piecePoint_crossing]
    congr 2
    simp only [T, crossTime]
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  have hacute : ∀ j < m, ∃ a : E, 0 < ⟪a, Polygon.velocity m q τ (j + (m - 1))⟫ ∧
      0 < ⟪a, Polygon.velocity m q τ j⟫ := by
    intro j hj
    obtain ⟨i, hi, hv, hij⟩ : ∃ i < m,
        Polygon.velocity m q τ (j + (m - 1)) = Polygon.velocity m q τ i ∧
        (P.liftPiece x₀ i = P.liftPiece x₀ j ∨ P.liftPiece x₀ i % 2 ≠ P.liftPiece x₀ j % 2) := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · refine ⟨m - 1, by omega, by rw [Nat.zero_add], .inr ?_⟩
        have h1 : P.bridgePiece (visit x₀ ((m - 1) / 8)) ((m - 1) % 8) = 3 := by
          have := P.crossingSide_le (visit x₀ ((m - 1) / 8))
          rw [bridgePiece]; split_ifs <;> omega
        have h2 : P.bridgePiece (visit x₀ (0 / 8)) (0 % 8) = 0 := by
          have := P.crossingSide_le (visit x₀ (0 / 8))
          rw [bridgePiece]; split_ifs <;> omega
        simp only [liftPiece, h1, h2]
        omega
      · refine ⟨j - 1, by omega, ?_, ?_⟩
        · rw [show j + (m - 1) = j - 1 + m by omega, Polygon.velocity_add_self]
        · have := P.liftPiece_succ (x₀ := x₀) (j - 1)
          rw [Nat.sub_add_cancel h0] at this
          omega
    rw [hv, hP.velocity_flatten hi, hP.velocity_flatten hj]
    set v := P.pieceVector x₀ (P.liftPiece x₀ i)
    set w := P.pieceVector x₀ (P.liftPiece x₀ j)
    have hvw : 0 ≤ ⟪v, w⟫ := by
      rcases hij with e | e
      · simp only [v, w, e]; exact real_inner_self_nonneg
      · simp only [v, w, inner_pieceVector _ _ e, le_refl]
    refine ⟨v + w, ?_, ?_⟩ <;> rw [inner_smul_right, inner_add_left] <;> refine mul_pos hd ?_
    · rw [real_inner_comm w v] at hvw
      linarith [real_inner_self_pos.2 (hP.pieceVector_ne_zero (x₀ := x₀) (P.liftPiece x₀ i))]
    · linarith [real_inner_self_pos.2 (hP.pieceVector_ne_zero (x₀ := x₀) (P.liftPiece x₀ j))]
  -- the times and their pairing
  choose partner hpartner huniq using fun i (hi : i < 2 * D.numCrossings) =>
    (existsUnique_visit (x₀ := x₀) hk hi).1
  let index : ℝ → ℕ := fun t =>
    if h : ∃ i < 2 * D.numCrossings, T i = t then h.choose else 0
  have hindex : ∀ i < 2 * D.numCrossings, index (T i) = i := fun i hi => by
    have h : ∃ i' < 2 * D.numCrossings, T i' = T i := ⟨i, hi, rfl⟩
    simp only [index, dif_pos h]
    exact hmono.injective h.choose_spec.2
  let σ : ℝ → ℝ := fun t =>
    if h : index t < 2 * D.numCrossings then T (partner _ h) else t
  have hσ : ∀ i (hi : i < 2 * D.numCrossings), σ (T i) = T (partner i hi) := fun i hi => by
    simp only [σ, hindex i hi, dif_pos hi]
  set X := (Finset.range (2 * D.numCrossings)).image T
  have hX : ∀ t, t ∈ X ↔ ∃ i < 2 * D.numCrossings, T i = t := by simp [X]
  obtain ⟨δ₀, hδ₀, H⟩ := ht.exists_crossed_width hacute X σ (fun t => edge (index t))
    (fun t h => by
      obtain ⟨i, hi, rfl⟩ := (hX t).1 h
      rw [hindex i hi]
      exact ⟨(hedge i hi).1, (hedge i hi).2.1, (hedge i hi).2.2.1⟩)
    (fun t h => by
      obtain ⟨i, hi, rfl⟩ := (hX t).1 h
      obtain ⟨hj, hne, hc⟩ := hpartner i hi
      rw [hσ i hi, hindex i hi, hindex _ hj, hcurve i hi, hcurve _ hj, hc]
      refine ⟨(hX _).2 ⟨_, hj, rfl⟩, ?_, rfl⟩
      rw [(hedge i hi).2.2.2, (hedge _ hj).2.2.2, LinearIndependent.pair_iff]
      intro a b hab
      have hperp : ⟪P.pieceVector x₀ (4 * i + P.crossingSide (visit x₀ i)),
          P.pieceVector x₀ (4 * partner i hi + P.crossingSide (visit x₀ (partner i hi)))⟫ = 0 := by
        refine inner_pieceVector _ _ ?_
        have := (existsUnique_visit (x₀ := x₀) hk hi).2 _ hj hne hc
        simp only [crossingSide, hc]
        split_ifs <;> omega
      set v := P.pieceVector x₀ (4 * i + P.crossingSide (visit x₀ i)) with hv
      set w := P.pieceVector x₀
        (4 * partner i hi + P.crossingSide (visit x₀ (partner i hi))) with hw
      have h1 := congrArg (fun z => ⟪v, z⟫) hab
      have h2 := congrArg (fun z => ⟪w, z⟫) hab
      simp only [inner_add_right, inner_smul_right, inner_zero_right, hperp, real_inner_comm v w,
        mul_zero, add_zero, zero_add, mul_eq_zero, inner_self_eq_zero] at h1 h2
      exact ⟨(h1.resolve_right fun h => h.elim (fun h' => hd.ne' (mul_eq_zero.2 h')) (hP.pieceVector_ne_zero _)),
        (h2.resolve_right fun h => h.elim (fun h' => hd.ne' (mul_eq_zero.2 h')) (hP.pieceVector_ne_zero _))⟩)
    (fun s hs t ht' e => by
      have place : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∃ k < m, τ k ≤ u ∧ u < τ (k + 1) := fun u hu => by
        have hex : ∃ k, u < τ (k + 1) :=
          ⟨m - 1, by rw [Nat.sub_add_cancel ht.pos, ht.time_last]; exact hu.2⟩
        have hk' : Nat.find hex < m := (Nat.find_min' hex (show u < τ (m - 1 + 1) by
          rw [Nat.sub_add_cancel ht.pos, ht.time_last]; exact hu.2)).trans_lt
            (Nat.sub_lt ht.pos one_pos)
        refine ⟨_, hk', ?_, Nat.find_spec hex⟩
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0, ht.time_zero]; exact hu.1
        · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          rw [Nat.sub_add_cancel h0] at this
          exact not_lt.1 this
      obtain ⟨k, hk', hk1, hk2⟩ := place s hs
      obtain ⟨l, hl', hl1, hl2⟩ := place t ht'
      obtain ⟨ek, mk⟩ := hP.curve_flatten hk hk' hk1 hk2
      obtain ⟨el, ml⟩ := hP.curve_flatten hk hl' hl1 hl2
      rw [ek, el, spacePoint_inj] at e
      obtain ⟨a1, -, a3, -, -, -⟩ := hP.bridge_spec (u := 1) (by simp) (visit x₀ (k / 8)) (r := k % 8)
      obtain ⟨b1, -, b3, -, -, -⟩ := hP.bridge_spec (u := 1) (by simp) (visit x₀ (l / 8)) (r := l % 8)
      rcases hP.piecePoint_eq hk (hpiece k hk') (hpiece l hl')
        ⟨a1.trans mk.1, mk.2.trans_le a3⟩ ⟨b1.trans ml.1, ml.2.trans_le b3⟩ e.1 with
        ⟨hK, hf⟩ | ⟨i, hi, j, hj, hij, hc, hKi, hfi, hKj, hfj⟩
      · rw [hK] at hf
        exact .inl (mul_left_cancel₀ hd.ne' (sub_left_inj.1 hf))
      · have hs' : s = T i := by
          simp only [T, crossTime]
          rw [eq_div_iff hd.ne', ← hKi, ← hfi]
          ring
        have ht'' : t = T j := by
          simp only [T, crossTime]
          rw [eq_div_iff hd.ne', ← hKj, ← hfj]
          ring
        refine .inr ⟨(hX s).2 ⟨i, hi, hs'.symm⟩, ?_⟩
        rw [hs', ht'', hσ i hi, huniq i hi j ⟨hj, hij.symm, hc.symm⟩])
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hgap, himm, hmeet, hder⟩ := H δ hδ
  refine ⟨hgap, himm, fun s hs t ht' => (hmeet s hs t ht').trans (or_congr_right ⟨?_, ?_⟩),
    fun i hi => ?_⟩
  · rintro ⟨hs', rfl⟩
    obtain ⟨i, hi, rfl⟩ := (hX s).1 hs'
    obtain ⟨hj, hne, hc⟩ := hpartner i hi
    exact ⟨i, hi, partner i hi, hj, hne.symm, hc.symm, rfl, hσ i hi⟩
  · rintro ⟨i, hi, j, hj, hij, hc, rfl, rfl⟩
    exact ⟨(hX _).2 ⟨i, hi, rfl⟩, by rw [hσ i hi, huniq i hi j ⟨hj, hij.symm, hc.symm⟩]⟩
  · refine ⟨8 * D.numCrossings * P.crossRun (visit x₀ i), ?_, ?_⟩
    · obtain ⟨-, h1, h2, -, -⟩ := hP.crossing_spec (visit x₀ i)
      exact mul_pos hd (Int.cast_pos.2 (by omega))
    · have := (hder (T i) ((hX _).2 ⟨i, hi, rfl⟩)).2
      rwa [hindex i hi, (hedge i hi).2.2.2, hP.pieceVector_crossing, smul_smul] at this

end IsValid

end Canon.UnorientedDiagram.Layout
