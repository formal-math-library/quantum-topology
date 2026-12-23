/-
The clauses on the grid of an exact certificate.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Clauses
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CubeCover

/-!
# Clauses of the grid

A corner of a cube lies at a rational point, and the only irrational quantity in its Lorentz
products is the time.  So each inequality on a corner becomes two polynomial inequalities after
squaring.

## Main definitions

* `LowDimensionalTopology.Exact.gridClauses`.

## Main results

* `LowDimensionalTopology.Exact.meets_gridClauses_iff`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy
open FreeGroup (invRev)
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Exact

/-- Comparing a multiple of a time with a number without square roots. -/
theorem mul_time_lt_iff {E : Type*} [NormedAddCommGroup E] (v : E) {a A : ℝ} (ha : 0 ≤ a) :
    a * time v < A ↔ 0 < A ∧ a ^ 2 * (1 + ‖v‖ ^ 2) < A ^ 2 := by
  rw [← time_sq, ← mul_pow]
  constructor
  · intro h
    have h0 : 0 ≤ a * time v := mul_nonneg ha (time_pos v).le
    exact ⟨h0.trans_lt h, pow_lt_pow_left₀ h h0 two_ne_zero⟩
  · exact fun ⟨hA, h⟩ => lt_of_pow_lt_pow_left₀ 2 hA.le h

/-- Three exact coordinates. -/
abbrev Triple : Type := Num × Num × Num

/-- A corner of the grid with numbers counted from the first. -/
def gridCorner (n N : ℕ) (a : ℕ × ℕ × ℕ) (e : ℕ × ℕ × ℕ) : Triple :=
  (numConst ((a.1 : ℤ) - N + e.1) n, numConst ((a.2.1 : ℤ) - N + e.2.1) n,
    numConst ((a.2.2 : ℤ) - N + e.2.2) n)

/-- The corners of one cube. -/
def cubeBits : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

/-- One more than the square of the norm. -/
def timeSqNum (p : Triple) : Num :=
  numAdd (numConst 1 0) (numAdd (numAdd (numMul p.1 p.1) (numMul p.2.1 p.2.1)) (numMul p.2.2 p.2.2))

/-- The inner product with the spatial part of a vector. -/
def dotNum (p : Triple) (v : Vec) : Num :=
  numAdd (numAdd (numMul p.1 v.2.1) (numMul p.2.1 v.2.2.1)) (numMul p.2.2 v.2.2.2)

/-- The two numbers saying that `a` times the time is less than `A`. -/
def belowNums (a A : Num) (p : Triple) : List Num :=
  [A, numSub (numMul A A) (numMul (numMul a a) (timeSqNum p))]

/-- The corner is deep in the ball at the vector `z`. -/
def ballNums (L : LatticeCode) (p : Triple) (z : Vec) : List Num :=
  belowNums (numMul (numMul (numConst 2 0) (numMul L.bigRadius L.room)) z.1)
    (numAdd (numAdd (numMul L.bigRadius L.bigRadius) (numMul L.room L.room))
      (numMul (numMul (numConst 2 0) (numMul L.bigRadius L.room)) (dotNum p z))) p

/-- The corner is deep in the horoball of the vector `z`. -/
def horoNums (L : LatticeCode) (p : Triple) (z : Vec) : List Num :=
  belowNums (numMul L.room z.1) (numAdd (numConst 1 0) (numMul L.room (dotNum p z))) p

/-- The corner is far outside the covered ball. -/
def outsideNum (L : LatticeCode) (p : Triple) : Num :=
  numSub (timeSqNum p) (numMul (numAdd L.coverCosh (numConst 4 L.gridSide))
    (numAdd L.coverCosh (numConst 4 L.gridSide)))

/-- The clause of one cube. -/
def cubeClause (P : Presentation) (Ms : List Mat) (L : LatticeCode) (a : ℕ × ℕ × ℕ) :
    List Alternative :=
  posAlt [outsideNum L (gridCorner L.gridSide L.gridSize a (0, 0, 0))] ::
    (L.coverList.map fun w => posAlt (cubeBits.flatMap fun e =>
      ballNums L (gridCorner L.gridSide L.gridSize a e) (orbit P Ms w))) ++
    L.cusps.flatMap fun c => c.coverCusps.map fun f => posAlt (cubeBits.flatMap fun e =>
      horoNums L (gridCorner L.gridSide L.gridSize a e) (c.nullVec P Ms f))

/-- The clauses of the grid. -/
def gridClauses (P : Presentation) (Ms : List Mat) (L : LatticeCode) : Demands :=
  [posAlt [numSub (numConst L.gridSize L.gridSide) (numMul (numConst 2 0) L.coverCosh)]] ::
    (List.range (2 * L.gridSize)).flatMap fun i => (List.range (2 * L.gridSize)).flatMap fun j =>
      (List.range (2 * L.gridSize)).map fun k => cubeClause P Ms L (i, j, k)

/-- The point with three exact coordinates. -/
def tripleVal (θ : ℝ) (p : Triple) : (EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 ![numVal θ p.1, numVal θ p.2.1, numVal θ p.2.2]

/-- The integers of a corner of a cube. -/
def bitsOf (e : Fin 3 → Fin 2) : ℕ × ℕ × ℕ :=
  ((e 0 : ℕ), (e 1 : ℕ), (e 2 : ℕ))

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}

/-- All corners are listed. -/
theorem forall_mem_cubeBits {R : ℕ × ℕ × ℕ → Prop} :
    (∀ e ∈ cubeBits, R e) ↔ ∀ e, R (bitsOf e) := by
  constructor
  · intro h e
    refine h _ ?_
    have : ∀ e : Fin 3 → Fin 2, bitsOf e ∈ cubeBits := by decide
    exact this e
  · intro h e he
    simp only [cubeBits, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h ![0, 0, 0], h ![0, 0, 1], h ![0, 1, 0], h ![0, 1, 1], h ![1, 0, 0], h ![1, 0, 1],
      h ![1, 1, 0], h ![1, 1, 1]]

/-- The value of a corner. -/
theorem tripleVal_gridCorner (n N : ℕ) (a : ℕ × ℕ × ℕ) (e : Fin 3 → Fin 2) :
    tripleVal θ (gridCorner n N a (bitsOf e)) = cubeCorner ((n + 1 : ℕ) : ℝ)⁻¹
      ![(a.1 : ℤ) - N, (a.2.1 : ℤ) - N, (a.2.2 : ℤ) - N] e := by
  ext i
  fin_cases i <;> simp [tripleVal, gridCorner, bitsOf, cubeCorner, div_eq_inv_mul]

/-- The value of one more than the square of the norm. -/
theorem numVal_timeSqNum (p : Triple) :
    numVal θ (timeSqNum p) = 1 + ‖tripleVal θ p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [timeSqNum, tripleVal, Fin.sum_univ_three, sq]

/-- The Lorentz product of a lifted corner with an exact vector. -/
theorem lorentz_lift_tripleVal (p : Triple) (z : Vec) :
    lorentzProd (lift (tripleVal θ p)) (vecVal θ z) =
      numVal θ z.1 * time (tripleVal θ p) - numVal θ (dotNum p z) := by
  simp [lorentzProd_apply, lift, vecVal, point, dotNum, tripleVal, PiLp.inner_apply,
    Fin.sum_univ_three]
  ring

/-- The two numbers. -/
theorem belowNums_iff {a A : Num} (ha : 0 ≤ numVal θ a) (p : Triple) :
    (∀ x ∈ belowNums a A p, 0 < numVal θ x) ↔
      numVal θ a * time (tripleVal θ p) < numVal θ A := by
  simp [belowNums, mul_time_lt_iff _ ha, numVal_timeSqNum, sq]

/-- A corner deep in a ball. -/
theorem ballNums_iff {L : LatticeCode} (hQ : 0 < numVal θ L.bigRadius) (hq : 0 < numVal θ L.room)
    (p : Triple) {z : Vec} (hz : 0 ≤ numVal θ z.1) :
    (∀ x ∈ ballNums L p z, 0 < numVal θ x) ↔
      lorentzProd (lift (tripleVal θ p)) (vecVal θ z) <
        (numVal θ L.bigRadius / numVal θ L.room + numVal θ L.room / numVal θ L.bigRadius) / 2 := by
  rw [ballNums, belowNums_iff (by simp; positivity), lorentz_lift_tripleVal, div_add_div _ _ hq.ne'
    hQ.ne', div_div, lt_div_iff₀ (by positivity)]
  simp only [numVal_mul, numVal_add, numVal_const, Nat.cast_zero, zero_add, div_one,
    Int.cast_ofNat]
  constructor <;> intro h <;> nlinarith

/-- A corner deep in a horoball. -/
theorem horoNums_iff {L : LatticeCode} (hq : 0 < numVal θ L.room) (p : Triple) {z : Vec}
    (hz : 0 ≤ numVal θ z.1) :
    (∀ x ∈ horoNums L p z, 0 < numVal θ x) ↔
      numVal θ L.room * lorentzProd (lift (tripleVal θ p)) (vecVal θ z) < 1 := by
  rw [horoNums, belowNums_iff (by simp; positivity), lorentz_lift_tripleVal]
  simp only [numVal_mul, numVal_add, numVal_const, Nat.cast_zero, zero_add, div_one, Int.cast_one]
  constructor <;> intro h <;> nlinarith

/-- A corner far outside. -/
theorem outsideNum_iff {L : LatticeCode} (hC : 0 ≤ numVal θ L.coverCosh) (p : Triple) :
    0 < numVal θ (outsideNum L p) ↔
      numVal θ L.coverCosh + 4 * ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ * time
          (coord (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
        lorentzProd (lift (tripleVal θ p)) (hyperboloid (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1
            one_pos)) := by
  have h4 : (0 : ℝ) ≤ numVal θ L.coverCosh + 4 * ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ := by positivity
  rw [hyperboloid_base, coord_base, time_zero, mul_one, lorentzProd_apply]
  simp only [lift, mul_one, inner_zero_right, sub_zero]
  rw [outsideNum, numVal_sub, numVal_timeSqNum, sub_pos, ← time_sq]
  simp only [numVal_mul, numVal_add, numVal_const, Int.cast_ofNat, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, ← sq]
  exact pow_lt_pow_iff_left₀ (by simpa using h4) (time_pos _).le two_ne_zero

/-- The integers between `-N` and `N` are counted from the first. -/
theorem forall_grid {N : ℕ} {R : (Fin 3 → ℤ) → Prop} :
    (∀ i < 2 * N, ∀ j < 2 * N, ∀ l < 2 * N, R ![(i : ℤ) - N, (j : ℤ) - N, (l : ℤ) - N]) ↔
      ∀ k : Fin 3 → ℤ, (∀ i, -(N : ℤ) ≤ k i ∧ k i < N) → R k := by
  constructor
  · intro h k hk
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_le_iff_add_nonneg.1 (hk 0).1)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_le_iff_add_nonneg.1 (hk 1).1)
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_le_iff_add_nonneg.1 (hk 2).1)
    have := h a (by linarith [(hk 0).2]) b (by linarith [(hk 1).2]) c (by linarith [(hk 2).2])
    rwa [show ![(a : ℤ) - N, (b : ℤ) - N, (c : ℤ) - N] = k by
      funext i; fin_cases i <;> simp [← ha, ← hb, ← hc]] at this
  · intro h i hi j hj l hl
    refine h _ fun m => ?_
    fin_cases m <;> simp <;> omega

variable {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- **The clauses of the grid say that the grid covers.** -/
theorem meets_gridClauses_iff (h : Realizes θ P Ms ρ) (L : LatticeCode)
    (hQ : 0 < numVal θ L.bigRadius) (hq : 0 < numVal θ L.room) (hC : 0 ≤ numVal θ L.coverCosh)
    (hnull : ∀ j, IsFutureNull ((L.data θ P).null j)) :
    Meets θ P (gridClauses P Ms L) ↔
      2 * numVal θ L.coverCosh * time (coord (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
          ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ * L.gridSize ∧
        ∀ k : Fin 3 → ℤ, (∀ i, -(L.gridSize : ℤ) ≤ k i ∧ k i < L.gridSize) →
          numVal θ L.coverCosh + 4 * ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ * time
              (coord (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) <
              lorentzProd (lift (cubeCorner ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ k 0))
                (hyperboloid (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos)) ∨
            (∃ w ∈ (L.data θ P).coverList, ∀ e,
              lorentzProd (lift (cubeCorner ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ k e))
                (hyperboloid (ρ w (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) <
                  (numVal θ L.bigRadius / numVal θ L.room +
                    numVal θ L.room / numVal θ L.bigRadius) / 2) ∨
            ∃ j, ∃ f ∈ (L.data θ P).coverCusps j, ∀ e, numVal θ L.room *
              lorentzProd (lift (cubeCorner ((L.gridSide + 1 : ℕ) : ℝ)⁻¹ k e))
                ((L.data θ P).nullAt ρ j f) < 1 := by
  simp only [gridClauses, meets_cons, meetsClause_cons, meetsClause_nil, or_false,
    meetsAlternative_posAlt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, meets_flatMap, meets_map, List.mem_range]
  refine and_congr ?_ (Iff.trans ?_ forall_grid)
  · simp [coord_base, time_zero, sub_pos, div_eq_inv_mul]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
    forall_congr' fun _ => forall_congr' fun l => forall_congr' fun _ => ?_
  have hballs : ∀ w e, (∀ x ∈ ballNums L (gridCorner L.gridSide L.gridSize (i, j, l) (bitsOf e))
      (orbit P Ms w), 0 < numVal θ x) ↔ lorentzProd (lift (cubeCorner ((L.gridSide + 1 : ℕ) : ℝ)⁻¹
        ![(i : ℤ) - L.gridSize, (j : ℤ) - L.gridSize, (l : ℤ) - L.gridSize] e))
        (hyperboloid (ρ (listedVal P w) (mk' (0 : EuclideanSpace ℝ (Fin 2)) 1 one_pos))) <
        (numVal θ L.bigRadius / numVal θ L.room +
          numVal θ L.room / numVal θ L.bigRadius) / 2 := fun w e => by
    have hz : 0 ≤ numVal θ (orbit P Ms w).1 := h.cosh_dist_base w ▸ (cosh_pos _).le
    rw [ballNums_iff hQ hq _ hz, tripleVal_gridCorner, h.hyperboloid_orbit]
  have hhoros : ∀ (c : Fin L.cusps.length) f e,
      (∀ x ∈ horoNums L (gridCorner L.gridSide L.gridSize (i, j, l) (bitsOf e))
        (L.cusps[c].nullVec P Ms f), 0 < numVal θ x) ↔ numVal θ L.room *
          lorentzProd (lift (cubeCorner ((L.gridSide + 1 : ℕ) : ℝ)⁻¹
            ![(i : ℤ) - L.gridSize, (j : ℤ) - L.gridSize, (l : ℤ) - L.gridSize] e))
            ((L.data θ P).nullAt ρ c (listedVal P f)) < 1 := fun c f e => by
    have hpos := ((hnull c).map (ρ (listedVal P f))).2
    have hn : linearRep (ρ (listedVal P f)) ((L.data θ P).null c) =
        vecVal θ (L.cusps[c].nullVec P Ms f) := h.nullAt_data L c f
    rw [hn] at hpos
    rw [horoNums_iff hq _ hpos.le, tripleVal_gridCorner, h.nullAt_data]
  simp only [cubeClause, meetsClause_cons, meetsClause_append, meetsClause_map,
    meetsAlternative_posAlt, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, List.forall_mem_flatMap, forall_mem_cubeBits, outsideNum_iff hC, hballs, or_assoc]
  rw [show gridCorner L.gridSide L.gridSize (i, j, l) (0, 0, 0) =
    gridCorner L.gridSide L.gridSize (i, j, l) (bitsOf 0) from rfl, tripleVal_gridCorner]
  refine or_congr Iff.rfl (or_congr ⟨fun ⟨w, hw, hwe⟩ => ⟨_, mem_valueSet.2 ⟨w, hw, rfl⟩, hwe⟩,
    fun ⟨_, hx, hwe⟩ => ?_⟩ ?_)
  · obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hx
    exact ⟨w, hw, hwe⟩
  constructor
  · rintro ⟨a, ha, hmeet⟩
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    simp only [meetsAlternative_posAlt, List.forall_mem_flatMap, forall_mem_cubeBits] at hmeet
    exact ⟨⟨m, hm⟩, _, mem_valueSet.2 ⟨f, hf, rfl⟩, fun e => (hhoros ⟨m, hm⟩ f e).1 (hmeet e)⟩
  · rintro ⟨c, _, hx, he⟩
    obtain ⟨f, hf, rfl⟩ := mem_valueSet.1 hx
    refine ⟨_, List.mem_flatMap.2 ⟨_, List.getElem_mem c.2, List.mem_map.2 ⟨f, hf, rfl⟩⟩, ?_⟩
    simp only [meetsAlternative_posAlt, List.forall_mem_flatMap, forall_mem_cubeBits]
    exact fun e => (hhoros c f e).2 (he e)

end LowDimensionalTopology.Exact
