/-
The local five-term identity for each edge of the shaped 3-2 move.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.BalancedCases
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.BetaCases
import Canon.QuantumTeichmuller.LeveledMoves

/-!
# The local five-term identity for each edge

The five tetrahedra of the move omit the five points `a < a' < a''` and `p < q`; their angles are
`πβ r j`.  The relations of the angles and of the face variables bring each of the nine edges to
its beta or balanced integral.

## Main results

* `QuantumTeichmuller.fiveAngle_eq_oppositeIndex`: the angle of a tetrahedron of the move at an
  edge.
* `QuantumTeichmuller.localFiveTerm_zero_one` and eight further theorems, one for each edge.
-/

open MeasureTheory Complex StateIntegral TuraevViro
open QuantumTeichmuller.OrderedTriangulation
open scoped Real

noncomputable section

namespace QuantumTeichmuller

/-- The pair of opposite edges containing the edge `ij` of the tetrahedron omitting `a`. -/
def oppositeIndex (a i j : Fin 5) : Option (Fin 3) :=
  let s := i.val + j.val - (if a < i then 1 else 0) - (if a < j then 1 else 0)
  if a = i ∨ a = j ∨ i = j then none
  else some (if s = 1 ∨ s = 5 then 0 else if s = 2 ∨ s = 4 then 1 else 2)

/-- The angle of a tetrahedron of the move at an edge. -/
theorem fiveAngle_eq_oppositeIndex (a i j : Fin 5) (hij : i ≠ j) (v : Fin 3 → ℝ) :
    fiveAngle a i j v = (oppositeIndex a i j).elim 0 v := by
  have key : ∀ a i j : Fin 5, i ≠ j → ∀ k,
      (Finset.univ.filter fun s : TetEdge =>
        s.1.image a.succAbove = {i, j} ∧ s.parameterIndex = k).card =
      if oppositeIndex a i j = some k then 1 else 0 := by decide +kernel
  have e : fiveAngle a i j v = ∑ k, ((Finset.univ.filter fun s : TetEdge =>
      s.1.image a.succAbove = {i, j} ∧ s.parameterIndex = k).card : ℝ) * v k := by
    simp_rw [fiveAngle, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s.1.image a.succAbove = {i, j}
    · rw [Finset.sum_eq_single s.parameterIndex] <;> simp_all [eq_comm]
    · simp [h]
  simp only [e, key a i j hij]
  rcases oppositeIndex a i j with _ | k <;> simp

/-- The values of `Fin.succAbove` on the five points. -/
theorem succAbove_five :
    (0 : Fin 5).succAbove 0 = 1 ∧
    (0 : Fin 5).succAbove 1 = 2 ∧
    (0 : Fin 5).succAbove 2 = 3 ∧
    (0 : Fin 5).succAbove 3 = 4 ∧
    (1 : Fin 5).succAbove 0 = 0 ∧
    (1 : Fin 5).succAbove 1 = 2 ∧
    (1 : Fin 5).succAbove 2 = 3 ∧
    (1 : Fin 5).succAbove 3 = 4 ∧
    (2 : Fin 5).succAbove 0 = 0 ∧
    (2 : Fin 5).succAbove 1 = 1 ∧
    (2 : Fin 5).succAbove 2 = 3 ∧
    (2 : Fin 5).succAbove 3 = 4 ∧
    (3 : Fin 5).succAbove 0 = 0 ∧
    (3 : Fin 5).succAbove 1 = 1 ∧
    (3 : Fin 5).succAbove 2 = 2 ∧
    (3 : Fin 5).succAbove 3 = 4 ∧
    (4 : Fin 5).succAbove 0 = 0 ∧
    (4 : Fin 5).succAbove 1 = 1 ∧
    (4 : Fin 5).succAbove 2 = 2 ∧
    (4 : Fin 5).succAbove 3 = 3 := by
  decide

/-- The angles, over `π`, of five tetrahedra related by a shaped 3-2 move along `pq`. -/
def IsMoveShape (β : Fin 5 → Fin 3 → ℝ) (a a' a'' p q : Fin 5) : Prop :=
  (∀ r j, 0 < β r j) ∧ (∀ r, β r 0 + β r 1 + β r 2 = 1) ∧
    fiveAngle a p q (β a) + fiveAngle a' p q (β a') + fiveAngle a'' p q (β a'') = 2 ∧
    ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      fiveAngle a i j (β a) + fiveAngle a' i j (β a') + fiveAngle a'' i j (β a'') =
        fiveAngle p i j (β p) + fiveAngle q i j (β q)

/-- The weight of the tetrahedron omitting `r`, of sign `e`, up to its constant phase. -/
def tetCore (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (e : ℤˣ) (r : Fin 5) (Z : Fin 5 → Fin 5 → ℝ) : ℂ :=
  if e = 1 then phiDen b (1 - β r 0) (β r 2) (Z r (r.succAbove 0))
      (Z r (r.succAbove 3) - Z r (r.succAbove 2))
    else phiNum b (1 - β r 0) (β r 2) (Z r (r.succAbove 0))
      (Z r (r.succAbove 3) - Z r (r.succAbove 2))

/-- The linear form of the delta factor of the tetrahedron omitting `r`. -/
def faceRow (r : Fin 5) (Z : Fin 5 → Fin 5 → ℝ) : ℝ :=
  Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2)

/-- The argument of the constant of the weight of a positive tetrahedron. -/
def weightAngle (b a₁ a₃ : ℝ) : ℝ :=
  π * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * ((2 * phiHalfWidth b) ^ 2)⁻¹ + 1) / 6) *
    (2 * phiHalfWidth b) ^ 2 / 4

/-- The argument of the constant phase of the weight of the tetrahedron omitting `r`. -/
def signedWeightAngle (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (e : ℤˣ) (r : Fin 5) : ℝ :=
  ((e : ℤ) : ℝ) * weightAngle b (β r 0) (β r 2)

/-- The change of the level at a shaped 3-2 move along `pq`: the sum over the three tetrahedra of
a sixth of the following less the preceding angle over `π` at `pq`. -/
def levelChange (β : Fin 5 → Fin 3 → ℝ) (σ : ℤˣ) (a a' a'' p q : Fin 5) : ℝ :=
  let d : Fin 5 → Fin 3 → ℝ := fun r j =>
    (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (β r (j + 1) - β r (j - 1))
  (fiveAngle a p q (d a) + fiveAngle a' p q (d a') + fiveAngle a'' p q (d a'')) / 6

/-- The argument of the constant of the five-term identity of the factors `tetCore`. -/
def localPhase (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (σ : ℤˣ) (a a' a'' p q : Fin 5) : ℝ :=
  -(π * phiHalfWidth b ^ 2 * levelChange β σ a a' a'' p q) -
      (signedWeightAngle b β (-σ * (-1) ^ (a : ℕ)) a +
        signedWeightAngle b β (-σ * (-1) ^ (a' : ℕ)) a' +
        signedWeightAngle b β (-σ * (-1) ^ (a'' : ℕ)) a'') +
    (signedWeightAngle b β (σ * (-1) ^ (p : ℕ)) p + signedWeightAngle b β (σ * (-1) ^ (q : ℕ)) q)

/-- The five-term identity of the factors at the edge `pq`, for the orientation `σ`. -/
def LocalFiveTerm (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (σ : ℤˣ) (a a' a'' p q : Fin 5) : Prop :=
  ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
    (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
    (∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s) →
    (∀ t, Z' t a' a'' = t) → (∀ r ∈ [p, q], faceRow r Z = 0) →
    (∀ t, ∀ r ∈ [a, a', a''], faceRow r (Z' t) = 0) →
    ∫ t : ℝ, tetCore b β (-σ * (-1) ^ (a : ℕ)) a (Z' t) *
        tetCore b β (-σ * (-1) ^ (a' : ℕ)) a' (Z' t) *
        tetCore b β (-σ * (-1) ^ (a'' : ℕ)) a'' (Z' t) =
      exp (I * (localPhase b β σ a a' a'' p q : ℝ)) *
        (tetCore b β (σ * (-1) ^ (p : ℕ)) p Z * tetCore b β (σ * (-1) ^ (q : ℕ)) q Z)

/-- Arithmetic of the three pairs of opposite edges. -/
theorem finThree_arith :
    (-1 : Fin 3) = 2 ∧ (1 + 1 : Fin 3) = 2 ∧ (2 + 1 : Fin 3) = 0 ∧ (2 - 1 : Fin 3) = 1 := by
  decide

/-- The constant of a beta case as one exponential. -/
theorem betaCase_const (b θ : ℝ) :
    exp (I * (betaPhase b : ℝ)) * exp (I * (θ : ℝ)) = exp (I * (betaPhase b + θ : ℝ)) := by
  rw [← exp_add, ← mul_add, ← ofReal_add]

/-- The constant of a balanced case as one exponential. -/
theorem balancedCase_const {b : ℝ} (hb : 0 < b) (n : ℕ) (θ : ℝ) :
    exp (I * (-(π / 4) : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ ^ n * exp (I * (θ : ℝ)) =
      exp (I * (-(π / 4) - n * inversionPhase b + θ : ℝ)) := by
  rw [phi_zero_sq hb, ← exp_neg, ← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

variable {b : ℝ} {β : Fin 5 → Fin 3 → ℝ}

/-- The identity of the edge `01`. -/
theorem localFiveTerm_zero_one (hb : 0 < b) (hβ : IsMoveShape β 2 3 4 0 1) :
    LocalFiveTerm b β 1 2 3 4 0 1 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e02 e03 e04 e12 e13 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e02 e03 e04 e12 e13 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_zero_one (b := b) hb (A₃ := 1 - β 3 0) (A₄ := 1 - β 4 0) (C₂ := β 2 2)
      (C₃ := β 3 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = 0 + β 3 2 + β 4 2 := by linarith
  have d01 : β 0 1 = 1 - β 4 0 + β 2 2 - β 4 2 := by linarith
  have d02 : β 0 2 = 0 + β 4 0 - β 2 2 - β 3 2 := by linarith
  have d10 : β 1 0 = 2 - β 3 0 - β 4 0 - β 3 2 - β 4 2 := by linarith
  have d11 : β 1 1 = -1 + β 3 0 + β 4 0 - β 2 2 + β 4 2 := by linarith
  have d12 : β 1 2 = 0 + β 2 2 + β 3 2 := by linarith
  have d20 : β 2 0 = 2 - β 3 0 - β 4 0 := by linarith
  have d21 : β 2 1 = -1 + β 3 0 + β 4 0 - β 2 2 := by linarith
  have d31 : β 3 1 = 1 - β 3 0 - β 3 2 := by linarith
  have d41 : β 4 1 = 1 - β 4 0 - β 4 2 := by linarith
  have H := H (Z 0 3) (Z 0 4) (Z 1 2) (Z 1 3) (Z 1 4)
  have hp := hrow 0 (by simp)
  have hq := hrow 1 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [betaCase_const] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 2 (by simp)
    have k1 := hrow' t 3 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x20 := hext t 2 (by simp) 0 (by simp)
    have x21 := hext t 2 (by simp) 1 (by simp)
    have x30 := hext t 3 (by simp) 0 (by simp)
    have x31 := hext t 3 (by simp) 1 (by simp)
    have x40 := hext t 4 (by simp) 0 (by simp)
    have x41 := hext t 4 (by simp) 1 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d02, d10, d12, d20, d21, d31, d41]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `02`. -/
theorem localFiveTerm_zero_two (hb : 0 < b) (hβ : IsMoveShape β 1 3 4 0 2) :
    LocalFiveTerm b β 1 1 3 4 0 2 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e03 e04 e12 e13 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e03 e04 e12 e13 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_zero_two (b := b) hb (A₃ := 1 - β 3 0) (A₄ := 1 - β 4 0) (C₁ := β 1 2)
      (C₃ := β 3 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = 0 + β 3 2 + β 4 2 := by linarith
  have d01 : β 0 1 = 1 - β 4 0 - β 1 2 - β 3 2 - β 4 2 := by linarith
  have d02 : β 0 2 = 0 + β 4 0 + β 1 2 := by linarith
  have d10 : β 1 0 = 0 + β 3 0 + β 4 0 + β 3 2 + β 4 2 := by linarith
  have d11 : β 1 1 = 1 - β 3 0 - β 4 0 - β 1 2 - β 3 2 - β 4 2 := by linarith
  have d20 : β 2 0 = 0 + β 3 0 + β 4 0 := by linarith
  have d21 : β 2 1 = 1 - β 3 0 - β 4 0 - β 1 2 - β 3 2 := by linarith
  have d22 : β 2 2 = 0 + β 1 2 + β 3 2 := by linarith
  have d31 : β 3 1 = 1 - β 3 0 - β 3 2 := by linarith
  have d41 : β 4 1 = 1 - β 4 0 - β 4 2 := by linarith
  have H := H (Z 0 3) (Z 0 4) (Z 1 2) (Z 2 3) (Z 2 4)
  have hp := hrow 0 (by simp)
  have hq := hrow 2 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [betaCase_const] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 1 (by simp)
    have k1 := hrow' t 3 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x10 := hext t 1 (by simp) 0 (by simp)
    have x12 := hext t 1 (by simp) 2 (by simp)
    have x30 := hext t 3 (by simp) 0 (by simp)
    have x32 := hext t 3 (by simp) 2 (by simp)
    have x40 := hext t 4 (by simp) 0 (by simp)
    have x42 := hext t 4 (by simp) 2 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d02, d10, d11, d20, d22]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `03`. -/
theorem localFiveTerm_zero_three (hb : 0 < b) (hβ : IsMoveShape β 1 2 4 0 3) :
    LocalFiveTerm b β 1 1 2 4 0 3 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e04 e12 e13 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e04 e12 e13 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_zero_three (b := b) hb (A₁ := 1 - β 1 0) (A₂ := 1 - β 2 0) (A₄ := 1 - β 4 0)
      (C₂ := β 2 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = 0 + β 1 0 + β 2 0 := by linarith
  have d01 : β 0 1 = 1 - β 4 0 + β 2 2 - β 4 2 := by linarith
  have d02 : β 0 2 = 0 - β 1 0 - β 2 0 + β 4 0 - β 2 2 + β 4 2 := by linarith
  have d11 : β 1 1 = 1 + β 2 0 + β 2 2 - β 4 2 := by linarith
  have d12 : β 1 2 = 0 - β 1 0 - β 2 0 - β 2 2 + β 4 2 := by linarith
  have d21 : β 2 1 = 1 - β 2 0 - β 2 2 := by linarith
  have d30 : β 3 0 = 0 + β 2 0 + β 4 0 := by linarith
  have d31 : β 3 1 = 1 + β 1 0 - β 4 0 - β 4 2 := by linarith
  have d32 : β 3 2 = 0 - β 1 0 - β 2 0 + β 4 2 := by linarith
  have d41 : β 4 1 = 1 - β 4 0 - β 4 2 := by linarith
  have H := H (Z 0 2) (Z 0 4) (Z 1 3) (Z 2 3) (Z 3 4)
  have hp := hrow 0 (by simp)
  have hq := hrow 3 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [balancedCase_const hb] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 1 (by simp)
    have k1 := hrow' t 2 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x10 := hext t 1 (by simp) 0 (by simp)
    have x13 := hext t 1 (by simp) 3 (by simp)
    have x20 := hext t 2 (by simp) 0 (by simp)
    have x23 := hext t 2 (by simp) 3 (by simp)
    have x40 := hext t 4 (by simp) 0 (by simp)
    have x43 := hext t 4 (by simp) 3 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, inversionPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d02, d12, d30, d32, d41]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `04`. -/
theorem localFiveTerm_zero_four (hb : 0 < b) (hβ : IsMoveShape β 1 2 3 0 4) :
    LocalFiveTerm b β (-1) 1 2 3 0 4 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e12 e13 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e12 e13 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_zero_four (b := b) hb (A₁ := 1 - β 1 0) (A₂ := 1 - β 2 0) (A₃ := 1 - β 3 0)
      (C₂ := β 2 2) (C₃ := β 3 2) (by linarith) (by linarith) (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = 0 + β 1 0 + β 2 0 := by linarith
  have d01 : β 0 1 = -1 - β 1 0 + β 3 0 + β 2 2 + β 3 2 := by linarith
  have d02 : β 0 2 = 2 - β 2 0 - β 3 0 - β 2 2 - β 3 2 := by linarith
  have d11 : β 1 1 = -1 - β 1 0 + β 2 2 + β 3 2 := by linarith
  have d12 : β 1 2 = 2 - β 2 2 - β 3 2 := by linarith
  have d21 : β 2 1 = 1 - β 2 0 - β 2 2 := by linarith
  have d31 : β 3 1 = 1 - β 3 0 - β 3 2 := by linarith
  have d40 : β 4 0 = 0 + β 2 0 + β 3 0 := by linarith
  have d41 : β 4 1 = 1 + β 1 0 - β 3 0 - β 3 2 := by linarith
  have d42 : β 4 2 = 0 - β 1 0 - β 2 0 + β 3 2 := by linarith
  have H := H (Z 0 2) (Z 0 3) (Z 1 4) (Z 2 4) (Z 3 4)
  have hp := hrow 0 (by simp)
  have hq := hrow 4 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [balancedCase_const hb] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 1 (by simp)
    have k1 := hrow' t 2 (by simp)
    have k2 := hrow' t 3 (by simp)
    have x10 := hext t 1 (by simp) 0 (by simp)
    have x14 := hext t 1 (by simp) 4 (by simp)
    have x20 := hext t 2 (by simp) 0 (by simp)
    have x24 := hext t 2 (by simp) 4 (by simp)
    have x30 := hext t 3 (by simp) 0 (by simp)
    have x34 := hext t 3 (by simp) 4 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, inversionPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d02, d11, d12, d21, d31, d40, d42]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `12`. -/
theorem localFiveTerm_one_two (hb : 0 < b) (hβ : IsMoveShape β 0 3 4 1 2) :
    LocalFiveTerm b β 1 0 3 4 1 2 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e13 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e13 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_one_two (b := b) hb (A₃ := 1 - β 3 0) (A₄ := 1 - β 4 0) (C₀ := β 0 2)
      (C₃ := β 3 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = 2 - β 3 2 - β 4 2 := by linarith
  have d01 : β 0 1 = -1 - β 0 2 + β 3 2 + β 4 2 := by linarith
  have d10 : β 1 0 = 2 - β 3 0 - β 4 0 - β 3 2 - β 4 2 := by linarith
  have d11 : β 1 1 = -1 + β 3 0 - β 0 2 + β 3 2 + β 4 2 := by linarith
  have d12 : β 1 2 = 0 + β 4 0 + β 0 2 := by linarith
  have d20 : β 2 0 = 0 + β 3 0 + β 4 0 := by linarith
  have d21 : β 2 1 = 1 - β 3 0 + β 0 2 - β 3 2 := by linarith
  have d22 : β 2 2 = 0 - β 4 0 - β 0 2 + β 3 2 := by linarith
  have d31 : β 3 1 = 1 - β 3 0 - β 3 2 := by linarith
  have d41 : β 4 1 = 1 - β 4 0 - β 4 2 := by linarith
  have H := H (Z 0 2) (Z 1 3) (Z 1 4) (Z 2 3) (Z 2 4)
  have hp := hrow 1 (by simp)
  have hq := hrow 2 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [betaCase_const] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 0 (by simp)
    have k1 := hrow' t 3 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x01 := hext t 0 (by simp) 1 (by simp)
    have x02 := hext t 0 (by simp) 2 (by simp)
    have x31 := hext t 3 (by simp) 1 (by simp)
    have x32 := hext t 3 (by simp) 2 (by simp)
    have x41 := hext t 4 (by simp) 1 (by simp)
    have x42 := hext t 4 (by simp) 2 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d01, d10, d12, d20, d22, d31, d41]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `13`. -/
theorem localFiveTerm_one_three (hb : 0 < b) (hβ : IsMoveShape β 0 2 4 1 3) :
    LocalFiveTerm b β (-1) 0 2 4 1 3 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e12 e14 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e12 e14 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_one_three (b := b) hb (A₀ := 1 - β 0 0) (A₂ := 1 - β 2 0) (A₄ := 1 - β 4 0)
      (C₂ := β 2 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d01 : β 0 1 = 1 + β 4 0 - β 2 2 + β 4 2 := by linarith
  have d02 : β 0 2 = 0 - β 0 0 - β 4 0 + β 2 2 - β 4 2 := by linarith
  have d10 : β 1 0 = 0 + β 0 0 + β 2 0 := by linarith
  have d11 : β 1 1 = 1 - β 2 0 - β 2 2 + β 4 2 := by linarith
  have d12 : β 1 2 = 0 - β 0 0 + β 2 2 - β 4 2 := by linarith
  have d21 : β 2 1 = 1 - β 2 0 - β 2 2 := by linarith
  have d30 : β 3 0 = 0 + β 2 0 + β 4 0 := by linarith
  have d31 : β 3 1 = 1 - β 0 0 - β 2 0 - β 4 0 - β 4 2 := by linarith
  have d32 : β 3 2 = 0 + β 0 0 + β 4 2 := by linarith
  have d41 : β 4 1 = 1 - β 4 0 - β 4 2 := by linarith
  have H := H (Z 0 3) (Z 1 2) (Z 1 4) (Z 2 3) (Z 3 4)
  have hp := hrow 1 (by simp)
  have hq := hrow 3 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [balancedCase_const hb] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 0 (by simp)
    have k1 := hrow' t 2 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x01 := hext t 0 (by simp) 1 (by simp)
    have x03 := hext t 0 (by simp) 3 (by simp)
    have x21 := hext t 2 (by simp) 1 (by simp)
    have x23 := hext t 2 (by simp) 3 (by simp)
    have x41 := hext t 4 (by simp) 1 (by simp)
    have x43 := hext t 4 (by simp) 3 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, inversionPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d02, d10, d12, d21, d30, d32]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `14`. -/
theorem localFiveTerm_one_four (hb : 0 < b) (hβ : IsMoveShape β 0 2 3 1 4) :
    LocalFiveTerm b β 1 0 2 3 1 4 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e12 e13 e23 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e12 e13 e23 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_one_four (b := b) hb (A₀ := 1 - β 0 0) (A₂ := 1 - β 2 0) (A₃ := 1 - β 3 0)
      (C₂ := β 2 2) (C₃ := β 3 2) (by linarith) (by linarith) (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d01 : β 0 1 = 1 - β 0 0 - β 2 0 - β 3 0 - β 2 2 - β 3 2 := by linarith
  have d02 : β 0 2 = 0 + β 2 0 + β 3 0 + β 2 2 + β 3 2 := by linarith
  have d10 : β 1 0 = 0 + β 0 0 + β 2 0 := by linarith
  have d11 : β 1 1 = 1 - β 0 0 - β 2 0 - β 2 2 - β 3 2 := by linarith
  have d12 : β 1 2 = 0 + β 2 2 + β 3 2 := by linarith
  have d21 : β 2 1 = 1 - β 2 0 - β 2 2 := by linarith
  have d31 : β 3 1 = 1 - β 3 0 - β 3 2 := by linarith
  have d40 : β 4 0 = 0 + β 2 0 + β 3 0 := by linarith
  have d41 : β 4 1 = 1 - β 0 0 - β 2 0 - β 3 0 - β 3 2 := by linarith
  have d42 : β 4 2 = 0 + β 0 0 + β 3 2 := by linarith
  have H := H (Z 0 4) (Z 1 2) (Z 1 3) (Z 2 4) (Z 3 4)
  have hp := hrow 1 (by simp)
  have hq := hrow 4 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [balancedCase_const hb] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 0 (by simp)
    have k1 := hrow' t 2 (by simp)
    have k2 := hrow' t 3 (by simp)
    have x01 := hext t 0 (by simp) 1 (by simp)
    have x04 := hext t 0 (by simp) 4 (by simp)
    have x21 := hext t 2 (by simp) 1 (by simp)
    have x24 := hext t 2 (by simp) 4 (by simp)
    have x31 := hext t 3 (by simp) 1 (by simp)
    have x34 := hext t 3 (by simp) 4 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, inversionPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d01, d02, d10, d12, d40, d42]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `23`. -/
theorem localFiveTerm_two_three (hb : 0 < b) (hβ : IsMoveShape β 0 1 4 2 3) :
    LocalFiveTerm b β 1 0 1 4 2 3 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e12 e13 e14 e24 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e12 e13 e14 e24 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_two_three (b := b) hb (A₀ := 1 - β 0 0) (A₁ := 1 - β 1 0) (C₀ := β 0 2)
      (C₁ := β 1 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d01 : β 0 1 = 1 - β 0 0 - β 0 2 := by linarith
  have d11 : β 1 1 = 1 - β 1 0 - β 1 2 := by linarith
  have d20 : β 2 0 = 0 + β 0 0 + β 1 0 := by linarith
  have d21 : β 2 1 = 1 - β 1 0 - β 1 2 + β 4 2 := by linarith
  have d22 : β 2 2 = 0 - β 0 0 + β 1 2 - β 4 2 := by linarith
  have d30 : β 3 0 = 2 - β 0 0 - β 1 0 - β 0 2 - β 1 2 := by linarith
  have d31 : β 3 1 = -1 + β 1 0 + β 0 2 + β 1 2 - β 4 2 := by linarith
  have d32 : β 3 2 = 0 + β 0 0 + β 4 2 := by linarith
  have d40 : β 4 0 = 2 - β 0 2 - β 1 2 := by linarith
  have d41 : β 4 1 = -1 + β 0 2 + β 1 2 - β 4 2 := by linarith
  have H := H (Z 0 3) (Z 1 2) (Z 1 3) (Z 2 4) (Z 3 4)
  have hp := hrow 2 (by simp)
  have hq := hrow 3 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [betaCase_const] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 0 (by simp)
    have k1 := hrow' t 1 (by simp)
    have k2 := hrow' t 4 (by simp)
    have x02 := hext t 0 (by simp) 2 (by simp)
    have x03 := hext t 0 (by simp) 3 (by simp)
    have x12 := hext t 1 (by simp) 2 (by simp)
    have x13 := hext t 1 (by simp) 3 (by simp)
    have x42 := hext t 4 (by simp) 2 (by simp)
    have x43 := hext t 4 (by simp) 3 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d01, d11, d20, d22, d30, d32, d40, d41]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

/-- The identity of the edge `24`. -/
theorem localFiveTerm_two_four (hb : 0 < b) (hβ : IsMoveShape β 0 1 3 2 4) :
    LocalFiveTerm b β 1 0 1 3 2 4 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e34 := hedge 3 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e12 e13 e14 e23 e34
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e12 e13 e14 e23 e34
  have p00 := hpos 0 0
  have p01 := hpos 0 1
  have p02 := hpos 0 2
  have s0 := hsum 0
  have p10 := hpos 1 0
  have p11 := hpos 1 1
  have p12 := hpos 1 2
  have s1 := hsum 1
  have p20 := hpos 2 0
  have p21 := hpos 2 1
  have p22 := hpos 2 2
  have s2 := hsum 2
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have H := fiveTerm_two_four (b := b) hb (A₀ := 1 - β 0 0) (A₁ := 1 - β 1 0) (C₀ := β 0 2)
      (C₁ := β 1 2) (C₃ := β 3 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d01 : β 0 1 = 1 - β 0 0 - β 0 2 := by linarith
  have d11 : β 1 1 = 1 - β 1 0 - β 1 2 := by linarith
  have d20 : β 2 0 = 0 + β 0 0 + β 1 0 := by linarith
  have d21 : β 2 1 = 1 - β 0 0 - β 1 0 - β 1 2 - β 3 2 := by linarith
  have d22 : β 2 2 = 0 + β 1 2 + β 3 2 := by linarith
  have d30 : β 3 0 = 0 + β 0 0 + β 1 0 + β 0 2 + β 1 2 := by linarith
  have d31 : β 3 1 = 1 - β 0 0 - β 1 0 - β 0 2 - β 1 2 - β 3 2 := by linarith
  have d40 : β 4 0 = 0 + β 0 2 + β 1 2 := by linarith
  have d41 : β 4 1 = 1 - β 0 0 - β 0 2 - β 1 2 - β 3 2 := by linarith
  have d42 : β 4 2 = 0 + β 0 0 + β 3 2 := by linarith
  have H := H (Z 0 4) (Z 1 2) (Z 1 4) (Z 2 3) (Z 3 4)
  have hp := hrow 2 (by simp)
  have hq := hrow 4 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z03 := hZ 0 3
  have z04 := hZ 0 4
  have z12 := hZ 1 2
  have z13 := hZ 1 3
  have z14 := hZ 1 4
  have z23 := hZ 2 3
  have z24 := hZ 2 4
  have z34 := hZ 3 4
  simp only [tetCore, faceRow, succAbove_five] at hp hq ⊢
  rw [betaCase_const] at H
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · have h_t := ht t
    have k0 := hrow' t 0 (by simp)
    have k1 := hrow' t 1 (by simp)
    have k2 := hrow' t 3 (by simp)
    have x02 := hext t 0 (by simp) 2 (by simp)
    have x04 := hext t 0 (by simp) 4 (by simp)
    have x12 := hext t 1 (by simp) 2 (by simp)
    have x14 := hext t 1 (by simp) 4 (by simp)
    have x32 := hext t 3 (by simp) 2 (by simp)
    have x34 := hext t 3 (by simp) 4 (by simp)
    have w01 := hZ' t 0 1
    have w02 := hZ' t 0 2
    have w03 := hZ' t 0 3
    have w04 := hZ' t 0 4
    have w12 := hZ' t 1 2
    have w13 := hZ' t 1 3
    have w14 := hZ' t 1 4
    have w23 := hZ' t 2 3
    have w24 := hZ' t 2 4
    have w34 := hZ' t 3 4
    simp only [faceRow, succAbove_five] at k0 k1 k2
    simp (decide := true) only [if_true, if_false]
    congr 1
    · congr 1 <;> congr 1 <;> linarith
    · congr 1 <;> linarith
  · simp (decide := true) only [if_true]
    congr 1
    · congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d20, d22, d30, d31, d40, d42]
      field_simp
      ring
    · congr 1 <;> congr 1 <;> linarith

end QuantumTeichmuller
