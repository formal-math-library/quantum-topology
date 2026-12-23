/-
The local five-term identity at the edge from the fourth to the fifth point.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.FiveTermContinuation

/-!
# The local five-term identity at the last edge

At the edge `34` of the shaped 3-2 move the variables of the faces around the edge enter the three
weights by a phase only.  Here the free variable is that of the face common to the other two
tetrahedra: the integral of the product of their weights is a beta integral, and is a phase times
the product of the three weights.

## Main results

* `QuantumTeichmuller.integral_fiveTerm_last`
-/

open MeasureTheory Complex StateIntegral Filter Topology
open QuantumTeichmuller.OrderedTriangulation
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- The beta integral of the edge `34`. -/
theorem fiveTerm_three_four (hb : 0 < b) {A₃ A₄ C₀ C₃ C₄ : ℝ} (hA₃ : 0 < A₃) (hA₃' : A₃ < 1)
    (hA₄ : 0 < A₄) (hA₄' : A₄ < 1) (hC : 0 < C₃ + C₄) (hC' : C₃ + C₄ < A₃ + A₄) :
    ∀ k y03 y04 y23 y24 : ℝ,
      ∫ t : ℝ, phiNum b A₃ C₃ y03 (t - y23) * phiDen b A₄ C₄ y04 (t - y24) =
        exp (I * (betaPhase b : ℝ)) * (faddeevPhi b 0 ^ 2)⁻¹ *
          exp (I * (π * phiHalfWidth b ^ 2 * (1 - 2 * (C₃ + C₄) * (1 - A₄)) : ℝ)) *
          (phiNum b (1 - C₃ - C₄) C₀ k (y04 - y03) *
            phiDen b (1 - A₃ - A₄ + C₃ + C₄) (1 - A₄ - C₀) k (y04 + y24 - y03 - y23) *
            phiNum b (A₃ + A₄ - 1) (C₃ + C₀ + A₄ - 1) (k + y03) (y24 - y23)) := by
  have key := @integral_pair_eq b hb
  intro k y03 y04 y23 y24
  have hn : faddeevPhi b 0 ^ 2 ≠ 0 := by rw [phi_zero_sq hb]; exact exp_ne_zero _
  rw [key A₃ A₄ (C₃ + C₄) (-y23) (-y24) (y04 - y03) hA₃ hA₃' hA₄ hA₄' hC hC'
    (fun t => numExp b C₃ y03 (t - y23) + denExp b C₄ y04 (t - y24)) _ 1 _
    (fun t => by simp only [numExp, denExp]; push_cast; ring)
    (fun t => by simp only [phiNum, phiDen, exp_add, ← sub_eq_add_neg]; ring) rfl]
  have i1 := phiAt_mul_neg hb (r := y04 + y24 - y03 - y23) (s := -(1 - A₃ - A₄ + C₃ + C₄))
    (by rw [abs_lt]; constructor <;> linarith)
  have i2 := phiAt_mul_neg hb (r := y24 - y23) (s := A₃ + A₄ - 1)
    (by rw [abs_lt]; constructor <;> linarith)
  have i3 := phiAt_mul_neg hb (r := y04 - y03) (s := 1 - C₃ - C₄)
    (by rw [abs_lt]; constructor <;> linarith)
  have n1 : phiAt b (y04 + y24 - y03 - y23) (-(1 - A₃ - A₄ + C₃ + C₄)) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  have n2 : phiAt b (-(y24 - y23)) (-(A₃ + A₄ - 1)) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  have n3 : phiAt b (-(y04 - y03)) (-(1 - C₃ - C₄)) ≠ 0 :=
    phiAt_ne_zero hb (by rw [abs_lt]; constructor <;> linarith)
  rw [show -y24 - -y23 - (y04 - y03) = -(y04 + y24 - y03 - y23) by ring,
    show -y24 - -y23 = -(y24 - y23) by ring, show 1 - A₃ - A₄ = -(A₃ + A₄ - 1) by ring,
    show C₃ + C₄ - 1 = -(1 - C₃ - C₄) by ring,
    show -(A₃ + A₄ - 1) + (C₃ + C₄) = - -(1 - A₃ - A₄ + C₃ + C₄) by ring, mul_one]
  simp only [phiNum, phiDen]
  rw [show -(A₃ + A₄ - 1) + C₃ + C₄ = 1 - A₃ - A₄ + C₃ + C₄ by ring]
  rw [eq_div_of_mul_eq n2 i2, eq_div_of_mul_eq n3 i3]
  field_simp
  rw [neg_neg, mul_comm] at i1
  rw [mul_assoc, i1, mul_left_comm]
  simp only [mul_assoc, ← exp_add]
  congr 2
  simp only [numExp, denExp]
  push_cast
  ring

/-- The five-term identity of the factors at the edge `pq` with the variable of the inner face of
the two tetrahedra free, for the orientation `σ`. -/
def LocalDualTerm (b : ℝ) (β : Fin 5 → Fin 3 → ℝ) (σ : ℤˣ) (a a' a'' p q : Fin 5) : Prop :=
  ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
    (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
    (∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s) →
    (∀ t, Z' t p q = t) → (∀ r ∈ [a, a', a''], faceRow r Z = 0) →
    (∀ t, ∀ r ∈ [p, q], faceRow r (Z' t) = 0) →
    ∫ t : ℝ, tetCore b β (σ * (-1) ^ (p : ℕ)) p (Z' t) *
        tetCore b β (σ * (-1) ^ (q : ℕ)) q (Z' t) =
      exp (I * (-localPhase b β σ a a' a'' p q : ℝ)) *
        (tetCore b β (-σ * (-1) ^ (a : ℕ)) a Z * tetCore b β (-σ * (-1) ^ (a' : ℕ)) a' Z *
          tetCore b β (-σ * (-1) ^ (a'' : ℕ)) a'' Z)

/-- The identity of the edge `34`. -/
theorem localDualTerm_three_four (hb : 0 < b) {β : Fin 5 → Fin 3 → ℝ}
    (hβ : IsMoveShape β 0 1 2 3 4) : LocalDualTerm b β 1 0 1 2 3 4 := by
  obtain ⟨hpos, hsum, h2, hedge⟩ := hβ
  have e01 := hedge 0 1 (by decide) (by decide)
  have e02 := hedge 0 2 (by decide) (by decide)
  have e03 := hedge 0 3 (by decide) (by decide)
  have e04 := hedge 0 4 (by decide) (by decide)
  have e12 := hedge 1 2 (by decide) (by decide)
  have e13 := hedge 1 3 (by decide) (by decide)
  have e14 := hedge 1 4 (by decide) (by decide)
  have e23 := hedge 2 3 (by decide) (by decide)
  have e24 := hedge 2 4 (by decide) (by decide)
  simp (disch := decide) only [fiveAngle_eq_oppositeIndex] at h2 e01 e02 e03 e04 e12 e13 e14 e23 e24
  norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def] at h2 e01 e02 e03 e04 e12 e13 e14 e23 e24
  have p30 := hpos 3 0
  have p31 := hpos 3 1
  have p32 := hpos 3 2
  have s3 := hsum 3
  have p40 := hpos 4 0
  have p41 := hpos 4 1
  have p42 := hpos 4 2
  have s4 := hsum 4
  have s0 := hsum 0
  have s1 := hsum 1
  have s2 := hsum 2
  have H := fiveTerm_three_four (b := b) hb (A₃ := 1 - β 3 0) (A₄ := 1 - β 4 0) (C₀ := β 0 2)
      (C₃ := β 3 2) (C₄ := β 4 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have d00 : β 0 0 = β 3 2 + β 4 2 := by linarith
  have d10 : β 1 0 = 2 - β 3 0 - β 4 0 - β 3 2 - β 4 2 := by linarith
  have d12 : β 1 2 = β 4 0 - β 0 2 := by linarith
  have d20 : β 2 0 = β 3 0 + β 4 0 := by linarith
  have d22 : β 2 2 = β 3 2 - β 4 0 + β 0 2 := by linarith
  have d01 : β 0 1 = 1 - β 3 2 - β 4 2 - β 0 2 := by linarith
  have d11 : β 1 1 = β 3 0 + β 3 2 + β 4 2 + β 0 2 - 1 := by linarith
  have d21 : β 2 1 = 1 - β 3 0 - β 3 2 - β 0 2 := by linarith
  have H := H (Z 0 1) (Z 0 3) (Z 0 4) (Z 2 3) (Z 2 4)
  have r0 := hrow 0 (by simp)
  have r1 := hrow 1 (by simp)
  have r2 := hrow 2 (by simp)
  have z01 := hZ 0 1
  have z02 := hZ 0 2
  have z12 := hZ 1 2
  have q3 := hrow' 0 3 (by simp)
  have q4 := hrow' 0 4 (by simp)
  have x03 := fun t => hext t 0 (by simp) 3 (by simp)
  have x04 := fun t => hext t 0 (by simp) 4 (by simp)
  have x13 := fun t => hext t 1 (by simp) 3 (by simp)
  have x14 := fun t => hext t 1 (by simp) 4 (by simp)
  have x23 := fun t => hext t 2 (by simp) 3 (by simp)
  have x24 := fun t => hext t 2 (by simp) 4 (by simp)
  simp only [faceRow, succAbove_five, hZ' _ 3 0, hZ' _ 3 1, hZ' _ 3 2, hZ' _ 4 0, hZ' _ 4 1,
    hZ' _ 4 2, x03, x04, x13, x14, x23, x24] at r0 r1 r2 q3 q4
  simp only [tetCore, succAbove_five, hZ' _ 3 0, hZ' _ 3 2, hZ' _ 4 0, hZ' _ 4 2, hZ' _ 4 3, ht,
    x03, x04, x23, x24]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (H.trans ?_)
  · simp (decide := true) only [if_true, if_false]
  · simp (decide := true) only [if_true, if_false]
    congr 1
    · rw [phi_zero_sq hb, ← exp_neg, ← exp_add, ← exp_add, ← mul_neg, ← mul_add, ← mul_add,
        ← ofReal_neg, ← ofReal_add, ← ofReal_add]
      congr 3
      simp (disch := decide) only [localPhase, levelChange, signedWeightAngle, weightAngle,
        fiveAngle_eq_oppositeIndex, betaPhase, inversionPhase]
      have hh : phiHalfWidth b ≠ 0 := (phiHalfWidth_pos hb).ne'
      norm_num [oppositeIndex, Fin.ext_iff, Fin.lt_def]
      simp only [finThree_arith, d00, d01, d10, d11, d12, d20, d21, d22]
      field_simp
      ring
    · congr 1
      · congr 1 <;> congr 1 <;> linarith
      · congr 1 <;> linarith

/-- The identity for one orientation gives it for the other. -/
theorem LocalDualTerm.neg (hb : 0 < b) {β : Fin 5 → Fin 3 → ℝ} {σ : ℤˣ} {a a' a'' p q : Fin 5}
    (hβ : ∀ r, |1 - β r 0| < 1) (h : LocalDualTerm b β σ a a' a'' p q) :
    LocalDualTerm b β (-σ) a a' a'' p q := by
  intro Z Z' hZ hZ' hext ht hrow hrow'
  have := congrArg (starRingEnd ℂ) (h Z Z' hZ hZ' hext ht hrow hrow')
  rw [← integral_conj] at this
  simpa only [map_mul, conj_tetCore hb (hβ _), neg_mul, neg_neg, ← exp_conj, conj_I, conj_ofReal,
    localPhase_neg, ofReal_neg, mul_neg, map_neg] using this

/-- **The local five-term identity at the edge `34`**, for `b + b⁻¹ = Q > 0`.  If the angles of the
five tetrahedra satisfy the relations of a shaped 3-2 move along this edge `pq`, the product of the
weights of the three tetrahedra around the edge is `exp (-πi(b + b⁻¹)² D / 4)` times the integral
of the product of the weights of the other two over the variable of their common face, with `D` as
in `integral_fiveTerm`. -/
theorem integral_fiveTerm_last {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (σ : ℤˣ) (a a' a'' p q : Fin 5) (ha : a < a') (ha' : a' < a'')
    (hne : [a, a', a'', p, q].Nodup) (h34 : p = 3 ∧ q = 4)
    (α : Fin 5 → Fin 3 → ℝ) (hpos : ∀ r j, 0 < α r j) (hsum : ∀ r, ∑ j, α r j = π)
    (h2π : fiveAngle a p q (α a) + fiveAngle a' p q (α a') + fiveAngle a'' p q (α a'') = 2 * π)
    (hedge : ∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      fiveAngle a i j (α a) + fiveAngle a' i j (α a') + fiveAngle a'' i j (α a'') =
        fiveAngle p i j (α p) + fiveAngle q i j (α q)) :
    let W : ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun e r Z =>
      tetrahedralFactor b e (α r 0 / π) (α r 2 / π) fun k => Z r (r.succAbove k)
    let eq : Fin 5 → (Fin 5 → Fin 5 → ℝ) → Prop := fun r Z =>
      Z r (r.succAbove 0) - Z r (r.succAbove 1) + Z r (r.succAbove 2) = 0
    let d : Fin 5 → Fin 3 → ℝ := fun r j =>
      (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (α r (j + 1) - α r (j - 1))
    let D : ℝ := (6 * π)⁻¹ *
      (fiveAngle a p q (d a) + fiveAngle a' p q (d a') + fiveAngle a'' p q (d a''))
    ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
      (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
      (∀ t, ∀ r ∈ [a, a', a''], ∀ s ∈ [p, q], Z' t r s = Z r s) →
      (∀ t, Z' t p q = t) → (∀ r ∈ [a, a', a''], eq r Z) →
      (∀ t, ∀ r ∈ [p, q], eq r (Z' t)) →
      W (-σ * (-1) ^ (a : ℕ)) a Z * W (-σ * (-1) ^ (a' : ℕ)) a' Z *
          W (-σ * (-1) ^ (a'' : ℕ)) a'' Z =
        exp (-(π * I * D * (b + b⁻¹) ^ 2 / 4)) *
          ∫ t, W (σ * (-1) ^ (p : ℕ)) p (Z' t) * W (σ * (-1) ^ (q : ℕ)) q (Z' t) := by
  have key : ∀ a a' a'' p q : Fin 5, a < a' → a' < a'' → [a, a', a'', p, q].Nodup →
      p = 3 ∧ q = 4 → a = 0 ∧ a' = 1 ∧ a'' = 2 := by decide +kernel
  obtain ⟨rfl, rfl, rfl⟩ := key a a' a'' p q ha ha' hne h34
  obtain ⟨rfl, rfl⟩ := h34
  intro W eq d D Z Z' hZ hZ' hext ht hrow hrow'
  have ha3 : ∀ r, 0 < α r 0 / π ∧ 0 ≤ α r 2 / π ∧ α r 0 / π + α r 2 / π ≤ 1 ∧ α r 0 / π ≤ 1 :=
    fun r => by
      have h1 := hsum r
      rw [Fin.sum_univ_three] at h1
      refine ⟨div_pos (hpos r 0) Real.pi_pos, (div_pos (hpos r 2) Real.pi_pos).le, ?_, ?_⟩
      · rw [← add_div, div_le_one Real.pi_pos]; linarith [hpos r 1]
      · rw [div_le_one Real.pi_pos]; linarith [hpos r 1, hpos r 2]
  -- the identity for a positive parameter
  have hreal : ∀ x : ℝ, 0 < x →
      let W : ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun e r Z =>
        tetrahedralFactor (x : ℂ) e (α r 0 / π) (α r 2 / π) fun k => Z r (r.succAbove k)
      W (-σ * (-1) ^ ((0 : Fin 5) : ℕ)) 0 Z * W (-σ * (-1) ^ ((1 : Fin 5) : ℕ)) 1 Z *
          W (-σ * (-1) ^ ((2 : Fin 5) : ℕ)) 2 Z =
        exp (-(π * I * D * ((x : ℂ) + (x : ℂ)⁻¹) ^ 2 / 4)) *
          ∫ t, W (σ * (-1) ^ ((3 : Fin 5) : ℕ)) 3 (Z' t) *
            W (σ * (-1) ^ ((4 : Fin 5) : ℕ)) 4 (Z' t) := by
    intro x hx W
    have hπ := Real.pi_pos
    set β : Fin 5 → Fin 3 → ℝ := fun r j => α r j / π with hβdef
    have hβ : IsMoveShape β 0 1 2 3 4 := by
      refine ⟨fun r j => div_pos (hpos r j) hπ, fun r => ?_, ?_, fun i j hij hne' => ?_⟩
      · have := hsum r
        rw [Fin.sum_univ_three] at this
        simp only [hβdef]
        field_simp
        linarith
      · simp only [hβdef, fiveAngle_div]
        field_simp
        linarith
      · simp only [hβdef, fiveAngle_div]
        field_simp
        linarith [hedge i j hij hne']
    have hbd : ∀ r, |1 - β r 0| < 1 := fun r => by
      obtain ⟨h, h', -, -⟩ := hβ
      rw [abs_lt]
      constructor <;> linarith [h r 0, h r 1, h r 2, h' r]
    have H : LocalDualTerm x β σ 0 1 2 3 4 := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact localDualTerm_three_four hx hβ
      · exact (localDualTerm_three_four hx hβ).neg hx hbd
    have H := H Z Z' hZ hZ' hext ht hrow hrow'
    have hW : ∀ e r Z, W e r Z = exp (I * (signedWeightAngle x β e r : ℝ)) * tetCore x β e r Z :=
      fun e r Z => tetrahedralFactor_eq_tetCore hx α e r (hbd r) Z
    have hD : D = levelChange β σ 0 1 2 3 4 := by
      have key : ∀ r, fiveAngle r 3 4 (d r) / π = fiveAngle r 3 4 fun j =>
          (((-σ * (-1) ^ (r : ℕ) : ℤˣ) : ℤ) : ℝ) * (β r (j + 1) - β r (j - 1)) := fun r => by
        rw [← fiveAngle_div]
        simp only [d, hβdef, ← sub_div, mul_div_assoc]
      simp only [D, levelChange, ← key]
      field_simp
    have hQ : (x : ℂ) + (x : ℂ)⁻¹ = ((2 * phiHalfWidth x : ℝ) : ℂ) := by
      simp only [phiHalfWidth]; push_cast; ring
    simp only [hW]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => mul_mul_mul_comm _ _ _ _),
      integral_const_mul, H, hD, hQ]
    have he : exp (I * (signedWeightAngle x β (-σ * (-1) ^ ((0 : Fin 5) : ℕ)) 0 : ℝ)) *
        exp (I * (signedWeightAngle x β (-σ * (-1) ^ ((1 : Fin 5) : ℕ)) 1 : ℝ)) *
        exp (I * (signedWeightAngle x β (-σ * (-1) ^ ((2 : Fin 5) : ℕ)) 2 : ℝ)) =
        exp (-(π * I * (levelChange β σ 0 1 2 3 4 : ℝ) *
            ((2 * phiHalfWidth x : ℝ) : ℂ) ^ 2 / 4)) *
          (exp (I * (signedWeightAngle x β (σ * (-1) ^ ((3 : Fin 5) : ℕ)) 3 : ℝ)) *
          exp (I * (signedWeightAngle x β (σ * (-1) ^ ((4 : Fin 5) : ℕ)) 4 : ℝ))) *
          exp (I * (-localPhase x β σ 0 1 2 3 4 : ℝ)) := by
      simp only [← exp_add, localPhase]
      congr 1
      push_cast
      ring
    linear_combination (tetCore x β (-σ * (-1) ^ ((0 : Fin 5) : ℕ)) 0 Z *
      tetCore x β (-σ * (-1) ^ ((1 : Fin 5) : ℕ)) 1 Z *
      tetCore x β (-σ * (-1) ^ ((2 : Fin 5) : ℕ)) 2 Z) * he
  set H : ℂ → ℤˣ → Fin 5 → (Fin 5 → Fin 5 → ℝ) → ℂ := fun c e r Z =>
    holWeight c e (α r 0 / π) (α r 2 / π) (Z r (r.succAbove 3) - Z r (r.succAbove 2))
      (Z r (r.succAbove 0)) with hH
  have hWH : ∀ {c : ℂ} {P : ℝ}, 0 < P → c + c⁻¹ = (P : ℂ) → ∀ e r Z,
      tetrahedralFactor c e (α r 0 / π) (α r 2 / π) (fun k => Z r (r.succAbove k)) = H c e r Z :=
    fun hP hc e r Z => tetrahedralFactor_eq_holWeight hP hc e (ha3 r).1 (ha3 r).2.2.2 _ _
  set rs : Fin 2 → Fin 5 := ![3, 4]
  set es : Fin 2 → ℤˣ := fun i => σ * (-1) ^ (rs i : ℕ)
  set I₂ : ℂ → ℂ := fun c => ∫ t, ∏ i, holWeight c (es i) (α (rs i) 0 / π) (α (rs i) 2 / π)
    (-Z 2 (rs i) + t * 1) (Z 0 (rs i)) with hI₂
  have hIH : ∀ c, I₂ c = ∫ t, H c (σ * (-1) ^ ((3 : Fin 5) : ℕ)) 3 (Z' t) *
      H c (σ * (-1) ^ ((4 : Fin 5) : ℕ)) 4 (Z' t) := fun c => by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show _ = H c (es 0) (rs 0) (Z' t) * H c (es 1) (rs 1) (Z' t)
    have x03 := hext t 0 (by simp) 3 (by simp)
    have x04 := hext t 0 (by simp) 4 (by simp)
    have x23 := hext t 2 (by simp) 3 (by simp)
    have x24 := hext t 2 (by simp) 4 (by simp)
    simp only [Fin.prod_univ_two, hH, rs, Matrix.cons_val_zero, Matrix.cons_val_one, succAbove_five,
      hZ' t 3 0, hZ' t 3 2, hZ' t 4 0, hZ' t 4 2, hZ' t 4 3, x03, x04, x23, x24, ht]
    ring_nf
  set F : ℂ → ℂ := fun c => exp (-(π * I * D * (c + c⁻¹) ^ 2 / 4)) * I₂ c with hF
  set G : ℂ → ℂ := fun c => H c (-σ * (-1) ^ ((0 : Fin 5) : ℕ)) 0 Z *
    H c (-σ * (-1) ^ ((1 : Fin 5) : ℕ)) 1 Z * H c (-σ * (-1) ^ ((2 : Fin 5) : ℕ)) 2 Z with hG
  have hFG : ∀ x : ℝ, 0 < x → F x = G x := fun x hx => by
    have key := hreal x hx
    have hc : (x : ℂ) + (x : ℂ)⁻¹ = ((x + x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only [hWH (by positivity : 0 < x + x⁻¹) hc] at key
    simp only [hF, hG, hIH]
    exact key.symm
  have hne1 : I₂ 1 ≠ 0 := by
    have h1 := hFG 1 one_pos
    rw [ofReal_one] at h1
    refine right_ne_zero_of_mul (a := exp (-(π * I * D * (1 + 1⁻¹) ^ 2 / 4))) ?_
    refine ne_of_eq_of_ne h1 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) <;>
    exact holWeight_ne_zero _ _ _ _ _ _
  set U : Set ℂ := {c | 0 < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hFa : AnalyticOnNhd ℂ F U := DifferentiableOn.analyticOnNhd (fun c hc => by
    have hne := AndersenKashaev.ne_zero_of_re_pos (show 0 < c.re from hc)
    exact (DifferentiableAt.mul (by fun_prop (disch := assumption))
      (differentiableAt_integral_prod_holWeight es (fun i => -Z 2 (rs i)) (fun _ => 1)
        (fun i _ => Z 0 (rs i)) (fun i => continuous_const) (fun i => (ha3 _).1)
        (fun i => (ha3 _).2.1) (fun i => (ha3 _).2.2.1) hne1 hc)).differentiableWithinAt) hU
  have hGa : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd (fun c hc => by
    refine DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_) <;>
    exact differentiableAt_holWeight hc _ (ha3 _).1 (ha3 _).2.2.2 _ _ _) hU
  have hfreq : ∃ᶠ c in 𝓝[≠] (1 : ℂ), F c = G c := by
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝[≠] (1 : ℂ))).frequently
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun r hr =>
          hFG _ (add_pos one_pos hr)).frequently
    · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  have key := hFa.eqOn_of_preconnected_of_frequently_eq hGa
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hfreq (AndersenKashaev.parameter_cases hQ hb).1
  simp only [W, hWH hQ hb]
  rw [← hIH]
  exact key.symm

end QuantumTeichmuller
