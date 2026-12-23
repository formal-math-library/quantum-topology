/-
The half turn of the standard closed surface of genus `g` about its axis: an involution with
`2 g + 2` fixed points whose orbit space is a sphere.
-/
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.Topology.InvolutionQuotient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected

/-!
# The half turn of the standard surface of genus `g`

The standard surface `Surface.standard g` is cut out of `ℝ³` by
`z² = (1 - x² - y²) · ∏ᵢ ((x - cᵢ)² + y² - r²)`, an equation in `x`, `y²` and `z²`.  The rotation
by the angle `π` about the first coordinate axis, `(x, y, z) ↦ (x, -y, -z)`, therefore maps the
surface to itself.  This file counts its fixed points and proves that its orbit space is a
sphere, for every genus.

Write `μ = 1 - x² - y²` and `lam = y² · ∏ᵢ ((x - cᵢ)² + y² - r²)`.  On the surface both are
nonnegative, `z² · y² = lam · μ`, and so `((lam - μ) / (lam + μ), 2 y z / (lam + μ))` is a point
of the unit circle, unchanged by the rotation.  Along the arc of the surface over a fixed `x`
with `|x| < 1` the first of these two numbers increases strictly with `y²`, from `-1` to `1`.
Hence `(x, y, z) ↦ (x, √(1 - x²) · (lam - μ) / (lam + μ), √(1 - x²) · 2 y z / (lam + μ))` is a
continuous map of the surface onto the unit sphere whose fibres are exactly the orbits of the
rotation; the surface being compact, it is a quotient map.

## Main results

* `Surface.Hyperelliptic.standardRot g`: the rotation, as a homeomorphism of `standard g`.
* `Surface.Hyperelliptic.exists_isQuotientMap_standardRot`: its orbit space is the 2-sphere.
* `Surface.Hyperelliptic.ncard_fixedPoints_standardRot`: it has exactly `2 g + 2` fixed points,
  the points `(±1, 0, 0)` and `(cᵢ ± r, 0, 0)`.
-/

open scoped BigOperators

noncomputable section

namespace Surface

namespace Hyperelliptic

/-! ### The two invariants `lam` and `μ` -/

/-- The invariant `lam = y² · ∏ᵢ ((x - cᵢ)² + y² - r²)` of the rotation. -/
def stdLam (g : ℕ) (x y : ℝ) : ℝ := y ^ 2 * ∏ i : Fin g, standardHole g i x (y ^ 2)

/-- The invariant `μ = 1 - x² - y²` of the rotation. -/
def stdMu (x y : ℝ) : ℝ := 1 - x ^ 2 - y ^ 2

/-- On the surface, `μ ≥ 0`. -/
theorem stdMu_nonneg {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) : 0 ≤ stdMu x y :=
  h.disc_nonneg

/-- On the surface, `lam ≥ 0`. -/
theorem stdLam_nonneg {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) : 0 ≤ stdLam g x y :=
  mul_nonneg (sq_nonneg y) h.prod_nonneg

/-- On the surface, `(y z)² = lam · μ`. -/
theorem sq_mul_eq_stdLam_mul_stdMu {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) :
    (y * z) ^ 2 = stdLam g x y * stdMu x y := by
  unfold StandardEq at h
  unfold stdLam stdMu
  rw [mul_pow, h]; ring

/-- On the surface, `lam + μ` vanishes only at the two points `(±1, 0, 0)`. -/
theorem eq_zero_of_stdLam_add_stdMu_eq_zero {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z)
    (hden : stdLam g x y + stdMu x y = 0) : x ^ 2 = 1 ∧ y = 0 ∧ z = 0 := by
  have h1 := stdLam_nonneg h
  have h2 := stdMu_nonneg h
  have hmu : stdMu x y = 0 := by linarith
  have hlam : stdLam g x y = 0 := by linarith
  have hp : 0 < ∏ i : Fin g, standardHole g i x (y ^ 2) :=
    prod_standardHole_pos_of_disc_nonpos (sq_nonneg y) hmu.le
  have hy : y = 0 := by
    unfold stdLam at hlam
    rcases mul_eq_zero.1 hlam with h0 | h0
    · exact pow_eq_zero_iff (by norm_num) |>.1 h0
    · exact absurd h0 hp.ne'
  have hz : z = 0 := by
    unfold StandardEq at h
    unfold stdMu at hmu
    rw [hmu, zero_mul] at h
    exact pow_eq_zero_iff (by norm_num) |>.1 h
  refine ⟨?_, hy, hz⟩
  unfold stdMu at hmu
  rw [hy] at hmu
  linarith

/-- On the surface and over `|x| < 1`, `lam + μ > 0`. -/
theorem stdLam_add_stdMu_pos {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) (hx : x ^ 2 < 1) :
    0 < stdLam g x y + stdMu x y := by
  have h1 := stdLam_nonneg h
  have h2 := stdMu_nonneg h
  rcases (add_nonneg h1 h2).lt_or_eq with h3 | h3
  · exact h3
  · exact absurd (eq_zero_of_stdLam_add_stdMu_eq_zero h h3.symm).1 hx.ne

/-! ### The point of the circle attached to a point of the surface -/

/-- The first coordinate `(lam - μ) / (lam + μ)` of the point of the unit circle attached to a
point of the surface. -/
def stdCos (g : ℕ) (x y : ℝ) : ℝ := (stdLam g x y - stdMu x y) / (stdLam g x y + stdMu x y)

/-- The second coordinate `2 y z / (lam + μ)` of the point of the unit circle attached to a
point of the surface. -/
def stdSin (g : ℕ) (x y z : ℝ) : ℝ := 2 * y * z / (stdLam g x y + stdMu x y)

/-- `stdCos` does not see the sign of `y`. -/
theorem stdCos_neg (g : ℕ) (x y : ℝ) : stdCos g x (-y) = stdCos g x y := by
  unfold stdCos stdLam stdMu; rw [neg_sq]

/-- `stdSin` is unchanged when `y` and `z` both change sign. -/
theorem stdSin_neg (g : ℕ) (x y z : ℝ) : stdSin g x (-y) (-z) = stdSin g x y z := by
  unfold stdSin stdLam stdMu; rw [neg_sq]; ring

/-- On the surface, `|stdCos| ≤ 1` (also where `lam + μ = 0`, by the convention `a / 0 = 0`). -/
theorem abs_stdCos_le_one {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) :
    |stdCos g x y| ≤ 1 := by
  have h1 := stdLam_nonneg h
  have h2 := stdMu_nonneg h
  unfold stdCos
  rw [abs_div, abs_of_nonneg (add_nonneg h1 h2)]
  apply div_le_one_of_le₀ _ (add_nonneg h1 h2)
  rw [abs_le]; constructor <;> linarith

/-- On the surface, `|stdSin| ≤ 1`. -/
theorem abs_stdSin_le_one {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z) :
    |stdSin g x y z| ≤ 1 := by
  have h1 := stdLam_nonneg h
  have h2 := stdMu_nonneg h
  have h3 := sq_mul_eq_stdLam_mul_stdMu h
  unfold stdSin
  rw [abs_div, abs_of_nonneg (add_nonneg h1 h2)]
  apply div_le_one_of_le₀ _ (add_nonneg h1 h2)
  apply abs_le_of_sq_le_sq _ (add_nonneg h1 h2)
  nlinarith [sq_nonneg (stdLam g x y - stdMu x y)]

/-- On the surface, away from the two points where `lam + μ = 0`, the pair
`(stdCos, stdSin)` lies on the unit circle. -/
theorem stdCos_sq_add_stdSin_sq {g : ℕ} {x y z : ℝ} (h : StandardEq g x y z)
    (hden : stdLam g x y + stdMu x y ≠ 0) : stdCos g x y ^ 2 + stdSin g x y z ^ 2 = 1 := by
  have h3 := sq_mul_eq_stdLam_mul_stdMu h
  unfold stdCos stdSin
  field_simp
  nlinarith

/-- Along the arc of the surface over a fixed `x`, `stdCos` increases strictly with `y²`. -/
theorem stdCos_lt {g : ℕ} {x y z y' z' : ℝ} (h : StandardEq g x y z)
    (h' : StandardEq g x y' z') (hyy : y ^ 2 < y' ^ 2) : stdCos g x y < stdCos g x y' := by
  have hl := stdLam_nonneg h
  have hm' := stdMu_nonneg h'
  have hmm : stdMu x y' < stdMu x y := by unfold stdMu; linarith
  have hprod : ∏ i : Fin g, standardHole g i x (y ^ 2) ≤
      ∏ i : Fin g, standardHole g i x (y' ^ 2) := by
    apply Finset.prod_le_prod
    · intro i _; exact h.standardHole_nonneg i
    · intro i _
      have := standardHole_add i x (y ^ 2) (y' ^ 2 - y ^ 2)
      rw [add_sub_cancel] at this
      rw [this]; linarith
  have hprod' : 0 < ∏ i : Fin g, standardHole g i x (y' ^ 2) := by
    apply Finset.prod_pos
    intro i _
    have := standardHole_add i x (y ^ 2) (y' ^ 2 - y ^ 2)
    rw [add_sub_cancel] at this
    rw [this]
    linarith [h.standardHole_nonneg i]
  have hy' : 0 < y' ^ 2 := lt_of_le_of_lt (sq_nonneg y) hyy
  have hl' : 0 < stdLam g x y' := mul_pos hy' hprod'
  have hll : stdLam g x y ≤ stdLam g x y' := by
    unfold stdLam
    exact mul_le_mul hyy.le hprod h.prod_nonneg hy'.le
  unfold stdCos
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left hmm hl', mul_le_mul_of_nonneg_right hll hm']

/-- Two points of the surface over the same `x` with `|x| < 1` and with the same point of the
circle are equal or exchanged by the rotation. -/
theorem eq_or_eq_neg_of_stdCos_eq {g : ℕ} {x y z y' z' : ℝ} (h : StandardEq g x y z)
    (h' : StandardEq g x y' z') (hx : x ^ 2 < 1) (hc : stdCos g x y = stdCos g x y')
    (hs : stdSin g x y z = stdSin g x y' z') :
    (y' = y ∧ z' = z) ∨ (y' = -y ∧ z' = -z) := by
  have hyy : y ^ 2 = y' ^ 2 := by
    rcases lt_trichotomy (y ^ 2) (y' ^ 2) with h1 | h1 | h1
    · exact absurd hc (stdCos_lt h h' h1).ne
    · exact h1
    · exact absurd hc (stdCos_lt h' h h1).ne'
  have hzz : z ^ 2 = z' ^ 2 := by
    unfold StandardEq at h h'
    rw [h, h', hyy]
  have hden := stdLam_add_stdMu_pos h hx
  have hlam : stdLam g x y' = stdLam g x y := by unfold stdLam; rw [hyy]
  have hmu : stdMu x y' = stdMu x y := by unfold stdMu; rw [hyy]
  have hyz : y * z = y' * z' := by
    unfold stdSin at hs
    rw [hlam, hmu] at hs
    have := (div_left_inj' hden.ne').1 hs
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hyy.symm with e1 | e1
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz.symm with e2 | e2
    · exact Or.inl ⟨e1, e2⟩
    · by_cases hy : y = 0
      · right
        exact ⟨by rw [e1, hy, neg_zero], e2⟩
      · left
        refine ⟨e1, ?_⟩
        rw [e1, e2] at hyz
        have hz : z = 0 := by
          have : y * (2 * z) = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact absurd h0 hy
          · linarith
        rw [e2, hz, neg_zero]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz.symm with e2 | e2
    · by_cases hy : y = 0
      · left
        exact ⟨by rw [e1, hy, neg_zero], e2⟩
      · right
        refine ⟨e1, ?_⟩
        rw [e1, e2] at hyz
        have hz : z = 0 := by
          have : y * (2 * z) = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact absurd h0 hy
          · linarith
        rw [e2, hz, neg_zero]
    · exact Or.inr ⟨e1, e2⟩

/-- Over every `x` with `|x| < 1`, every point of the unit circle comes from a point of the
surface: `stdCos` runs from `-1` at the lowest admissible `y²` to `1` at `y² = 1 - x²`, and the
sign of `z` is chosen to match that of the second coordinate. -/
theorem exists_standardEq_of_sq_add_sq {g : ℕ} {x C D : ℝ} (hx : x ^ 2 < 1)
    (hCD : C ^ 2 + D ^ 2 = 1) :
    ∃ y z, StandardEq g x y z ∧ stdCos g x y = C ∧ stdSin g x y z = D := by
  -- the lowest admissible value `u₀` of `y²`: the largest of `0` and the `r² - (x - cᵢ)²`
  obtain ⟨u₀, hu₀, hu₀i, hu₀h, hLu₀⟩ : ∃ u₀ : ℝ, 0 ≤ u₀ ∧
      (∀ i : Fin g, 0 ≤ standardHole g i x u₀) ∧ u₀ < 1 - x ^ 2 ∧
      u₀ * ∏ i : Fin g, standardHole g i x u₀ = 0 := by
    obtain ⟨o, -, ho⟩ := Finset.exists_max_image (Finset.univ : Finset (Option (Fin g)))
      (fun o => o.elim 0 fun i => standardRadius g ^ 2 - (x - standardCentre g i) ^ 2)
      ⟨none, Finset.mem_univ _⟩
    have h0 := ho none (Finset.mem_univ _)
    have hi : ∀ i : Fin g, standardRadius g ^ 2 - (x - standardCentre g i) ^ 2 ≤
        o.elim 0 fun i => standardRadius g ^ 2 - (x - standardCentre g i) ^ 2 :=
      fun i => ho (some i) (Finset.mem_univ _)
    refine ⟨o.elim 0 fun i => standardRadius g ^ 2 - (x - standardCentre g i) ^ 2, h0, ?_, ?_, ?_⟩
    · intro i
      unfold standardHole
      linarith [hi i]
    · cases o with
      | none => simpa using hx
      | some j =>
        simp only [Option.elim_some] at h0 ⊢
        have := disc_pos_of_standardHole_nonpos j h0 (x := x) (by unfold standardHole; linarith)
        linarith
    · cases o with
      | none => simp
      | some j =>
        simp only [Option.elim_some]
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        unfold standardHole; ring
  -- facts on the interval `[u₀, 1 - x²]`
  have hhole : ∀ u, u₀ ≤ u → ∀ i : Fin g, 0 ≤ standardHole g i x u := by
    intro u hu i
    have := standardHole_add i x u₀ (u - u₀)
    rw [add_sub_cancel] at this
    rw [this]; linarith [hu₀i i]
  have hL : ∀ u, u₀ ≤ u → 0 ≤ u * ∏ i : Fin g, standardHole g i x u := fun u hu =>
    mul_nonneg (hu₀.trans hu) (Finset.prod_nonneg fun i _ => hhole u hu i)
  have hLtop : 0 < (1 - x ^ 2) * ∏ i : Fin g, standardHole g i x (1 - x ^ 2) :=
    mul_pos (by linarith)
      (prod_standardHole_pos_of_disc_nonpos (by linarith) (by linarith))
  have hden : ∀ u ∈ Set.Icc u₀ (1 - x ^ 2),
      0 < u * ∏ i : Fin g, standardHole g i x u + (1 - x ^ 2 - u) := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · linarith [hL u hu.1]
    · rw [h1]; linarith
  have hcont : ContinuousOn (fun u : ℝ =>
      (u * ∏ i : Fin g, standardHole g i x u - (1 - x ^ 2 - u)) /
        (u * ∏ i : Fin g, standardHole g i x u + (1 - x ^ 2 - u))) (Set.Icc u₀ (1 - x ^ 2)) := by
    apply ContinuousOn.div
    · unfold standardHole; fun_prop
    · unfold standardHole; fun_prop
    · intro u hu; exact (hden u hu).ne'
  have hC : C ∈ Set.Icc ((u₀ * ∏ i : Fin g, standardHole g i x u₀ - (1 - x ^ 2 - u₀)) /
      (u₀ * ∏ i : Fin g, standardHole g i x u₀ + (1 - x ^ 2 - u₀)))
      (((1 - x ^ 2) * ∏ i : Fin g, standardHole g i x (1 - x ^ 2) - (1 - x ^ 2 - (1 - x ^ 2))) /
      ((1 - x ^ 2) * ∏ i : Fin g, standardHole g i x (1 - x ^ 2) +
        (1 - x ^ 2 - (1 - x ^ 2)))) := by
    have hC1 : |C| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg D]
    rw [hLu₀, sub_self, sub_zero, add_zero, div_self hLtop.ne', zero_sub, zero_add,
      neg_div, div_self (by linarith : (1 - x ^ 2 - u₀) ≠ 0)]
    exact abs_le.1 hC1
  obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc hu₀h.le hcont hC
  have hu0 : 0 ≤ u := hu₀.trans hu.1
  have hP : 0 ≤ ∏ i : Fin g, standardHole g i x u := Finset.prod_nonneg fun i _ => hhole u hu.1 i
  have hW : 0 ≤ (1 - x ^ 2 - u) * ∏ i : Fin g, standardHole g i x u :=
    mul_nonneg (by linarith [hu.2]) hP
  have hy : √u ^ 2 = u := Real.sq_sqrt hu0
  set W := (1 - x ^ 2 - u) * ∏ i : Fin g, standardHole g i x u with hWdef
  have key : ∀ z : ℝ, z ^ 2 = W → (0 ≤ D → 0 ≤ z) → (D < 0 → z ≤ 0) →
      StandardEq g x (√u) z ∧ stdCos g x (√u) = C ∧ stdSin g x (√u) z = D := by
    intro z hz hz1 hz2
    have hon : StandardEq g x (√u) z := by
      unfold StandardEq
      rw [hy, hz]
    have hlam : stdLam g x (√u) = u * ∏ i : Fin g, standardHole g i x u := by
      unfold stdLam; rw [hy]
    have hmu : stdMu x (√u) = 1 - x ^ 2 - u := by unfold stdMu; rw [hy]
    have hcos : stdCos g x (√u) = C := by
      unfold stdCos; rw [hlam, hmu]; exact hFu
    refine ⟨hon, hcos, ?_⟩
    have hd := hden u hu
    have hsq := stdCos_sq_add_stdSin_sq hon (by rw [hlam, hmu]; exact hd.ne')
    rw [hcos] at hsq
    have hSD : stdSin g x (√u) z ^ 2 = D ^ 2 := by linarith
    rcases le_or_gt 0 D with hD | hD
    · have hS : 0 ≤ stdSin g x (√u) z := by
        unfold stdSin; rw [hlam, hmu]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg u)) (hz1 hD))
          hd.le
      exact (sq_eq_sq₀ hS hD).1 hSD
    · have hS : stdSin g x (√u) z ≤ 0 := by
        unfold stdSin; rw [hlam, hmu]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Real.sqrt_nonneg u))
            (hz2 hD)) hd.le
      have := (sq_eq_sq₀ (neg_nonneg.2 hS) (neg_nonneg.2 hD.le)).1 (by rw [neg_sq, neg_sq, hSD])
      linarith
  rcases le_or_gt 0 D with hD | hD
  · exact ⟨√u, √W, key (√W) (Real.sq_sqrt hW) (fun _ => Real.sqrt_nonneg W)
      (fun h => absurd hD (not_le.2 h))⟩
  · exact ⟨√u, -√W, key (-√W) (by rw [neg_sq, Real.sq_sqrt hW])
      (fun h => absurd hD (not_lt.2 h)) (fun _ => neg_nonpos.2 (Real.sqrt_nonneg W))⟩

/-! ### The rotation -/

/-- The rotation by the angle `π` about the first coordinate axis of Euclidean 3-space. -/
def rotX : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q 0, -q 1, -q 2]
  invFun q := !₂[q 0, -q 1, -q 2]
  left_inv q := by
    ext i; fin_cases i <;> simp
  right_inv q := by
    ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The rotation about the first axis maps the standard surface to itself. -/
theorem rotX_mem_standard_iff (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard g ↔ rotX q ∈ standard g := by
  simp [standard, rotX]

/-- The rotation by `π` about the first axis, `(x, y, z) ↦ (x, -y, -z)`, as a
self-homeomorphism of the standard surface of genus `g`. -/
def standardRot (g : ℕ) : standard g ≃ₜ standard g :=
  rotX.subtype (rotX_mem_standard_iff g)

/-- The rotation keeps the first coordinate. -/
theorem standardRot_apply_zero (g : ℕ) (p : standard g) :
    (standardRot g p : EuclideanSpace ℝ (Fin 3)) 0 = (p : EuclideanSpace ℝ (Fin 3)) 0 := by
  simp [standardRot, rotX]

/-- The rotation changes the sign of the second coordinate. -/
theorem standardRot_apply_one (g : ℕ) (p : standard g) :
    (standardRot g p : EuclideanSpace ℝ (Fin 3)) 1 = -(p : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp [standardRot, rotX]

/-- The rotation changes the sign of the third coordinate. -/
theorem standardRot_apply_two (g : ℕ) (p : standard g) :
    (standardRot g p : EuclideanSpace ℝ (Fin 3)) 2 = -(p : EuclideanSpace ℝ (Fin 3)) 2 := by
  simp [standardRot, rotX]

/-- The rotation is an involution. -/
theorem standardRot_standardRot (g : ℕ) (p : standard g) :
    standardRot g (standardRot g p) = p := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [standardRot_apply_zero]
  · simp [standardRot_apply_one]
  · simp [standardRot_apply_two]

/-! ### The quotient map onto the sphere -/

/-- The map `(x, y, z) ↦ (x, √(1 - x²) · stdCos, √(1 - x²) · stdSin)` of `ℝ³` to itself. -/
def standardQuotAux (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, √(1 - q 0 ^ 2) * stdCos g (q 0) (q 1), √(1 - q 0 ^ 2) * stdSin g (q 0) (q 1) (q 2)]

/-- The first coordinate of `standardQuotAux g q` is the first coordinate of `q`. -/
theorem standardQuotAux_apply_zero (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    standardQuotAux g q 0 = q 0 := rfl

/-- The second coordinate of `standardQuotAux g q` is `√(1 - x²) · stdCos`, where `x` is the first
coordinate of `q`. -/
theorem standardQuotAux_apply_one (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    standardQuotAux g q 1 = √(1 - q 0 ^ 2) * stdCos g (q 0) (q 1) := rfl

/-- The third coordinate of `standardQuotAux g q` is `√(1 - x²) · stdSin`, where `x` is the first
coordinate of `q`. -/
theorem standardQuotAux_apply_two (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) :
    standardQuotAux g q 2 = √(1 - q 0 ^ 2) * stdSin g (q 0) (q 1) (q 2) := rfl

/-- The map `standardQuotAux` sends the standard surface into the unit sphere. -/
theorem standardQuotAux_mem_sphere {g : ℕ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standard g) :
    standardQuotAux g q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h : StandardEq g (q 0) (q 1) (q 2) := hq
  have hx : 0 ≤ 1 - q 0 ^ 2 := by linarith [h.sq_le_one]
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, standardQuotAux_apply_zero,
    standardQuotAux_apply_one, standardQuotAux_apply_two, mul_pow, Real.sq_sqrt hx]
  by_cases hden : stdLam g (q 0) (q 1) + stdMu (q 0) (q 1) = 0
  · have := (eq_zero_of_stdLam_add_stdMu_eq_zero h hden).1
    rw [this]; ring
  · have := stdCos_sq_add_stdSin_sq h hden
    linear_combination (1 - q 0 ^ 2) * this

/-- The map of the standard surface of genus `g` to the unit sphere that keeps the first
coordinate `x` and places the point of the circle `(stdCos, stdSin)` on the parallel of
height `x`. -/
def standardQuot (g : ℕ) (p : standard g) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨standardQuotAux g p, standardQuotAux_mem_sphere p.2⟩

/-- The map `standardQuot` is continuous; at the two points over `x = ±1` this holds because the
radius `√(1 - x²)` of the parallel tends to zero. -/
theorem continuous_standardQuot (g : ℕ) : Continuous (standardQuot g) := by
  apply Continuous.subtype_mk
  have hb : Continuous fun p : standard g => √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) := by
    fun_prop
  have hden : ∀ p : standard g, √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) ≠ 0 →
      stdLam g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) +
        stdMu ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 := by
    intro p hp hd
    have h : StandardEq g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1)
      ((p : EuclideanSpace ℝ (Fin 3)) 2) := p.2
    apply hp
    rw [(eq_zero_of_stdLam_add_stdMu_eq_zero h hd).1]
    simp
  have hnum : Continuous fun p : standard g =>
      stdLam g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) -
        stdMu ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) := by
    unfold stdLam stdMu standardHole; fun_prop
  have hdenc : Continuous fun p : standard g =>
      stdLam g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) +
        stdMu ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) := by
    unfold stdLam stdMu standardHole; fun_prop
  have hyz : Continuous fun p : standard g =>
      2 * (p : EuclideanSpace ℝ (Fin 3)) 1 * (p : EuclideanSpace ℝ (Fin 3)) 2 := by
    fun_prop
  have h1 : Continuous fun p : standard g => √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
      stdCos g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply continuous_mul_of_abs_le_one hb
    · intro p
      exact abs_stdCos_le_one p.2
    · intro p hp
      unfold stdCos
      exact hnum.continuousAt.div hdenc.continuousAt (hden p hp)
  have h2 : Continuous fun p : standard g => √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
      stdSin g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1)
        ((p : EuclideanSpace ℝ (Fin 3)) 2) := by
    apply continuous_mul_of_abs_le_one hb
    · intro p
      exact abs_stdSin_le_one p.2
    · intro p hp
      unfold stdSin
      exact hyz.continuousAt.div hdenc.continuousAt (hden p hp)
  unfold standardQuotAux
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simpa using h1
  · simpa using h2

/-- The map `standardQuot` takes the same value on a point and on its image under the
rotation. -/
theorem standardQuot_standardRot (g : ℕ) (p : standard g) :
    standardQuot g (standardRot g p) = standardQuot g p := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [standardQuot, standardQuotAux_apply_zero, standardRot_apply_zero]
  · simp [standardQuot, standardQuotAux_apply_one, standardRot_apply_zero,
      standardRot_apply_one, stdCos_neg]
  · simp [standardQuot, standardQuotAux_apply_two, standardRot_apply_zero,
      standardRot_apply_one, standardRot_apply_two, stdSin_neg]

/-- The fibres of `standardQuot` are the orbits of the rotation. -/
theorem standardQuot_eq_iff (g : ℕ) (p p' : standard g) :
    standardQuot g p = standardQuot g p' ↔ (p' = p ∨ p' = standardRot g p) := by
  constructor
  · intro h
    have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = (p' : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (w : EuclideanSpace ℝ (Fin 3)) 0) h
    have h1 : √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
        stdCos g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1) =
        √(1 - (p' : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
        stdCos g ((p' : EuclideanSpace ℝ (Fin 3)) 0) ((p' : EuclideanSpace ℝ (Fin 3)) 1) :=
      congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (w : EuclideanSpace ℝ (Fin 3)) 1) h
    have h2 : √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
        stdSin g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1)
          ((p : EuclideanSpace ℝ (Fin 3)) 2) =
        √(1 - (p' : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) *
        stdSin g ((p' : EuclideanSpace ℝ (Fin 3)) 0) ((p' : EuclideanSpace ℝ (Fin 3)) 1)
          ((p' : EuclideanSpace ℝ (Fin 3)) 2) :=
      congrArg (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (w : EuclideanSpace ℝ (Fin 3)) 2) h
    have hp : StandardEq g ((p : EuclideanSpace ℝ (Fin 3)) 0) ((p : EuclideanSpace ℝ (Fin 3)) 1)
      ((p : EuclideanSpace ℝ (Fin 3)) 2) := p.2
    have hp' : StandardEq g ((p' : EuclideanSpace ℝ (Fin 3)) 0)
      ((p' : EuclideanSpace ℝ (Fin 3)) 1) ((p' : EuclideanSpace ℝ (Fin 3)) 2) := p'.2
    rw [← h0] at h1 h2 hp'
    have key : ((p' : EuclideanSpace ℝ (Fin 3)) 1 = (p : EuclideanSpace ℝ (Fin 3)) 1 ∧
        (p' : EuclideanSpace ℝ (Fin 3)) 2 = (p : EuclideanSpace ℝ (Fin 3)) 2) ∨
        ((p' : EuclideanSpace ℝ (Fin 3)) 1 = -(p : EuclideanSpace ℝ (Fin 3)) 1 ∧
        (p' : EuclideanSpace ℝ (Fin 3)) 2 = -(p : EuclideanSpace ℝ (Fin 3)) 2) := by
      rcases hp.sq_le_one.lt_or_eq with hx | hx
      · have hs : 0 < √(1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2) :=
          Real.sqrt_pos.2 (by linarith)
        exact eq_or_eq_neg_of_stdCos_eq hp hp' hx (mul_left_cancel₀ hs.ne' h1)
          (mul_left_cancel₀ hs.ne' h2)
      · left
        have e1 : ∀ {y z : ℝ}, StandardEq g ((p : EuclideanSpace ℝ (Fin 3)) 0) y z →
            y = 0 ∧ z = 0 := by
          intro y z hyz
          have hm := hyz.disc_nonneg
          have hy : y = 0 := by
            have : y ^ 2 ≤ 0 := by linarith
            exact pow_eq_zero_iff (by norm_num) |>.1 (le_antisymm this (sq_nonneg y))
          refine ⟨hy, ?_⟩
          unfold StandardEq at hyz
          rw [hy, hx] at hyz
          have : z ^ 2 = 0 := by rw [hyz]; ring
          exact pow_eq_zero_iff (by norm_num) |>.1 this
        rw [(e1 hp).1, (e1 hp).2, (e1 hp').1, (e1 hp').2]
        exact ⟨rfl, rfl⟩
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      · exact h0.symm
      · exact k1
      · exact k2
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      · simpa [standardRot_apply_zero] using h0.symm
      · simpa [standardRot_apply_one] using k1
      · simpa [standardRot_apply_two] using k2
  · rintro (rfl | rfl)
    · rfl
    · exact (standardQuot_standardRot g p).symm

/-- The map `standardQuot` is onto the sphere. -/
theorem surjective_standardQuot (g : ℕ) : Function.Surjective (standardQuot g) := by
  intro w
  have hw : (w : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (w : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (w : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h1 : (w : EuclideanSpace ℝ (Fin 3)) ∈
        {x : EuclideanSpace ℝ (Fin 3) | ∑ i, x i ^ 2 = 1 ^ 2} := by
      rw [← EuclideanSpace.sphere_zero_eq 1 zero_le_one]; exact w.2
    simpa [Fin.sum_univ_three] using h1
  set X := (w : EuclideanSpace ℝ (Fin 3)) 0 with hX
  set Y := (w : EuclideanSpace ℝ (Fin 3)) 1 with hY
  set Z := (w : EuclideanSpace ℝ (Fin 3)) 2 with hZ
  have hX1 : X ^ 2 ≤ 1 := by nlinarith [sq_nonneg Y, sq_nonneg Z]
  rcases hX1.lt_or_eq with hx | hx
  · have hs : 0 < √(1 - X ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hs2 : √(1 - X ^ 2) ^ 2 = 1 - X ^ 2 := Real.sq_sqrt (by linarith)
    have hCD : (Y / √(1 - X ^ 2)) ^ 2 + (Z / √(1 - X ^ 2)) ^ 2 = 1 := by
      rw [div_pow, div_pow, hs2, ← add_div, div_eq_one_iff_eq (by linarith)]
      linarith
    obtain ⟨y, z, hon, hc, hsn⟩ := exists_standardEq_of_sq_add_sq (g := g) hx hCD
    refine ⟨⟨!₂[X, y, z], hon⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change √(1 - X ^ 2) * stdCos g X y = Y
      rw [hc]; field_simp
    · change √(1 - X ^ 2) * stdSin g X y z = Z
      rw [hsn]; field_simp
  · have hY0 : Y = 0 := by
      have : Y ^ 2 ≤ 0 := by nlinarith [sq_nonneg Z]
      exact pow_eq_zero_iff (by norm_num) |>.1 (le_antisymm this (sq_nonneg Y))
    have hZ0 : Z = 0 := by
      have : Z ^ 2 ≤ 0 := by nlinarith [sq_nonneg Y]
      exact pow_eq_zero_iff (by norm_num) |>.1 (le_antisymm this (sq_nonneg Z))
    have hon : StandardEq g X 0 0 := by
      unfold StandardEq; rw [hx]; ring
    refine ⟨⟨!₂[X, 0, 0], hon⟩, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change √(1 - X ^ 2) * stdCos g X 0 = Y
      rw [hx, hY0]; simp
    · change √(1 - X ^ 2) * stdSin g X 0 0 = Z
      rw [hx, hZ0]; simp

/-- The map `standardQuot` is a quotient map: a continuous surjection from a compact space to a
Hausdorff space. -/
theorem isQuotientMap_standardQuot (g : ℕ) : Topology.IsQuotientMap (standardQuot g) := by
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  exact (continuous_standardQuot g).isClosedMap.isQuotientMap (continuous_standardQuot g)
    (surjective_standardQuot g)

/-! ### The main statements -/

/-- The standard surface of genus `g` is connected. -/
theorem connectedSpace_standard (g : ℕ) : ConnectedSpace (standard g) := by
  have hfix : (1 - (1 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = 0 := by norm_num
  have hp₀ : StandardEq g 1 0 0 := by unfold StandardEq; rw [hfix]; ring
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  refine connectedSpace_of_involution_quotient (standardRot g)
    (standardRot g).continuous (standardRot_standardRot g) (standardQuot g)
    (isQuotientMap_standardQuot g) (standardQuot_eq_iff g) ⟨!₂[1, 0, 0], hp₀⟩ ?_
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [standardRot_apply_zero]
  · simp [standardRot_apply_one]
  · simp [standardRot_apply_two]

/-- The standard surface is an infinite set: it is connected and has two distinct points. -/
theorem infinite_standard (g : ℕ) : Infinite (standard g) := by
  have h1 : ConnectedSpace (standard g) := connectedSpace_standard g
  have h2 : Nontrivial (standard g) :=
    ⟨⟨⟨!₂[1, 0, 0], by simp [standard]⟩, ⟨!₂[-1, 0, 0], by simp [standard]⟩, fun h => by
      have h0 := congrArg (fun p : standard g => (p : EuclideanSpace ℝ (Fin 3)) 0) h
      norm_num at h0⟩⟩
  exact PreconnectedSpace.infinite

/-- The orbit space of the rotation by `π` about the first axis is a 2-sphere, for every genus
`g`: there is a quotient map of the standard surface onto the unit sphere of `ℝ³` whose fibres are
the orbits of the rotation.  The surface is thus a double cover of the sphere, branched at the
fixed points of the rotation. -/
theorem exists_isQuotientMap_standardRot (g : ℕ) :
    ∃ q : standard g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Topology.IsQuotientMap q ∧ ∀ x y, q x = q y ↔ (y = x ∨ y = standardRot g x) :=
  ⟨standardQuot g, isQuotientMap_standardQuot g, standardQuot_eq_iff g⟩

/-! ### The fixed points -/

/-- The first coordinates of the fixed points of the rotation: `±1` and `cᵢ ± r`. -/
def fixedCoord (g : ℕ) : Bool ⊕ (Fin g × Bool) → ℝ
  | Sum.inl true => 1
  | Sum.inl false => -1
  | Sum.inr (i, true) => standardCentre g i + standardRadius g
  | Sum.inr (i, false) => standardCentre g i - standardRadius g

/-- The `2 g + 2` numbers `±1`, `cᵢ ± r` are pairwise distinct. -/
theorem fixedCoord_injective (g : ℕ) : Function.Injective (fixedCoord g) := by
  have hb : ∀ (i : Fin g), -1 < standardCentre g i - standardRadius g ∧
      standardCentre g i + standardRadius g < 1 := by
    intro i
    have h := abs_standardCentre_add_standardRadius_lt i
    have h1 := neg_abs_le (standardCentre g i)
    have h2 := le_abs_self (standardCentre g i)
    constructor <;> linarith
  have hsep : ∀ {i j : Fin g}, i ≠ j → ∀ s t : ℝ, |s| ≤ standardRadius g →
      |t| ≤ standardRadius g → standardCentre g i + s ≠ standardCentre g j + t := by
    intro i j hij s t hs ht h
    have h6 := six_mul_standardRadius_le_abs_standardCentre_sub hij
    have hr := standardRadius_pos i
    have e : standardCentre g i - standardCentre g j = t - s := by linarith
    rw [e] at h6
    have : |t - s| ≤ |t| + |s| := abs_sub _ _
    linarith
  have hr0 : ∀ i : Fin g, |standardRadius g| ≤ standardRadius g := fun i =>
    (abs_of_pos (standardRadius_pos i)).le
  have hr1 : ∀ i : Fin g, |-standardRadius g| ≤ standardRadius g := fun i => by
    rw [abs_neg]; exact hr0 i
  rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
  · cases a <;> cases b <;> simp [fixedCoord] at h ⊢ <;> linarith
  · exfalso
    obtain ⟨h1, h2⟩ := hb j
    have hr := standardRadius_pos j
    cases a <;> cases b <;> simp only [fixedCoord] at h <;> linarith
  · exfalso
    obtain ⟨h1, h2⟩ := hb i
    have hr := standardRadius_pos i
    cases a <;> cases b <;> simp only [fixedCoord] at h <;> linarith
  · by_cases hij : i = j
    · subst hij
      have hr := standardRadius_pos i
      cases a <;> cases b <;> simp only [fixedCoord] at h <;> first | rfl | (exfalso; linarith)
    · exfalso
      cases a <;> cases b <;> simp only [fixedCoord, sub_eq_add_neg] at h
      · exact hsep hij _ _ (hr1 i) (hr1 i) h
      · exact hsep hij _ _ (hr1 i) (hr0 i) h
      · exact hsep hij _ _ (hr0 i) (hr1 i) h
      · exact hsep hij _ _ (hr0 i) (hr0 i) h

/-- The points `(±1, 0, 0)` and `(cᵢ ± r, 0, 0)` lie on the standard surface. -/
theorem standardEq_fixedCoord (g : ℕ) (a : Bool ⊕ (Fin g × Bool)) :
    StandardEq g (fixedCoord g a) 0 0 := by
  unfold StandardEq
  rcases a with (a | ⟨i, a⟩)
  · cases a <;> simp [fixedCoord]
  · have : ∏ j : Fin g, standardHole g j (fixedCoord g (Sum.inr (i, a))) (0 ^ 2) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases a <;> simp [fixedCoord, standardHole]
    rw [this]; ring

/-- The points `(±1, 0, 0)` and `(cᵢ ± r, 0, 0)` of the standard surface of genus `g`, indexed by
a type with `2 g + 2` elements. -/
def fixedPoint (g : ℕ) (a : Bool ⊕ (Fin g × Bool)) : standard g :=
  ⟨!₂[fixedCoord g a, 0, 0], standardEq_fixedCoord g a⟩

/-- The `2 g + 2` points `fixedPoint g a` of the standard surface of genus `g` are pairwise
distinct. -/
theorem fixedPoint_injective (g : ℕ) : Function.Injective (fixedPoint g) := by
  intro a b h
  apply fixedCoord_injective g
  exact congrArg (fun p : standard g => (p : EuclideanSpace ℝ (Fin 3)) 0) h

/-- The fixed points of the rotation are exactly the points `(±1, 0, 0)` and
`(cᵢ ± r, 0, 0)`. -/
theorem range_fixedPoint (g : ℕ) :
    Set.range (fixedPoint g) = Function.fixedPoints (standardRot g) := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [standardRot_apply_zero]
    · simp [standardRot_apply_one, fixedPoint]
    · simp [standardRot_apply_two, fixedPoint]
  · intro hp
    have hp' : standardRot g p = p := hp
    have h1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      have := congrArg (fun p : standard g => (p : EuclideanSpace ℝ (Fin 3)) 1) hp'
      simp only [standardRot_apply_one] at this
      linarith
    have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have := congrArg (fun p : standard g => (p : EuclideanSpace ℝ (Fin 3)) 2) hp'
      simp only [standardRot_apply_two] at this
      linarith
    have hon : StandardEq g ((p : EuclideanSpace ℝ (Fin 3)) 0)
      ((p : EuclideanSpace ℝ (Fin 3)) 1) ((p : EuclideanSpace ℝ (Fin 3)) 2) := p.2
    rw [h1, h2] at hon
    unfold StandardEq at hon
    have hzero : (1 - (p : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 - 0 ^ 2) *
        ∏ i : Fin g, standardHole g i ((p : EuclideanSpace ℝ (Fin 3)) 0) (0 ^ 2) = 0 := by
      rw [← hon]; ring
    have hx : ∃ a, fixedCoord g a = (p : EuclideanSpace ℝ (Fin 3)) 0 := by
      rcases mul_eq_zero.1 hzero with h | h
      · have : ((p : EuclideanSpace ℝ (Fin 3)) 0 - 1) *
            ((p : EuclideanSpace ℝ (Fin 3)) 0 + 1) = 0 := by
          linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact ⟨Sum.inl true, by simp only [fixedCoord]; linarith⟩
        · exact ⟨Sum.inl false, by simp only [fixedCoord]; linarith⟩
      · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
        unfold standardHole at hi
        have : ((p : EuclideanSpace ℝ (Fin 3)) 0 - standardCentre g i - standardRadius g) *
            ((p : EuclideanSpace ℝ (Fin 3)) 0 - standardCentre g i + standardRadius g) = 0 := by
          linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact ⟨Sum.inr (i, true), by simp only [fixedCoord]; linarith⟩
        · exact ⟨Sum.inr (i, false), by simp only [fixedCoord]; linarith⟩
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · exact ha
    · exact h1.symm
    · exact h2.symm

/-- The rotation of the standard surface of genus `g` has exactly `2 g + 2` fixed points. -/
theorem ncard_fixedPoints_standardRot (g : ℕ) :
    (Function.fixedPoints (standardRot g)).ncard = 2 * g + 2 := by
  rw [← range_fixedPoint, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fixedPoint_injective g), Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

end Hyperelliptic

end Surface
