/-
The turning of the polygon with an inscribed circle.
-/
import Canon.Lemmas.Montesinos.Polygon.Action
import Canon.Lemmas.Montesinos.Polygon.Incircle
import Canon.Lemmas.Montesinos.Turning.Euler

/-!
# The turning of the standard polygon

The sides of the polygon with an inscribed circle, read once around and then with the first side
repeated, give a closed chain of reflections of the projective line.  Two neighbours have
crossing chords of turning `-(1 - 1/α)` seen from a point before all their four ends, and around
the cycle each of the two families of ends passes a given point once.  So the total turning is the
negative of the excess.

## Main results

* `PolygonPlane.exists_reflectionChain`
-/

noncomputable section

open MirrorChamber Real Finset
open CrossRatioCocycle (area)
open Montesinos.Turning
open FibredBoundary hiding mirror
open scoped LinearAlgebra.Projectivization

namespace PolygonPlane

/-- The point of the boundary at the angle `x` of the circle. -/
private def circlePoint (x : ℝ) : Line :=
  direction (x / 2)

/-- The ends of the side in the direction `x`. -/
private def sideEnds (δ x : ℝ) : Line × Line :=
  (circlePoint (x + δ), circlePoint (x - δ))

/-- The number of turns from `ψ` to `x`. -/
private def turns (ψ x : ℝ) : ℤ :=
  ⌊(x - ψ) / (2 * π)⌋

private theorem circlePoint_add_two_pi (x : ℝ) : circlePoint (x + 2 * π) = circlePoint x := by
  rw [circlePoint, circlePoint, direction, direction, Projectivization.mk_eq_mk_iff']
  refine ⟨-1, ?_⟩
  rw [show (x + 2 * π) / 2 = x / 2 + π by ring, cos_add_pi, sin_add_pi]
  simp

private theorem sgn_sin_half {s : ℝ} (h : Int.fract (s / (2 * π)) ≠ 0) :
    sgn (sin (s / 2)) = (-1) ^ ⌊s / (2 * π)⌋ := by
  set v := s / (2 * π) with hv
  have hs : s / 2 = Int.fract v * π + ⌊v⌋ * π := by
    rw [← add_mul, Int.fract_add_floor, hv]
    field_simp
  have h0 : 0 < Int.fract v := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h)
  have hp : 0 < sin (Int.fract v * π) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Int.fract_lt_one v, pi_pos])
  rw [hs, sin_add_int_mul_pi, sgn_mul, sgn, sgn, sign_pos hp, SignType.coe_one, mul_one]
  rcases Int.even_or_odd ⌊v⌋ with e | e <;> simp [e.neg_one_zpow]

/-- The orientation of three points of the circle by numbers of turns. -/
private theorem orientation_circlePoint {x y z : ℝ} (h₁ : Int.fract ((y - x) / (2 * π)) ≠ 0)
    (h₂ : Int.fract ((z - y) / (2 * π)) ≠ 0) (h₃ : Int.fract ((x - z) / (2 * π)) ≠ 0) :
    orientation (circlePoint x) (circlePoint y) (circlePoint z) =
      -((2 * (turns x y + turns y z + turns z x) + 3 : ℤ) : ℝ) := by
  have harea : ∀ a b : ℝ, area (cos (a / 2), sin (a / 2)) (cos (b / 2), sin (b / 2)) =
      sin ((b - a) / 2) := fun a b => by
    rw [sub_div, sin_sub]
    simp only [area]
    ring
  rw [circlePoint, circlePoint, circlePoint, direction, direction, direction, orientation_mk,
    harea, harea, harea, sgn_mul, sgn_mul, sgn_sin_half h₁, sgn_sin_half h₂, sgn_sin_half h₃,
    ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
  change (-1 : ℝ) ^ (turns x y + turns y z + turns z x) = _
  have hsum : (y - x) / (2 * π) + (z - y) / (2 * π) + (x - z) / (2 * π) = 0 := by ring
  have e : ∀ u : ℝ, u = (⌊u⌋ : ℝ) + Int.fract u := fun u => (Int.floor_add_fract u).symm
  have lt : ∀ u : ℝ, Int.fract u ≠ 0 → 0 < Int.fract u ∧ Int.fract u < 1 := fun u h =>
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h), Int.fract_lt_one _⟩
  rw [e ((y - x) / (2 * π)), e ((z - y) / (2 * π)), e ((x - z) / (2 * π))] at hsum
  obtain ⟨a₁, b₁⟩ := lt _ h₁
  obtain ⟨a₂, b₂⟩ := lt _ h₂
  obtain ⟨a₃, b₃⟩ := lt _ h₃
  have lo : ((-3 : ℤ) : ℝ) < ((turns x y + turns y z + turns z x : ℤ) : ℝ) := by
    simp only [turns]; push_cast; linarith
  have hi : ((turns x y + turns y z + turns z x : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
    simp only [turns]; push_cast; linarith
  rw [Int.cast_lt] at lo hi
  rcases (by omega : turns x y + turns y z + turns z x = -1 ∨
    turns x y + turns y z + turns z x = -2) with h | h <;> rw [h] <;> norm_num

private theorem turns_eq_zero {ψ x : ℝ} (h₀ : 0 ≤ x - ψ) (h₁ : x - ψ < 2 * π) : turns ψ x = 0 :=
  Int.floor_eq_zero_iff.2 ⟨div_nonneg h₀ two_pi_pos.le, (div_lt_one two_pi_pos).2 h₁⟩

private theorem turns_eq_neg_one {ψ x : ℝ} (h₀ : x - ψ < 0) (h₁ : -(2 * π) ≤ x - ψ) :
    turns ψ x = -1 := by
  rw [turns, Int.floor_eq_iff]
  push_cast
  rw [le_div_iff₀ two_pi_pos, div_lt_iff₀ two_pi_pos]
  exact ⟨by linarith, by linarith⟩

private theorem fract_ne_zero_of_lt {x : ℝ} (h₀ : x ≠ 0) (h₁ : |x| < 2 * π) :
    Int.fract (x / (2 * π)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 h
  rw [eq_comm, div_eq_iff two_pi_pos.ne'] at hk
  subst hk
  rw [abs_mul, abs_of_pos two_pi_pos, mul_lt_iff_lt_one_left two_pi_pos] at h₁
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₁)
  simp [this] at h₀

private theorem turns_swap {ψ x : ℝ} (h : Int.fract ((x - ψ) / (2 * π)) ≠ 0) :
    turns x ψ = -turns ψ x - 1 := by
  rw [turns, turns, show (ψ - x) / (2 * π) = -((x - ψ) / (2 * π)) by ring, Int.floor_neg]
  have : ⌈(x - ψ) / (2 * π)⌉ = ⌊(x - ψ) / (2 * π)⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem _).2
    fun ⟨k, hk⟩ => h (by rw [← hk, Int.fract_intCast])
  omega

/-- The two neighbouring sides `x < y` seen from `ψ`. -/
private theorem pairOrientation_sideEnds {δ x y ψ : ℝ} (hxy : x < y) (hy : y < x + 2 * δ)
    (hδ : δ < π / 2) (hψ : ∀ z ∈ [x - δ, x + δ, y - δ, y + δ], Int.fract ((z - ψ) / (2 * π)) ≠ 0) :
    pairOrientation (circlePoint ψ) (sideEnds δ y) (sideEnds δ x) = 1 / 2 -
      (((turns ψ (y - δ) - turns ψ (x - δ) + (turns ψ (y + δ) - turns ψ (x + δ)) : ℤ)) : ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hψ
  obtain ⟨hA, hC, hB, hD⟩ := hψ
  have flip : ∀ z, Int.fract ((z - ψ) / (2 * π)) ≠ 0 → Int.fract ((ψ - z) / (2 * π)) ≠ 0 := by
    intro z h h'
    rw [show (ψ - z) / (2 * π) = -((z - ψ) / (2 * π)) by ring, Int.fract_neg_eq_zero] at h'
    exact h h'
  have term : ∀ Y Z, Int.fract ((Y - ψ) / (2 * π)) ≠ 0 → Int.fract ((Z - ψ) / (2 * π)) ≠ 0 →
      Z - Y ≠ 0 → |Z - Y| < 2 * π →
      orientation (circlePoint ψ) (circlePoint Y) (circlePoint Z) =
        -((2 * (turns ψ Y + turns Y Z - turns ψ Z) + 1 : ℤ) : ℝ) := fun Y Z hY hZ hne hlt => by
    rw [orientation_circlePoint hY (fract_ne_zero_of_lt hne hlt) (flip Z hZ), turns_swap hZ]
    congr 2
    ring
  have bd : ∀ z : ℝ, -(2 * π) < z → z < 2 * π → |z| < 2 * π := fun z h h' => abs_lt.2 ⟨h, h'⟩
  have := pi_pos
  simp only [pairOrientation, sideEnds]
  rw [term _ _ hD hC (by linarith) (bd _ (by linarith) (by linarith)),
    term _ _ hD hA (by linarith) (bd _ (by linarith) (by linarith)),
    term _ _ hB hC (by linarith) (bd _ (by linarith) (by linarith)),
    term _ _ hB hA (by linarith) (bd _ (by linarith) (by linarith)),
    turns_eq_neg_one (ψ := y + δ) (x := x + δ) (by linarith) (by linarith),
    turns_eq_neg_one (ψ := y + δ) (x := x - δ) (by linarith) (by linarith),
    turns_eq_zero (ψ := y - δ) (x := x + δ) (by linarith) (by linarith),
    turns_eq_neg_one (ψ := y - δ) (x := x - δ) (by linarith) (by linarith)]
  push_cast
  ring

/-- The rotation of the plane by `-θ`. -/
private def rotation (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (cos θ * v.1 + sin θ * v.2, -sin θ * v.1 + cos θ * v.2)
  map_add' u v := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c v := Prod.ext (by simp; ring) (by simp; ring)
  invFun v := (cos θ * v.1 - sin θ * v.2, sin θ * v.1 + cos θ * v.2)
  left_inv v := Prod.ext (by simp only; linear_combination v.1 * sin_sq_add_cos_sq θ)
    (by simp only; linear_combination v.2 * sin_sq_add_cos_sq θ)
  right_inv v := Prod.ext (by simp only; linear_combination v.1 * sin_sq_add_cos_sq θ)
    (by simp only; linear_combination v.2 * sin_sq_add_cos_sq θ)

private theorem areaFactor_rotation (θ : ℝ) : areaFactor (rotation θ) = 1 := by
  simp only [areaFactor, area, rotation, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination sin_sq_add_cos_sq θ

private theorem rotation_smul (ψ x : ℝ) :
    rotation (ψ / 2) • circlePoint x = circlePoint (x - ψ) := by
  rw [circlePoint, circlePoint, direction, direction, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [sub_div, cos_sub, sin_sub]
  simp [rotation, LinearEquiv.smul_def]
  constructor <;> ring

private theorem circlePoint_zero : circlePoint 0 = infinity := by
  rw [circlePoint, direction, infinity, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp⟩

private theorem circlePoint_eq_realPoint {x : ℝ} (h : sin (x / 2) ≠ 0) :
    circlePoint x = realPoint (cos (x / 2) / sin (x / 2)) := by
  rw [circlePoint, direction, realPoint, Projectivization.mk_eq_mk_iff']
  exact ⟨sin (x / 2), by simp [mul_div_cancel₀ _ h]⟩

/-- The value of the step between neighbouring sides. -/
private theorem stepValue_sideEnds {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {t δ β x y ψ : ℝ} {α : ℕ}
    (hα : 2 ≤ α) (hβ : β = π / (2 * α)) (hδ0 : 0 < δ) (hδ : δ < π / 2) (hδt : t * sin δ = 1)
    (hxy : x < y) (hy : y < x + 2 * δ) (hg : (t * sin ((y - x) / 2)) ^ 2 = cos β ^ 2)
    (hL : IsReflection L (sideEnds δ x)) (hL' : IsReflection L' (sideEnds δ y))
    (hR : ∀ z, (rotate L L')^[α] z = z)
    (hψ : ∀ z ∈ [x - δ, x + δ, y - δ, y + δ], Int.fract ((z - ψ) / (2 * π)) ≠ 0) :
    stepValue L L' α (circlePoint ψ) (sideEnds δ x) (sideEnds δ y) =
      (((turns ψ (y - δ) - turns ψ (x - δ) + (turns ψ (y + δ) - turns ψ (x + δ)) : ℤ)) : ℝ) -
        (1 - 1 / α) := by
  set g := (y - x) / 2 with hgd
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hgδ : g < δ := by rw [hgd]; linarith
  set a := (π - δ - g) / 2 with ha
  set ψ₀ := x - δ - 2 * a with hψ₀
  have hπ := pi_pos
  have ha0 : 0 < a := by rw [ha]; linarith
  set M := rotation (ψ₀ / 2)
  have hM : sgn (areaFactor M) = 1 := by
    rw [areaFactor_rotation, sgn, sign_pos one_pos, SignType.coe_one]
  -- the four ends seen from `ψ₀`
  set cA := cos a / sin a with hcA
  set cB := cos (a + g) / sin (a + g) with hcB
  set cC := cos (a + δ) / sin (a + δ) with hcC
  set cD := cos (a + δ + g) / sin (a + δ + g) with hcD
  have sA : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have sB : 0 < sin (a + g) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sC : 0 < sin (a + δ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sD : 0 < sin (a + δ + g) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have diff : ∀ u v, sin u ≠ 0 → sin v ≠ 0 →
      cos u / sin u - cos v / sin v = sin (v - u) / (sin u * sin v) := fun u v hu hv => by
    rw [sin_sub]
    field_simp
  have dAB : cA - cB = sin g / (sin a * sin (a + g)) := by
    rw [diff _ _ sA.ne' sB.ne']; ring_nf
  have dBC : cB - cC = sin (δ - g) / (sin (a + g) * sin (a + δ)) := by
    rw [diff _ _ sB.ne' sC.ne']; ring_nf
  have dCD : cC - cD = sin g / (sin (a + δ) * sin (a + δ + g)) := by
    rw [diff _ _ sC.ne' sD.ne']; ring_nf
  have dAD : cA - cD = sin (δ + g) / (sin a * sin (a + δ + g)) := by
    rw [diff _ _ sA.ne' sD.ne']; ring_nf
  have sg : 0 < sin g := sin_pos_of_pos_of_lt_pi hg0 (by linarith)
  have sdg : 0 < sin (δ - g) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sdg' : 0 < sin (δ + g) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have oAB : cB < cA := sub_pos.1 (dAB ▸ by positivity)
  have oBC : cC < cB := sub_pos.1 (dBC ▸ by positivity)
  have oCD : cD < cC := sub_pos.1 (dCD ▸ by positivity)
  have hx : mapPair M (sideEnds δ x) = chordPair (cC, cA) := by
    simp only [mapPair, sideEnds, chordPair, M, rotation_smul]
    rw [show x + δ - ψ₀ = 2 * (a + δ) by rw [hψ₀]; ring, show x - δ - ψ₀ = 2 * a by rw [hψ₀]; ring,
      circlePoint_eq_realPoint (by simpa using sC.ne'),
      circlePoint_eq_realPoint (by simpa using sA.ne')]
    simp [hcC, hcA]
  have hy' : mapPair M (sideEnds δ y) = chordPair (cD, cB) := by
    simp only [mapPair, sideEnds, chordPair, M, rotation_smul]
    rw [show y + δ - ψ₀ = 2 * (a + δ + g) by rw [hψ₀, hgd]; ring,
      show y - δ - ψ₀ = 2 * (a + g) by rw [hψ₀, hgd]; ring,
      circlePoint_eq_realPoint (by simpa using sD.ne'),
      circlePoint_eq_realPoint (by simpa using sB.ne')]
    simp [hcD, hcB]
  have hinf : M • circlePoint ψ₀ = infinity := by
    rw [rotation_smul, sub_self, circlePoint_zero]
  obtain ⟨-, hv⟩ := isStep_and_stepValue_eq_turn (L := M * L * M⁻¹) (L' := M * L' * M⁻¹)
    (c := (cC, cA)) (c' := (cD, cB)) (α := α) (hx ▸ hL.conj M) (hy' ▸ hL'.conj M) (oBC.trans oAB)
    (oCD.trans oBC) (by omega) fun z => by
      rw [← smul_inv_smul M z, rotate_conj_iterate, hR]
  rw [← hx, ← hy', ← hinf, stepValue_conj, hM, one_mul] at hv
  -- the angle
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < π / 2 := by
    rw [hβ, div_lt_div_iff_of_pos_left hπ (by positivity) two_pos]
    have : (2 : ℝ) ≤ α := by exact_mod_cast hα
    linarith
  have ct : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have st : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hprod : t ^ 2 * (sin (δ - g) * sin (δ + g)) = sin β ^ 2 := by
    rw [sin_sub, sin_add]
    linear_combination (t ^ 2 * sin δ ^ 2) * sin_sq_add_cos_sq g
      - t ^ 2 * sin g ^ 2 * sin_sq_add_cos_sq δ + (t * sin δ + 1) * hδt - hg
      - sin_sq_add_cos_sq β
  have ht : t ≠ 0 := fun h => by simp [h] at hδt
  have hratio : ratio cD cB cC cA = (cos β / sin β) ^ 2 := by
    rw [ratio, dAB, dBC, dCD, dAD, div_pow, ← hg, ← hprod]
    field_simp
  have hturn : turn (cC, cA) (cD, cB) = -(1 - 1 / α) := by
    rw [turn_swap (cD, cB) (cC, cA), turn_of_crosses ⟨oCD, oBC, oAB⟩, angle]
    dsimp only
    rw [hratio, sqrt_sq (by positivity),
      show cos β / sin β = tan (π / 2 - β) by rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div],
      arctan_tan (by linarith) (by linarith), hβ]
    field_simp
  rw [hturn] at hv
  -- moving the point
  have h0 : pairOrientation (circlePoint ψ₀) (sideEnds δ y) (sideEnds δ x) = 1 / 2 := by
    have z0 : ∀ z ∈ [x - δ, x + δ, y - δ, y + δ], 0 < z - ψ₀ ∧ z - ψ₀ < 2 * π := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hψ₀]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hgd] at hgδ hg0 ha <;> linarith
    rw [pairOrientation_sideEnds hxy hy hδ fun z hz => fract_ne_zero_of_lt (z0 z hz).1.ne'
        (abs_lt.2 ⟨by linarith [(z0 z hz).1], (z0 z hz).2⟩)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z0
    rw [turns_eq_zero z0.1.1.le z0.1.2, turns_eq_zero z0.2.1.1.le z0.2.1.2,
      turns_eq_zero z0.2.2.1.1.le z0.2.2.1.2, turns_eq_zero z0.2.2.2.1.le z0.2.2.2.2]
    simp
  have h1 := pairOrientation_sideEnds hxy hy hδ hψ
  simp only [stepValue] at hv ⊢
  linarith

variable {r : ℕ} [NeZero r]

private theorem sum_range_natCast (f : ZMod r → ℝ) : ∑ k ∈ range r, f k = ∑ i, f i :=
  sum_nbij' (fun k => (k : ZMod r)) (fun i => i.val) (fun _ _ => mem_univ _)
    (fun i _ => mem_range.2 i.val_lt) (fun _ hk => ZMod.val_natCast_of_lt (mem_range.1 hk))
    (fun i _ => ZMod.natCast_zmod_val i) fun _ _ => rfl

/-- The denominators of the standard chain: those of the polygon, then that of the band. -/
def chainDenominator (r : ℕ) (α : ZMod r → ℕ) (j : ℕ) : ℕ :=
  if j % (r + 1) < r then α (j % (r + 1) : ℕ) else 1

/-- The excess of the standard chain is that of the polygon. -/
theorem excess_chainDenominator (α : ZMod r → ℕ) :
    excess (r + 1) (chainDenominator r α) = (∑ i, (1 - 1 / (α i : ℝ))) - 2 := by
  rw [excess, sum_range_succ]
  have h : ∀ j < r, chainDenominator r α j = α (j : ZMod r) := fun j hj => by
    rw [chainDenominator, Nat.mod_eq_of_lt (by omega), if_pos hj]
  have hlast : chainDenominator r α r = 1 := by
    rw [chainDenominator, Nat.mod_eq_of_lt (by omega), if_neg (lt_irrefl r)]
  rw [hlast, sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]]
  simp only [Nat.cast_one, div_one, sub_self, add_zero]
  congr 1
  exact sum_range_natCast fun i => 1 - 1 / (α i : ℝ)

variable {α : ZMod r → ℕ} {hr : 3 ≤ r} {hα : ∀ i, 2 ≤ α i} {n : ZMod r → Fin 3 → ℝ} {t : ℝ}
  {φ : ℕ → ℝ}

/-- **The turning of the standard polygon.**  The sides of a polygon with an inscribed circle,
the first one repeated for the band, form a chain of reflections whose total turning is the
negative of the excess. -/
theorem exists_reflectionChain (ht : 1 < t)
    (hgap : ∀ k, φ k < φ (k + 1) ∧ φ (k + 1) - φ k < 2 * arcsin (1 / t))
    (hperiod : ∀ k, φ (k + r) = φ k + 2 * π)
    (hni : ∀ i, n i = tangentNormal t ((φ i.val + π / 2) / 2))
    (hn : IsMirrorSystem form (cycleCoxeter hr α hα) n) (hne : (chamber form n).Nonempty) :
    ∃ (L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : ℕ → Line × Line),
      IsReflectionChain (r + 1) L P (chainDenominator r α) ∧
      (∀ j x, boundaryAction hn hne
        ((cycleCoxeter hr α hα).simple ((j % (r + 1) : ℕ) : ZMod r)) x = L j • x) ∧
      (∀ j, P j = (direction ((φ (j % (r + 1)) + arcsin (1 / t)) / 2),
        direction ((φ (j % (r + 1)) - arcsin (1 / t)) / 2))) ∧
      ∀ p, turningSum (r + 1) L P (chainDenominator r α) p =
        -excess (r + 1) (chainDenominator r α) := by
  have : Fact (1 < r) := ⟨by omega⟩
  have ht0 : 0 < t := by linarith
  set δ := arcsin (1 / t) with hδ
  have hδ0 : 0 < δ := arcsin_pos.2 (one_div_pos.2 ht0)
  have hδ1 : δ < π / 2 := arcsin_lt_pi_div_two.2 ((div_lt_one ht0).2 ht)
  have hδt : t * sin δ = 1 := by
    rw [hδ, sin_arcsin (by linarith [one_div_pos.2 ht0]) ((div_le_one ht0).2 ht.le)]
    field_simp
  have hper : ∀ k m, φ (k + r * m) = φ k + 2 * π * m := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, hperiod, ih]; push_cast; ring
  have hnk : ∀ k : ℕ, n (k : ZMod r) = tangentNormal t ((φ k + π / 2) / 2) := fun k => by
    have e := hper (k % r) (k / r)
    rw [Nat.mod_add_div] at e
    rw [hni, ZMod.val_natCast, e, tangentNormal, tangentNormal,
      show 2 * ((φ (k % r) + 2 * π * (k / r : ℕ) + π / 2) / 2) =
        2 * ((φ (k % r) + π / 2) / 2) + (k / r : ℕ) * (2 * π) by ring,
      cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  set Mir : ZMod r → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := fun i => mirror (hn.unit i) with hMir
  have hact : ∀ i z, boundaryAction hn hne ((cycleCoxeter hr α hα).simple i) z = Mir i • z :=
    boundaryAction_simple hn hne
  have hrefl : ∀ k : ℕ, IsReflection (Mir k) (sideEnds δ (φ k)) := by
    intro k
    refine ⟨by rw [hMir, areaFactor_mirror]; norm_num, fun x => ?_, ?_, ?_⟩
    · rw [← hact, ← hact, ← Equiv.Perm.mul_apply,
        ← map_mul, ← CoxeterMatrix.toCoxeterSystem_simple,
        CoxeterSystem.simple_mul_simple_self, map_one]
      rfl
    all_goals
      rw [← hact, boundaryAction_simple_fixed hn hne ht (hnk k)]
    exacts [Or.inl rfl, Or.inr rfl]
  have hrot : ∀ k : ℕ, ∀ x, (rotate (Mir k) (Mir ((k : ZMod r) + 1)))^[α (k : ZMod r)] x = x := by
    intro k x
    have h := (cycleCoxeter hr α hα).toCoxeterSystem.simple_mul_simple_pow (k : ZMod r)
      ((k : ZMod r) + 1)
    rw [CoxeterMatrix.toCoxeterSystem_simple] at h
    have hM : cycleCoxeter hr α hα (k : ZMod r) ((k : ZMod r) + 1) = α (k : ZMod r) := by
      rw [cycleCoxeter_apply, if_neg (add_one_ne_self _), if_pos rfl]
    rw [hM] at h
    have h' := congrArg (boundaryAction hn hne) h
    rw [map_pow, map_mul, map_one] at h'
    refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe h') x)
    rw [Equiv.Perm.coe_pow]
    refine congrFun (congrArg (·^[α (k : ZMod r)]) (funext fun z => ?_)) x
    rw [Equiv.Perm.mul_apply, hact, hact]
    rfl
  have hends : sideEnds δ (φ r) = sideEnds δ (φ 0) := by
    have e := hperiod 0
    rw [Nat.zero_add] at e
    simp only [sideEnds, e, show φ 0 + 2 * π + δ = φ 0 + δ + 2 * π by ring,
      show φ 0 + 2 * π - δ = φ 0 - δ + 2 * π by ring, circlePoint_add_two_pi]
  set c : ℕ → ℕ := fun j => j % (r + 1) with hc
  set L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := fun j => Mir (c j) with hL
  set P : ℕ → Line × Line := fun j => sideEnds δ (φ (c j)) with hP
  have hstep : ∀ j, (c j < r ∧ c (j + 1) = c j + 1) ∨ (c j = r ∧ c (j + 1) = 0) := by
    intro j
    have h1 := Nat.mod_lt j (Nat.succ_pos r)
    simp only [hc, Nat.succ_eq_add_one, Nat.add_mod j 1,
      Nat.mod_eq_of_lt (show 1 < r + 1 by omega)] at h1 ⊢
    rcases (Nat.lt_succ_iff.1 h1).lt_or_eq with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt (by omega)⟩
    · exact Or.inr ⟨h, by rw [h]; exact Nat.mod_self _⟩
  have chain : IsReflectionChain (r + 1) L P (chainDenominator r α) := by
    refine ⟨fun j => hrefl _, fun j => ?_, fun j => ?_, fun j x => ?_, fun j => ?_⟩
    · intro e
      simp only [hP, sideEnds, circlePoint, direction, Projectivization.mk_eq_mk_iff'] at e
      obtain ⟨a, ha⟩ := e
      have h1 := congrArg Prod.fst ha
      have h2 := congrArg Prod.snd ha
      simp only [Prod.smul_mk, smul_eq_mul] at h1 h2
      have : sin ((φ (c j) + δ) / 2 - (φ (c j) - δ) / 2) = 0 := by
        rw [sin_sub, ← h1, ← h2]; ring
      rw [show (φ (c j) + δ) / 2 - (φ (c j) - δ) / 2 = δ by ring] at this
      exact (sin_pos_of_pos_of_lt_pi hδ0 (by linarith [pi_pos])).ne' this
    · rw [chainDenominator]
      split_ifs
      · have := hα (j % (r + 1) : ℕ); omega
      · rfl
    · rcases hstep j with ⟨h, e⟩ | ⟨h, e⟩
      · simp only [hL, chainDenominator, hc] at h e ⊢
        rw [if_pos h, e, Nat.cast_succ]
        exact hrot _ x
      · simp only [hL, chainDenominator, hc] at h e ⊢
        rw [if_neg h.not_lt, h, e, Function.iterate_one, rotate, ZMod.natCast_self, Nat.cast_zero]
        simpa using (hrefl 0).involutive x
    · simp only [hL, hP, hc, chainDenominator, Nat.add_mod_right, and_self]
  refine ⟨L, P, chain, fun j x => hact _ x, fun j => rfl, fun p => ?_⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Set.Ioo (0 : ℝ) 1, u ∉ (fun x => Int.fract (x / (2 * π))) ''
      ((fun k => φ k - δ) '' Set.Iic r ∪ (fun k => φ k + δ) '' Set.Iic r) :=
    (Set.Ioo_infinite one_pos).exists_notMem_finset ((((Set.finite_Iic r).image _).union
      ((Set.finite_Iic r).image _)).image fun x => Int.fract (x / (2 * π))).toFinset |>.imp
      fun u hu => ⟨hu.1, fun h => hu.2 ((Set.Finite.mem_toFinset _).2 h)⟩
  set ψ := 2 * π * u
  have hψ : ∀ z ∈ (fun k => φ k - δ) '' Set.Iic r ∪ (fun k => φ k + δ) '' Set.Iic r,
      Int.fract ((z - ψ) / (2 * π)) ≠ 0 := by
    intro z hz h
    refine hu' ⟨z, hz, ?_⟩
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 h
    have : z / (2 * π) = u + k := by
      rw [show z = z - ψ + ψ by ring, add_div, ← hk]
      simp only [ψ]
      field_simp
      ring
    simp only [this, Int.fract_add_intCast]
    exact Int.fract_eq_self.2 ⟨hu.1.le, hu.2⟩
  rw [chain.turningSum_eq p (circlePoint ψ), turningSum, sum_range_succ,
    excess_chainDenominator]
  have hband : stepValue (L r) (L (r + 1)) (chainDenominator r α r) (circlePoint ψ) (P r)
      (P (r + 1)) = 0 := by
    have e1 : c r = r := Nat.mod_eq_of_lt (by omega)
    have e2 : c (r + 1) = 0 := Nat.mod_self _
    simp only [hP, e1, e2, hends, stepValue, orbitOrientation, pairOrientation_self, add_zero,
      sum_const_zero, zero_div, sub_self]
  have hW : ∀ k < r, stepValue (L k) (L (k + 1)) (chainDenominator r α k) (circlePoint ψ) (P k)
      (P (k + 1)) = (((turns ψ (φ (k + 1) - δ) - turns ψ (φ k - δ) +
        (turns ψ (φ (k + 1) + δ) - turns ψ (φ k + δ)) : ℤ)) : ℝ) -
        (1 - 1 / (α (k : ZMod r) : ℝ)) := by
    intro k hk
    have e1 : c k = k := Nat.mod_eq_of_lt (by omega)
    have e2 : c (k + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
    have e3 : chainDenominator r α k = α (k : ZMod r) := by
      rw [chainDenominator]; simp only [hc] at e1; rw [e1, if_pos hk]
    simp only [hL, hP, e1, e2, e3]
    refine stepValue_sideEnds (β := π / (2 * α (k : ZMod r))) (hα _) rfl hδ0 hδ1 hδt (hgap k).1
      (by linarith [(hgap k).2]) ?_ (hrefl k) (hrefl (k + 1))
      (by rw [Nat.cast_succ]; exact hrot k) fun z hz => hψ z ?_
    · have hf := hn.finite (k : ZMod r) ((k + 1 : ℕ) : ZMod r)
      have hM : cycleCoxeter hr α hα (k : ZMod r) ((k + 1 : ℕ) : ZMod r) = α (k : ZMod r) := by
        rw [Nat.cast_succ, cycleCoxeter_apply, if_neg (add_one_ne_self _), if_pos rfl]
      rw [hM, hnk, hnk, form_tangentNormal ht.le] at hf
      have := hf (by have := hα (k : ZMod r); omega)
      rw [show π / (α (k : ZMod r) : ℝ) = 2 * (π / (2 * α (k : ZMod r))) by ring, cos_two_mul,
        show (φ (k + 1) + π / 2) / 2 - (φ k + π / 2) / 2 = (φ (k + 1) - φ k) / 2 by ring] at this
      linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨k, hk.le, rfl⟩, Or.inr ⟨k, hk.le, rfl⟩,
        Or.inl ⟨k + 1, Nat.succ_le_of_lt hk, rfl⟩, Or.inr ⟨k + 1, Nat.succ_le_of_lt hk, rfl⟩]
  have hshift : ∀ z, turns ψ (z + 2 * π) = turns ψ z + 1 := fun z => by
    rw [turns, turns, show (z + 2 * π - ψ) / (2 * π) = (z - ψ) / (2 * π) + 1 by field_simp; ring,
      Int.floor_add_one]
  have htel : ∑ k ∈ range r, (((turns ψ (φ (k + 1) - δ) - turns ψ (φ k - δ) +
      (turns ψ (φ (k + 1) + δ) - turns ψ (φ k + δ)) : ℤ)) : ℝ) = 2 := by
    rw [← Int.cast_sum, sum_add_distrib, sum_range_sub (fun k => turns ψ (φ k - δ)),
      sum_range_sub (fun k => turns ψ (φ k + δ))]
    have e := hperiod 0
    rw [Nat.zero_add] at e
    rw [e, show φ 0 + 2 * π - δ = φ 0 - δ + 2 * π by ring,
      show φ 0 + 2 * π + δ = φ 0 + δ + 2 * π by ring, hshift, hshift]
    norm_num
  rw [hband, sum_congr rfl fun k hk => hW k (mem_range.1 hk), sum_sub_distrib, htel, add_zero]
  have := sum_range_natCast fun i => 1 - 1 / (α i : ℝ)
  linarith

end PolygonPlane

end
