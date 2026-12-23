/-
The sign of the turn of a rectangle depends on its middle ends through their parities.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.LowerNeck
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.RotatedOne
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnLoop

/-!
# Parities and the turn of a rectangle

Orientations of the rectangles that are normalised at the long necks are carried by a turn with a
sign at each four ends.  Two turns are read on two rotated triangles, so this sign changes with an
end as those of the rotations do: with an outer end by the half turn of the strip between the old
and the new end, and with a middle end by the parities alone.  At a lower neck it is multiplied by
the sign of the rotations of the second triangle, and the product depends on the ends through the
parity of the third one alone (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, §8.4.3, with signs).

## Main definitions

* `RefinedNotions.SignedNaturality.IsNormalisedSystem`: normalised orientations of the rectangles.
* `RefinedNotions.SignedNaturality.IsTurnAt`, `RefinedNotions.SignedNaturality.IsLowerNeckSign`: the signs
  of the turn at four ends, and at a lower neck.

## Main results

* `RefinedNotions.SignedNaturality.IsNormalisedSystem.last_mul_eq`: the last end.
* `RefinedNotions.SignedNaturality.IsNormalisedSystem.third_mul_eq`, `second_mul_eq`: the middle ends.
* `RefinedNotions.SignedNaturality.IsNormalisedSystem.exists_isLowerNeckSign`: **the lower neck**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.RectangleSigns
open FarFloer.Signs (SignFunction IsTriangleSignSystem IsTrianglePotential IsTriangleFraming
  IsNormalised endParity flipField flipOut flipBack isGeneric_neg)
open scoped Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ}

/-- The orientations `sgn` of the rectangles with any generic ends are *normalised* for the systems
`s` on the strip and `t` on the triangle: the sign at the neck between two triangles is one, and so
is that of gluing a strip at the last vertex, and at the first one next to the sign of passing the
rectangle. -/
structure IsNormalisedSystem (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ) : Prop where
  strip : IsSignSystem s
  triangle : IsTriangleSignSystem s t
  rectangle : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ)
  neck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
    IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
      (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1
  first : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
      (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
      ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val)
  last : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
    IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
      (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1

/-- Normalised orientations exist. -/
theorem exists_isNormalisedSystem {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hs : IsSignSystem s)
    (ht : IsTriangleSignSystem s t) : ∃ sgn, IsNormalisedSystem s t sgn := by
  obtain ⟨sgn, h₁, h₂, h₃, h₄⟩ := exists_normalisedEnds hs ht
  exact ⟨sgn, hs, ht, h₁, h₂, h₃, h₄⟩

/-- The number `η` is the sign of the turn at the ends `a`, `b`, `c`, `e`. -/
def IsTurnAt (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ)
    (a b c e : Fin d → ℝ) (η : ℤ) : Prop :=
  IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn ![b, c, -e, -a]) η

/-- The number `μ` is the sign at the lower necks: at ends with an even first triangle, minus the
sign of the turn times that of the rotations of the second triangle is `μ`, next to a sign of the
parity of the third end. -/
def IsLowerNeckSign (t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ) (μ : ℤ) : Prop :=
  (μ = 1 ∨ μ = -1) ∧
    ∀ a b c e q : Fin d → ℝ, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e → IsGeneric q →
      endParity b + endParity c + endParity q + d = 0 → ∀ η ρ : ℤ, IsTurnAt sgn a b c e η →
        IsRotatedTriangleSign t a q e ρ → -η * ρ = μ * (-1) ^ (d * endParity c).val

namespace IsNormalisedSystem

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (h : IsNormalisedSystem s t sgn) {a a' b b' c c' e e' q q' : Fin d → ℝ} {η η' ρ ρ' : ℤ}
include h

omit h in
/-- The ends of a turned rectangle. -/
theorem turnedEnds_vec : turnedEnds ![a, b, c, e] = ![b, c, -e, -a] := by
  funext j
  fin_cases j <;> simp [turnedEnds]

/-- **The turn has a sign** at any generic ends. -/
theorem exists_isTurnAt (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) : ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ IsTurnAt sgn a b c e η := by
  have hφ := isGenericEnds_vec ha hb hc he
  obtain ⟨η, hη, k⟩ := exists_turn_sign_eq_mul hφ (h.rectangle _ hφ)
    (h.rectangle _ (isGenericEnds_turnedEnds hφ))
  rw [turnedEnds_vec] at k
  exact ⟨η, hη, k⟩

/-- **The first end**: at two ends the signs of the turn multiply to that of the half turn of the
strip between them, next to a sign of the parities. -/
theorem first_mul_eq (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) (hη : IsTurnAt sgn a b c e η)
    (hη' : IsTurnAt sgn a' b c e η') {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    η' * η * c₀ = (-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
      (endParity a' + endParity a)).val :=
  turnSign_mul_eq_pow h.rectangle h.first h.last ha' ha hb hc he (by rwa [turnedEnds_vec])
    (by rwa [turnedEnds_vec]) hflip

/-- **Two turns on two rotated triangles**, whose common end `m` is any. -/
theorem mul_rotated_eq {m : Fin d → ℝ} (hm : IsGeneric m) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) {η₃ ρ₁ ρ₂ : ℤ} (hη : IsTurnAt sgn a b c e η)
    (hη₃ : IsTurnAt sgn (-e) a b (-c) η₃) (h₁ : IsRotatedTriangleSign t m (-e) (-a) ρ₁)
    (h₂ : IsRotatedTriangleSign t (-m) b (-c) ρ₂) :
    η * η₃ * (ρ₁ * ρ₂) = (-1) ^ ((endParity b + endParity c + endParity m + d).val *
      (endParity m + endParity e + endParity a + d).val) := by
  rw [IsTurnAt, neg_neg, neg_neg] at hη₃
  rw [turnSigns_mul_eq_rotatedSigns h.rectangle h.neck h.triangle ha hb hc he hm
    (I := fun x y z => endParity x + endParity y + endParity z + d)
    (fun x y z hx hy hz S f hS hf => triangleParity_eq hx hy hz hS hf) hη hη₃ h₁ h₂]
  simp only [endParity_neg ha, endParity_neg he]
  have h2 : (2 : ZMod 2) = 0 := rfl
  congr 3
  linear_combination (d : ZMod 2) * h2

/-- **The last end**: at two ends the signs of the turn multiply to that of the half turn of the
strip between their negatives, next to a sign of the parities. -/
theorem last_mul_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e)
    (he' : IsGeneric e') (hη : IsTurnAt sgn a b c e η) (hη' : IsTurnAt sgn a b c e' η') {c₀ : ℤ}
    (hflip : ∀ S g, IsPotential (-e') (-e) S → IsModelFraming g S →
      s e e' (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s (-e') (-e) S g) :
    η' * η * (-1) ^ ((endParity a + endParity e + d) * (endParity e + endParity e')).val = c₀ := by
  have hM := h.triangle.isModelSign
  have hne := isGeneric_neg he
  have hne' := isGeneric_neg he'
  have hna := isGeneric_neg ha
  have hnc := isGeneric_neg hc
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ, IsGeneric m := ⟨_, isGeneric_halfPi⟩
  obtain ⟨η₃, -, k₃⟩ := h.exists_isTurnAt hne ha hb hnc
  obtain ⟨η₃', -, k₃'⟩ := h.exists_isTurnAt hne' ha hb hnc
  obtain ⟨r₁, -, k₁⟩ := exists_isRotatedTriangleSign hM hm hne hna
  obtain ⟨r₁', -, k₁'⟩ := exists_isRotatedTriangleSign hM hm hne' hna
  obtain ⟨r₂, v₂, k₂⟩ := exists_isRotatedTriangleSign hM (isGeneric_neg hm) hb hnc
  have A := h.mul_rotated_eq hm ha hb hc he hη k₃ k₁ k₂
  have A' := h.mul_rotated_eq hm ha hb hc he' hη' k₃' k₁' k₂
  have M := k₁.middle_mul_eq k₁' h.strip h.triangle hm hne hne' hna
  have F := h.first_mul_eq hne hne' ha hb hnc k₃ k₃' (by simpa using hflip)
  rw [endParity_neg he, endParity_neg he'] at M F
  rw [endParity_neg hc] at F
  have hr : r₂ * r₂ = 1 := by rcases v₂ with rfl | rfl <;> rfl
  have key : ∀ p q r x y m u : ZMod 2, (-1 : ℤ) ^ ((p + x + u) * (x + y)).val =
      (-1) ^ ((x + u + p + q + (r + u)) * (y + u + (x + u))).val *
        (-1) ^ (m.val * (y + u + (x + u)).val) *
          ((-1) ^ ((q + r + m + u).val * (m + x + p + u).val) *
            (-1) ^ ((q + r + m + u).val * (m + y + p + u).val)) := by decide
  rw [key (endParity a) (endParity b) (endParity c) (endParity e) (endParity e') (endParity m),
    ← A, ← A', ← M, ← F]
  have a₁ := neg_one_pow_mul_self ((endParity b + endParity c + endParity m + d).val *
    (endParity m + endParity e + endParity a + d).val)
  have a₂ := neg_one_pow_mul_self ((endParity b + endParity c + endParity m + d).val *
    (endParity m + endParity e' + endParity a + d).val)
  rw [← A] at a₁
  rw [← A'] at a₂
  linear_combination c₀ * (η' * η₃' * r₁') ^ 2 * a₁ + c₀ * a₂ - c₀ * (η' * η₃' * r₁') ^ 2 * hr

/-- **The third end**: at two ends the signs of the turn multiply to one of the parities. -/
theorem third_mul_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (hc' : IsGeneric c')
    (he : IsGeneric e) (hη : IsTurnAt sgn a b c e η) (hη' : IsTurnAt sgn a b c' e η') :
    η' * η = (-1) ^ ((endParity a + d) * (endParity c' + endParity c)).val := by
  have hM := h.triangle.isModelSign
  have hne := isGeneric_neg he
  have hna := isGeneric_neg ha
  have hnc := isGeneric_neg hc
  have hnc' := isGeneric_neg hc'
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ, IsGeneric m := ⟨_, isGeneric_halfPi⟩
  have hnm := isGeneric_neg hm
  obtain ⟨η₃, -, k₃⟩ := h.exists_isTurnAt hne ha hb hnc
  obtain ⟨η₃', -, k₃'⟩ := h.exists_isTurnAt hne ha hb hnc'
  obtain ⟨r₁, v₁, k₁⟩ := exists_isRotatedTriangleSign hM hm hne hna
  obtain ⟨r₂, -, k₂⟩ := exists_isRotatedTriangleSign hM hnm hb hnc
  obtain ⟨r₂', -, k₂'⟩ := exists_isRotatedTriangleSign hM hnm hb hnc'
  obtain ⟨c₀, v₀, hflip⟩ := exists_flipSign_neg h.strip hc hc'
  have A := h.mul_rotated_eq hm ha hb hc he hη k₃ k₁ k₂
  have A' := h.mul_rotated_eq hm ha hb hc' he hη' k₃' k₁ k₂'
  have L := h.last_mul_eq hne ha hb hnc hnc' k₃ k₃' (by simpa using hflip)
  have R := k₂.last_mul_eq_pow k₂' h.strip h.triangle hnm hb hnc hnc' (by simpa using hflip)
  rw [endParity_neg hc, endParity_neg hc'] at L R
  rw [endParity_neg he] at L
  rw [endParity_neg hm] at R
  have key : ∀ p q r x y m u : ZMod 2, (-1 : ℤ) ^ ((p + u) * (y + x)).val =
      (-1) ^ ((q + x + m + u).val * (m + r + p + u).val) *
        (-1) ^ ((q + y + m + u).val * (m + r + p + u).val) *
          ((-1) ^ ((r + u + (x + u) + u) * (x + u + (y + u))).val *
            (-1) ^ ((m + u + (x + u) + u).val * (x + u + (y + u)).val)) := by decide
  have hr : r₁ * r₁ * (c₀ * c₀) = 1 := by
    rcases v₁ with rfl | rfl <;> rcases v₀ with rfl | rfl <;> rfl
  rw [key (endParity a) (endParity b) (endParity e) (endParity c) (endParity c') (endParity m),
    ← A, ← A']
  generalize (-1 : ℤ) ^ ((endParity e + d + (endParity c + d) + d) *
    (endParity c + d + (endParity c' + d))).val = X at L ⊢
  generalize (-1 : ℤ) ^ ((endParity m + d + (endParity c + d) + d).val *
    (endParity c + d + (endParity c' + d)).val) = Y at R ⊢
  linear_combination -(η' * η * r₁ ^ 2 * (r₂' * r₂ * Y)) * L - η' * η * r₁ ^ 2 * c₀ * R -
    η' * η * hr

/-- **The second end**: at two ends the signs of the turn multiply to one of the parities. -/
theorem second_mul_eq (ha : IsGeneric a) (hb : IsGeneric b) (hb' : IsGeneric b')
    (hc : IsGeneric c) (he : IsGeneric e) (hη : IsTurnAt sgn a b c e η)
    (hη' : IsTurnAt sgn a b' c e η') :
    η' * η = (-1) ^ (endParity a * (endParity b' + endParity b)).val := by
  have hM := h.triangle.isModelSign
  have hne := isGeneric_neg he
  have hna := isGeneric_neg ha
  have hnc := isGeneric_neg hc
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ, IsGeneric m := ⟨_, isGeneric_halfPi⟩
  have hnm := isGeneric_neg hm
  obtain ⟨η₃, -, k₃⟩ := h.exists_isTurnAt hne ha hb hnc
  obtain ⟨η₃', -, k₃'⟩ := h.exists_isTurnAt hne ha hb' hnc
  obtain ⟨r₁, v₁, k₁⟩ := exists_isRotatedTriangleSign hM hm hne hna
  obtain ⟨r₂, -, k₂⟩ := exists_isRotatedTriangleSign hM hnm hb hnc
  obtain ⟨r₂', -, k₂'⟩ := exists_isRotatedTriangleSign hM hnm hb' hnc
  have A := h.mul_rotated_eq hm ha hb hc he hη k₃ k₁ k₂
  have A' := h.mul_rotated_eq hm ha hb' hc he hη' k₃' k₁ k₂'
  have L := h.third_mul_eq hne ha hb hb' hnc k₃ k₃'
  have R := k₂.middle_mul_eq k₂' h.strip h.triangle hnm hb hb' hnc
  rw [endParity_neg he] at L
  rw [endParity_neg hm] at R
  have key : ∀ p r x y q m u : ZMod 2, (-1 : ℤ) ^ (p * (y + x)).val =
      (-1) ^ ((x + q + m + u).val * (m + r + p + u).val) *
        (-1) ^ ((y + q + m + u).val * (m + r + p + u).val) *
          ((-1) ^ ((r + u + u) * (y + x)).val * (-1) ^ ((m + u).val * (y + x).val)) := by decide
  have hr : r₁ * r₁ = 1 := by rcases v₁ with rfl | rfl <;> rfl
  have u₁ := neg_one_pow_mul_self ((endParity e + d + d) * (endParity b' + endParity b)).val
  have u₂ := neg_one_pow_mul_self ((endParity m + d).val * (endParity b' + endParity b).val)
  rw [key (endParity a) (endParity e) (endParity b) (endParity b') (endParity c) (endParity m) d,
    ← A, ← A']
  rw [← L] at u₁ ⊢
  rw [← R] at u₂ ⊢
  linear_combination -(η' * η * (η₃' * η₃) ^ 2 * (r₂' * r₂) ^ 2) * hr -
    η' * η * (r₂' * r₂) ^ 2 * u₁ - η' * η * u₂

/-- The product of the signs of the turn and of the rotations of the triangle with the ends `a`, `q`
and `e` keeps with the last end. -/
theorem neck_last_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e)
    (he' : IsGeneric e') (hq : IsGeneric q) (hη : IsTurnAt sgn a b c e η)
    (hη' : IsTurnAt sgn a b c e' η') (hρ : IsRotatedTriangleSign t a q e ρ)
    (hρ' : IsRotatedTriangleSign t a q e' ρ') : η' * ρ' * (η * ρ) = 1 := by
  obtain ⟨c₀, v₀, hflip⟩ := exists_flipSign_neg h.strip (isGeneric_neg he) (isGeneric_neg he')
  have L := h.last_mul_eq ha hb hc he he' hη hη' (by simpa using hflip)
  have R := hρ.last_mul_eq_pow hρ' h.strip h.triangle ha hq he he' (by simpa using hflip)
  have key : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x.val * y.val) = (-1) ^ (x * y).val := by decide
  rw [key] at R
  have u := neg_one_pow_mul_self ((endParity a + endParity e + d) *
    (endParity e + endParity e')).val
  have hr : c₀ * c₀ = 1 := by rcases v₀ with rfl | rfl <;> rfl
  generalize (-1 : ℤ) ^ ((endParity a + endParity e + d) * (endParity e + endParity e')).val = X
    at L R u
  linear_combination -(η' * ρ' * (η * ρ)) * u + ρ' * ρ * X * L + c₀ * R + hr

/-- The product of the signs of the turn and of the rotations of the triangle with the ends `a`, `q`
and `e` keeps with the first end when the triangle with the ends `b`, `c` and `q` is even. -/
theorem neck_first_eq (ha : IsGeneric a) (ha' : IsGeneric a') (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) (hq : IsGeneric q)
    (hp : endParity b + endParity c + endParity q + d = 0) (hη : IsTurnAt sgn a b c e η)
    (hη' : IsTurnAt sgn a' b c e η') (hρ : IsRotatedTriangleSign t a q e ρ)
    (hρ' : IsRotatedTriangleSign t a' q e ρ') : η' * ρ' * (η * ρ) = 1 := by
  obtain ⟨c₀, v₀, hflip⟩ := exists_flipSign_neg h.strip ha ha'
  have L := h.first_mul_eq ha ha' hb hc he hη hη' hflip
  have R := hρ.first_mul_eq_pow hρ' h.strip h.triangle ha ha' hq he hflip
  have key : ∀ p p' q r x y u : ZMod 2, q + r + y + u = 0 →
      (-1 : ℤ) ^ ((p + y + x + u).val * (p + p').val) =
        (-1) ^ ((p + q + r + x) * (p' + p)).val := by
    decide
  rw [key _ _ _ _ _ _ _ hp] at R
  have u := neg_one_pow_mul_self ((endParity a + endParity b + endParity c + endParity e) *
    (endParity a' + endParity a)).val
  have hr : c₀ * c₀ = 1 := by rcases v₀ with rfl | rfl <;> rfl
  generalize (-1 : ℤ) ^ ((endParity a + endParity b + endParity c + endParity e) *
    (endParity a' + endParity a)).val = X at L R u
  linear_combination -(η' * ρ' * (η * ρ)) * hr + ρ' * ρ * c₀ * L + c₀ * R + hr

/-- **The sign at the lower neck** is one number, next to a sign of the parity of the third end. -/
theorem exists_isLowerNeckSign : ∃ μ, IsLowerNeckSign t sgn μ := by
  have hM := h.triangle.isModelSign
  by_cases hex : ∃ b c q : Fin d → ℝ, IsGeneric b ∧ IsGeneric c ∧ IsGeneric q ∧
      endParity b + endParity c + endParity q + d = 0
  swap
  · exact ⟨1, Or.inl rfl, fun a b c e q _ hb hc _ hq hp => absurd ⟨b, c, q, hb, hc, hq, hp⟩ hex⟩
  obtain ⟨b₀, c₀, q₀, hb₀, hc₀, hq₀, hp₀⟩ := hex
  obtain ⟨a₀, ha₀⟩ : ∃ m : Fin d → ℝ, IsGeneric m := ⟨_, isGeneric_halfPi⟩
  obtain ⟨η₀, v₀, k₀⟩ := h.exists_isTurnAt ha₀ hb₀ hc₀ ha₀
  obtain ⟨ρ₀, w₀, j₀⟩ := exists_isRotatedTriangleSign hM ha₀ hq₀ ha₀
  have hμ : ∀ x : ZMod 2, (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := by decide
  refine ⟨-η₀ * ρ₀ * (-1) ^ (d * endParity c₀).val, ?_,
    fun a b c e q ha hb hc he hq hp η ρ hη hρ => ?_⟩
  · rcases v₀ with rfl | rfl <;> rcases w₀ with rfl | rfl <;>
      rcases hμ (d * endParity c₀) with h | h <;> rw [h] <;> simp
  obtain ⟨η₁, -, k₁⟩ := h.exists_isTurnAt ha₀ hb hc he
  obtain ⟨η₂, v₂, k₂⟩ := h.exists_isTurnAt ha₀ hb hc ha₀
  obtain ⟨η₃, v₃, k₃⟩ := h.exists_isTurnAt ha₀ hb₀ hc ha₀
  obtain ⟨ρ₁, -, j₁⟩ := exists_isRotatedTriangleSign hM ha₀ hq he
  obtain ⟨ρ₂, w₂, j₂⟩ := exists_isRotatedTriangleSign hM ha₀ hq ha₀
  have e₁ := h.neck_first_eq ha ha₀ hb hc he hq hp hη k₁ hρ j₁
  have e₂ := h.neck_last_eq ha₀ hb hc he ha₀ hq k₁ k₂ j₁ j₂
  have e₃ := h.second_mul_eq ha₀ hb hb₀ hc ha₀ k₂ k₃
  have e₄ := h.third_mul_eq ha₀ hb₀ hc hc₀ ha₀ k₃ k₀
  have e₅ := j₂.middle_mul_eq j₀ h.strip h.triangle ha₀ hq hq₀ ha₀
  have e₆ : η * ρ = η₂ * ρ₂ := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e₁ with ⟨x, y⟩ | ⟨x, y⟩ <;>
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' e₂ with ⟨z, w⟩ | ⟨z, w⟩ <;> omega
  have key : ∀ p y z x y' z' x' u : ZMod 2, y + z + x + u = 0 → y' + z' + x' + u = 0 →
      (-1 : ℤ) ^ (p * (y' + y)).val * (-1) ^ ((p + u) * (z' + z)).val *
        (-1) ^ (p.val * (x' + x).val) = (-1) ^ (u * z').val * (-1) ^ (u * z).val := by decide
  have e₇ := key (endParity a₀) _ _ _ _ _ _ _ hp hp₀
  rw [← e₃, ← e₄, ← e₅] at e₇
  have r₃ : η₃ * η₃ = 1 := by rcases v₃ with rfl | rfl <;> rfl
  have r₀ : η₀ * ρ₀ * (η₀ * ρ₀) = 1 := by
    rcases v₀ with rfl | rfl <;> rcases w₀ with rfl | rfl <;> rfl
  rw [neg_mul, e₆]
  linear_combination -(η₀ * ρ₀) * e₇ + η₂ * ρ₂ * (η₀ * ρ₀) ^ 2 * r₃ + η₂ * ρ₂ * r₀

/-- **Four turns**: their signs multiply to one. -/
theorem round_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e)
    {η₀ η₁ η₂ η₃ : ℤ} (h₀ : IsTurnAt sgn a b c e η₀) (h₁ : IsTurnAt sgn b c (-e) (-a) η₁)
    (h₂ : IsTurnAt sgn c (-e) a (-b) η₂) (h₃ : IsTurnAt sgn (-e) a b (-c) η₃) :
    η₀ * η₁ * (η₂ * η₃) = 1 := by
  have hM := h.triangle.isModelSign
  have hne := isGeneric_neg he
  have hnb := isGeneric_neg hb
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ, IsGeneric m := ⟨_, isGeneric_halfPi⟩
  have hnm := isGeneric_neg hm
  obtain ⟨r₁, v₁, k₁⟩ := exists_isRotatedTriangleSign hM hm hne (isGeneric_neg ha)
  obtain ⟨r₂, v₂, k₂⟩ := exists_isRotatedTriangleSign hM hnm hb (isGeneric_neg hc)
  have A := h.mul_rotated_eq hm ha hb hc he h₀ h₃ k₁ k₂
  have B := h.mul_rotated_eq hnm hc hne ha hnb h₂ (by rwa [neg_neg]) (by rwa [neg_neg])
    (by rwa [neg_neg])
  rw [endParity_neg hb, endParity_neg he, endParity_neg hm] at B
  have key : ∀ p q r x m u : ZMod 2, (-1 : ℤ) ^ ((x + u + p + (m + u) + u).val *
      (m + u + (q + u) + r + u).val) = (-1) ^ ((q + r + m + u).val * (m + x + p + u).val) := by
    decide
  rw [key] at B
  have u := neg_one_pow_mul_self ((endParity b + endParity c + endParity m + d).val *
    (endParity m + endParity e + endParity a + d).val)
  have hr : r₁ * r₁ * (r₂ * r₂) = 1 := by
    rcases v₁ with rfl | rfl <;> rcases v₂ with rfl | rfl <;> rfl
  generalize (-1 : ℤ) ^ ((endParity b + endParity c + endParity m + d).val *
    (endParity m + endParity e + endParity a + d).val) = X at A B u
  linear_combination η₂ * η₁ * (r₂ * r₁) * A + X * B + u - η₀ * η₁ * (η₂ * η₃) * hr

variable (hins : IsNormalised s)
include hins

/-- Whole turns of the first end keep the sign of the turn. -/
theorem isTurnAt_shiftEnd (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) (n : ℤ) (hη : IsTurnAt sgn (shiftEnd n a) b c e η) :
    IsTurnAt sgn a b c e η := by
  have hM := h.triangle.isModelSign
  have ha' := ha.shiftEnd n
  obtain ⟨η', v', k'⟩ := h.exists_isTurnAt ha hb hc he
  obtain ⟨r, v, k⟩ := exists_isRotatedTriangleSign hM ha he he
  obtain ⟨r', w, j⟩ := exists_isRotatedTriangleSign hM ha' he he
  obtain ⟨c₀, -, hflip⟩ := exists_flipSign_neg h.strip ha ha'
  have L := h.first_mul_eq ha ha' hb hc he k' hη hflip
  have R := k.first_mul_eq j h.strip h.triangle ha ha' he he
    (FarFloer.Signs.endParity_shiftEnd n a) hflip
  have e₁ : r' = r := k.shift n 0 0 (by rwa [shiftEnd_zero]) h.strip hins
    h.triangle ha he he
  rw [FarFloer.Signs.endParity_shiftEnd, CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero,
    pow_zero, ← R, e₁] at L
  rwa [show η = η' by
    rcases v with rfl | rfl <;> rcases v' with rfl | rfl <;> linarith]

/-- **The turn at a shift** of the upper end has the sign of the turn. -/
theorem isTurnAt_of_model [NeZero d] (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) {n : ℤ} {φ ψ : Fin 4 → Fin d → ℝ} (hφ : φ = ![a, b, c, shiftEnd n e])
    (hψ : ψ = turnedEnds (rotatedEnds n φ)) (hη : IsTurnModelSign n φ (sgn φ) (sgn ψ) η) :
    IsTurnAt sgn a b c e η := by
  subst hφ hψ
  have hk := hη.potentialTurnSign h.rectangle
    (fun φ n hφ H hH B b hB hb => sgn_rotated_eq h.triangle h.rectangle h.neck hφ n hH hB hb)
    (isGenericEnds_vec ha hb hc (he.shiftEnd n))
  have er : rotatedEnds n ![a, b, c, shiftEnd n e] = ![shiftEnd (-n) a, b, c, e] := by
    funext j
    fin_cases j <;> simp [rotatedEnds, shiftEnd_add, shiftEnd_zero]
  rw [er, turnedEnds_vec] at hk
  exact h.isTurnAt_shiftEnd hins ha hb hc he (-n) hk

/-- **Two turns at a shift** of the upper end have the signs of one turn after the other. -/
theorem doubleTurn_eq [NeZero d] (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) {n : ℤ} {φ ψ : Fin 4 → Fin d → ℝ} (hφ : φ = ![a, b, c, shiftEnd n e])
    (hψ : ψ = ![c, -e, a, shiftEnd n (-b)]) {η₀ η₁ σ : ℤ} (h₀ : IsTurnAt sgn a b c e η₀)
    (h₁ : IsTurnAt sgn b c (-e) (-a) η₁)
    (hσ : IsDoubleTurnModelSign n φ (sgn φ) (sgn ψ) σ) : σ = η₀ * η₁ := by
  have hne := isGeneric_neg he
  have hna := isGeneric_neg ha
  have hnb := isGeneric_neg hb
  have hnc := isGeneric_neg hc
  have hneg : ∀ x : Fin d → ℝ, -shiftEnd (-n) (-x) = shiftEnd n x := fun x => by
    funext i
    simp only [shiftEnd, Pi.neg_apply]
    split_ifs <;> push_cast <;> ring
  set φ₃ : Fin 4 → Fin d → ℝ := ![-e, a, b, shiftEnd n (-c)] with hφ₃
  have e₀ : turnedEnds (rotatedEnds n φ₃) = φ := by
    rw [hφ, hφ₃]
    funext j
    fin_cases j <;> simp [turnedEnds, rotatedEnds, shiftEnd_add, shiftEnd_zero, hneg]
  have e₂ : turnedEnds (turnedEnds (cornerRotatedEnds n φ)) = ψ := by
    rw [hφ, hψ]
    funext j
    fin_cases j <;> simp [turnedEnds, cornerRotatedEnds, shiftEnd_add, shiftEnd_zero]
    simpa using hneg (-b)
  have e₃ : turnedEnds (rotatedEnds n ψ) = φ₃ := by
    rw [hψ, hφ₃]
    funext j
    fin_cases j <;> simp [turnedEnds, rotatedEnds, shiftEnd_add, shiftEnd_zero]
    simpa using hneg (-c)
  have g₃ := isGenericEnds_vec hne ha hb (hnc.shiftEnd n)
  have g₂ := isGenericEnds_vec hc hne ha (hnb.shiftEnd n)
  rw [← hφ₃] at g₃
  rw [← hψ] at g₂
  obtain ⟨σ₃, v₃, k₃⟩ := exists_isTurnModelSign (n := n) g₃ (h.rectangle _ g₃)
    (h.rectangle _ (isGenericEnds_rotatedEnds n g₃))
    (h.rectangle _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n g₃)))
  obtain ⟨σ₂, v₂, k₂⟩ := exists_isTurnModelSign (n := n) g₂ (h.rectangle _ g₂)
    (h.rectangle _ (isGenericEnds_rotatedEnds n g₂))
    (h.rectangle _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n g₂)))
  have t₃ := h.isTurnAt_of_model hins hne ha hb hnc hφ₃ rfl k₃
  have t₂ := h.isTurnAt_of_model hins hc hne ha hnb hψ rfl k₂
  have hh : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have key := turnLoop_sign_eq_one hh
    (FloerTheory.SignedRectangles.fifth_lt_dualHeight (by norm_num) hh).le g₃
    ((h.rectangle _ g₃).model _ hh) (exists_rectanglePotential _ _ _ _ hh) k₃
    (by rw [e₀]; exact hσ) (by rw [e₀, e₂]; exact e₃ ▸ k₂)
  have hround := h.round_eq ha hb hc he h₀ h₁ t₂ t₃
  rcases v₂ with rfl | rfl <;> rcases v₃ with rfl | rfl <;> linarith

end IsNormalisedSystem

end RefinedNotions.SignedNaturality

end
