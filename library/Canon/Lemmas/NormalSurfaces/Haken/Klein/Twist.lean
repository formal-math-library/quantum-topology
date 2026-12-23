/-
Groups of shifts of sheets and the universal property of edge labels.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Klein.Cochain
import Mathlib.Tactic.Abel

/-!
# Shifts of sheets

A group `P` acting on sheets and a normalised two-cocycle `ω` on it with values in functions of
the sheets to an elementary abelian 2-group give the group of pairs of an element and a shift of
every sheet. Edge labels are universal when labels in every group factor through them.

## Main definitions and results

* `NormalSurfaces.Haken.Klein.Twisted`: the group.
* `NormalSurfaces.Haken.Klein.HasUniversalLabels`: the universal property.
* `NormalSurfaces.Haken.Klein.isLabel_oriented`: labels given on increasing pairs.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Haken.Klein

variable {P : Type} [Group P] {S : Type} [MulAction P S] {W : Type} [AddCommGroup W]

/-- A normalised two-cocycle with values in functions of the sheets, in characteristic two. -/
structure IsTwist (ω : P → P → S → W) : Prop where
  /-- Every value has order two. -/
  add_self : ∀ w : W, w + w = 0
  /-- The identity twists nothing from the left. -/
  one_left : ∀ q y, ω 1 q y = 0
  /-- The identity twists nothing from the right. -/
  one_right : ∀ p y, ω p 1 y = 0
  /-- The cocycle identity. -/
  cocycle : ∀ p q r y, ω p q (r • y) + ω (p * q) r y = ω q r y + ω p (q * r) y

/-- The pairs of an element and a shift of every sheet. -/
@[ext]
structure Twisted {ω : P → P → S → W} (hω : IsTwist ω) where
  /-- The element. -/
  point : P
  /-- The shift. -/
  shift : S → W

namespace Twisted

variable {ω : P → P → S → W} {hω : IsTwist ω}

instance : One (Twisted hω) := ⟨⟨1, 0⟩⟩

instance : Mul (Twisted hω) :=
  ⟨fun a b => ⟨a.point * b.point, fun y =>
    a.shift (b.point • y) + b.shift y + ω a.point b.point y⟩⟩

instance : Inv (Twisted hω) :=
  ⟨fun a => ⟨a.point⁻¹, fun y => a.shift (a.point⁻¹ • y) + ω a.point⁻¹ a.point (a.point⁻¹ • y)⟩⟩

/-- The element of the identity is the identity. -/
@[simp] theorem point_one : (1 : Twisted hω).point = 1 := rfl

/-- The identity shifts nothing. -/
@[simp] theorem shift_one (y : S) : (1 : Twisted hω).shift y = 0 := rfl
/-- The element of a product is the product of the elements. -/
@[simp] theorem point_mul (a b : Twisted hω) : (a * b).point = a.point * b.point := rfl

/-- The shift of a product. -/
@[simp] theorem shift_mul (a b : Twisted hω) (y : S) :
    (a * b).shift y = a.shift (b.point • y) + b.shift y + ω a.point b.point y := rfl
/-- The element of an inverse is the inverse of the element. -/
@[simp] theorem point_inv (a : Twisted hω) : a⁻¹.point = a.point⁻¹ := rfl

/-- The shift of an inverse. -/
@[simp] theorem shift_inv (a : Twisted hω) (y : S) :
    a⁻¹.shift y = a.shift (a.point⁻¹ • y) + ω a.point⁻¹ a.point (a.point⁻¹ • y) := rfl

instance : Group (Twisted hω) where
  mul_assoc a b c := by
    refine Twisted.ext (mul_assoc _ _ _) (funext fun y => ?_)
    simp only [shift_mul, point_mul, mul_smul]
    have e := hω.cocycle a.point b.point c.point y
    calc _ = a.shift (b.point • c.point • y) + (b.shift (c.point • y) + c.shift y) +
          (ω a.point b.point (c.point • y) + ω (a.point * b.point) c.point y) := by abel
      _ = _ := by rw [e]; abel
  one_mul a := by
    refine Twisted.ext (one_mul _) (funext fun y => ?_)
    simp [hω.one_left]
  mul_one a := by
    refine Twisted.ext (mul_one _) (funext fun y => ?_)
    simp [hω.one_right]
  inv_mul_cancel a := by
    refine Twisted.ext (inv_mul_cancel _) (funext fun y => ?_)
    simp only [shift_mul, shift_inv, point_inv, inv_smul_smul, shift_one]
    calc _ = (a.shift y + a.shift y) + (ω a.point⁻¹ a.point y + ω a.point⁻¹ a.point y) := by abel
      _ = 0 := by rw [hω.add_self, hω.add_self, add_zero]

/-- The element of a pair, as a homomorphism. -/
def pointHom : Twisted hω →* P where
  toFun := point
  map_one' := rfl
  map_mul' _ _ := rfl

end Twisted

variable {ι : Type} [LinearOrder ι] {tets : Finset (Finset ι)}

/-- Labels in every group factor through `ℓ`, compatibly with the labels themselves. -/
def HasUniversalLabels (tets : Finset (Finset ι)) (ℓ : ι → ι → P) : Prop :=
  ∀ (G : Type) [Group G] (N : ι → ι → G), IsLabel tets N →
    ∃ (Φ : P →* G) (κ : ι → G),
      (∀ t ∈ tets, ∀ u ∈ t, ∀ v ∈ t, N u v = (κ u)⁻¹ * Φ (ℓ u v) * κ v) ∧
        ∀ π : G →* P, (∀ t ∈ tets, ∀ u ∈ t, ∀ v ∈ t, π (N u v) = ℓ u v) → ∀ p, π (Φ p) = p

/-- A function of increasing pairs, inverted on decreasing ones. -/
def oriented {G : Type*} [Group G] (M : ι → ι → G) (u v : ι) : G :=
  if u < v then M u v else if v < u then (M v u)⁻¹ else 1

/-- **Labels on increasing pairs** that multiply along increasing triples are labels. -/
theorem isLabel_oriented {G : Type*} [Group G] {M : ι → ι → G}
    (hM : ∀ t ∈ tets, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, u < v → v < w → M u v * M v w = M u w) :
    IsLabel tets (oriented M) := by
  intro t ht u hu v hv w hw
  have huv := @hM t ht u hu v hv w hw
  have huw := @hM t ht u hu w hw v hv
  have hvu := @hM t ht v hv u hu w hw
  have hvw := @hM t ht v hv w hw u hu
  have hwu := @hM t ht w hw u hu v hv
  have hwv := @hM t ht w hw v hv u hu
  unfold oriented
  rcases lt_trichotomy u v with h₁ | rfl | h₁
  · rcases lt_trichotomy v w with h₂ | rfl | h₂
    · simp [h₁, h₂, h₁.trans h₂, huv h₁ h₂]
    · simp [h₁]
    · rcases lt_trichotomy u w with h₃ | rfl | h₃
      · simp [h₁, h₂, h₂.not_gt, h₃, ← huw h₃ h₂]
      · simp [h₁, h₁.not_gt]
      · simp [h₁, h₂, h₂.not_gt, h₃, h₃.not_gt, ← hwu h₃ h₁, mul_inv_rev]
  · simp
  · rcases lt_trichotomy v w with h₂ | rfl | h₂
    · rcases lt_trichotomy u w with h₃ | rfl | h₃
      · simp [h₁, h₁.not_gt, h₂, h₃, ← hvu h₁ h₃]
      · simp [h₁, h₁.not_gt]
      · simp [h₁, h₁.not_gt, h₂, h₃, h₃.not_gt, ← hvw h₂ h₃, mul_inv_rev]
    · simp [h₁, h₁.not_gt]
    · simp [h₁, h₁.not_gt, h₂, h₂.not_gt, h₂.trans h₁, (h₂.trans h₁).not_gt, ← hwv h₂ h₁,
        mul_inv_rev]

end NormalSurfaces.Haken.Klein
