/-
The tangential structure of complex lines.
-/
import Canon.CobordismProgram.TangentialStructure

/-!
# The tangential structure of complex lines

`ℝ^∞` is `ℂ^∞` with the coordinates `2k` and `2k + 1` as real and imaginary parts.  The complex
lines form a subspace of the infinite Grassmannian of planes.  A structure for its inclusion on a
plane field orients the field, and the structures inducing a given orientation at a point are the
pairs of a non-zero complex vector and a point of the upper half plane.

## Main definitions

* `StableMappingClass.complexJ`: multiplication by `i` on `ℝ^∞`.
* `StableMappingClass.ComplexLine`: the space of complex lines.
* `StableMappingClass.complexTheta`: its inclusion, with fibres
  `StableMappingClass.ComplexFibre` and model fibre `StableMappingClass.ComplexModel`.
-/

noncomputable section

namespace StableMappingClass

/-- The coordinate paired with a given one. -/
def pairIndex (n : ℕ) : ℕ :=
  if Even n then n + 1 else n - 1

/-- Pairing coordinates is an involution. -/
theorem pairIndex_pairIndex (n : ℕ) : pairIndex (pairIndex n) = n := by
  rcases Nat.even_or_odd n with h | h
  · rw [pairIndex, pairIndex, if_pos h, if_neg (by simp [Nat.even_add_one, h])]
    rfl
  · obtain ⟨k, rfl⟩ := h
    simp [pairIndex]

/-- The sign of multiplication by `i` at a coordinate. -/
def pairSign (n : ℕ) : ℝ :=
  if Even n then -1 else 1

/-- Multiplication by `i` on `ℝ^∞ = ℂ^∞`. -/
def complexJ : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun v := Finsupp.onFinset (v.support.image pairIndex)
    (fun n => pairSign n * v (pairIndex n)) fun n hn => Finset.mem_image.2
      ⟨pairIndex n, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hn), pairIndex_pairIndex n⟩
  map_add' v w := Finsupp.ext fun n => by simp [mul_add]
  map_smul' c v := Finsupp.ext fun n => by simp [mul_left_comm]

/-- The coordinates of the product with `i`. -/
theorem complexJ_apply (v : ℕ →₀ ℝ) (n : ℕ) : complexJ v n = pairSign n * v (pairIndex n) :=
  rfl

/-- Multiplication by `i` squares to minus one. -/
theorem complexJ_complexJ (v : ℕ →₀ ℝ) : complexJ (complexJ v) = -v := by
  ext n
  rw [complexJ_apply, complexJ_apply, pairIndex_pairIndex, ← mul_assoc, Finsupp.neg_apply]
  suffices h : pairSign n * pairSign (pairIndex n) = -1 by rw [h, neg_one_mul]
  rcases Nat.even_or_odd n with h | h
  · simp [pairSign, pairIndex, h, Nat.even_add_one]
  · obtain ⟨k, rfl⟩ := h
    simp [pairSign, pairIndex]

/-- The complex lines in `ℂ^∞`, a subspace of the infinite Grassmannian of planes. -/
abbrev ComplexLine : Type :=
  {W : TopCat.infiniteGrassmannian 2 // ∀ v ∈ W.1, complexJ v ∈ W.1}

/-- The tangential structure of complex lines. -/
def complexTheta : C(ComplexLine, TopCat.infiniteGrassmannian 2) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The fibres of the bundle of complex lines. -/
abbrev ComplexFibre : ComplexLine → Type :=
  CobordismProgram.TangentialFibre complexTheta

/-- The model fibre of the bundle of complex lines. -/
abbrev ComplexModel : Type :=
  EuclideanSpace ℝ (Fin 2)

end StableMappingClass
