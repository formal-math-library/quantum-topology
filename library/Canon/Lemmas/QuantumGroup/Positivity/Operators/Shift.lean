import Canon.Lemmas.NilHecke.DemazureDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Operators that shift the degree

An operator on polynomials shifts the degree by `m` when it maps a homogeneous polynomial of
degree `k` to zero or to a homogeneous polynomial of degree `k + m`.

* `QuantumGroup.PositivityRoute.ShiftsDegree`: the property.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {R σ : Type*} [CommRing R]

/-- The operator maps the polynomials of degree `k` to those of degree `k + m`. -/
def ShiftsDegree (F : Module.End R (MvPolynomial σ R)) (m : ℤ) : Prop :=
  ∀ (k : ℕ) (f : MvPolynomial σ R), f.IsHomogeneous k →
    F f = 0 ∨ ∃ l : ℕ, (l : ℤ) = k + m ∧ (F f).IsHomogeneous l

namespace ShiftsDegree

variable {F G : Module.End R (MvPolynomial σ R)} {m m' : ℤ}

/-- The identity shifts the degree by zero. -/
theorem one : ShiftsDegree (1 : Module.End R (MvPolynomial σ R)) 0 := fun k _ hf =>
  Or.inr ⟨k, (add_zero _).symm, hf⟩

/-- Composition adds the shifts. -/
theorem mul (hF : ShiftsDegree F m) (hG : ShiftsDegree G m') :
    ShiftsDegree (F * G) (m + m') := by
  intro k f hf
  rcases hG k f hf with h | ⟨l, hl, h⟩
  · exact Or.inl (by rw [Module.End.mul_apply, h, map_zero])
  · rcases hF l _ h with h' | ⟨l', hl', h'⟩
    · exact Or.inl (by rw [Module.End.mul_apply, h'])
    · exact Or.inr ⟨l', by omega, h'⟩

/-- Multiplication by a homogeneous polynomial shifts the degree by its degree. -/
theorem mulLeft {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    ShiftsDegree (LinearMap.mulLeft R p) d := fun k f hf =>
  Or.inr ⟨d + k, by push_cast; ring, hp.mul hf⟩

/-- Multiples by homogeneous polynomials add their degree. -/
theorem smul {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hF : ShiftsDegree F m) :
    ShiftsDegree (p • F) (d + m) :=
  (mulLeft hp).mul hF

/-- A divided difference lowers the degree by one. -/
theorem demazure [DecidableEq σ] {a b : σ} (hab : a ≠ b) :
    ShiftsDegree (Soergel.demazure a b : Module.End R (MvPolynomial σ R)) (-1) := by
  intro k f hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (Soergel.demazure_eq_zero_of_mem_weightedHomogeneousSubmodule 1 hab
      (e := 0) hf Nat.zero_lt_one)
  · refine Or.inr ⟨k - 1, by omega, ?_⟩
    exact Soergel.demazure_mem_weightedHomogeneousSubmodule 1 hab (d := k - 1)
      (by rw [Nat.sub_add_cancel hk]; exact hf)

/-- Transport along an isomorphism preserving degrees keeps the shift. -/
theorem map {τ : Type*} (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (h1 : ∀ {f : MvPolynomial σ R} {k : ℕ}, f.IsHomogeneous k → (φ f).IsHomogeneous k)
    (h2 : ∀ {f : MvPolynomial τ R} {k : ℕ}, f.IsHomogeneous k → (φ.symm f).IsHomogeneous k)
    (hF : ShiftsDegree F m) :
    ShiftsDegree ((φ.toLinearMap.comp F).comp φ.symm.toLinearMap) m := by
  intro k f hf
  rcases hF k _ (h2 hf) with h | ⟨l, hl, h⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨l, hl, h1 h⟩

end ShiftsDegree

end QuantumGroup.PositivityRoute

end
