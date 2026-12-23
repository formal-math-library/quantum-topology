import Canon.Lemmas.QuantumTorus.FlipRelations

/-!
# The lattice maps of the pentagon on the orthogonal of the two directions

Five quantum mutations alternately in two directions `a`, `b` have monomial parts `M₀, …, M₄`
that are steps of the pentagon (`Skein.QuantumTorus.FractionField.IsPentagonStep`). This file
proves the part of the pentagon relation that concerns the lattice only: on the vectors orthogonal
to `a` and `b` the composite `M₀ ∘ M₁ ∘ M₂ ∘ M₃ ∘ M₄` agrees with every isometry that exchanges
`a` and `b` and moves every vector by a combination of them.

* `Skein.QuantumTorus.FractionField.IsPentagonStep.apply_orthogonal`: one step carries the
  orthogonal of `a` and `b` to itself.
* `Skein.QuantumTorus.FractionField.IsPentagonStep.comp_eq_of_orthogonal`: the composite of the
  five steps on the orthogonal of `a` and `b`.
-/

namespace Skein

namespace QuantumTorus

namespace FractionField

variable {Λ : Type*} [AddCommGroup Λ]

/-- A step of the pentagon in the direction `a` with second direction `b` sends a vector that is
orthogonal to `a` and `b` for the second form to a vector orthogonal to `a` and `b` for the first
form, and moves it by a multiple of `a`. -/
theorem IsPentagonStep.apply_orthogonal {ω ω' : Λ →+ Λ →+ ℤ} {M : Λ →+ Λ} {a b : Λ}
    (h : IsPentagonStep ω ω' M a b) {z : Λ} (hza : ω' z a = 0) (hzb : ω' z b = 0) :
    ω (M z) a = 0 ∧ ω (M z) b = 0 ∧ ∃ n : ℤ, M z = z + n • a := by
  obtain ⟨hiso, hMa, hMb, hMx⟩ := h
  have h1 : ω (M z) a = 0 := by
    have h2 := hiso z a
    rw [hMa, map_neg, hza, neg_eq_zero] at h2
    exact h2
  refine ⟨h1, ?_, hMx z⟩
  have h2 := hiso z b
  rw [hMb, map_add, hzb] at h2
  split_ifs at h2 with h3
  · rw [h1, add_zero] at h2
    exact h2
  · rw [map_zero, add_zero] at h2
    exact h2

/-- **The lattice part of the pentagon relation.** Let `M₀, …, M₄` be steps of the pentagon
alternately in the directions `a` and `b`, with `ω₀ a b = ± 1`, and let `P` be an isometry from
`ω₅` to `ω₀` that exchanges `a` and `b` and moves every vector by a combination of them. Then
`M₀ ∘ M₁ ∘ M₂ ∘ M₃ ∘ M₄` and `P` agree on the vectors orthogonal to `a` and `b` for `ω₅`. -/
theorem IsPentagonStep.comp_eq_of_orthogonal {ω₀ ω₁ ω₂ ω₃ ω₄ ω₅ : Λ →+ Λ →+ ℤ}
    {M₀ M₁ M₂ M₃ M₄ P : Λ →+ Λ} {a b : Λ} (hω : ∀ x, ω₀ x x = 0)
    (h₀ : IsPentagonStep ω₀ ω₁ M₀ a b) (h₁ : IsPentagonStep ω₁ ω₂ M₁ b a)
    (h₂ : IsPentagonStep ω₂ ω₃ M₂ a b) (h₃ : IsPentagonStep ω₃ ω₄ M₃ b a)
    (h₄ : IsPentagonStep ω₄ ω₅ M₄ a b) (hab : ω₀ a b = 1 ∨ ω₀ a b = -1)
    (hPa : P a = b) (hPb : P b = a) (hPx : ∀ x, ∃ m n : ℤ, P x = x + m • a + n • b)
    (hPiso : ∀ x y, ω₀ (P x) (P y) = ω₅ x y) {y : Λ} (hya : ω₅ y a = 0) (hyb : ω₅ y b = 0) :
    M₀ (M₁ (M₂ (M₃ (M₄ y)))) = P y := by
  obtain ⟨a4, b4, n4, e4⟩ := h₄.apply_orthogonal hya hyb
  obtain ⟨b3, a3, n3, e3⟩ := h₃.apply_orthogonal b4 a4
  obtain ⟨a2, b2, n2, e2⟩ := h₂.apply_orthogonal a3 b3
  obtain ⟨b1, a1, n1, e1⟩ := h₁.apply_orthogonal b2 a2
  obtain ⟨a0, b0, n0, e0⟩ := h₀.apply_orthogonal a1 b1
  obtain ⟨m, n, hP⟩ := hPx y
  have hp1 : ω₀ (P y) a = 0 := by rw [← hPb, hPiso]; exact hyb
  have hp2 : ω₀ (P y) b = 0 := by rw [← hPa, hPiso]; exact hya
  have hd : M₀ (M₁ (M₂ (M₃ (M₄ y)))) = P y + (n0 + n2 + n4 - m) • a + (n1 + n3 - n) • b := by
    rw [e0, e1, e2, e3, e4, hP]
    simp only [sub_smul, add_smul]
    abel
  have hba : ω₀ b a = -ω₀ a b := form_antisymm hω b a
  have c1 : ω₀ (M₀ (M₁ (M₂ (M₃ (M₄ y))))) a = -((n1 + n3 - n) * ω₀ a b) := by
    rw [hd, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hp1, map_zsmul,
      map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hω, hba, smul_zero, zero_add,
      zero_add, smul_eq_mul, mul_neg]
  have c2 : ω₀ (M₀ (M₁ (M₂ (M₃ (M₄ y))))) b = (n0 + n2 + n4 - m) * ω₀ a b := by
    rw [hd, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hp2, map_zsmul,
      map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hω, smul_zero, zero_add,
      add_zero, smul_eq_mul]
  have hε0 : ω₀ a b ≠ 0 := by
    rcases hab with h | h <;> rw [h] <;> norm_num
  rw [a0, zero_eq_neg] at c1
  rw [b0] at c2
  have hn : n1 + n3 - n = 0 := (mul_eq_zero.mp c1).resolve_right hε0
  have hm : n0 + n2 + n4 - m = 0 := (mul_eq_zero.mp c2.symm).resolve_right hε0
  rw [hd, hm, hn, zero_smul, zero_smul, add_zero, add_zero]

end FractionField

end QuantumTorus

end Skein
