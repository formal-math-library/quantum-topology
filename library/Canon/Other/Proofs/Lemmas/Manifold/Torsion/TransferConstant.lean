import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentChar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Specialisation

/-!
# The constant between two transfers

The torsion of a complex of faces with real coefficients is real. So the constant of the middle
faces is real, and two transfers that are inverse to each other at opposite logarithms pin it to a
sign.

## Main results

* `Canon.BasedChainComplex.exists_torsion_ofFaces_eq_ofReal`
* `Canon.BasedChainComplex.exists_sign_eq_of_transfers`
-/

noncomputable section

open Complex

namespace Canon.BasedChainComplex

/-- A complex of faces with real coefficients has real torsion. -/
theorem exists_torsion_ofFaces_eq_ofReal {σ : Type*} [Fintype σ] {deg : σ → ℕ} {a : σ → σ → ℂ}
    (ha : IsSquareZero deg a) (hreal : ∀ r s, (a r s).im = 0) (h : (ofFaces deg a ha).IsAcyclic) :
    ∃ r : ℝ, h.torsion = r := by
  have hre : ∀ r s, ((a r s).re : ℂ) = a r s := fun r s => Complex.ext rfl (hreal r s).symm
  have hR : IsSquareZero deg fun r s => (a r s).re := fun r s hd => by
    have := ha r s hd
    rw [← Complex.ofReal_inj]
    push_cast
    simpa only [hre] using this
  have e : (ofFaces deg _ hR).baseChange Complex.ofRealHom = ofFaces deg a ha := by
    rw [baseChange_ofFaces]
    congr 1
    exact funext fun r => funext fun s => hre r s
  have hf : ((ofFaces deg _ hR).baseChange Complex.ofRealHom).IsAcyclic := e.symm ▸ h
  obtain ⟨-, p, q, -, hq, hpq, -⟩ := exists_torsion_baseChange_eq_div Complex.ofRealHom
    Complex.ofRealHom Complex.ofReal_injective hf
  refine ⟨p / q, ?_⟩
  have ht : h.torsion = hf.torsion := by congr 1; exact e.symm
  rw [ht, Complex.ofReal_div]
  exact (eq_div_iff hq).2 hpq

/-- If `C u` is, up to sign, a real constant times the value of the exponent `k` times `E u`, and
`E u` is up to sign `C (-u)`, the constant is a sign. -/
theorem exists_sign_eq_of_transfers {n : ℕ} {C E : (Fin n → ℂ) → BasedChainComplex ℂ}
    {k : Fin n → ℤ} {r : ℝ}
    (hlast : ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((C u).IsAcyclic ↔ (E u).IsAcyclic) ∧ ∃ ε : ℤˣ, ∀ (hC : (C u).IsAcyclic)
        (hE : (E u).IsAcyclic),
          hC.torsion = ((ε : ℤ) : ℂ) * exponentChar u k * r * hE.torsion)
    (hfirst : ∀ u : Fin n → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∃ ε : ℤˣ, ∀ (hC : (C (-u)).IsAcyclic) (hE : (E u).IsAcyclic),
        hE.torsion = ((ε : ℤ) : ℂ) * hC.torsion)
    {u : Fin n → ℂ} (hu : ∀ i, exp (2 * u i) ≠ 1) (h : (C u).IsAcyclic)
    (h' : (C (-u)).IsAcyclic) : ∃ ε : ℤˣ, r = ((ε : ℤ) : ℝ) := by
  have hu' : ∀ i, exp (2 * (-u) i) ≠ 1 := fun i => by simpa [exp_neg] using hu i
  have hE := (hlast u hu).1.1 h
  have hE' := (hlast (-u) hu').1.1 h'
  obtain ⟨ε₁, h₁⟩ := (hlast u hu).2
  obtain ⟨ε₂, h₂⟩ := hfirst u hu
  obtain ⟨ε₃, h₃⟩ := (hlast (-u) hu').2
  obtain ⟨ε₄, h₄⟩ := hfirst (-u) hu'
  have hC : (C (-(-u))).IsAcyclic := by rw [neg_neg]; exact h
  have heq : hC.torsion = h.torsion := by congr 1; rw [neg_neg]
  have hone : (exponentChar u k : ℂ) * exponentChar (-u) k = 1 := by
    rw [← exponentChar_neg, ← Units.val_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one, Units.val_one]
  set e : ℤˣ := ε₁ * ε₂ * ε₃ * ε₄
  have key : h.torsion = ((e : ℤ) : ℂ) * r ^ 2 * h.torsion := by
    conv_lhs => rw [h₁ h hE, h₂ h' hE, h₃ h' hE', h₄ hC hE', heq]
    simp only [e, Units.val_mul, Int.cast_mul]
    linear_combination ((ε₁ : ℤ) : ℂ) * (ε₂ : ℤ) * (ε₃ : ℤ) * (ε₄ : ℤ) * (r : ℂ) ^ 2 *
      h.torsion * hone
  have h1 : ((e : ℤ) : ℂ) * (r : ℂ) ^ 2 = 1 :=
    (mul_eq_right₀ (BasedChainComplex.torsion_ne_zero _)).1 key.symm
  have h2 : ((e : ℤ) : ℝ) * r ^ 2 = 1 := by exact_mod_cast h1
  rcases Int.units_eq_one_or e with he | he <;> rw [he] at h2
  · have h3 : r ^ 2 = 1 := by simpa using h2
    rcases sq_eq_one_iff.1 h3 with hr | hr
    · exact ⟨1, by simp [hr]⟩
    · exact ⟨-1, by simp [hr]⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h2
    nlinarith [sq_nonneg r]

end Canon.BasedChainComplex

end
