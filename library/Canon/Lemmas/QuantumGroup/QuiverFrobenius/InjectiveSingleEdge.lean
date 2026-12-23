/-
Injectivity of the Frobenius map of one edge from the independence of powers.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveInduction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.SingleEdge

/-!
# One edge

* `QuantumGroup.QuiverFrobenius.injective_of_powersIndependent`: if the `ℓ`-th powers of the
  generators are independent, the Frobenius map, which only rescales them, is injective.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}
  {C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
variable (Q d) in
/-- The variables of the arrows multiplied by `r`, those of the reversed arrows kept. -/
def scaleArrows (r : k) : MvPolynomial (Q.Entry d) k →ₐ[k] MvPolynomial (Q.Entry d) k :=
  MvPolynomial.aeval fun z =>
    (Sum.elim (fun _ => r) (fun _ => (1 : k)) z.1) • MvPolynomial.X z

/-- Independence of the powers gives injectivity of the Frobenius map. -/
theorem injective_of_powersIndependent (hne : ∀ e, Q.s e ≠ Q.t e)
    (hc : (q : k) - (↑q⁻¹ : k) ≠ 0) (h : PowersIndependent q Q d ℓ)
    (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ C φ) : Function.Injective φ := by
  set c : k := ((q : k) - ↑q⁻¹) ^ ℓ with hcdef
  have hc' : c ≠ 0 := pow_ne_zero ℓ hc
  have hinv : ∀ r : k, r ≠ 0 → (scaleArrows Q d r).comp (scaleArrows Q d r⁻¹) = AlgHom.id k _ :=
    fun r hr => MvPolynomial.algHom_ext fun z => by
      obtain ⟨e | e, p⟩ := z <;> simp [scaleArrows, smul_smul, hr]
  have hψ : IsPowerMap q ℓ (φ.comp (scaleArrows Q d c⁻¹)) := fun z => by
    obtain ⟨e | e, i, j⟩ := z
    · simp only [AlgHom.comp_apply, scaleArrows, MvPolynomial.aeval_X, Sum.elim_inl, map_smul]
      rw [hφ]
      simp only [frobMatrix, dif_neg (hne e)]
      exact inv_smul_smul₀ hc' _
    · simp only [AlgHom.comp_apply, scaleArrows, MvPolynomial.aeval_X, Sum.elim_inr, one_smul]
      rw [hφ]
      simp only [frobMatrix, dif_neg (hne e)]
      rfl
  intro a b hab
  have hs : ∀ x, scaleArrows Q d c⁻¹ (scaleArrows Q d c x) = x := fun x => by
    have := hinv c⁻¹ (inv_ne_zero hc')
    rw [inv_inv] at this
    exact DFunLike.congr_fun this x
  refine (Function.LeftInverse.injective hs) (h _ hψ ?_)
  simpa only [AlgHom.comp_apply, hs] using hab

end QuantumGroup.QuiverFrobenius

end
