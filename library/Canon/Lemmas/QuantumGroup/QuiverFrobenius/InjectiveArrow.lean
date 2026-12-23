/-
Injectivity of the Frobenius map of a single arrow, from a model.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveInduction

/-!
# Single arrows

A quiver with one arrow maps to any algebra with matrices satisfying the equations of that arrow.
So its Frobenius map is injective as soon as the images of the coordinate functions are
independent in one such model.

* `QuantumGroup.QuiverFrobenius.injective_of_loop_model`: a loop.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}
  {C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Subsingleton Q.I₁]
  {d : Q.I₀ → ℕ}

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
/-- A family for the only arrow. -/
def singleFamily {B : Type*} (e₀ : Q.I₁)
    (X : Matrix (Fin (d (Q.s e₀))) (Fin (d (Q.t e₀))) B)
    (D : Matrix (Fin (d (Q.t e₀))) (Fin (d (Q.s e₀))) B) : Q.MatrixFamily d B
  | .inl e => Subsingleton.elim e₀ e ▸ X
  | .inr e => Subsingleton.elim e₀ e ▸ D

variable {B : Type*} [Ring B] [Algebra k B] (e₀ : Q.I₁)

/-- A loop model with independent coefficients makes the Frobenius map of a single loop
injective. -/
theorem injective_of_loop_model (he : Q.s e₀ = Q.t e₀)
    {A A' D D' : Matrix (Fin (d (Q.s e₀))) (Fin (d (Q.s e₀))) B} (h : IsLoopPair q A D)
    (hA₁ : A * A' = 1) (hA₂ : A' * A = 1) (hD₁ : D * D' = 1) (hD₂ : D' * D = 1)
    (ψ : MvPolynomial ((Fin (d (Q.s e₀)) × Fin (d (Q.s e₀))) ⊕
      (Fin (d (Q.s e₀)) × Fin (d (Q.s e₀)))) k →ₐ[k] B)
    (hψA : ∀ i j, ψ (MvPolynomial.X (.inl (i, j))) =
      reflectionLift A A' h.aa hA₁ hA₂ (C _ i j))
    (hψD : ∀ i j, ψ (MvPolynomial.X (.inr (i, j))) =
      reflectionLift D D' h.dd hD₁ hD₂ (C _ i j))
    (hψ : Function.Injective ψ)
    (φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ C φ) : Function.Injective φ := by
  have hd : d (Q.s e₀) = d (Q.t e₀) := congrArg d he
  let G := singleFamily e₀ (A.submatrix id (Fin.cast hd.symm)) (D.submatrix (Fin.cast hd.symm) id)
  let Ys : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B :=
    fun e => Subsingleton.elim e₀ e ▸ A'
  let Yt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B :=
    fun e => Subsingleton.elim e₀ e ▸ D'.submatrix (Fin.cast hd.symm) (Fin.cast hd.symm)
  have hG : IsLocalizedFamily q G Ys Yt := by
    refine ⟨⟨fun e _ => ?_, fun e hne => absurd ?_ hne, fun x y hxy => absurd hxy ?_⟩,
      fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · obtain rfl := Subsingleton.elim e₀ e
      exact h
    · exact Subsingleton.elim e₀ e ▸ he
    · rcases x with e | e <;> rcases y with f | f <;> simp [Subsingleton.elim e f]
    all_goals obtain rfl := Subsingleton.elim e₀ e
    · rw [sourceFactor, dif_pos he]; exact hA₁
    · rw [sourceFactor, dif_pos he]; exact hA₂
    · rw [targetFactor, dif_pos he]
      show D.submatrix (Fin.cast hd.symm) (Fin.cast hd.symm) *
        D'.submatrix (Fin.cast hd.symm) (Fin.cast hd.symm) = 1
      rw [← submatrix_cast_mul, hD₁, submatrix_cast_one]
    · rw [targetFactor, dif_pos he]
      show D'.submatrix (Fin.cast hd.symm) (Fin.cast hd.symm) *
        D.submatrix (Fin.cast hd.symm) (Fin.cast hd.symm) = 1
      rw [← submatrix_cast_mul, hD₂, submatrix_cast_one]
  let π := localizedLift _ _ _ hG
  have hL : π.comp (loopHomLeft q Q d e₀ he) = reflectionLift A A' h.aa hA₁ hA₂ := by
    refine reflectionAlgHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, loopHomLeft]
    erw [reflectionLift_gen, reflectionLift_gen, localizedLift_gen]
    rfl
  have hR : π.comp (loopHomRight q Q d e₀ he) = reflectionLift D D' h.dd hD₁ hD₂ := by
    refine reflectionAlgHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, loopHomRight]
    erw [reflectionLift_gen, reflectionLift_gen, localizedLift_gen]
    rfl
  let ρ : (Fin (d (Q.s e₀)) × Fin (d (Q.s e₀))) ⊕ (Fin (d (Q.s e₀)) × Fin (d (Q.s e₀))) →
      Q.Entry d := Sum.elim (fun p => ⟨.inl e₀, (p.1, Fin.cast hd p.2)⟩)
        fun p => ⟨.inr e₀, (Fin.cast hd p.1, p.2)⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨e | e, i, j⟩ <;> obtain rfl := Subsingleton.elim e₀ e
    exacts [⟨.inl (i, Fin.cast hd.symm j), rfl⟩, ⟨.inr (Fin.cast hd.symm i, j), rfl⟩]
  have key : (π.comp φ).comp (MvPolynomial.rename ρ) = ψ := by
    refine MvPolynomial.algHom_ext fun p => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, hφ]
    rcases p with ⟨i, j⟩ | ⟨i, j⟩
    · rw [hψA, ← hL]
      simp only [ρ, Sum.elim_inl, frobMatrix, dif_pos he]
      rfl
    · rw [hψD, ← hR]
      simp only [ρ, Sum.elim_inr, frobMatrix, dif_pos he]
      rfl
  intro a b hab
  obtain ⟨a', rfl⟩ := MvPolynomial.rename_surjective ρ hρ a
  obtain ⟨b', rfl⟩ := MvPolynomial.rename_surjective ρ hρ b
  exact congrArg _ (hψ (by rw [← key]; exact congrArg π hab))

end QuantumGroup.QuiverFrobenius
