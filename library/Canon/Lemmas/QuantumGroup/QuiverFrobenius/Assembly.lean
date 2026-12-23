/-
The Frobenius maps of a quiver are injective, and the embedding for a single edge.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusLift
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Split
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.InjectiveArrow

/-!
# Assembly of the Frobenius embeddings

The matrices `frobMatrix` define a homomorphism out of the polynomial ring of a quiver, which is
injective if that of every single arrow is.  For a single edge the same powers, taken in
`D_q(Mat(Q, d))`, give the embedding of the polynomial ring onto the subalgebra of `ℓ`-th powers.

* `QuantumGroup.QuiverFrobenius.injective_frobeniusHom`: injectivity for every finite quiver.
* `QuantumGroup.QuiverFrobenius.exists_embedding_edge`: the embedding into `D_q(N → M)`.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  {C : ∀ N, Matrix (Fin N) (Fin N) (ReflectionAlgebra q N)}

include hℓ h1 hq

/-- The Frobenius map of the polynomial ring exists. -/
theorem exists_frobeniusHom {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
    [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} (hC : IsLoopCentral q Q d C) :
    ∃ φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d,
      IsFrobeniusHom ℓ C φ :=
  ⟨centralLift _ (frobMatrix_mem_center hℓ h1 hq hC),
    fun e => centralLift_gen _ _ e.1 e.2.1 e.2.2⟩

/-- **The Frobenius map of a finite quiver is injective if those of single arrows are.** -/
theorem injective_frobeniusHom
    (hC : ∀ (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁]
      (d : Q.I₀ → ℕ), IsLoopCentral q Q d C)
    (hone : ∀ (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Unique Q.I₁]
      (d : Q.I₀ → ℕ) (φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d),
      IsFrobeniusHom ℓ C φ → Function.Injective φ)
    (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Finite Q.I₁]
    (d : Q.I₀ → ℕ) (φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : IsFrobeniusHom ℓ C φ) : Function.Injective φ := by
  classical
  refine injective_of_arrows (C := C) d
    (fun I _ s t _ => exists_frobeniusHom hℓ h1 hq (hC ⟨Q.I₀, I, s, t⟩ d))
    (fun I _ s t e₀ he => splitMap_injective_of_lower (fun e => by simp) fun e f he' hf => ?_)
    (fun I _ s t hI => ?_) Q.I₁ Q.s Q.t inferInstance φ hφ
  · obtain rfl : e = e₀ := he'
    exact lt_of_le_of_ne (he f) (Ne.symm hf)
  · obtain ⟨hI⟩ := hI
    exact hone ⟨Q.I₀, I, s, t⟩ d

omit hℓ h1 hq in
variable (q ℓ) in
/-- The images of the coordinate functions of edges in `D_q(Mat(Q, d))`. -/
def quiverPowers (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    (d : Q.I₀ → ℕ) : Q.MatrixFamily d (QuantumQuiverAlgebra q Q d)
  | .inl e => Matrix.of fun i j =>
      ((q : ℂ) - ↑q⁻¹) ^ ℓ • QuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ
  | .inr e => Matrix.of fun i j => QuantumQuiverAlgebra.gen q Q d (.inr e) i j ^ ℓ

/-- **The embedding of `O(Mat(e) × Mat(e^∨))` into `D_q(N → M)`.** -/
theorem exists_embedding_edge (Q : SourceTargetQuiver.{u, v}) [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] [Subsingleton Q.I₁] (d : Q.I₀ → ℕ)
    (hne : ∀ e, Q.s e ≠ Q.t e)
    (hinj : ∀ φ : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d,
      IsFrobeniusHom ℓ C φ → Function.Injective φ) :
    ∃ (ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d))
      (σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d))
      (Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d),
      IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ ∧
      IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ ∧
      Function.Injective Fr ∧
      (∀ x i j, Fr (QuiverCoordinateRing.gen ℂ Q d x i j) = quiverPowers q ℓ Q d x i j) ∧
      (∀ f, Fr f ∈ Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d)) ∧
      Fr.range = QuantumQuiverAlgebra.powerSubalgebra q Q d ℓ := by
  obtain ⟨ρ, hρ⟩ := exists_standardAction (q := q) (Q := Q) (d := d)
  obtain ⟨σ, -, hσ, -, -⟩ := exists_naturalAction_framed (Q := Q) (d := d)
  have hM : ∀ x i j, quiverPowers q ℓ Q d x i j ∈
      Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) := by
    rintro (e | e) i j
    · exact Subalgebra.smul_mem _ (commute_quiverGen_pow hℓ h1 hq (.inl e) hne i j) _
    · exact commute_quiverGen_pow hℓ h1 hq (.inr e) hne i j
  refine ⟨ρ, σ, centralLift _ hM, hρ, hσ, ?_, centralLift_gen _ hM, centralLift_mem_center _ hM,
    ?_⟩
  · refine Function.Injective.of_comp (f := toLocalized q Q d) ?_
    refine hinj ((toLocalized q Q d).comp (centralLift _ hM)) fun e => ?_
    show toLocalized q Q d (centralLift _ hM (QuiverCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2)) = _
    rw [centralLift_gen]
    obtain ⟨e | e, i, j⟩ := e <;>
      simp only [quiverPowers, frobMatrix, dif_neg (hne e)]
    · change toLocalized q Q d
        (((q : ℂ) - ↑q⁻¹) ^ ℓ • QuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ) = _
      rw [map_smul, map_pow, toLocalized_gen]
      rfl
    · show toLocalized q Q d (QuantumQuiverAlgebra.gen q Q d (.inr e) i j ^ ℓ) = _
      rw [map_pow, toLocalized_gen]
      rfl
  · rw [range_centralLift, QuantumQuiverAlgebra.powerSubalgebra]
    have hc : ((q : ℂ) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ fun e => by
      refine (pow_two_ne_one hℓ h1 hq).1 ?_
      rw [sub_eq_zero] at e
      rw [pow_two]
      nth_rw 2 [e]
      exact q.mul_inv
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro z ⟨e | e, i, j, rfl⟩
      · refine Subalgebra.smul_mem _ ?_ _
        exact Algebra.subset_adjoin ⟨Sum.inl e, i, j, rfl⟩
      · exact Algebra.subset_adjoin ⟨Sum.inr e, i, j, rfl⟩
    · rintro z ⟨e | e, i, j, rfl⟩
      · rw [← inv_smul_smul₀ hc (QuantumQuiverAlgebra.gen q Q d (Sum.inl e) i j ^ ℓ)]
        refine Subalgebra.smul_mem _ ?_ _
        exact Algebra.subset_adjoin ⟨Sum.inl e, i, j, rfl⟩
      · exact Algebra.subset_adjoin ⟨Sum.inr e, i, j, rfl⟩

end QuantumGroup.QuiverFrobenius

end
