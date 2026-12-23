/-
The matrices of powers in the quantum differential operators transform classically.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEquivariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ExchangePowers
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusMatrix

/-!
# The `ℓ`-th powers under a quantum change of basis

Let `g` be the homomorphism `f` out of `D_q(Mat(Q, d))°` after a quantum change of basis `S`, so
`g (X) = S f (X) S⁻¹` on the matrices of generators.  Then the matrices `P` of `ℓ`-th powers satisfy
`g (P) = S^(ℓ) f (P) (S^(ℓ))⁻¹` with entrywise powers.

* `QuantumGroup.QuiverFrobenius.map_reflectionCoeff_gauge`: the matrix `C` of a loop.
* `QuantumGroup.QuiverFrobenius.map_frobMatrix_gauge`: every arrow.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- The matrix `C` of a transformed matrix. -/
theorem map_reflectionCoeff_gauge {N : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) {f g : ReflectionAlgebra q N →ₐ[k] B} {S S' : Matrix (Fin N) (Fin N) B}
    (hS : Exch (rMat q N) (rMat q⁻¹ N) S S' S S')
    (hfS : ∀ i j a b, Commute (f (reflGen q N i j)) (S a b))
    (hg : (reflGen q N).map g = S * (reflGen q N).map f * S') :
    (reflectionCoeff q N ℓ).map g =
      S.map (· ^ ℓ) * (reflectionCoeff q N ℓ).map f * S'.map (· ^ ℓ) := by
  have e := gauge_reflectionCoeff hq hℓ hℓ1 f g hS hS hS hfS hfS hg
  rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, map_pow_mul_inv hq hℓ hS, Matrix.one_mul]

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

section Cast

variable {V : Type*} {d : V → ℕ} {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}

omit [Algebra k B] in
/-- A transformed square matrix, with its columns moved to an equal vertex. -/
theorem gauge_submatrix_symm {r c : V} (P : Matrix (Fin (d r)) (Fin (d r)) B) (h : r = c) :
    (S r * P * S' r).submatrix id (Fin.cast (congrArg d h.symm)) =
      S r * P.submatrix id (Fin.cast (congrArg d h.symm)) * S' c := by
  subst h
  simp

omit [Algebra k B] in
/-- A transformed square matrix, with its rows moved to an equal vertex. -/
theorem gauge_submatrix_symm' {r c : V} (P : Matrix (Fin (d r)) (Fin (d r)) B) (h : r = c) :
    (S r * P * S' r).submatrix (Fin.cast (congrArg d h.symm)) id =
      S c * P.submatrix (Fin.cast (congrArg d h.symm)) id * S' r := by
  subst h
  simp

end Cast

/-- **The matrices of `ℓ`-th powers transform classically** under a quantum change of basis. -/
theorem map_frobMatrix_gauge (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {f g : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B}
    {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B} (hS : IsExchangeFamily d q S S')
    (hf : ∀ x w i j a b, Commute (f (LocalizedQuantumQuiverAlgebra.gen q Q d x i j)) (S w a b))
    (hg : ∀ x, (LocalizedQuantumQuiverAlgebra.gen q Q d x).map g =
      S (Q.doubledSource x) * (LocalizedQuantumQuiverAlgebra.gen q Q d x).map f *
        S' (Q.doubledTarget x)) (x : Q.I₁ ⊕ Q.I₁) :
    (frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x).map g =
      (S (Q.doubledSource x)).map (· ^ ℓ) *
        (frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x).map f *
          (S' (Q.doubledTarget x)).map (· ^ ℓ) := by
  have hG := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).toIsQuiverFamily.map f
  rcases x with e | e
  · by_cases h : Q.s e = Q.t e
    · have eL : ∀ φ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
          (reflGen q _).map (φ.comp (loopHomLeft q Q d e h)) =
            ((LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).map φ).submatrix id
              (Fin.cast (congrArg d h)) := fun φ =>
        Matrix.ext fun i j => congrArg φ (reflectionLift_gen _ _ _ i j)
      have key := map_reflectionCoeff_gauge hq hℓ hℓ1 (f := f.comp (loopHomLeft q Q d e h))
        (g := g.comp (loopHomLeft q Q d e h)) (hS.exch_self (Q.s e)) (fun i j a b => ?_) ?_
      · simp only [frobMatrix, dif_pos h]
        have := congrArg (fun M => M.submatrix id (Fin.cast (congrArg d h.symm))) key
        exact this.trans (gauge_submatrix_symm (S := fun w => (S w).map (· ^ ℓ))
          (S' := fun w => (S' w).map (· ^ ℓ)) _ h)
      · rw [← Matrix.map_apply (f := f.comp (loopHomLeft q Q d e h)), eL]
        exact hf (.inl e) _ _ _ _ _
      · rw [eL, eL, hg]
        exact gauge_submatrix _ h
    · have eL : ∀ φ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
          (frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) (.inl e)).map φ =
            ((q : k) - ↑q⁻¹) ^ ℓ • ((LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)).map φ).map
              (· ^ ℓ) := fun φ => Matrix.ext fun i j => by
        simp only [frobMatrix, dif_neg h, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
          map_smul, map_pow]
      rw [eL, eL, hg, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg _ ((map_pow_gauge hq hℓ (hG.edge e h).xx (hS.exch_self (Q.s e))
        (hS.exch_self (Q.t e)) (hS.commute h) (hf (.inl e) _) (hf (.inl e) _)).trans
          (Matrix.mul_assoc _ _ _).symm)
  · by_cases h : Q.s e = Q.t e
    · have eL : ∀ φ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
          (reflGen q _).map (φ.comp (loopHomRight q Q d e h)) =
            ((LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).map φ).submatrix
              (Fin.cast (congrArg d h)) id := fun φ =>
        Matrix.ext fun i j => congrArg φ (reflectionLift_gen _ _ _ i j)
      have key := map_reflectionCoeff_gauge hq hℓ hℓ1 (f := f.comp (loopHomRight q Q d e h))
        (g := g.comp (loopHomRight q Q d e h)) (hS.exch_self (Q.s e)) (fun i j a b => ?_) ?_
      · simp only [frobMatrix, dif_pos h]
        have := congrArg (fun M => M.submatrix (Fin.cast (congrArg d h.symm)) id) key
        exact this.trans (gauge_submatrix_symm' (S := fun w => (S w).map (· ^ ℓ))
          (S' := fun w => (S' w).map (· ^ ℓ)) _ h)
      · rw [← Matrix.map_apply (f := f.comp (loopHomRight q Q d e h)), eL]
        exact hf (.inr e) _ _ _ _ _
      · rw [eL, eL, hg]
        exact gauge_submatrix' _ h
    · have eL : ∀ φ : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B,
          (frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) (.inr e)).map φ =
            ((LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)).map φ).map (· ^ ℓ) := fun φ =>
        Matrix.ext fun i j => by
          simp only [frobMatrix, dif_neg h, Matrix.map_apply, Matrix.of_apply, map_pow]
      rw [eL, eL, hg]
      exact (map_pow_gauge hq hℓ (hG.edge e h).dd (hS.exch_self (Q.t e))
        (hS.exch_self (Q.s e)) (hS.commute (Ne.symm h)) (hf (.inr e) _) (hf (.inr e) _)).trans
          (Matrix.mul_assoc _ _ _).symm

end QuantumGroup.QuiverFrobenius
