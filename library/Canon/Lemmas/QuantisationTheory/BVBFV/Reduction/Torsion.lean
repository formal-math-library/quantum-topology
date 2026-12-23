/-
Existence of the torsion factor of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Fibre
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsion
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The torsion factor exists

The constant of a fibre integral along a matrix that keeps degrees does not vanish: the blocks of
even and of odd members of the frame and of the quadratic exponent are nondegenerate.  A fibre
integral to cohomological residual fields and the relative torsion therefore give a torsion
factor, once the relative torsion exists in all bases, as it does on an adapted triangulation.

## Main results

* `QuantisationTheory.BVBFV.exists_isTorsionFactor_ofBases`: cohomological residual fields.
* `QuantisationTheory.BVBFV.exists_isTorsionFactor`: every space of residual fields.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A matrix that keeps the parity has as determinant the product of its two blocks. -/
theorem det_eq_mul_parity {T : Type} [Fintype T] [DecidableEq T] (p : T → ℤ) (A : Matrix T T ℝ)
    (h : ∀ x y, ¬(Even (p x) ↔ Even (p y)) → A x y = 0) :
    A.det = (A.submatrix (fun r : {r // Even (p r)} => r.1) (fun r => r.1)).det *
      (A.submatrix (fun r : {r // Odd (p r)} => r.1) (fun r => r.1)).det := by
  rw [Matrix.twoBlockTriangular_det A (fun x => Even (p x)) fun x hx y hy =>
    h x y fun e => hx (e.2 hy)]
  refine congrArg₂ (· * ·) rfl ?_
  let e := Equiv.subtypeEquivRight fun x : T => (Int.not_even_iff_odd (n := p x)).symm
  exact (Matrix.det_submatrix_equiv_self e (A.toSquareBlockProp fun i => ¬Even (p i))).symm

section Constant

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

/-- The frame of a fibre integral has a positive Berezinian. -/
theorem frameBerezinian_pos {m : ℕ} {de : Fin m → ℤ} {e f : Fin m → Bool × ι × ρ → ℝ}
    {σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ}
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (hdeg : ∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree deg y ≠ -1 - de r → f r y = 0))
    (hspan : Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤)
    (hpar : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) :
    0 < frameBerezinian deg' de σ M e f := by
  let row : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → Bool × ι × ρ → ℝ := Sum.elim M (Sum.elim e f)
  let A : Matrix ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ((Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) ℝ := Matrix.of fun x y => row x (σ y)
  have hrow : ∀ x y, coordinateDegree deg y ≠ frameDegree deg' de x → row x y = 0 := by
    rintro (x | r | r) y h
    exacts [hM x y h, (hdeg r y).1 h, (hdeg r y).2 h]
  have hli : LinearIndependent ℝ row := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · simp only [row, Set.Sum.elim_range, ← Set.union_assoc]
      exact hspan.ge
    · rw [finrank_fintype_fun_eq_card, Fintype.card_congr σ]
  have hA : A.det ≠ 0 := by
    have h : LinearIndependent ℝ A.row :=
      hli.map' (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap (LinearEquiv.ker _)
    exact ((Matrix.isUnit_iff_isUnit_det A).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero
  have hblocks := det_eq_mul_parity (fun x => frameDegree deg' de x) A fun x y hxy =>
    hrow x (σ y) fun h => hxy (h ▸ hpar y)
  rw [hblocks] at hA
  exact div_pos (abs_pos.2 (left_ne_zero_of_mul hA)) (abs_pos.2 (right_ne_zero_of_mul hA))

/-- The constant of a fibre integral along a matrix that keeps degrees does not vanish. -/
theorem fibreConstant_ne_zero {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing} {κ : LaurentSeries ℂ}
    (hM : ∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0)
    (h : ∃ L, IsFibreIntegral n aPart deg deg' M L F Ψ₀ κ) : κ ≠ 0 := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, -, -, hspan, hpar, -, hq, hdet, -, -, -, -, rfl⟩ := h
  refine HahnSeries.single_ne_zero (mul_ne_zero ?_ (Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (frameBerezinian_pos hM hdeg hspan hpar)).ne'))
  rw [det_eq_mul_parity de q fun r s hrs => (hq r s).2 fun h0 => hrs (by
    rw [show de s = -de r by omega, even_neg])] at hdet
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_)
    (pow_ne_zero _ (by simp [Complex.I_ne_zero]))) ?_
  · exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity)))
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero
      (Real.sqrt_pos.2 (abs_pos.2 (left_ne_zero_of_mul hdet))).ne')
  · exact Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (abs_pos.2 (right_ne_zero_of_mul hdet))).ne'

end Constant

variable {n : ℕ} {P : PolarisedManifold n}

/-- Above the dimension there are no classes. -/
theorem subsingleton_cohomologyA {p : ℕ} (hp : n + 1 < p) : Subsingleton (P.cohomologyA p) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ y
  refine congrArg _ (closed_ext fun z w => ?_)
  have h : ∀ γ : P.closedA p, γ.1.1 z = 0 := fun γ =>
    form_eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) (γ.1.1 z)
  rw [h α, h β]

/-- **Cohomological residual fields have a torsion factor**, if the torsion exists in all bases. -/
theorem exists_isTorsionFactor_ofBases {gf : GaugeFixing P}
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t) (c : ResidualBases gf) (N : ℕ) :
    ∃ κ, FieldTheoryResults.BVBFV.IsTorsionFactor c N κ := by
  let k : ℕ → ℕ := fun p => if h : p < n + 2 then c.rank ⟨p, h⟩ else 0
  let h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p) := fun p =>
    if hp : p < n + 2 then (c.basisA ⟨p, hp⟩).reindex (finCongr (show c.rank ⟨p, hp⟩ = k p by simp [k, hp]))
    else
      haveI := subsingleton_cohomologyA (P := P) (show n + 1 < p by omega)
      haveI : IsEmpty (Fin (k p)) := by simp only [k, dif_neg hp]; exact Fin.isEmpty
      Basis.empty _
  obtain ⟨t, ht⟩ := htorsion k h
  refine ⟨_, k, h, t, fun p => ⟨dif_pos p.2, fun j => ?_⟩, ht, rfl⟩
  simp only [h, dif_pos p.2, Basis.reindex_apply]
  rfl

/-- **Every space of residual fields has a torsion factor**, if the torsion exists in all
bases. -/
theorem exists_isTorsionFactor
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    (W : ResidualSpace P) (gf : GaugeFixing P) (ι : Type) [Fintype ι] :
    ∃ κ, W.IsTorsionFactor ι κ := by
  obtain ⟨c⟩ := nonempty_residualBases gf
  obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases W c
  obtain ⟨Ψ₀, κ₀, hκ₀⟩ := exists_isFibreIntegral_exp (ι := ι) hM
  obtain ⟨τ, hτ⟩ := exists_isTorsionFactor_ofBases htorsion c (Fintype.card ι)
  have h0 : κ₀ ≠ 0 := fibreConstant_ne_zero (fun x y hy => by
    rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy) hκ₀
  exact ⟨τ * κ₀⁻¹, gf, c, M, Ψ₀, κ₀, hM, hκ₀, by rwa [inv_mul_cancel_right₀ h0]⟩

end QuantisationTheory.BVBFV
