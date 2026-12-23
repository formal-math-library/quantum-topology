/-
Independence of the powers of the generators of an edge.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeColumnStep
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeSymmetry
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RankOne

/-!
# Independence of powers for an edge of any size

The case `1 × 1` is that of rank one.  Adjoining columns gives `1 × M`, the symmetry `N × 1` and
adjoining columns again `N × M`.

* `QuantumGroup.QuiverFrobenius.powersIndependent_flip`: the symmetry.
* `QuantumGroup.QuiverFrobenius.powersIndependent_oneArrow`: the result.
-/

noncomputable section

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {ℓ : ℕ}

/-- Without variables there is nothing to prove. -/
theorem powersIndependent_zero (q : kˣ) (N : ℕ) : PowersIndependent q oneArrow ![N, 0] ℓ :=
  powersIndependent_of_model (X := (0 : Matrix (Fin N) (Fin 0) k))
    (D := (0 : Matrix (Fin 0) (Fin N) k)) (Y := 1)
    ⟨Matrix.ext fun _ y => y.1.elim0, Matrix.ext fun x _ => x.1.elim0,
      Matrix.ext fun x _ => x.2.elim0⟩
    (by simp) (by simp)
    (MvPolynomial.aeval fun z => z.elim (fun p => p.2.elim0) fun p => p.1.elim0)
    (fun _ j => j.elim0) (fun i => i.elim0) (fun a b h => by
      obtain ⟨x, rfl⟩ := MvPolynomial.C_surjective (R := k) (EdgeVar N 0) a
      obtain ⟨y, rfl⟩ := MvPolynomial.C_surjective (R := k) (EdgeVar N 0) b
      simpa using h)

/-- The case of rank one. -/
theorem powersIndependent_one [IsAlgClosed k] {q : kˣ} (hℓ : Odd ℓ) (h1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : k) ℓ) : PowersIndependent q oneArrow ![1, 1] ℓ := by
  rw [show (![1, 1] : Fin 2 → ℕ) = fun _ => 1 from funext fun i => by fin_cases i <;> rfl]
  intro φ hφ
  let ρ : Fin 2 → oneArrow.Entry (fun _ => 1) := ![⟨.inl 0, (0, 0)⟩, ⟨.inr 0, (0, 0)⟩]
  have hρ : Function.Surjective ρ := by
    rintro ⟨e | e, i, j⟩ <;> obtain rfl := Fin.eq_zero (e : Fin 1) <;>
      obtain rfl := Fin.eq_zero i <;> obtain rfl := Fin.eq_zero j
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h := injective_oneArrow_powers hq hℓ h1 (φ.comp (MvPolynomial.rename ρ))
    (by rw [AlgHom.comp_apply, MvPolynomial.rename_X, hφ]; rfl)
    (by rw [AlgHom.comp_apply, MvPolynomial.rename_X, hφ]; rfl)
  intro a b hab
  obtain ⟨a', rfl⟩ := MvPolynomial.rename_surjective ρ hρ a
  obtain ⟨b', rfl⟩ := MvPolynomial.rename_surjective ρ hρ b
  exact congrArg _ (h hab)

/-- An edge reversed, its indices reversed and `q` inverted. -/
theorem powersIndependent_flip {q : kˣ} (hℓ : Odd ℓ) (h1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : k) ℓ) {N M : ℕ}
    (h : PowersIndependent q⁻¹ oneArrow ![M, N] ℓ) : PowersIndependent q oneArrow ![N, M] ℓ := by
  have hne : ∀ e : oneArrow.I₁, oneArrow.s e ≠ oneArrow.t e :=
    fun _ => show (0 : Fin 2) ≠ 1 by decide
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  obtain ⟨φ, hφ⟩ := exists_powerMap (Q := oneArrow) (d := ![M, N]) hℓ h1 hq' hne
  have hG := isLocalizedFamily_gen (q := q⁻¹) (Q := oneArrow) (d := ![M, N])
  let X₀ : Matrix (Fin M) (Fin N) (LocalizedQuantumQuiverAlgebra q⁻¹ oneArrow ![M, N]) :=
    LocalizedQuantumQuiverAlgebra.gen q⁻¹ oneArrow ![M, N] (.inl 0)
  let D₀ : Matrix (Fin N) (Fin M) (LocalizedQuantumQuiverAlgebra q⁻¹ oneArrow ![M, N]) :=
    LocalizedQuantumQuiverAlgebra.gen q⁻¹ oneArrow ![M, N] (.inr 0)
  have hp : IsEdgePair q (-D₀.submatrix Fin.rev Fin.rev) (X₀.submatrix Fin.rev Fin.rev) := by
    have := (hG.edge 0 (hne 0)).symm
    rw [inv_inv] at this
    exact this
  let Z : Matrix (Fin N) (Fin N) (LocalizedQuantumQuiverAlgebra q⁻¹ oneArrow ![M, N]) :=
    genTargetInv q⁻¹ oneArrow ![M, N] 0
  have hfac : 1 + ((q : k) - ↑q⁻¹) •
      (-D₀.submatrix Fin.rev Fin.rev * X₀.submatrix Fin.rev Fin.rev) =
      (1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) • (D₀ * X₀)).submatrix
        Fin.revPerm Fin.revPerm := by
    have hneg : (↑q⁻¹ : k) - (q : k) = -((q : k) - ↑q⁻¹) := (neg_sub _ _).symm
    rw [inv_inv, hneg, neg_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, submatrix_apply,
      Matrix.neg_apply, Matrix.one_apply, Fin.revPerm_apply, Fin.rev_inj, neg_mul]
    refine congrArg (_ + ·) ((congrArg _ ((Finset.sum_neg_distrib _).trans
      (congrArg Neg.neg ?_))).trans (smul_neg _ _))
    exact Fintype.sum_equiv Fin.revPerm _ _ fun x => rfl
  have t₁ : (1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) • (D₀ * X₀)) * Z = 1 := by
    have e := hG.target_mul 0
    simp only [targetFactor, dif_neg (hne 0)] at e
    exact e
  have t₂ : Z * (1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) • (D₀ * X₀)) = 1 := by
    have e := hG.mul_target 0
    simp only [targetFactor, dif_neg (hne 0)] at e
    exact e
  let s : MvPolynomial (EdgeVar N M) k →ₐ[k] MvPolynomial (oneArrow.Entry ![M, N]) k :=
    MvPolynomial.aeval (Sum.elim
      (fun p => -MvPolynomial.X ⟨.inr 0, (p.1.rev, p.2.rev)⟩)
      fun p => MvPolynomial.X ⟨.inl 0, (p.1.rev, p.2.rev)⟩)
  let s' : MvPolynomial (oneArrow.Entry ![M, N]) k →ₐ[k] MvPolynomial (EdgeVar N M) k :=
    MvPolynomial.aeval fun z => match z with
      | ⟨.inl _, p⟩ => MvPolynomial.X (.inr (Fin.rev p.1, Fin.rev p.2))
      | ⟨.inr _, p⟩ => -MvPolynomial.X (.inl (Fin.rev p.1, Fin.rev p.2))
  have hs : s'.comp s = AlgHom.id k _ := MvPolynomial.algHom_ext fun x => by
    rcases x with p | p <;> simp [s, s']
  refine powersIndependent_of_model hp (Y := Z.submatrix Fin.revPerm Fin.revPerm) ?_ ?_
    (φ.comp s) (fun i j => ?_) (fun i j => ?_) ?_
  · rw [hfac, submatrix_mul_equiv, t₁, submatrix_one_equiv]
  · rw [hfac, submatrix_mul_equiv, t₂, submatrix_one_equiv]
  · simp only [s, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, map_neg]
    rw [hφ, Matrix.neg_apply, hℓ.neg_pow]
    rfl
  · simp only [s, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr]
    rw [hφ]
    rfl
  · exact (h φ hφ).comp (Function.LeftInverse.injective (g := s') fun a =>
      DFunLike.congr_fun hs a)

/-- **The `ℓ`-th powers of the generators of an edge are algebraically independent.** -/
theorem powersIndependent_oneArrow [IsAlgClosed k] {q : kˣ} (hℓ : Odd ℓ) (h1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : k) ℓ) (N M : ℕ) : PowersIndependent q oneArrow ![N, M] ℓ := by
  have row : ∀ {p : kˣ}, IsPrimitiveRoot (p : k) ℓ → ∀ M : ℕ,
      PowersIndependent p oneArrow ![1, M] ℓ := fun {p} hp M => by
    induction M with
    | zero => exact powersIndependent_zero p 1
    | succ M ih => exact powersIndependent_column hℓ h1 hp (powersIndependent_one hℓ h1 hp) ih
  have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]
    exact hq.inv
  induction M with
  | zero => exact powersIndependent_zero q N
  | succ M ih =>
    exact powersIndependent_column hℓ h1 hq (powersIndependent_flip hℓ h1 hq (row hq' N)) ih

end QuantumGroup.QuiverFrobenius

end
