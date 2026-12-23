/-
Rigid roots of integer systems with any number of equations, and their conjugates.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Roots of overdetermined systems

A root of any family of integer polynomials whose Jacobian there has no kernel is a nondegenerate
root of as many of them as there are variables.  With a second copy of the variables for the
complex conjugate root it is bounded, and so are the inverses of the values of polynomials in the
coordinates and their conjugates that do not vanish there.

## Main results

* `LowDimensionalTopology.RootBound.exists_det_ne_zero`
* `LowDimensionalTopology.RootBound.norm_le_of_injective`
-/

open MvPolynomial Finset

noncomputable section

namespace LowDimensionalTopology.RootBound

variable {σ τ ι : Type*}

/-- Rows that separate all vectors contain a nondegenerate square of rows. -/
theorem exists_det_ne_zero [Fintype σ] [DecidableEq σ] (r : ι → σ → ℂ)
    (hr : ∀ v : σ → ℂ, (∀ e, ∑ i, r e i * v i = 0) → v = 0) :
    ∃ k : σ → ι, (Matrix.of fun s i => r (k s) i).det ≠ 0 := by
  have hspan : Submodule.span ℂ (Set.range r) = ⊤ := by
    by_contra h
    obtain ⟨L, hL, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hL' : ∀ u : σ → ℂ, L u = ∑ i, u i * L (Pi.single i 1) := fun u => by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hv := hr (fun i => L (Pi.single i 1)) fun e => by
      rw [← hL']
      exact hle (Submodule.subset_span ⟨e, rfl⟩)
    exact hL (LinearMap.ext fun u => by simp [hL' u, fun i => congrFun hv i])
  obtain ⟨b, hb, hbs, hli⟩ := exists_linearIndependent ℂ (Set.range r)
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hbs, hspan])
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card σ = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let u := Fintype.equivOfCardEq hcard
  choose k hk using fun s => hb (u s).2
  refine ⟨k, IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 ?_)⟩
  rw [← Matrix.linearIndependent_rows_iff_isUnit]
  have : (Matrix.of fun s i => r (k s) i).row = fun s => ((u s : b) : σ → ℂ) := by
    funext s
    exact hk s
  rw [this]
  exact hli.comp _ u.injective

/-- A renamed polynomial is constant in the other variables. -/
theorem pderiv_rename_eq_zero (h : σ → τ) {i : τ} (hi : i ∉ Set.range h) (p : MvPolynomial σ ℤ) :
    pderiv i (rename h p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hne : h j ≠ i := fun hh => hi ⟨j, hh⟩
    simp [hp, pderiv_X_of_ne hne]

/-- The value at the conjugate point. -/
theorem aeval_conj (x : σ → ℂ) (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun i => starRingEnd ℂ (x i)) p =
      starRingEnd ℂ (MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- Renaming keeps sizes. -/
theorem IsSized.rename {p : MvPolynomial σ ℤ} {d S : ℕ} (hp : IsSized p d S) (h : σ → τ) :
    IsSized (MvPolynomial.rename h p) d S := by
  have hX : MvPolynomial.rename h p = MvPolynomial.aeval (fun i => X (h i)) p :=
    DFunLike.congr_fun (algHom_ext (f := MvPolynomial.rename h)
      (g := MvPolynomial.aeval fun i => X (h i)) fun i => by simp) p
  rw [hX]
  simpa using hp.aeval (fun i => IsSized.var (h i)) le_rfl

/-- **Rigid roots are bounded.**  At a root of integer polynomials of degree at most `K` and size at
most `2 ^ K` whose Jacobian has no kernel, the coordinates, and the inverses of such polynomials in
the coordinates and their conjugates that do not vanish, are at most a tower of height three. -/
theorem norm_le_of_injective [Fintype σ] {K : ℕ} (hK : 2 ≤ K) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ e, IsSized (f e) K (2 ^ K)) {x : σ → ℂ}
    (hx : ∀ e, MvPolynomial.aeval x (f e) = 0)
    (hinj : ∀ v : σ → ℂ,
      (∀ e, ∑ i, MvPolynomial.aeval x (pderiv i (f e)) * v i = 0) → v = 0) :
    (∀ i, ‖x i‖ ≤ Diagram.iteratedExp 3 (8 * (2 * Fintype.card σ + K + 1))) ∧
      ∀ q : MvPolynomial (σ ⊕ σ) ℤ, IsSized q K (2 ^ K) →
        MvPolynomial.aeval (Sum.elim x fun i => starRingEnd ℂ (x i)) q ≠ 0 →
        ‖MvPolynomial.aeval (Sum.elim x fun i => starRingEnd ℂ (x i)) q‖⁻¹ ≤
          Diagram.iteratedExp 3 (8 * (2 * Fintype.card σ + K + 1)) := by
  classical
  obtain ⟨k, hk⟩ := exists_det_ne_zero (fun e i => MvPolynomial.aeval x (pderiv i (f e))) hinj
  set A : Matrix σ σ ℂ := Matrix.of fun s i => MvPolynomial.aeval x (pderiv i (f (k s)))
  let F : σ ⊕ σ → MvPolynomial (σ ⊕ σ) ℤ :=
    Sum.elim (fun s => rename Sum.inl (f (k s))) fun s => rename Sum.inr (f (k s))
  set y : σ ⊕ σ → ℂ := Sum.elim x fun i => starRingEnd ℂ (x i) with hy
  have hFx : ∀ s, MvPolynomial.aeval y (F s) = 0 := by
    rintro (s | s)
    · simp only [F, Sum.elim_inl, aeval_rename, hy, Sum.elim_comp_inl, hx]
    · simp only [F, Sum.elim_inr, aeval_rename, hy, Sum.elim_comp_inr, aeval_conj, hx, map_zero]
  have hFJ : (Matrix.of fun s i => MvPolynomial.aeval y (pderiv i (F s))) =
      Matrix.fromBlocks A 0 0 (A.map (starRingEnd ℂ)) := by
    ext (s | s) (i | i)
    · simp only [Matrix.of_apply, F, Sum.elim_inl, pderiv_rename Sum.inl_injective, aeval_rename,
        hy, Sum.elim_comp_inl, Matrix.fromBlocks_apply₁₁, A]
    · simp [F, pderiv_rename_eq_zero]
    · simp [F, pderiv_rename_eq_zero]
    · simp only [Matrix.of_apply, F, Sum.elim_inr, pderiv_rename Sum.inr_injective, aeval_rename,
        hy, Sum.elim_comp_inr, aeval_conj, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, A]
  have hdet : (Matrix.of fun s i => MvPolynomial.aeval y (pderiv i (F s))).det ≠ 0 := by
    rw [hFJ, Matrix.det_fromBlocks_zero₂₁, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact mul_ne_zero hk ((map_ne_zero_iff _ (starRingEnd ℂ).injective).2 hk)
  let e : Fin (Fintype.card (σ ⊕ σ)) ≃ σ ⊕ σ := (Fintype.equivFin _).symm
  let G : Fin (Fintype.card (σ ⊕ σ)) → MvPolynomial (Fin (Fintype.card (σ ⊕ σ))) ℤ :=
    fun t => rename e.symm (F (e t))
  have hG : ∀ t, IsSized (G t) K (2 ^ K) := fun t => by
    refine IsSized.rename ?_ _
    rcases e t with s | s <;> exact (hf _).rename _
  have hev : ∀ p : MvPolynomial (σ ⊕ σ) ℤ,
      MvPolynomial.aeval (y ∘ e) (rename e.symm p) = MvPolynomial.aeval y p := fun p => by
    rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hGdet : (Matrix.of fun t i => MvPolynomial.aeval (y ∘ e) (pderiv i (G t))).det ≠ 0 := by
    rw [show (Matrix.of fun t i => MvPolynomial.aeval (y ∘ e) (pderiv i (G t))) =
        (Matrix.of fun s i => MvPolynomial.aeval y (pderiv i (F s))).submatrix e e from ?_,
      Matrix.det_submatrix_equiv_self]
    · exact hdet
    ext t i
    simp only [Matrix.of_apply, Matrix.submatrix_apply, G]
    conv_lhs => rw [← e.symm_apply_apply i, pderiv_rename e.symm.injective, hev]
  have hN : Fintype.card (σ ⊕ σ) = 2 * Fintype.card σ := by rw [Fintype.card_sum, two_mul]
  have hroot : ∀ t, MvPolynomial.aeval (y ∘ e) (G t) = 0 := fun t => by rw [hev, hFx]
  have hmain := fun q hq hqx =>
    norm_le_of_det_ne_zero hK hG (q := rename e.symm q) (IsSized.rename hq _) hroot hGdet hqx
  rw [← hN]
  refine ⟨fun i => ?_, fun q hq hqx => ?_⟩
  · have h := (hmain 1 ((IsSized.one).mono (Nat.zero_le _) Nat.one_le_two_pow) (by simp)).1
      (e.symm (Sum.inl i))
    simpa [hy] using h
  · simpa [hev] using (hmain q hq (by rwa [hev])).2

end LowDimensionalTopology.RootBound

end
