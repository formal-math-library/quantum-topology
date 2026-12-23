/-
The signature of a hermitian matrix over a von Neumann algebra is that of a spanning block.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.VonNeumann.CommonMultiples

/-!
# The signature of a spanning block

Let a vector give a faithful trace on a von Neumann algebra.  If every further row of a hermitian
matrix is, up to a factor that is no divisor of zero, a combination of the rows of a diagonal block,
then the matrix has the signature of this block.  So two families of vectors that are combinations
of each other up to such factors have Gram matrices of the same signature.

## Main results

* `TopologicalFour.LTwo.IsTraceSignature.of_spanning`: the signature of the matrix.
* `TopologicalFour.LTwo.IsTraceSignature.gram`: the Gram matrices of two families.
-/

open scoped InnerProductSpace nonZeroDivisors
open Bicommutant

noncomputable section

namespace TopologicalFour.LTwo

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra K} {δ : K} {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} {s : ℝ}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {h : Matrix (ι ⊕ κ) (ι ⊕ κ) M.toStarSubalgebra}

/-- A hermitian matrix has the signature of a diagonal block whose rows span the others. -/
theorem IsTraceSignature.of_spanning (hδ : IsTracialVector M δ)
    (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) (h1 : τ 1 = 1) (hh : h.IsHermitian)
    {u : κ → M.toStarSubalgebra} (hu : ∀ j, u j ∈ M.toStarSubalgebra⁰)
    {d : κ → ι → M.toStarSubalgebra}
    (hd : ∀ j l, u j * h (.inr j) l = ∑ i, d j i * h (.inl i) l)
    (hs : IsTraceSignature τ h.toBlocks₁₁ s) : IsTraceSignature τ h s := by
  set D : Matrix (ι ⊕ κ) (ι ⊕ κ) M.toStarSubalgebra :=
    Matrix.fromBlocks 1 0 (-Matrix.of d) (Matrix.diagonal u) with hD
  have hinj : Function.Injective (matrixOperator (star D)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : ∀ i, ∑ l, (star (D l i) : M.toStarSubalgebra).1 (v l) = 0 := fun i =>
      (blockOperator_apply _ v i).symm.trans (congrArg (fun v : PiLp 2 _ => v i) hv)
    have hκ : ∀ j, v (.inr j) = 0 := fun j => by
      refine (injective_iff_map_eq_zero _).1 (hδ.injective_star_of_mem (u j).2
        (hδ.mem_nonZeroDivisors_iff.1 (hu j))) _ (Eq.trans ?_ (hv' (.inr j)))
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => by simp [hD], zero_add,
        Finset.sum_eq_single j (fun l _ hl => by simp [hD, hl]) (by simp)]
      simp [hD]
    refine PiLp.ext (Sum.rec (fun i => Eq.trans ?_ (hv' (.inl i))) hκ)
    rw [Fintype.sum_sum_type, Finset.sum_eq_single i (fun l _ hl => by simp [hD, hl]) (by simp)]
    simp [hD, hκ]
  have hr : ∀ j l, (D * h) (.inr j) l = 0 := fun j l => by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_eq_single j (fun l _ hl => by
      simp [hD, hl.symm]) (by simp)]
    simp [hD, hd]
  have hDh : D * h * star D = Matrix.fromBlocks h.toBlocks₁₁ 0 0 0 := by
    have hr' : ∀ j l, (D * h * star D) (.inr j) l = 0 := fun j l => by
      simp [Matrix.mul_apply (M := D * h), hr]
    refine Matrix.ext fun i l => ?_
    rcases i with i | i <;> rcases l with l | l
    · simp [Matrix.mul_apply, hD, Matrix.one_apply, Matrix.star_apply, apply_ite]
      rfl
    · exact ((Matrix.isHermitian_mul_mul_conjTranspose D hh).apply _ _).symm.trans
        ((congrArg star (hr' l _)).trans (star_zero _))
    · exact hr' i _
    · exact hr' i _
  obtain ⟨t, ht⟩ := exists_isTraceSignature hτ hh
  have h2 := ht.congr hδ.comm hτ D hinj
  rw [hDh] at h2
  exact (hs.fromBlocks_zero h1).unique h2 ▸ ht

section Gram

variable {C : Type*} [AddCommGroup C] [Module M.toStarSubalgebra C]
  {Λ : C → C →ₗ[M.toStarSubalgebra] M.toStarSubalgebra} {x : ι → C} {y : κ → C}

/-- Adding vectors that are combinations of a family, up to factors that are no divisors of zero,
keeps the signature of the Gram matrix. -/
theorem IsTraceSignature.gram_sumElim (hδ : IsTracialVector M δ)
    (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) (h1 : τ 1 = 1) (hΛ : ∀ x y, Λ y x = star (Λ x y))
    (hy : ∀ j, ∃ u ∈ M.toStarSubalgebra⁰, ∃ d : ι → M.toStarSubalgebra, ∀ w,
      Λ w (u • y j) = Λ w (∑ i, d i • x i))
    (hs : IsTraceSignature τ (Matrix.of fun i j => Λ (x j) (x i)) s) :
    IsTraceSignature τ (Matrix.of fun i j => Λ (Sum.elim x y j) (Sum.elim x y i)) s := by
  choose u hu d hd using hy
  refine hs.of_spanning hδ hτ h1 (Matrix.ext fun i j => (hΛ _ _).symm) hu (d := d) fun j l => ?_
  have := hd j (Sum.elim x y l)
  simp only [map_smul, map_sum, smul_eq_mul] at this
  exact this

/-- **Gram matrices** of two families that are combinations of each other, up to factors that are no
divisors of zero and to vectors orthogonal to all, have the same signature. -/
theorem IsTraceSignature.gram (hδ : IsTracialVector M δ)
    (hτ : ∀ x, τ x = ⟪δ, (x : K →L[ℂ] K) δ⟫_ℂ) (h1 : τ 1 = 1) (hΛ : ∀ x y, Λ y x = star (Λ x y))
    (hy : ∀ j, ∃ u ∈ M.toStarSubalgebra⁰, ∃ d : ι → M.toStarSubalgebra, ∀ w,
      Λ w (u • y j) = Λ w (∑ i, d i • x i))
    (hx : ∀ i, ∃ u ∈ M.toStarSubalgebra⁰, ∃ d : κ → M.toStarSubalgebra, ∀ w,
      Λ w (u • x i) = Λ w (∑ j, d j • y j))
    (hs : IsTraceSignature τ (Matrix.of fun i j => Λ (x j) (x i)) s) :
    IsTraceSignature τ (Matrix.of fun i j => Λ (y j) (y i)) s := by
  obtain ⟨t, ht⟩ := exists_isTraceSignature (h := Matrix.of fun i j => Λ (y j) (y i)) hτ
    (Matrix.ext fun i j => (hΛ _ _).symm)
  have h2 := (ht.gram_sumElim hδ hτ h1 hΛ hx).reindex (Equiv.sumComm κ ι)
  have h3 := hs.gram_sumElim hδ hτ h1 hΛ hy
  refine (h3.unique (t := t) ?_) ▸ ht
  convert h2 using 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

end Gram

end TopologicalFour.LTwo

end
