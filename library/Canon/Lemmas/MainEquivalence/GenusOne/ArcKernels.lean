import Canon.Lemmas.MainEquivalence.Levels.LevelPoints
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Kernels of matrices along arcs

Let the determinant of a matrix over a smooth algebra be zero.  Along every truncated arc the matrix
kills a vector that does not vanish at the centre.  If the matrix is the completing part of the
kernel of a linear map, such a vector gives an element of the kernel.

## Main results

* `SatakeTheory.OneLabel.TruncatedDisc.exists_mulVec_eq_zero`: kernels along truncated arcs.
* `LinearMap.exists_of_mulVec_completion`: elements of the kernel.
* `LinearMap.surjective_of_isUnit_det_completion`: invertible completing parts.
-/

noncomputable section

universe u

open Matrix Module
open SatakeTheory.OneLabel
open scoped PowerSeries

/-- **Kernels over power series**: a matrix with determinant zero kills a vector with an invertible
coordinate. -/
theorem PowerSeries.exists_mulVec_eq_zero {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι k⟦X⟧} (hA : A.det = 0) : ∃ y, A *ᵥ y = 0 ∧ ∃ i, IsUnit (y i) := by
  classical
  obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hA
  have hn : ∃ n, ∃ i, coeff n (v i) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    obtain ⟨n, hn⟩ := exists_coeff_ne_zero_iff_ne_zero.2 hi
    exact ⟨n, i, hn⟩
  have hd (i : ι) : (X : k⟦X⟧) ^ Nat.find hn ∣ v i := X_pow_dvd_iff.2 fun m hm ↦ by
    by_contra h'
    exact Nat.find_min hn hm ⟨i, h'⟩
  choose y hy using hd
  obtain ⟨i, hi⟩ := Nat.find_spec hn
  refine ⟨y, ?_, i, isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)⟩
  · have hv' : v = (X : k⟦X⟧) ^ Nat.find hn • y := funext hy
    rw [hv', mulVec_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero)
  · rwa [hy, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at hi

/-- **Kernels along truncated arcs**: let the determinant of a matrix over a smooth algebra be zero.
Along every truncated arc it kills a vector with an invertible coordinate. -/
theorem SatakeTheory.OneLabel.TruncatedDisc.exists_mulVec_eq_zero {k R : Type u} {ι : Type*} [Field k]
    [CommRing R] [Algebra k R] [Algebra.FormallySmooth k R] [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : m ≠ 0) (φ : R →ₐ[k] TruncatedDisc k m) {A : Matrix ι ι R} (hA : A.det = 0) :
    ∃ y, A.map φ *ᵥ y = 0 ∧ ∃ i, IsUnit (y i) := by
  let p : k⟦X⟧ →ₐ[k] TruncatedDisc k m := ofSeries
  have := LanglandsTheory.isAdicComplete_ker_ofSeries k m hm
  obtain ⟨χ, hχ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    ((Ideal.quotientKerAlgEquivOfSurjective (f := p) ofSeries_surjective).symm.toAlgHom.comp φ)
  have h (b : R) : p (χ b) = φ b :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := p) ofSeries_surjective).symm.injective
      ((Ideal.quotientKerAlgEquivOfSurjective_symm_apply (f := p) ofSeries_surjective (χ b)).trans
        (AlgHom.congr_fun hχ b))
  obtain ⟨y, hy, i, hi⟩ := PowerSeries.exists_mulVec_eq_zero (A := A.map χ)
    (by rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hA, map_zero])
  refine ⟨fun i ↦ p (y i), funext fun j ↦ ?_, i, hi.map p⟩
  have := congrArg p (congrFun hy j)
  simpa [mulVec, dotProduct, h] using this

namespace LinearMap

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {d : V →ₗ[R] W} {a p : ℕ} {ψ : (Fin a → R) →ₗ[R] W}

/-- The completing part of a combination. -/
theorem snd_equivFun_symm (b : Basis (Fin p) R (ker (d.coprod ψ))) (v : Fin p → R) :
    (b.equivFun.symm v).1.2 = (of fun i j ↦ (b j).1.2 i) *ᵥ v := by
  ext i
  let L : ker (d.coprod ψ) →ₗ[R] R := proj i ∘ₗ snd R _ _ ∘ₗ Submodule.subtype _
  change L _ = _
  rw [b.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul L _ _).trans (mul_comm _ _)

/-- A vector that the completing part kills gives an element of the kernel. -/
theorem exists_of_mulVec_completion (b : Basis (Fin p) R (ker (d.coprod ψ))) {v : Fin p → R}
    (hv : (of fun i j ↦ (b j).1.2 i) *ᵥ v = 0) : ∃ x, d x = 0 ∧ ∀ r : R, r • x = 0 → r • v = 0 := by
  have hy := (snd_equivFun_symm b v).trans hv
  refine ⟨(b.equivFun.symm v).1.1, ?_, fun r hr ↦ b.equivFun.symm.injective ?_⟩
  · have := mem_ker.1 (b.equivFun.symm v).2
    rwa [coprod_apply, hy, map_zero, add_zero] at this
  · rw [map_zero, map_smul]
    exact Subtype.ext (Prod.ext hr ((congrArg (r • ·) hy).trans (smul_zero r)))

/-- If the completing part of the kernel is invertible, the map is surjective. -/
theorem surjective_of_isUnit_det_completion {ψ : (Fin p → R) →ₗ[R] W}
    (h : Function.Surjective (d.coprod ψ)) (b : Basis (Fin p) R (ker (d.coprod ψ)))
    (hb : IsUnit (of fun i j ↦ (b j).1.2 i).det) : Function.Surjective d := by
  intro w
  obtain ⟨⟨x, v⟩, rfl⟩ := h w
  let u := b.equivFun.symm ((of fun i j ↦ (b j).1.2 i)⁻¹ *ᵥ v)
  have hu : u.1.2 = v := by
    rw [snd_equivFun_symm, mulVec_mulVec, mul_nonsing_inv _ hb, one_mulVec]
  have := mem_ker.1 u.2
  rw [coprod_apply, hu] at this
  refine ⟨x - u.1.1, ?_⟩
  rw [map_sub, coprod_apply, eq_neg_of_add_eq_zero_left this, sub_neg_eq_add]

end LinearMap
