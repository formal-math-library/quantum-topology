import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMoves
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Determinants of self-adjoint maps on Lagrangian submodules

A self-adjoint map that preserves a Lagrangian submodule `L` and its image by an isometry has the
same determinant on both.  For the squares of the characteristic polynomials are the characteristic
polynomial on the vectors orthogonal to the deep part of a dual system, and monic polynomials with
the same square agree.

## Main results

* `SatakeTheory.det_polar_eq_of_isometry`: the two determinants agree.
-/

open QuadraticMap

open Polynomial in
/-- Monic polynomials of one degree with the same square agree when two is invertible. -/
theorem Polynomial.Monic.eq_of_sq_eq {R : Type*} [CommRing R] [Invertible (2 : R)] {p q : R[X]}
    (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree) (h : p ^ 2 = q ^ 2) : p = q := by
  nontriviality R
  have h₁ : (p + q).leadingCoeff = 2 := by
    rw [leadingCoeff_add_of_degree_eq (by rw [degree_eq_natDegree hp.ne_zero,
      degree_eq_natDegree hq.ne_zero, hd]), hp, hq, one_add_one_eq_two]
    rw [hp, hq, one_add_one_eq_two]
    exact (isUnit_of_invertible (2 : R)).ne_zero
  refine sub_eq_zero.1 ((isUnit_leadingCoeff_mul_right_eq_zero_iff
    (h₁ ▸ isUnit_of_invertible (2 : R))).1 ?_)
  linear_combination h

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}
  {L : Submodule R V}

variable (Q) in
/-- The matrix of a map on the vectors `e`, its coefficients read with the vectors `f`. -/
def polarMatrix {ι : Type*} (e f : ι → V) (v : Module.End R V) : Matrix ι ι R :=
  Matrix.of fun i j => polar Q (v (e i)) (f j)

/-- The matrix of a composite, where the vectors `e` span the images of the first map up to a
submodule that the second preserves. -/
theorem polarMatrix_mul {ι : Type*} [Fintype ι] {e f : ι → V} {D : Submodule R V}
    (hD : ∀ d ∈ D, ∀ i, polar Q d (f i) = 0) {u v : Module.End R V}
    (hu : ∀ i, u (e i) - ∑ j, polar Q (u (e i)) (f j) • e j ∈ D) (hv : ∀ d ∈ D, v d ∈ D) :
    polarMatrix Q e f (v * u) = polarMatrix Q e f u * polarMatrix Q e f v := by
  ext i k
  have h := hD _ (hv _ (hu i)) k
  rw [map_sub, polar_sub_left, sub_eq_zero] at h
  refine h.trans ?_
  rw [map_sum, polar_comm]
  refine (map_sum (polarBilin Q (f k)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, map_smul, polarBilin_apply_apply, polar_comm Q (f k)]
  rfl

namespace IsDualSystem

variable {n : ℕ} {e f : Fin n → V} (h : IsDualSystem Q L e f) {v : Module.End R V}

include h

/-- The characteristic polynomial of a self-adjoint map on a dual system is the square of that on
`L`. -/
theorem charpoly_polarMatrix_sumElim (hL : ∀ x ∈ L, Q x = 0)
    (hv : ∀ x y, polar Q (v x) y = polar Q x (v y)) (hvL : ∀ x ∈ L, v x ∈ L) :
    (polarMatrix Q (Sum.elim e f) (Sum.elim f e) v).charpoly =
      (polarMatrix Q e f v).charpoly ^ 2 := by
  have h₁ : polarMatrix Q (Sum.elim e f) (Sum.elim f e) v = Matrix.fromBlocks
      (polarMatrix Q e f v) 0 (polarMatrix Q f f v) (polarMatrix Q e f v).transpose := by
    ext (i | i) (j | j)
    · rfl
    · exact polar_eq_zero_of_isotropic hL (hvL _ (h.mem i)) (h.mem j)
    · rfl
    · exact (hv _ _).trans (polar_comm _ _ _)
  rw [h₁, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_transpose, pow_two]

end IsDualSystem

/-- The vectors orthogonal to the deep part are combinations of the dual system up to it. -/
theorem IsLagrangian.sub_sum_mem_deepPart (hL : IsLagrangian Q L) {n : ℕ} {e f : Fin n → V}
    (h : IsDualSystem Q L e f) {x : V} (hx : ∀ d ∈ deepPart Q L f, polar Q d x = 0) :
    x - ∑ i, polar Q x (Sum.elim f e i) • Sum.elim e f i ∈ deepPart Q L f := by
  set y := x - ∑ i, polar Q x (e i) • f i with hy
  have hye (i : Fin n) : polar Q (e i) y = 0 := by
    rw [hy, polar_sub_right, polar_sum_smul_right]
    simp [h.polar_eq, polar_comm Q x]
  have hyf (i : Fin n) : polar Q y (f i) = polar Q x (f i) := by
    rw [polar_comm, hy, polar_sub_right, polar_sum_smul_right]
    simp [h.polar_eq_zero, polar_comm Q x]
  have hyL : y ∈ L := hL.mem_of_forall_polar fun l hl => by
    have h₁ : polar Q (l - ∑ i, polar Q l (f i) • e i) y = 0 := by
      have hd := h.sub_sum_mem_deepPart hl
      rw [hy, polar_sub_right, hx _ hd, polar_sum_smul_right]
      simp [hd.2]
    rw [polar_sub_left, sub_eq_zero] at h₁
    rw [h₁, polar_comm, polar_sum_smul_right]
    simp [polar_comm Q y, hye]
  have h₂ := h.sub_sum_mem_deepPart hyL
  simp only [hyf] at h₂
  rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
  exact h₂

/-- **A self-adjoint map has one determinant** on a Lagrangian submodule and on the submodule that
an isometry moves it to. -/
theorem det_polar_eq_of_isometry [Invertible (2 : R)] (hL : IsLagrangian Q L) {n : ℕ}
    {e f : Fin n → V} (h : IsDualSystem Q L e f) {v : Module.End R V}
    (hv : ∀ x y, polar Q (v x) y = polar Q x (v y)) (hvL : ∀ x ∈ L, v x ∈ L)
    (hvD : ∀ x ∈ deepPart Q L f, v x ∈ deepPart Q L f) {ρ : V ≃ₗ[R] V} (hρ : ∀ x, Q (ρ x) = Q x)
    (hρD : ∀ x ∈ deepPart Q L f, ρ x = x) (hvρ : ∀ x ∈ L, ∃ y ∈ L, v (ρ x) = ρ y) :
    (Matrix.of fun i j => polar Q (v (e i)) (f j)).det =
      (Matrix.of fun i j => polar Q (v (ρ (e i))) (ρ (f j))).det := by
  have hρρ (x y : V) : polar Q (ρ x) (ρ y) = polar Q x y := by
    simp only [polar, ← map_add, hρ]
  set D := deepPart Q L f with hD
  -- the dual system moved by the isometry
  have h' : IsDualSystem Q (L.map (ρ : V →ₗ[R] V)) (ρ ∘ e) (ρ ∘ f) :=
    ⟨fun i => ⟨_, h.mem i, rfl⟩, fun i => (hρ _).trans (h.isotropic i),
      fun i j => (hρρ _ _).trans (h.polar_eq_zero i j), fun i j => (hρρ _ _).trans (h.polar_eq i j)⟩
  have hvL' : ∀ x ∈ L.map (ρ : V →ₗ[R] V), v x ∈ L.map (ρ : V →ₗ[R] V) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := hvρ x hx
    exact ⟨y, hy, hy'.symm⟩
  have hL' : ∀ x ∈ L.map (ρ : V →ₗ[R] V), Q x = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hρ x).trans (hL.isotropic x hx)
  -- both characteristic polynomials have the same square
  have hsq : (polarMatrix Q e f v).charpoly ^ 2 =
      (polarMatrix Q (ρ ∘ e) (ρ ∘ f) v).charpoly ^ 2 := by
    have hDE (d : V) (hd : d ∈ D) (i : Fin n ⊕ Fin n) : polar Q d (Sum.elim f e i) = 0 := by
      cases i with
      | inl i => exact hd.2 i
      | inr i => exact polar_eq_zero_of_isotropic hL.isotropic hd.1 (h.mem i)
    have hDE' (d : V) (hd : d ∈ D) (i : Fin n ⊕ Fin n) : polar Q d (Sum.elim e f i) = 0 := by
      cases i with
      | inl i => exact polar_eq_zero_of_isotropic hL.isotropic hd.1 (h.mem i)
      | inr i => exact hd.2 i
    have hρD' (d : V) (hd : d ∈ D) : ρ.symm d = d := (ρ.symm_apply_eq).2 (hρD d hd).symm
    have hρE (d : V) (hd : d ∈ D) (i : Fin n ⊕ Fin n) : polar Q d (ρ (Sum.elim e f i)) = 0 := by
      rw [← hρD d hd, hρρ, hDE' d hd]
    rw [← h.charpoly_polarMatrix_sumElim hL.isotropic hv hvL,
      ← h'.charpoly_polarMatrix_sumElim hL' hv hvL']
    have h₁ : polarMatrix Q (Sum.elim (ρ ∘ e) (ρ ∘ f)) (Sum.elim (ρ ∘ f) (ρ ∘ e)) v =
        polarMatrix Q (Sum.elim e f) (Sum.elim f e)
          ((ρ.symm : V →ₗ[R] V) * (v * (ρ : V →ₗ[R] V))) := by
      ext i j
      change polar Q (v _) _ = polar Q (ρ.symm (v (ρ (Sum.elim e f i)))) _
      rw [← hρρ (ρ.symm _), ρ.apply_symm_apply]
      cases i <;> cases j <;> rfl
    have h₂ : polarMatrix Q (Sum.elim e f) (Sum.elim f e) (ρ : V →ₗ[R] V) *
        polarMatrix Q (Sum.elim e f) (Sum.elim f e) (ρ.symm : V →ₗ[R] V) = 1 := by
      rw [← polarMatrix_mul hDE (fun i => hL.sub_sum_mem_deepPart h fun d hd => hρE d hd i)
        fun d hd => (hρD' d hd).symm ▸ hd]
      ext i j
      change polar Q (ρ.symm (ρ (Sum.elim e f i))) _ = _
      rw [ρ.symm_apply_apply, Matrix.one_apply]
      rcases i with i | i <;> rcases j with j | j
      · simpa using h.polar_eq i j
      · simpa using polar_eq_zero_of_isotropic hL.isotropic (h.mem i) (h.mem j)
      · simpa using h.polar_eq_zero i j
      · simpa [eq_comm] using (polar_comm Q _ _).trans (h.polar_eq j i)
    rw [h₁, polarMatrix_mul (u := v * (ρ : V →ₗ[R] V)) hDE
        (fun i => hL.sub_sum_mem_deepPart h fun d hd => (hv _ _).symm.trans (hρE _ (hvD d hd) i))
        fun d hd => (hρD' d hd).symm ▸ hd,
      polarMatrix_mul hDE (fun i => hL.sub_sum_mem_deepPart h fun d hd => hρE d hd i) hvD,
      Matrix.charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 h₂, one_mul]
  change (polarMatrix Q e f v).det = (polarMatrix Q (ρ ∘ e) (ρ ∘ f) v).det
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff]
  nontriviality R
  rw [(Matrix.charpoly_monic _).eq_of_sq_eq (Matrix.charpoly_monic _)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]) hsq]

end SatakeTheory
