/-
The transposition symmetry of the traces of the double mate on multiplicity spaces.
-/
import Canon.Lemmas.SquaredNorm.Frame
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Transposition

In a normalised frame `X`, `Y`, `d` let `V = X i ⊗ X j` and `W = Y i ⊗ X l`. The adjunction
bijections identify `X l ⟶ V` with `W ⟶ X j` and `V ⟶ X l` with `X j ⟶ W`. The main result
`SquaredNorm.IsNormalizedFrame.tau_dual_tensor_eq` says that the trace of the double mate on
`X j ⟶ W` equals its trace on `X l ⟶ V`: the matrices `N_i = (tau (X i ⊗ X j) l)_{j l}` of a
normalised frame satisfy `tau (Y i ⊗ X l) j = (N_i)_{j l}`, so that the matrix of the dual
object is the transpose.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*}

namespace IsNormalizedFrame

variable {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
  {d : I → k} (h : IsNormalizedFrame X Y d)

include h

/-- The scalar form of `SquaredNorm.leftTrace_tensorLeftHomEquiv` in a normalised frame. -/
theorem coeff_tensorLeftHomEquiv_mul (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (j l : I)
    (f : X l ⟶ A ⊗ X j) (g : A ⊗ X j ⟶ X l) :
    coeff k (tensorLeftHomEquiv (X j) A' A (X l) g ≫
        (tensorLeftHomEquiv (X l) A A' (X j)).symm f) * d j =
      coeff k (twist (X l) (Y l) (A ⊗ X j) (Y j ⊗ A') f ≫ g) * d l := by
  have := leftTrace_tensorLeftHomEquiv A A' (X j) (Y j) (X l) (Y l) f g
  rw [h.leftTrace_eq, h.leftTrace_eq] at this
  exact h.splitUnit.smul_id_injective this

variable [Fintype I] [DecidableEq I]

/-- **Transposition.** In a normalised frame, the trace of the double mate on the morphisms
`X j ⟶ Y i ⊗ X l` equals its trace on the morphisms `X l ⟶ X i ⊗ X j`. -/
theorem tau_dual_tensor_eq (i j l : I) (DV : Decomp X (X i ⊗ X j))
    (DW : Decomp X (Y i ⊗ X l)) :
    tau (k := k) Y (Y l ⊗ X i) DW j = tau (k := k) Y (Y j ⊗ Y i) DV l := by
  classical
  have hX := h.frame
  have hl := hX.split l
  have hj := hX.split j
  let E₁ := CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) (X l) (X i) (Y i) (X j)
  let E₂ := CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) (X j) (Y i) (X i) (X l)
  let p : Fin (DW.m j) → (X l ⟶ X i ⊗ X j) := fun a => E₁ (DW.π j a)
  let q : Fin (DW.m j) → (X i ⊗ X j ⟶ X l) := fun a => E₂.symm (DW.ι j a)
  let P : Matrix (Fin (DW.m j)) (Fin (DV.m l)) k :=
    Matrix.of fun a c => coeff k (p a ≫ DV.π l c)
  let Q : Matrix (Fin (DW.m j)) (Fin (DV.m l)) k :=
    Matrix.of fun a c => coeff k (DV.ι l c ≫ q a)
  let Pt : Matrix (Fin (DV.m l)) (Fin (DW.m j)) k :=
    Matrix.of fun c a => coeff k (DW.ι j a ≫ E₁.symm (DV.ι l c))
  let Θ : Matrix (Fin (DV.m l)) (Fin (DV.m l)) k :=
    Matrix.of fun c e => theta' (k := k) Y (Y j ⊗ Y i) DV l c e
  -- the inclusions of `V` are combinations of the `p a`
  have hι : ∀ c, DV.ι l c = ∑ a, Pt c a • p a := by
    intro c
    conv_lhs => rw [← E₁.apply_symm_apply (DV.ι l c), DW.hom_eq_sum' hX (E₁.symm (DV.ι l c))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  have h1 : Pt * P = 1 := by
    ext c e
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : coeff k (DV.ι l c ≫ DV.π l e) = ∑ a, Pt c a * P a e := by
      conv_lhs => rw [hι c]
      rw [Preadditive.sum_comp, hl.coeff_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Linear.smul_comp, hl.coeff_smul]; rfl
    rw [← h2, DV.ι_π]
    split_ifs
    · exact hl.coeff_id
    · exact hl.coeff_zero
  -- the double mate of `p b` against the projections of `V`
  have hT : ∀ b e, coeff k (twist (X l) (Y l) (X i ⊗ X j) (Y j ⊗ Y i) (p b) ≫ DV.π l e) =
      ∑ c, P b c * Θ c e := by
    intro b e
    conv_lhs => rw [DV.hom_eq_sum hX (p b)]
    rw [twist_sum, Preadditive.sum_comp, hl.coeff_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [twist_smul, Linear.smul_comp, hl.coeff_smul]; rfl
  -- the pairing of the double mates of the `p b` with the `q a`
  have h2 : P * Θ * Q.transpose = (d j / d l) • (1 : Matrix (Fin (DW.m j)) (Fin (DW.m j)) k) := by
    ext b a
    have h3 := h.coeff_tensorLeftHomEquiv_mul (X i) (Y i) j l (p b) (q a)
    have h4 : tensorLeftHomEquiv (X j) (Y i) (X i) (X l) (q a) = DW.ι j a :=
      E₂.apply_symm_apply (DW.ι j a)
    have h5 : (tensorLeftHomEquiv (X l) (X i) (Y i) (X j)).symm (p b) = DW.π j b :=
      E₁.symm_apply_apply (DW.π j b)
    rw [h4, h5, DW.ι_π] at h3
    have h6 : coeff k (twist (X l) (Y l) (X i ⊗ X j) (Y j ⊗ Y i) (p b) ≫ q a) =
        (P * Θ * Q.transpose) b a := by
      rw [DV.comp_eq_sum hX, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun e _ => by
        rw [hT b e, Matrix.mul_apply]; rfl
    rw [← h6, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hdl := h.ne_zero l
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, hj.coeff_id, one_mul] at h3
      rw [if_pos rfl, mul_one, eq_div_iff hdl, ← h3]
    · rw [if_neg hab, hj.coeff_zero, zero_mul] at h3
      rw [if_neg (Ne.symm hab), mul_zero]
      exact (mul_eq_zero.mp h3.symm).resolve_right hdl
  -- the matrix `Θ` is an involution
  have hbalV := h.rightTrace_eq_leftTrace_tensor i j
  have hbalW := h.rightTrace_eq_leftTrace_dual_tensor i l
  have hΘ : Θ * Θ = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply, ← theta'_mul_theta Y (Y j ⊗ Y i) DV hX l a c]
    exact Finset.sum_congr rfl fun b _ => by
      rw [theta_eq_theta' Y (Y j ⊗ Y i) DV hX hbalV h.isNormalized h.rightTrace_id_ne_zero l b c]
      rfl
  -- hence `P * Qᵀ` is conjugate to a multiple of `Θ`
  have h7 : Q.transpose = (d j / d l) • (Θ * Pt) := by
    have h8 : Θ * Q.transpose = (d j / d l) • Pt := by
      calc Θ * Q.transpose = Pt * (P * Θ * Q.transpose) := by
            rw [Matrix.mul_assoc P, ← Matrix.mul_assoc Pt, h1, Matrix.one_mul]
        _ = (d j / d l) • Pt := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    calc Q.transpose = Θ * (Θ * Q.transpose) := by rw [← Matrix.mul_assoc, hΘ, Matrix.one_mul]
      _ = (d j / d l) • (Θ * Pt) := by rw [h8, Matrix.mul_smul]
  have h9 : Matrix.trace (P * Q.transpose) = (d j / d l) * Matrix.trace Θ := by
    rw [h7, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      Matrix.mul_assoc, h1, Matrix.mul_one]
  -- the trace on `W`
  have h10 : ∀ a, theta (k := k) Y (Y l ⊗ X i) DW j a a * d j =
      (P * Q.transpose) a a * d l := by
    intro a
    have h11 := h.coeff_tensorLeftHomEquiv_mul (Y i) (X i) l j (DW.ι j a) (DW.π j a)
    rw [theta_eq_theta' Y (Y l ⊗ X i) DW hX hbalW h.isNormalized h.rightTrace_id_ne_zero j a a]
    have h12 : coeff k (p a ≫ q a) = (P * Q.transpose) a a := by
      rw [DV.comp_eq_sum hX, Matrix.mul_apply]
      rfl
    rw [← h12]
    exact h11.symm
  have h13 : tau (k := k) Y (Y l ⊗ X i) DW j * d j = Matrix.trace (P * Q.transpose) * d l := by
    rw [tau, Matrix.trace, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => h10 a
  have h14 : Matrix.trace Θ = tau (k := k) Y (Y j ⊗ Y i) DV l := by
    rw [tau, Matrix.trace]
    exact Finset.sum_congr rfl fun c _ =>
      (theta_eq_theta' Y (Y j ⊗ Y i) DV hX hbalV h.isNormalized h.rightTrace_id_ne_zero l c c).symm
  rw [h9, h14] at h13
  have hdl := h.ne_zero l
  have hdj := h.ne_zero j
  have h15 : d j / d l * tau (k := k) Y (Y j ⊗ Y i) DV l * d l =
      tau (k := k) Y (Y j ⊗ Y i) DV l * d j := by
    field_simp
  rw [h15] at h13
  exact mul_right_cancel₀ hdj h13

end IsNormalizedFrame

end SquaredNorm
