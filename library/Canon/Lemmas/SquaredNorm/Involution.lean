/-
The double mate on the multiplicity spaces of a balanced object is an involution.
-/
import Canon.Lemmas.SquaredNorm.Balanced
import Canon.Lemmas.SquaredNorm.Decomp
import Canon.Lemmas.SquaredNorm.InvolutionTrace
import Mathlib.Algebra.Module.BigOperators

/-!
# The double mate as an involution

Let `X : I → C` be a frame (`SquaredNorm.IsFrame`) whose members have normalised two-sided duals
`Y i` with nonzero trace, and let `V` be an object with a two-sided dual `V'` on which the left
and the right trace agree. For a decomposition `D` of `V` the double mate
(`SquaredNorm.twist`) acts on the inclusions by a matrix `SquaredNorm.theta`, and this matrix
squares to the identity. Hence the double mate is an involution of each space `X i ⟶ V`, and
the trace of `𝟙 V` is the combination of the traces of the `𝟙 (X i)` with coefficients
`SquaredNorm.tau`, the traces of these involutions.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I]
variable {X : I → C} (Y : I → C) [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
variable {V : C} (V' : C) [ExactPairing V V'] [ExactPairing V' V]

/-- The matrix of the double mate of the projections of a decomposition, paired with the
inclusions: the scalar of `ι i a ≫ twist (π i b)`. -/
noncomputable def theta (D : Decomp X V) (i : I) (a b : Fin (D.m i)) : k :=
  coeff k (D.ι i a ≫ twist V V' (X i) (Y i) (D.π i b))

/-- The matrix of the double mate of the inclusions of a decomposition, paired with the
projections: the scalar of `twist (ι i a) ≫ π i b`. -/
noncomputable def theta' (D : Decomp X V) (i : I) (a b : Fin (D.m i)) : k :=
  coeff k (twist (X i) (Y i) V V' (D.ι i a) ≫ D.π i b)

/-- The trace of the matrix `theta`. -/
noncomputable def tau (D : Decomp X V) (i : I) : k :=
  ∑ a, theta (k := k) Y V' D i a a

variable (D : Decomp X V) (hX : IsFrame k X)

include hX

/-- The right trace of `π i b ≫ ι i a`. -/
theorem rightTrace_π_ι (i : I) (a b : Fin (D.m i)) :
    Pivotal.rightTrace V V' (D.π i b ≫ D.ι i a) =
      theta (k := k) Y V' D i a b • Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) := by
  rw [rightTrace_comp (X i) (Y i) V V' (D.ι i a) (D.π i b),
    (hX.split i).eq_smul (D.ι i a ≫ twist V V' (X i) (Y i) (D.π i b)),
    Pivotal.rightTrace_smul]
  rfl

/-- The left trace of `π i b ≫ ι i a`. -/
theorem leftTrace_π_ι (i : I) (a b : Fin (D.m i)) :
    Pivotal.leftTrace V V' (D.π i b ≫ D.ι i a) =
      theta' (k := k) Y V' D i a b • Pivotal.leftTrace (X i) (Y i) (𝟙 (X i)) := by
  rw [leftTrace_comp (X i) (Y i) V V' (D.ι i a) (D.π i b),
    (hX.split i).eq_smul (twist (X i) (Y i) V V' (D.ι i a) ≫ D.π i b),
    Pivotal.leftTrace_smul]
  rfl

omit [MonoidalLinear k C] in
/-- The matrices `theta'` and `theta` are inverse to each other. -/
theorem theta'_mul_theta [DecidableEq I] (i : I) (a c : Fin (D.m i)) :
    ∑ b, theta' (k := k) Y V' D i a b * theta (k := k) Y V' D i b c =
      if a = c then 1 else 0 := by
  have h := D.comp_eq_sum hX (twist (X i) (Y i) V V' (D.ι i a))
    (twist V V' (X i) (Y i) (D.π i c))
  rw [← twist_comp, D.ι_π] at h
  simp only [theta, theta']
  rw [← h]
  split_ifs with hac
  · rw [twist_id, (hX.split i).coeff_id]
  · rw [twist_zero, (hX.split i).coeff_zero]

/-- The right trace of the identity of `V` in terms of the traces of the members of the
frame. -/
theorem rightTrace_id_eq_sum :
    Pivotal.rightTrace V V' (𝟙 V) =
      ∑ i, tau (k := k) Y V' D i • Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) := by
  conv_lhs => rw [← D.total]
  rw [Pivotal.rightTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pivotal.rightTrace_sum, tau, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => rightTrace_π_ι Y V' D hX i a a

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double mate of an inclusion in terms of the inclusions. -/
theorem twist_ι [DecidableEq I] (i : I) (a : Fin (D.m i)) :
    twist (X i) (Y i) V V' (D.ι i a) = ∑ b, theta' (k := k) Y V' D i a b • D.ι i b :=
  D.hom_eq_sum hX _

section balanced

variable (hbal : ∀ f : V ⟶ V, Pivotal.rightTrace V V' f = Pivotal.leftTrace V V' f)
  (hn : ∀ i, IsNormalized (X i) (Y i))
  (hd : ∀ i, Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)

include D hbal hn hd

/-- When the two traces agree on `V`, the matrices `theta` and `theta'` coincide. -/
theorem theta_eq_theta' (i : I) (a b : Fin (D.m i)) :
    theta (k := k) Y V' D i a b = theta' (k := k) Y V' D i a b := by
  have h := hbal (D.π i b ≫ D.ι i a)
  rw [rightTrace_π_ι Y V' D hX, leftTrace_π_ι Y V' D hX, ← hn i] at h
  by_contra hne
  apply hd i
  have h0 : (theta (k := k) Y V' D i a b - theta' (k := k) Y V' D i a b) •
      Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) = 0 := by
    rw [sub_smul, h, sub_self]
  rw [← one_smul k (Pivotal.rightTrace (X i) (Y i) (𝟙 (X i))),
    ← inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_smul, h0, smul_zero]

/-- When the two traces agree on `V`, the matrix `theta` squares to the identity. -/
theorem theta_mul_theta [DecidableEq I] (i : I) (a c : Fin (D.m i)) :
    ∑ b, theta (k := k) Y V' D i a b * theta (k := k) Y V' D i b c =
      if a = c then 1 else 0 := by
  rw [← theta'_mul_theta Y V' D hX i a c]
  exact Finset.sum_congr rfl fun b _ => by
    rw [theta_eq_theta' Y V' D hX hbal hn hd i a b]

/-- When the two traces agree on `V`, the double mate is an involution of `X i ⟶ V`. -/
theorem twist_twist [DecidableEq I] (i : I) (f : X i ⟶ V) :
    twist (X i) (Y i) V V' (twist (X i) (Y i) V V' f) = f := by
  have key : ∀ a : Fin (D.m i),
      twist (X i) (Y i) V V' (twist (X i) (Y i) V V' (D.ι i a)) = D.ι i a := by
    intro a
    rw [twist_ι Y V' D hX i a, twist_sum]
    simp_rw [twist_smul, twist_ι Y V' D hX, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have : ∀ c, ∑ b, theta' (k := k) Y V' D i a b * theta' (k := k) Y V' D i b c =
        if a = c then 1 else 0 := by
      intro c
      rw [← theta'_mul_theta Y V' D hX i a c]
      exact Finset.sum_congr rfl fun b _ => by
        rw [theta_eq_theta' Y V' D hX hbal hn hd i b c]
    simp_rw [this]
    simp
  conv_lhs => rw [D.hom_eq_sum hX f]
  conv_rhs => rw [D.hom_eq_sum hX f]
  rw [twist_sum, twist_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [twist_smul, twist_smul, key]

/-- When the two traces agree on `V` and the field has characteristic zero, the trace of the
matrix `theta` is an integer. -/
theorem exists_int_tau [DecidableEq I] [CharZero k] (i : I) :
    ∃ z : ℤ, tau (k := k) Y V' D i = z := by
  have h : Matrix.of (fun a b => theta (k := k) Y V' D i a b) *
      Matrix.of (fun a b => theta (k := k) Y V' D i a b) = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact theta_mul_theta Y V' D hX hbal hn hd i a c
  obtain ⟨z, hz⟩ := exists_int_trace_of_mul_self_eq_one _ h
  exact ⟨z, by rw [← hz]; rfl⟩

end balanced

end SquaredNorm
