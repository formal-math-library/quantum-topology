/-
The formal symmetry of a Dirac operator read in coordinates.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.Manifold.Divergence.Determinant
import Canon.Lemmas.Riemannian.Weitzenbock.Frame

/-!
# A Dirac operator is formally symmetric

In coordinates the Dirac operator of Dirac frame data is the first order system with symbol
`Σₖ eᵏⁱ cₖ` and term of order zero `Σₖ cₖ Ωₖ`.  For the Riemannian density `1 / |det e|` the
divergence of a field of the frame is a sum of connection coefficients, so, Clifford
multiplication being skew and parallel, the system is its own formal adjoint.

## Main definitions

* `Riemannian.Weitzenbock.DiracFrame.symbol`, `DiracFrame.zeroOrder`: the coefficients.

## Main results

* `IsDiracFrame.sum_fderiv_density_smul`: the divergence of a field of the frame.
* `IsDiracFrame.formalAdjointZero_eq`: the term of order zero of the formal adjoint.
-/

open Module Finset Set
open scoped Topology RealInnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace DiracFrame

variable (F : DiracFrame ι E W)

/-- The symbol of the Dirac operator in the coordinates of the basis `v`. -/
def symbol (v : Basis ι ℝ E) (i : ι) (y : E) : W →L[ℝ] W :=
  ∑ k, v.coord i (F.vec k y) • F.cliff k y

/-- The term of order zero of the Dirac operator. -/
def zeroOrder (y : E) : W →L[ℝ] W := ∑ k, F.cliff k y * F.conn k y

omit [DecidableEq ι] in
/-- The Dirac operator as a system in coordinates. -/
theorem dirac_eq_system (v : Basis ι ℝ E) (ψ : E → W) (y : E) :
    F.dirac ψ y = (∑ i, F.symbol v i y (fderiv ℝ ψ y (v i))) + F.zeroOrder y (ψ y) := by
  have h : ∀ k, fderiv ℝ ψ y (F.vec k y) = ∑ i, v.coord i (F.vec k y) • fderiv ℝ ψ y (v i) :=
    fun k => by
      conv_lhs => rw [← v.sum_repr (F.vec k y)]
      simp only [map_sum, map_smul, Basis.coord_apply]
  simp only [dirac, nabla, dv, symbol, zeroOrder, h, map_add, map_sum, map_smul,
    _root_.sum_apply, smul_apply, mul_apply_eq_comp, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end DiracFrame

namespace IsDiracFrame

variable [FiniteDimensional ℝ E] {F : DiracFrame ι E W} {v : Basis ι ℝ E} {ρ : E → ℝ} {y : E}
  (hF : IsDiracFrame F) (hy : y ∈ F.domain)
  (hρ : ∀ z ∈ F.domain, ρ z = |v.det fun k => F.vec k z|⁻¹)
include hF hy hρ

/-- The density is positive and differentiable, and the divergence of a field of the frame for it
is the trace of the covariant derivative of the field. -/
theorem sum_fderiv_density_smul (k : ι) : DifferentiableAt ℝ ρ y ∧ ρ y ≠ 0 ∧
    ∑ i, v.coord i (fderiv ℝ (fun z => ρ z • F.vec k z) y (v i)) =
      ρ y * ∑ l, F.coeff l k l y := by
  have hd : ∀ j, DifferentiableAt ℝ (F.vec j) y := fun j =>
    hF.differentiableAt two_ne_zero (hF.contDiffOn_vec j) hy
  let B : Basis ι ℝ E := basisOfLinearIndependentOfCardEqFinrank' _ (hF.independent y hy)
    (Module.finrank_eq_card_basis v).symm
  have hB : ∀ j, B j = F.vec j y := fun j => by
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hev : ρ =ᶠ[𝓝 y] fun z => |v.det B|⁻¹ / |B.det fun j => F.vec j z| := by
    filter_upwards [hF.isOpen.mem_nhds hy] with z hz
    rw [hρ z hz, congrFun (congrArg DFunLike.coe (v.det.eq_smul_basis_det B))
      fun j => F.vec j z]
    simp [abs_mul, div_eq_mul_inv, mul_comm]
  have hne : ρ y ≠ 0 := by
    rw [hρ y hy, show (fun j => F.vec j y) = B from funext fun j => (hB j).symm]
    exact inv_ne_zero (abs_ne_zero.2 (v.isUnit_det B).ne_zero)
  refine ⟨(Manifold.hasFDerivAt_div_abs_basis_det hd B hB _).differentiableAt.congr_of_eventuallyEq
    hev, hne, ?_⟩
  have ht := Manifold.trace_fderiv_div_abs_basis_det_smul hd B hB (|v.det B|⁻¹) k
  have hρy : ρ y = |v.det B|⁻¹ := by
    rw [hρ y hy, show (fun j => F.vec j y) = B from funext fun j => (hB j).symm]
  rw [← (hev.smul (Filter.EventuallyEq.refl _ (F.vec k))).fderiv_eq,
    LinearMap.trace_eq_matrix_trace ℝ v, Matrix.trace] at ht
  simp only [Matrix.diag, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe] at ht
  simp only [Basis.coord_apply] at ht ⊢
  refine ht.trans ?_
  rw [hρy]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  have hbr : VectorField.lieBracket ℝ (F.vec l) (F.vec k) y =
      ∑ c, F.structFun l k c y • F.vec c y := hF.torsion_free l k y hy
  have hskew : F.coeff k l l y = 0 := by linarith [hF.coeff_skew k l l y hy]
  simp only [hbr, ← hB, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, DiracFrame.structFun, hskew,
    sub_zero]

variable [FiniteDimensional ℝ W]
  (hskew : ∀ a, ∀ z ∈ F.domain, ∀ p q, ⟪F.cliff a z p, q⟫ = -⟪p, F.cliff a z q⟫)
include hskew

omit [FiniteDimensional ℝ E] [DecidableEq ι] hF hρ in
/-- The symbol is skew. -/
theorem adjoint_symbol (i : ι) : -adjoint (F.symbol v i y) = F.symbol v i y := by
  rw [neg_eq_iff_eq_neg]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  simp [DiracFrame.symbol, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hskew _ y hy, Finset.sum_neg_distrib]

/-- **The Dirac operator is formally symmetric for the Riemannian density.** -/
theorem formalAdjointZero_eq :
    DiracSystem.formalAdjointZero v ρ (F.symbol v) F.zeroOrder y = F.zeroOrder y := by
  obtain ⟨hC, hK⟩ : (∀ j, DifferentiableAt ℝ (F.cliff j) y) ∧
      ∀ j, DifferentiableAt ℝ (fun z => ρ z • F.vec j z) y :=
    ⟨fun j => hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff j) hy,
      fun j => (hF.sum_fderiv_density_smul hy hρ j).1.smul
        (hF.differentiableAt two_ne_zero (hF.contDiffOn_vec j) hy)⟩
  have hkey : ∑ i, fderiv ℝ (fun z => ρ z • F.symbol v i z) y (v i) =
      ρ y • ∑ k, (F.cliff k y * F.conn k y - F.conn k y * F.cliff k y) := by
    have hexp : ∀ i, (fun z => ρ z • F.symbol v i z) =
        fun z => ∑ k, (v.coord i).toContinuousLinearMap (ρ z • F.vec k z) • F.cliff k z :=
      fun i => funext fun z => by
        simp [DiracFrame.symbol, Finset.smul_sum, smul_smul]
    have hd : ∀ i, fderiv ℝ (fun z => ρ z • F.symbol v i z) y (v i) =
        ∑ k, (v.coord i (fderiv ℝ (fun z => ρ z • F.vec k z) y (v i)) • F.cliff k y +
          (ρ y * v.coord i (F.vec k y)) • fderiv ℝ (F.cliff k) y (v i)) := fun i => by
      have h1 : ∀ k, HasFDerivAt
          (fun z => (v.coord i).toContinuousLinearMap (ρ z • F.vec k z))
          ((v.coord i).toContinuousLinearMap.comp (fderiv ℝ (fun z => ρ z • F.vec k z) y)) y :=
        fun k => (v.coord i).toContinuousLinearMap.hasFDerivAt.comp y (hK k).hasFDerivAt
      have hh : HasFDerivAt
          (fun z => ∑ k, (v.coord i).toContinuousLinearMap (ρ z • F.vec k z) • F.cliff k z) _ y :=
        HasFDerivAt.fun_sum fun k _ => (h1 k).smul (hC k).hasFDerivAt
      rw [hexp, hh.fderiv]
      simp [add_comm]
    have hdv : ∀ k, ∑ i, v.coord i (F.vec k y) • fderiv ℝ (F.cliff k) y (v i) =
        F.dv k (F.cliff k) y := fun k => by
      conv_rhs => rw [DiracFrame.dv, ← v.sum_repr (F.vec k y)]
      simp only [map_sum, map_smul, Basis.coord_apply]
    have hpar : ∀ k, F.dv k (F.cliff k) y = (∑ c, F.coeff k k c y • F.cliff c y) +
        (F.cliff k y * F.conn k y - F.conn k y * F.cliff k y) := fun k => by
      rw [← hF.compatible k k y hy]; abel
    simp only [hd]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul,
      fun k => (hF.sum_fderiv_density_smul hy hρ k).2.2, hdv, hpar, smul_add]
    rw [← add_assoc, add_eq_right]
    have hcancel : ∑ k, ∑ l, F.coeff l k l y • F.cliff k y +
        ∑ k, ∑ c, F.coeff k k c y • F.cliff c y = 0 := by
      rw [Finset.sum_comm (f := fun k c => F.coeff k k c y • F.cliff c y),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← add_smul, hF.coeff_skew l k l y hy, neg_add_cancel, zero_smul]
    simp only [← Finset.sum_smul, ← smul_add] at hcancel ⊢
    rw [hcancel, smul_zero]
  have hρne : ρ y ≠ 0 ∨ IsEmpty ι := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
    · exact .inr h
    · exact .inl (hF.sum_fderiv_density_smul hy hρ k).2.1
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  rw [hkey]
  rcases hρne with hne | h
  swap
  · simp [DiracFrame.zeroOrder]
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  simp [DiracFrame.zeroOrder, sum_inner, inner_sum,
    hskew _ y hy, hF.conn_skew _ y hy, Finset.sum_sub_distrib]

omit hρ [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The symbol is conformal for the inverse metric. -/
theorem inner_symbol_add (i j : ι) (p q : W) :
    ⟪F.symbol v i y p, F.symbol v j y q⟫ + ⟪F.symbol v j y p, F.symbol v i y q⟫ =
      2 * (∑ k, v.coord i (F.vec k y) * v.coord j (F.vec k y)) * ⟪p, q⟫ := by
  have hkl : ∀ k l, ⟪F.cliff k y p, F.cliff l y q⟫ + ⟪F.cliff l y p, F.cliff k y q⟫ =
      if k = l then 2 * ⟪p, q⟫ else 0 := fun k l => by
    have h := congrArg (fun A : W →L[ℝ] W => ⟪p, A q⟫) (hF.clifford y hy k l)
    simp only [add_apply, smul_apply, mul_apply_eq_comp, inner_add_right, real_inner_smul_right,
      one_apply_eq_self] at h
    rw [hskew k y hy, hskew l y hy, ← neg_add, h]
    split_ifs <;> ring
  simp only [DiracFrame.symbol, _root_.sum_apply, smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ k, ∑ l, v.coord i (F.vec k y) * v.coord j (F.vec l y) *
    (⟪F.cliff k y p, F.cliff l y q⟫ + ⟪F.cliff l y p, F.cliff k y q⟫)) ?_ ?_
  · simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  · simp only [hkl, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

omit hρ hskew [FiniteDimensional ℝ W] in
/-- The inverse metric is positive on tuples of vectors. -/
theorem sum_coord_mul_inner_pos {p : ι → W} (hp : p ≠ 0) :
    0 < ∑ i, ∑ j, (∑ k, v.coord i (F.vec k y) * v.coord j (F.vec k y)) * ⟪p i, p j⟫ := by
  set w : ι → W := fun k => ∑ i, v.coord i (F.vec k y) • p i
  have e : ∑ i, ∑ j, (∑ k, v.coord i (F.vec k y) * v.coord j (F.vec k y)) * ⟪p i, p j⟫ =
      ∑ k, ⟪w k, w k⟫ := by
    simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_mul]
    rw [Finset.sum_comm (γ := ι) (s := Finset.univ) (t := Finset.univ)]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine Finset.sum_pos' (fun k _ => real_inner_self_nonneg) ?_
  by_contra hne
  push Not at hne
  refine hp (funext fun j => ?_)
  set L : E →ₗ[ℝ] W := ∑ i, (v.coord i).smulRight (p i)
  have hL : L = 0 := by
    refine LinearMap.ext_on
      ((hF.independent y hy).span_eq_top_of_card_eq_finrank'
        (Module.finrank_eq_card_basis v).symm) ?_
    rintro _ ⟨k, rfl⟩
    have h0 : w k = 0 := inner_self_eq_zero.1
      (le_antisymm (hne k (Finset.mem_univ k)) real_inner_self_nonneg)
    simpa [L, w] using h0
  simpa [L, Finsupp.single_apply] using LinearMap.congr_fun hL (v j)

end IsDiracFrame

end Weitzenbock

end Riemannian
