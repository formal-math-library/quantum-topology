/-
The local index formula for a real operator graded by the volume element.
-/
import Canon.Lemmas.Manifold.SignatureFormula.DoubleReading
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.TensorComplexification

/-!
# The local index formula for real operators

A regular operator on a real inner product space of sections anticommutes with a symmetric
involution which is minus the Clifford volume element in the charts.  Its kernel splits into the two
eigenspaces of the involution, and the difference of their real dimensions is twice the weighted
integral of the index density.  The proof complexifies the operator: the two eigenspaces become
complex inner product spaces, and pairs of sections are the real space on which the operator acts.

## Main definitions

* `Supplements.RealIndex.complexCore`: the inner product of a complexification.
* `Supplements.RealIndex.IsRealGrading`: the involutions considered.

## Main results

* `Supplements.RealIndex.isGradedOperator_pairEnd`.
* `Supplements.RealIndex.finrank_sub_eq_sum_integral`.
-/

open Module CliffordFour Riemannian.Weitzenbock
open MeasureTheory hiding volume
open FurtherNotions.WeightFiltration (Complexification)
open scoped RealInnerProductSpace

noncomputable section

namespace Supplements.RealIndex

section Complexification

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V']

/-- The inner product of the complexification, conjugate linear in the first vector. -/
@[implicit_reducible]
def complexCore : InnerProductSpace.Core ℂ (Complexification V) where
  inner x y := ⟨⟪x.1, y.1⟫ + ⟪x.2, y.2⟫, ⟪x.1, y.2⟫ - ⟪x.2, y.1⟫⟩
  conj_inner_symm x y := by
    refine Complex.ext ?_ ?_
    · simp [real_inner_comm]
    · simp [real_inner_comm]
  re_inner_nonneg x := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite x h := by
    have h' : ⟪x.1, x.1⟫ + ⟪x.2, x.2⟫ = 0 := congrArg Complex.re h
    rw [add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg] at h'
    exact Prod.ext (inner_self_eq_zero.1 h'.1) (inner_self_eq_zero.1 h'.2)
  add_left x y z := by
    refine Complex.ext ?_ ?_
    · show ⟪x.1 + y.1, z.1⟫ + ⟪x.2 + y.2, z.2⟫ = _
      simp only [inner_add_left, Complex.add_re]
      ring
    · show ⟪x.1 + y.1, z.2⟫ - ⟪x.2 + y.2, z.1⟫ = _
      simp only [inner_add_left, Complex.add_im]
      ring
  smul_left x y r := by
    refine Complex.ext ?_ ?_
    · show ⟪r.re • x.1 - r.im • x.2, y.1⟫ + ⟪r.re • x.2 + r.im • x.1, y.2⟫ = _
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    · show ⟪r.re • x.1 - r.im • x.2, y.2⟫ - ⟪r.re • x.2 + r.im • x.1, y.1⟫ = _
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring

/-- The norm of a complexification. -/
@[reducible]
def complexNormed (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    NormedAddCommGroup (Complexification V) :=
  complexCore.toNormedAddCommGroup

attribute [local instance] complexNormed

/-- The complex inner product of a complexification. -/
@[reducible]
def complexInner (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    InnerProductSpace ℂ (Complexification V) :=
  .ofCore complexCore.toCore

attribute [local instance] complexInner

/-- The complexification of a map with an adjoint. -/
theorem inner_map_left {f : V →ₗ[ℝ] V'} {g : V' →ₗ[ℝ] V} (h : ∀ a b, ⟪f a, b⟫ = ⟪a, g b⟫)
    (x : Complexification V) (y : Complexification V') :
    inner ℂ (Complexification.map f x) y = inner ℂ x (Complexification.map g y) :=
  Complex.ext (congrArg₂ (· + ·) (h _ _) (h _ _)) (congrArg₂ (· - ·) (h _ _) (h _ _))

/-- The kernel of a complexified map has the dimension of the kernel. -/
theorem finrank_ker_map (f : V →ₗ[ℝ] V') :
    finrank ℂ (LinearMap.ker (Complexification.map f)) = finrank ℝ (LinearMap.ker f) := by
  let e : LinearMap.ker (Complexification.map f) ≃ₗ[ℂ] Complexification (LinearMap.ker f) :=
    { toFun := fun x => (⟨x.1.1, congrArg (fun v : Complexification V' => v.1) x.2⟩,
        ⟨x.1.2, congrArg (fun v : Complexification V' => v.2) x.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨(x.1.1, x.2.1), LinearMap.mem_ker.2
        (Prod.ext (LinearMap.mem_ker.1 x.1.2) (LinearMap.mem_ker.1 x.2.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, ← (FurtherNotions.WeightFiltration.TensorComplexification.tensorEquiv
    (LinearMap.ker f)).finrank_eq, finrank_baseChange]

end Complexification

attribute [local instance] complexNormed complexInner

section Grading

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A symmetric involution which anticommutes with an operator. -/
structure IsRealGrading (T σ : End ℝ S) : Prop where
  /-- It is an involution. -/
  apply_apply : ∀ s, σ (σ s) = s
  /-- It is symmetric. -/
  inner_left : ∀ s t, ⟪σ s, t⟫ = ⟪s, σ t⟫
  /-- It anticommutes with the operator. -/
  map_apply : ∀ s, T (σ s) = -σ (T s)

variable {T σ : End ℝ S} (h : IsRealGrading T σ)

/-- The operator from the first eigenspace of the involution to the second. -/
def IsRealGrading.plusOperator : σ.eigenspace 1 →ₗ[ℝ] σ.eigenspace (-1) :=
  T.restrict fun s hs => End.mem_eigenspace_iff.2 <| by
    rw [neg_one_smul, ← neg_eq_iff_eq_neg, ← h.map_apply, End.mem_eigenspace_iff.1 hs, one_smul]

/-- The operator from the second eigenspace of the involution to the first. -/
def IsRealGrading.minusOperator : σ.eigenspace (-1) →ₗ[ℝ] σ.eigenspace 1 :=
  T.restrict fun s hs => End.mem_eigenspace_iff.2 <| by
    rw [one_smul, ← neg_inj, ← h.map_apply, End.mem_eigenspace_iff.1 hs, neg_one_smul, map_neg]

/-- The kernel of the first half of the operator. -/
theorem IsRealGrading.mem_ker_plusOperator {a : σ.eigenspace 1} :
    a ∈ LinearMap.ker h.plusOperator ↔ T a = 0 :=
  LinearMap.mem_ker.trans Subtype.ext_iff

/-- The kernel of the second half of the operator. -/
theorem IsRealGrading.mem_ker_minusOperator {a : σ.eigenspace (-1)} :
    a ∈ LinearMap.ker h.minusOperator ↔ T a = 0 :=
  LinearMap.mem_ker.trans Subtype.ext_iff

/-- Pairs of elements of a subspace as pairs. -/
def pairIncl (U : Submodule ℝ S) : Complexification U →ₗ[ℝ] WithLp 2 (S × S) where
  toFun x := WithLp.toLp 2 (x.1, x.2)
  map_add' _ _ := rfl
  map_smul' r x := by
    have h : r • x = ((r • x.1, r • x.2) : Complexification U) := by
      rw [← Complex.coe_smul]
      exact Prod.ext
        (show (r : ℂ).re • x.1 - (r : ℂ).im • x.2 = r • x.1 by simp)
        (show (r : ℂ).re • x.2 + (r : ℂ).im • x.1 = r • x.2 by simp)
    rw [h]
    rfl

include h in
/-- **The complexified halves make up the operator on two copies.** -/
theorem isGradedOperator_pairEnd (hT : T.IsSymmetric) :
    HeatTrace.IsGradedOperator (Complexification.map h.plusOperator)
      (Complexification.map h.minusOperator) (pairEnd T) (pairIncl (σ.eigenspace 1))
      (pairIncl (σ.eigenspace (-1))) where
  adjoint := inner_map_left fun a b => hT a b
  inner_plus _ _ := rfl
  inner_minus _ _ := rfl
  inner_eq_zero a b := by
    have h0 : ∀ (u : σ.eigenspace 1) (v : σ.eigenspace (-1)),
        ⟪(u : S), (v : S)⟫ = 0 := fun u v => by
      have e := h.inner_left u v
      rw [End.mem_eigenspace_iff.1 u.2, End.mem_eigenspace_iff.1 v.2, one_smul, neg_one_smul,
        inner_neg_right] at e
      linarith
    exact (congrArg₂ (· + ·) (h0 a.1 b.1) (h0 a.2 b.2)).trans (add_zero 0)
  exists_eq_add s := by
    have hp : ∀ v, (2⁻¹ : ℝ) • (v + σ v) ∈ σ.eigenspace 1 := fun v => End.mem_eigenspace_iff.2 <| by
      rw [map_smul, map_add, h.apply_apply, add_comm, one_smul]
    have hm : ∀ v, (2⁻¹ : ℝ) • (v - σ v) ∈ σ.eigenspace (-1) := fun v =>
      End.mem_eigenspace_iff.2 <| by
        rw [map_smul, map_sub, h.apply_apply, neg_one_smul, ← smul_neg, neg_sub]
    have he : ∀ v : S, v = (2⁻¹ : ℝ) • (v + σ v) + (2⁻¹ : ℝ) • (v - σ v) := fun v => by module
    exact ⟨(⟨_, hp s.fst⟩, ⟨_, hp s.snd⟩), (⟨_, hm s.fst⟩, ⟨_, hm s.snd⟩),
      congrArg (WithLp.toLp 2) (Prod.ext (he s.fst) (he s.snd))⟩
  map_plus _ := rfl
  map_minus _ := rfl

end Grading

section Index

/-- The volume element anticommutes with the generators. -/
theorem volume_mul {A : Type*} [Ring A] [Algebra ℝ A] {γ : Fin 4 → A} (h : IsCliffordFamily γ)
    (a : Fin 4) : volume γ * γ a = -(γ a * volume γ) := by
  have e := h.mul_word a [0, 1, 2, 3]
  rw [show word γ [0, 1, 2, 3] = volume γ by simp [volume, word],
    show ([0, 1, 2, 3] : List (Fin 4)).countP (fun d => d != a) = 3 by fin_cases a <;> rfl] at e
  rw [e]
  simp [pow_succ]

variable {J E S : Type*} {W : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {T σ : End ℝ S} {read : J → S →ₗ[ℝ] E → W}
  {F : J → DiracFrame (Fin 4) E W} {γ : Fin 4 → W →L[ℝ] W} {m χ : J → E → ℝ} {K : J → Set E}
  {μ : Measure E} [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]

/-- **The local index formula for a real operator.**  The difference of the dimensions of the two
halves of the kernel is twice the weighted integral of the index density. -/
theorem finrank_sub_eq_sum_integral (h : IsReadingAtlas T read F γ m χ K μ)
    (hdim : finrank ℝ E = 4) (hcl : IsClifford γ) (hskew : ∀ a u v, ⟪γ a u, v⟫ = -⟪u, γ a v⟫)
    (hT : SpectralFlow.RegularOperator T) (hσ : IsRealGrading T σ)
    (hread : ∀ j s, ∀ y ∈ (F j).domain, read j (σ s) y = -volume γ (read j s y)) :
    (finrank ℝ (LinearMap.ker hσ.plusOperator) : ℝ) - finrank ℝ (LinearMap.ker hσ.minusOperator) =
      2 * ∑ j, ∫ y in K j, χ j y * m j y * frameDensity (-volume γ) γ (F j) y ∂μ := by
  set γ' : Fin 4 → WithLp 2 (W × W) →L[ℝ] WithLp 2 (W × W) := fun a => double (γ a)
  have hcl' : IsClifford γ' := fun a b => by
    rw [← map_mul, ← map_mul, ← map_add, hcl a b, map_smul, map_one]
  have hv : double (-volume γ) = -volume γ' := by simp only [γ', volume, map_neg, map_mul]
  have hr : ∀ j s, ∀ y ∈ (F j).domain, ∀ e : ℝ, s ∈ σ.eigenspace e →
      -volume γ (read j s y) = e • read j s y := fun j s y hy e hs => by
    rw [← hread j s y hy, End.mem_eigenspace_iff.1 hs, map_smul]
    rfl
  obtain ⟨-, -, hind⟩ := (isReadingAtlas_pair h).finrank_ker_sub_eq_sum_integral hdim hcl'
    (fun a u v => by
      rw [double_apply, double_apply]
      show ⟪γ a u.fst, v.fst⟫ + ⟪γ a u.snd, v.snd⟫ = -(⟪u.fst, γ a v.fst⟫ + ⟪u.snd, γ a v.snd⟫)
      rw [hskew, hskew, neg_add])
    (isGradedOperator_pairEnd hσ hT.isSymmetric) (regularOperator_pairEnd hT)
    (ε := double (-volume γ))
    (fun a => by rw [hv, neg_mul, mul_neg, volume_mul hcl'.isCliffordFamily])
    (fun X hX => by
      rw [hv]
      exact (((hX 0).mul_right ((hX 1).mul_right ((hX 2).mul_right (hX 3)))).symm).neg_left)
    (fun j a y hy => by
      rw [double_apply]
      exact congrArg (WithLp.toLp 2) (Prod.ext ((hr j _ y hy 1 a.1.2).trans (one_smul ℝ _))
        ((hr j _ y hy 1 a.2.2).trans (one_smul ℝ _))))
    (fun j b y hy => by
      rw [double_apply]
      exact congrArg (WithLp.toLp 2) (Prod.ext ((hr j _ y hy (-1) b.1.2).trans (neg_one_smul ℝ _))
        ((hr j _ y hy (-1) b.2.2).trans (neg_one_smul ℝ _))))
  rw [finrank_ker_map, finrank_ker_map] at hind
  rw [hind, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (h.isCompact j).measurableSet fun y hy => ?_
  simp only [frameDensity_doubleFrame (h.chart j).isDiracFrame (h.subset j hy)]
  ring

end Index

end Supplements.RealIndex
