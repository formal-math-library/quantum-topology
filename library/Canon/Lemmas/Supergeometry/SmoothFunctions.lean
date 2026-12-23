import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Smooth functions on an open set

The smooth functions on an open set `V` of `ℝ^p` are an algebra with partial derivatives, in which
Hadamard's lemma holds at every point of `V`.

## Main definitions

* `Supermanifold.smoothFunctions V`: the algebra.
* `Supermanifold.partialDeriv i`: the partial derivatives.

## Main results

* `Supermanifold.exists_eq_add_sum`: Hadamard's lemma.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supermanifold

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

variable (V) in
/-- The smooth functions on an open set of `ℝ^p`. -/
def smoothFunctions : Subalgebra ℝ (V → ℝ) where
  carrier := {f | ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' _ := contMDiff_const

open Classical in
/-- The extension of a function on an open set by zero. -/
def extendByZero (f : V → ℝ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if h : x ∈ V then f ⟨x, h⟩ else 0

theorem extendByZero_apply (f : V → ℝ) (x : V) : extendByZero f x = f x :=
  dif_pos x.2

theorem extendByZero_add (f g : V → ℝ) :
    extendByZero (f + g) = extendByZero f + extendByZero g := by
  funext x
  by_cases h : x ∈ V <;> simp [extendByZero, h]

theorem extendByZero_mul (f g : V → ℝ) :
    extendByZero (f * g) = extendByZero f * extendByZero g := by
  funext x
  by_cases h : x ∈ V <;> simp [extendByZero, h]

theorem extendByZero_smul (c : ℝ) (f : V → ℝ) : extendByZero (c • f) = c • extendByZero f := by
  funext x
  by_cases h : x ∈ V <;> simp [extendByZero, h]

theorem mem_smoothFunctions {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x ∈ V, ContDiffAt ℝ ∞ F x) : (fun x : V => F x) ∈ smoothFunctions V := fun x =>
  contMDiffAt_subtype_iff.2 (hF x x.2).contMDiffAt

theorem extendByZero_eventuallyEq (F : EuclideanSpace ℝ (Fin p) → ℝ) (x : V) :
    extendByZero (fun y : V => F y) =ᶠ[𝓝 x.1] F := by
  filter_upwards [V.2.mem_nhds x.2] with y hy
  exact extendByZero_apply (fun y : V => F y) ⟨y, hy⟩

theorem contDiffAt_extendByZero (f : smoothFunctions V) (x : V) :
    ContDiffAt ℝ ∞ (extendByZero f.1) x := by
  have h := f.2 x
  rw [show f.1 = fun y : V => extendByZero f.1 y from
    funext fun y => (extendByZero_apply _ y).symm] at h
  exact (contMDiffAt_subtype_iff.1 h).contDiffAt

theorem differentiableAt_extendByZero (f : smoothFunctions V) (x : V) :
    DifferentiableAt ℝ (extendByZero f.1) x :=
  (contDiffAt_extendByZero f x).differentiableAt (by simp)

/-- The coordinates. -/
def coordinate (i : Fin p) : smoothFunctions V :=
  ⟨fun x => x.1 i, mem_smoothFunctions (F := fun x => x i) fun _ _ =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff.contDiffAt⟩

/-- The partial derivatives. -/
def partialDeriv (i : Fin p) : smoothFunctions V →ₗ[ℝ] smoothFunctions V where
  toFun f := ⟨fun x => fderiv ℝ (extendByZero f.1) x (EuclideanSpace.single i 1),
    mem_smoothFunctions (F := fun x => fderiv ℝ (extendByZero f.1) x (EuclideanSpace.single i 1))
      fun x hx => ((contDiffAt_extendByZero f ⟨x, hx⟩).fderiv_right (by simp)).clm_apply
        contDiffAt_const⟩
  map_add' f g := Subtype.ext (funext fun x => by
    change fderiv ℝ (extendByZero (f.1 + g.1)) x _ = _
    rw [extendByZero_add, fderiv_add (differentiableAt_extendByZero f x)
      (differentiableAt_extendByZero g x)]
    rfl)
  map_smul' c f := Subtype.ext (funext fun x => by
    change fderiv ℝ (extendByZero (c • f.1)) x _ = _
    rw [extendByZero_smul, fderiv_const_smul (differentiableAt_extendByZero f x)]
    rfl)

theorem partialDeriv_mul (i : Fin p) (f g : smoothFunctions V) :
    partialDeriv i (f * g) = partialDeriv i f * g + f * partialDeriv i g :=
  Subtype.ext (funext fun x => by
    change fderiv ℝ (extendByZero (f.1 * g.1)) x _ = _
    rw [extendByZero_mul, fderiv_mul (differentiableAt_extendByZero f x)
      (differentiableAt_extendByZero g x), extendByZero_apply, extendByZero_apply]
    exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _)))

theorem partialDeriv_one (i : Fin p) : partialDeriv i (1 : smoothFunctions V) = 0 := by
  have := partialDeriv_mul i (1 : smoothFunctions V) 1
  rwa [mul_one, mul_one, one_mul, left_eq_add] at this

theorem partialDeriv_coordinate (i j : Fin p) :
    partialDeriv i (coordinate j : smoothFunctions V) = if i = j then 1 else 0 :=
  Subtype.ext (funext fun x => by
    change fderiv ℝ (extendByZero fun y : V => y.1 j) x _ = _
    rw [(extendByZero_eventuallyEq (fun y => y j) x).fderiv_eq, show
      (fun y : EuclideanSpace ℝ (Fin p) => y j) =
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm])

theorem sum_sub_mul_self (c x : EuclideanSpace ℝ (Fin p)) :
    ∑ i, (x i - c i) * (x i - c i) = ‖x - c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, pow_two]

/-- Hadamard's lemma for the functions on an open set. -/
theorem exists_eq_add_sum (f : smoothFunctions V) (c : V) :
    ∃ g : Fin p → smoothFunctions V, f = algebraMap ℝ _ (f.1 c) +
      ∑ i, (coordinate i - algebraMap ℝ _ (c.1 i)) * g i := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.2.mem_nhds c.2)
  let χ : ContDiffBump c.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let F : EuclideanSpace ℝ (Fin p) → ℝ := fun x => χ x * extendByZero f.1 x
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · exact χ.contDiff.contDiffAt.mul (contDiffAt_extendByZero f ⟨x, hx⟩)
    · have hx' : x ∉ tsupport χ := fun h => hx (hball (χ.tsupport_eq ▸ h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      exact (congrArg (· * extendByZero f.1 y) hy).trans (zero_mul _)
  have hF' : ContDiff ℝ ∞ fun t => F (t + c.1) := hF.comp (contDiff_id.add contDiff_const)
  let G : Fin p → EuclideanSpace ℝ (Fin p) → ℝ := fun i x =>
    Hadamard.meanFDeriv (fun t => F (t + c.1)) (x - c.1) (EuclideanSpace.single i 1)
  have hG : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    ((Hadamard.contDiff_meanFDeriv hF').comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const
  let h : EuclideanSpace ℝ (Fin p) → ℝ := fun x =>
    (‖x - c.1‖ ^ 2)⁻¹ * (1 - χ x) * extendByZero f.1 x
  have hh : ∀ x ∈ V, ContDiffAt ℝ ∞ h x := fun x hx => by
    by_cases hxc : x = c.1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      rw [hxc]
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [h, hy, Pi.one_apply, sub_self, mul_zero, zero_mul]
    · have hn : ContDiffAt ℝ ∞ (fun y => ‖y - c.1‖ ^ 2) x :=
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      exact ((hn.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc)))).mul
        (contDiffAt_const.sub χ.contDiff.contDiffAt)).mul (contDiffAt_extendByZero f ⟨x, hx⟩)
  have hi : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) => x i - c.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff.sub contDiff_const
  have hFc : F c = f.1 c := by
    simp only [F, extendByZero_apply, χ.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_mul]
  have hsum : ∀ x, ∑ i, (x i - c.1 i) * G i x = F x - F c := fun x => by
    have hb : x - c.1 = ∑ i, (x i - c.1 i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have := Hadamard.meanFDeriv_apply hF' (x - c.1)
    rw [sub_add_cancel, zero_add] at this
    rw [← this]
    conv_rhs => rw [hb]
    rw [map_sum, ← hb]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  refine ⟨fun i => ⟨fun x => G i x + (x.1 i - c.1 i) * h x,
    mem_smoothFunctions (F := fun x => G i x + (x i - c.1 i) * h x)
      fun x hx => (hG i).contDiffAt.add ((hi i).contDiffAt.mul (hh x hx))⟩,
    Subtype.ext (funext fun x => ?_)⟩
  have hx : f.1 x = f.1 c + ∑ i, (x.1 i - c.1 i) * (G i x + (x.1 i - c.1 i) * h x) := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsum,
      sum_sub_mul_self, hFc]
    have : ‖x.1 - c.1‖ ^ 2 * h x = f.1 x - F x := by
      simp only [h, F, extendByZero_apply]
      by_cases hxc : x.1 = c.1
      · rw [hxc, χ.eventuallyEq_one.eq_of_nhds, Pi.one_apply]
        simp
      · rw [← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.2
          (sub_ne_zero.2 hxc))), sub_mul, one_mul]
    rw [this]
    ring
  refine hx.trans ?_
  simp [coordinate]

end Supermanifold

end
