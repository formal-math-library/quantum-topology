import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Topology.LocallyFinite

/-!
# The staircase between Čech cocycles and closed forms

For open sets with a locally finite partition of unity on their union, a cocycle of forms of
degree `q` on the `(m + 2)`-fold intersections is the alternating sum of the forms on the
`(m + 1)`-fold intersections got by averaging over one index; their exterior derivatives are a
cocycle of degree `q + 1`. Repeated, this turns a constant cocycle into a closed form.

## Main results

* `Canon.EquivariantForm.homotopy`, `Canon.EquivariantForm.step`
* `Canon.EquivariantForm.IsAdapted.sum_homotopy_eq`
* `Canon.EquivariantForm.IsAdapted.isCocycle_step`
-/

noncomputable section

open Set Topology ContinuousAlternatingMap Filter
open scoped ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon.EquivariantForm

variable {X : Type*} {q m : ℕ}

/-- The average of a family of forms by the functions `χ`. -/
def glue (χ : X → Space → ℝ) (F : X → Form q) : Form q := fun v => ∑ᶠ x, χ x v • F x v

/-- The average over the first index. -/
def homotopy (χ : X → Space → ℝ) (F : (Fin (m + 1) → X) → Form q) (s : Fin m → X) : Form q :=
  glue χ fun x => F (Fin.cons x s)

/-- The exterior derivative of the average over the first index. -/
def step (χ : X → Space → ℝ) (F : (Fin (m + 1) → X) → Form q) (s : Fin m → X) : Form (q + 1) :=
  extDeriv (homotopy χ F s)

/-- Constants as forms of degree zero. -/
def constForm (c : (Fin m → X) → Sl2) (s : Fin m → X) : Form 0 :=
  fun _ => constOfIsEmpty ℝ Space (Fin 0) (c s)

/-- The alternating sum over the omitted index vanishes on the intersections. -/
def IsCocycle (U : X → Set Space) (F : (Fin (m + 1) → X) → Form q) : Prop :=
  ∀ s : Fin (m + 2) → X, ∀ v, (∀ j, v ∈ U (s j)) →
    ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) • F (s ∘ j.succAbove) v = 0

/-- The functions `χ` are smooth, locally finite on the half-space and sum to one on the open set
`W`, in which the support of `χ x` lies in the open set `U x`. -/
structure IsAdapted (χ : X → Space → ℝ) (U : X → Set Space) (W : Set Space) : Prop where
  contDiff : ∀ x, ContDiff ℝ ∞ (χ x)
  exists_finite : ∀ v ∈ upperHalf, ∃ N ∈ 𝓝 v, {x | (tsupport (χ x) ∩ N).Nonempty}.Finite
  isOpen : IsOpen W
  subset_upperHalf : W ⊆ upperHalf
  isOpen_apply : ∀ x, IsOpen (U x)
  apply_subset : ∀ x, U x ⊆ W
  mem_of_mem_tsupport : ∀ x, ∀ v ∈ W, v ∈ tsupport (χ x) → v ∈ U x
  finsum_eq_one : ∀ v ∈ W, ∑ᶠ x, χ x v = 1

variable {χ : X → Space → ℝ} {U : X → Set Space} {W : Set Space}

/-- Exterior derivatives commute with a fixed linear map of the values. -/
theorem extDeriv_compContinuousAlternatingMap (L : Sl2 →L[ℝ] Sl2) {α : Form q} {v : Space}
    (h : DifferentiableAt ℝ α v) :
    extDeriv (fun w => L.compContinuousAlternatingMap (α w)) v =
      L.compContinuousAlternatingMap (extDeriv α v) := by
  have h' : DifferentiableAt ℝ (fun w => L.compContinuousAlternatingMap (α w)) v :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Space Sl2 Sl2 (Fin q)
      L).differentiableAt.comp v h
  ext1 u
  rw [extDeriv_apply h', ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    extDeriv_apply h, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  exact (congrArg (· (u i)) (L.hasFDerivAt.comp v
    (h.hasFDerivAt.continuousAlternatingMap_apply_const (i.removeNth u))).fderiv).trans
      (congrArg L (congrArg (· (u i)) (h.hasFDerivAt.continuousAlternatingMap_apply_const
        (i.removeNth u)).fderiv.symm))

/-- The exterior derivative of a finite combination. -/
theorem extDeriv_finsetSum {κ : Type*} (t : Finset κ) (a : κ → ℝ) {F : κ → Form q} {v : Space}
    (h : ∀ j ∈ t, DifferentiableAt ℝ (F j) v) :
    extDeriv (fun w => ∑ j ∈ t, a j • F j w) v = ∑ j ∈ t, a j • extDeriv (F j) v := by
  simp only [extDeriv]
  rw [fderiv_fun_sum fun j hj => (h j hj).fun_const_smul (a j), ← alternatizeUncurryFinCLM_apply,
    _root_.map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [fderiv_fun_const_smul (h j hj), map_smul, alternatizeUncurryFinCLM_apply]

/-- The exterior derivative of a smooth form is smooth. -/
theorem contDiffOn_extDeriv {V : Set Space} (hV : IsOpen V) {α : Form q}
    (h : ContDiffOn ℝ ∞ α V) : ContDiffOn ℝ ∞ (extDeriv α) V := by
  have := (alternatizeUncurryFinCLM ℝ Space Sl2 (n := q)).contDiff.comp_contDiffOn
    (h.fderiv_of_isOpen hV (m := ∞) (by simp))
  exact this.congr fun v _ => (alternatizeUncurryFinCLM_apply _).symm

/-- A form of degree zero with constant value is smooth. -/
theorem contDiffOn_constForm (c : (Fin m → X) → Sl2) (s : Fin m → X) (V : Set Space) :
    ContDiffOn ℝ ∞ (constForm c s) V := contDiffOn_const

/-- A form of degree zero with constant value is closed. -/
theorem extDeriv_constForm (c : (Fin m → X) → Sl2) (s : Fin m → X) (v : Space) :
    extDeriv (constForm c s) v = 0 := by
  rw [extDeriv, show constForm c s = fun _ => constOfIsEmpty ℝ Space (Fin 0) (c s) from rfl,
    fderiv_fun_const, Pi.zero_apply, ← alternatizeUncurryFinCLM_apply,
    _root_.map_zero]

namespace IsAdapted

variable (hA : IsAdapted χ U W)

include hA

/-- Near a point of the half-space an average is a finite sum. -/
theorem exists_eventually_glue_eq {v : Space} (hv : v ∈ upperHalf) :
    ∃ t : Finset X, ∀ F : X → Form q, glue χ F =ᶠ[𝓝 v] fun w => ∑ x ∈ t, χ x w • F x w := by
  obtain ⟨N, hN, hfin⟩ := hA.exists_finite v hv
  refine ⟨hfin.toFinset, fun F => Filter.mem_of_superset hN fun w hw => ?_⟩
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [hfin.coe_toFinset]
  exact ⟨w, subset_tsupport _ fun h0 => hx (by simp only [h0]; exact zero_smul ℝ _), hw⟩

/-- The average of smooth forms is smooth. -/
theorem contDiffOn_glue {F : X → Form q} (hF : ∀ x, ContDiffOn ℝ ∞ (F x) upperHalf) :
    ContDiffOn ℝ ∞ (glue χ F) upperHalf := by
  intro v hv
  obtain ⟨t, ht⟩ := hA.exists_eventually_glue_eq (q := q) hv
  refine (ContDiffWithinAt.sum (s := t) fun x _ =>
    ((hA.contDiff x).contDiffWithinAt.smul (hF x v hv))).congr_of_eventuallyEq
      ((ht F).filter_mono nhdsWithin_le_nhds) (ht F).self_of_nhds

/-- The average over the first index of smooth forms is smooth. -/
theorem contDiffOn_homotopy {F : (Fin (m + 1) → X) → Form q}
    (hF : ∀ s, ContDiffOn ℝ ∞ (F s) upperHalf) (s : Fin m → X) :
    ContDiffOn ℝ ∞ (homotopy χ F s) upperHalf :=
  hA.contDiffOn_glue fun _ => hF _

/-- A step keeps smoothness. -/
theorem contDiffOn_step {F : (Fin (m + 1) → X) → Form q}
    (hF : ∀ s, ContDiffOn ℝ ∞ (F s) upperHalf) (s : Fin m → X) :
    ContDiffOn ℝ ∞ (step χ F s) upperHalf :=
  contDiffOn_extDeriv isOpen_upperHalf (hA.contDiffOn_homotopy hF s)

/-- An average of forms that agree with `ω` at a point of `W` where they count is `ω` there. -/
theorem glue_eq {F : X → Form q} {v : Space} (hv : v ∈ W) {a : Space [⋀^Fin q]→L[ℝ] Sl2}
    (h : ∀ x, v ∈ U x → F x v = a) : glue χ F v = a := by
  have hs : (Function.support fun x => χ x v).Finite := by
    obtain ⟨N, hN, hfin⟩ := hA.exists_finite v (hA.subset_upperHalf hv)
    exact hfin.subset fun x hx => ⟨v, subset_tsupport _ hx, mem_of_mem_nhds hN⟩
  have h1 : ∀ x, χ x v • F x v = χ x v • a := fun x => by
    by_cases hx : χ x v = 0
    · rw [hx, zero_smul ℝ, zero_smul ℝ]
    · rw [h x (hA.mem_of_mem_tsupport x v hv (subset_tsupport _ hx))]
  rw [glue, finsum_congr h1, ← finsum_smul, hA.finsum_eq_one v hv, one_smul]

/-- **The homotopy**: on an intersection the alternating sum of the averages is the cocycle. -/
theorem sum_homotopy_eq {F : (Fin (m + 1) → X) → Form q} (hF : IsCocycle U F)
    {s : Fin (m + 1) → X} {v : Space} (hv : ∀ j, v ∈ U (s j)) :
    ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) • homotopy χ F (s ∘ j.succAbove) v = F s v := by
  have hW : v ∈ W := hA.apply_subset _ (hv 0)
  obtain ⟨t, ht⟩ := hA.exists_eventually_glue_eq (q := q) (hA.subset_upperHalf hW)
  calc ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) • homotopy χ F (s ∘ j.succAbove) v
      = ∑ x ∈ t, χ x v • ∑ j : Fin (m + 1),
          (-1 : ℝ) ^ (j : ℕ) • F (Fin.cons x (s ∘ j.succAbove)) v := by
        simp only [homotopy, (ht _).self_of_nhds, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = ∑ x ∈ t, χ x v • F s v := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : χ x v = 0
        · rw [hx, zero_smul ℝ, zero_smul ℝ]
        congr 1
        have hc := hF (Fin.cons x s) v (Fin.cases
          (hA.mem_of_mem_tsupport x v hW (subset_tsupport _ hx)) hv)
        rw [Fin.sum_univ_succ] at hc
        have h0 : (Fin.cons x s : Fin (m + 2) → X) ∘ (0 : Fin (m + 2)).succAbove = s := by
          ext i
          simp
        have hj : ∀ j : Fin (m + 1), (Fin.cons x s : Fin (m + 2) → X) ∘ j.succ.succAbove =
            Fin.cons x (s ∘ j.succAbove) := fun j => funext fun i => by
          induction i using Fin.cases <;> simp
        simp only [h0, hj, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg,
          mul_one, neg_smul, Finset.sum_neg_distrib, add_neg_eq_zero] at hc
        exact hc.symm
    _ = F s v := by
        rw [← Finset.sum_smul]
        have := (ht fun _ => fun _ => F s v).self_of_nhds
        have h1 : glue χ (fun _ => fun _ => F s v) v = F s v := hA.glue_eq hW fun _ _ => rfl
        rw [h1] at this
        rw [Finset.sum_smul]
        exact this.symm

/-- A step turns a cocycle of closed forms into a cocycle. -/
theorem isCocycle_step {F : (Fin (m + 2) → X) → Form q} (hF : IsCocycle U F)
    (hs : ∀ s, ContDiffOn ℝ ∞ (F s) upperHalf)
    (hd : ∀ s v, (∀ j, v ∈ U (s j)) → extDeriv (F s) v = 0) :
    IsCocycle U (step χ F) := by
  intro s v hv
  have hW := hA.subset_upperHalf (hA.apply_subset _ (hv 0))
  simp only [step]
  rw [← extDeriv_finsetSum Finset.univ _ fun j _ =>
    ((hA.contDiffOn_homotopy hs (s ∘ j.succAbove)).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hW), Filter.EventuallyEq.extDeriv_eq
    ((Filter.eventually_all.2 fun j => (hA.isOpen_apply (s j)).mem_nhds (hv j)).mono
      fun w hw => hA.sum_homotopy_eq hF hw)]
  exact hd s v hv

/-- The forms of a step are closed. -/
theorem extDeriv_step {F : (Fin (m + 1) → X) → Form q}
    (hF : ∀ s, ContDiffOn ℝ ∞ (F s) upperHalf) (s : Fin m → X) {v : Space} (hv : v ∈ upperHalf) :
    extDeriv (step χ F s) v = 0 :=
  extDeriv_extDeriv_apply ((hA.contDiffOn_homotopy hF s).contDiffAt
    (isOpen_upperHalf.mem_nhds hv)) (by simp; exact WithTop.coe_le_coe.2 le_top)

end IsAdapted

end Canon.EquivariantForm

end
