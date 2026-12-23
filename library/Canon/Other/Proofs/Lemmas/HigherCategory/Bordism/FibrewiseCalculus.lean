import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Calculus of maps smooth along fibres

Maps smooth along the fibres of `E × P → P`, with derivatives continuous in point and parameter,
are closed under pairing and composition. The proofs go by induction on the order of
differentiability, using the derivative along the fibres.
-/

open scoped ContDiff Topology
open Set Filter

namespace Canon.Bordism

universe u

variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Type*} [TopologicalSpace P]

/-- The derivative along the fibre of a map on a trivial bundle. -/
noncomputable def fibreDeriv (f : E × P → F) (q : E × P) : E →L[ℝ] F :=
  fderiv ℝ (fun e ↦ f (e, q.2)) q.1

/-- The finite-order form of being smooth along fibres. -/
def IsContDiffAlongFibres (k : ℕ) (f : E × P → F) (U : Set (E × P)) : Prop :=
  (∀ q ∈ U, ContDiffAt ℝ k (fun e ↦ f (e, q.2)) q.1) ∧
    ∀ i ≤ k, ContinuousOn (fun q : E × P ↦ iteratedFDeriv ℝ i (fun e ↦ f (e, q.2)) q.1) U

variable {k : ℕ} {f f' : E × P → F} {U V : Set (E × P)}

/-- Smoothness along fibres is differentiability to all finite orders along fibres. -/
theorem isSmoothAlongFibres_iff_forall :
    IsSmoothAlongFibres f U ↔ ∀ k : ℕ, IsContDiffAlongFibres k f U :=
  ⟨fun h k ↦ ⟨fun q hq ↦ (h.1 q hq).of_le (mod_cast le_top), fun i _ ↦ h.2 i⟩,
    fun h ↦ ⟨fun q hq ↦ contDiffAt_infty.2 fun k ↦ (h k).1 q hq, fun i ↦ (h i).2 i le_rfl⟩⟩

theorem IsSmoothAlongFibres.contDiffAlongFibres (h : IsSmoothAlongFibres f U) (k : ℕ) :
    IsContDiffAlongFibres k f U :=
  isSmoothAlongFibres_iff_forall.1 h k

omit [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Maps equal on an open subset of a trivial bundle agree near each of its points in each slice. -/
theorem eventuallyEq_slice_of_eqOn (hU : IsOpen U) (hfg : EqOn f f' U) {q : E × P} (hq : q ∈ U) :
    (fun e ↦ f (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ f' (e, q.2) :=
  eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun _ he ↦ hfg he

namespace IsContDiffAlongFibres

/-- Maps differentiable along fibres to finite order are continuous. -/
theorem continuousOn (h : IsContDiffAlongFibres k f U) : ContinuousOn f U := by
  have h0 := (continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn (h.2 0 k.zero_le)
  exact h0.congr fun q _ ↦ by simp

/-- Order zero is continuity. -/
theorem zero_iff (hU : IsOpen U) : IsContDiffAlongFibres 0 f U ↔ ContinuousOn f U := by
  refine ⟨continuousOn, fun h ↦ ⟨fun q hq ↦ contDiffAt_zero.2 ?_, fun i hi ↦ ?_⟩⟩
  · exact ⟨_, (hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq,
      h.comp (Continuous.prodMk_left q.2).continuousOn fun _ he ↦ he⟩
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn h

/-- Equality on an open set preserves finite-order smoothness along fibres. -/
theorem congr (h : IsContDiffAlongFibres k f U) (hU : IsOpen U) (hfg : EqOn f' f U) :
    IsContDiffAlongFibres k f' U :=
  ⟨fun q hq ↦ (h.1 q hq).congr_of_eventuallyEq (eventuallyEq_slice_of_eqOn hU hfg hq),
    fun i hi ↦ (h.2 i hi).congr fun q hq ↦
      ((eventuallyEq_slice_of_eqOn hU hfg hq).iteratedFDeriv ℝ i).eq_of_nhds⟩

/-- Restriction to a subset. -/
theorem mono (h : IsContDiffAlongFibres k f U) (hV : V ⊆ U) : IsContDiffAlongFibres k f V :=
  ⟨fun q hq ↦ h.1 q (hV hq), fun i hi ↦ (h.2 i hi).mono hV⟩

/-- A lower order of differentiability. -/
theorem of_le (h : IsContDiffAlongFibres k f U) {j : ℕ} (hj : j ≤ k) :
    IsContDiffAlongFibres j f U :=
  ⟨fun q hq ↦ (h.1 q hq).of_le (mod_cast hj), fun i hi ↦ h.2 i (hi.trans hj)⟩

/-- A map is `k + 1` times differentiable along fibres iff it is continuous and differentiable
along fibres with derivative `k` times so. -/
theorem succ_iff (hU : IsOpen U) :
    IsContDiffAlongFibres (k + 1) f U ↔ ContinuousOn f U ∧
      (∀ q ∈ U, DifferentiableAt ℝ (fun e ↦ f (e, q.2)) q.1) ∧
        IsContDiffAlongFibres k (fibreDeriv f) U := by
  have ho : ∀ s : P, IsOpen {e : E | (e, s) ∈ U} :=
    fun s ↦ hU.preimage (Continuous.prodMk_left s)
  constructor
  · intro h
    refine ⟨h.continuousOn, fun q hq ↦ (h.1 q hq).differentiableAt (by simp),
      fun q hq ↦ ?_, fun i hi ↦ ?_⟩
    · exact (h.1 q hq).fderiv_right (by norm_cast)
    · refine ((continuousMultilinearCurryRightEquiv' ℝ i E F).continuous.comp_continuousOn
        (h.2 (i + 1) (by omega))).congr fun q _ ↦ ?_
      simp only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right,
        LinearIsometryEquiv.apply_symm_apply]
      rfl
  · rintro ⟨hc, hd, hf'⟩
    refine ⟨fun q hq ↦ ?_, fun i hi ↦ ?_⟩
    · have hon : ContDiffOn ℝ (k + 1) (fun e ↦ f (e, q.2)) {e | (e, q.2) ∈ U} :=
        (contDiffOn_succ_iff_fderiv_of_isOpen (ho q.2)).2
          ⟨fun e he ↦ (hd (e, q.2) he).differentiableWithinAt, by simp,
            fun e he ↦ (hf'.1 (e, q.2) he).contDiffWithinAt⟩
      exact hon.contDiffAt ((ho q.2).mem_nhds hq)
    · cases i with
      | zero => exact ((zero_iff hU).2 hc).2 0 le_rfl
      | succ i =>
        refine ((continuousMultilinearCurryRightEquiv' ℝ i E F).symm.continuous.comp_continuousOn
          (hf'.2 i (by omega))).congr fun q _ ↦ ?_
        simp only [iteratedFDeriv_succ_eq_comp_right]
        rfl

/-- The derivative along fibres loses one order. -/
theorem fibreDeriv (h : IsContDiffAlongFibres (k + 1) f U) (hU : IsOpen U) :
    IsContDiffAlongFibres k (fibreDeriv f) U :=
  ((succ_iff hU).1 h).2.2

/-- The derivative along fibres is the derivative of the slices. -/
theorem hasFDerivAt (h : IsContDiffAlongFibres (k + 1) f U) {q : E × P} (hq : q ∈ U) :
    HasFDerivAt (fun e ↦ f (e, q.2)) (Bordism.fibreDeriv f q) q.1 :=
  ((h.1 q hq).differentiableAt (by simp)).hasFDerivAt

/-- Maps into two spaces pair up. -/
theorem prodMk {g : E × P → G} (hf : IsContDiffAlongFibres k f U)
    (hg : IsContDiffAlongFibres k g U) : IsContDiffAlongFibres k (fun q ↦ (f q, g q)) U := by
  refine ⟨fun q hq ↦ (hf.1 q hq).prodMk (hg.1 q hq), fun i hi ↦ ?_⟩
  refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i ↦ E) F G).continuous.comp_continuousOn
    ((hf.2 i hi).prodMk (hg.2 i hi))).congr fun q hq ↦ ?_
  exact iteratedFDeriv_prodMk (hf.1 q hq) (hg.1 q hq) (mod_cast hi)

/-- A map of the point alone. -/
theorem of_contDiffOn {g : E → F} {W : Set E} (hW : IsOpen W) (hg : ContDiffOn ℝ k g W) :
    IsContDiffAlongFibres k (fun q : E × P ↦ g q.1) (W ×ˢ univ) := by
  refine ⟨fun q hq ↦ hg.contDiffAt (hW.mem_nhds hq.1), fun i hi ↦ ?_⟩
  refine ((hg.continuousOn_iteratedFDerivWithin (mod_cast hi) hW.uniqueDiffOn).congr
    fun e he ↦ (iteratedFDerivWithin_of_isOpen i hW he).symm).comp continuous_fst.continuousOn
      fun q hq ↦ hq.1

/-- Composition over the parameter space: the chain rule by induction on the order. -/
theorem comp : ∀ {k : ℕ} {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (E × P)} {W : Set (F × P)}
    {g : E × P → F} {h : F × P → G}, IsOpen U → IsOpen W → IsContDiffAlongFibres k h W →
    IsContDiffAlongFibres k g U → MapsTo (fun q ↦ (g q, q.2)) U W →
    IsContDiffAlongFibres k (fun q ↦ h (g q, q.2)) U := by
  intro k
  induction k with
  | zero =>
    intro F G _ _ _ _ U W g h hU hW hh hg hmap
    exact (zero_iff hU).2 (hh.continuousOn.comp
      (hg.continuousOn.prodMk continuous_snd.continuousOn) hmap)
  | succ k ih =>
    intro F G _ _ _ _ U W g h hU hW hh hg hmap
    have hd : ∀ q ∈ U, HasFDerivAt (fun e ↦ h (g (e, q.2), q.2))
        ((Bordism.fibreDeriv h (g q, q.2)).comp (Bordism.fibreDeriv g q)) q.1 := fun q hq ↦
      HasFDerivAt.comp (g := fun x ↦ h (x, q.2)) q.1 (hh.hasFDerivAt (hmap hq))
        (hg.hasFDerivAt hq)
    refine (succ_iff hU).2 ⟨hh.continuousOn.comp
      (hg.continuousOn.prodMk continuous_snd.continuousOn) hmap,
      fun q hq ↦ (hd q hq).differentiableAt, ?_⟩
    have hpair : IsContDiffAlongFibres k
        (fun q ↦ (Bordism.fibreDeriv h (g q, q.2), Bordism.fibreDeriv g q)) U :=
      (ih hU hW (hh.fibreDeriv hW) (hg.of_le k.le_succ) hmap).prodMk (hg.fibreDeriv hU)
    have hB : ContDiff ℝ k fun x : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ x.1.comp x.2 :=
      isBoundedBilinearMap_comp.contDiff
    refine (ih hU (isOpen_univ.prod isOpen_univ)
      (of_contDiffOn isOpen_univ hB.contDiffOn) hpair fun q _ ↦ ⟨mem_univ _, mem_univ _⟩).congr
        hU fun q hq ↦ ?_
    exact (hd q hq).fderiv

end IsContDiffAlongFibres

namespace IsSmoothAlongFibres

/-- Maps smooth along fibres are continuous. -/
theorem continuousOn (h : IsSmoothAlongFibres f U) : ContinuousOn f U :=
  (h.contDiffAlongFibres 0).continuousOn

/-- Equality on an open set preserves smoothness along fibres. -/
theorem congr (h : IsSmoothAlongFibres f U) (hU : IsOpen U) (hfg : EqOn f' f U) :
    IsSmoothAlongFibres f' U :=
  isSmoothAlongFibres_iff_forall.2 fun k ↦ (h.contDiffAlongFibres k).congr hU hfg

/-- Maps smooth along fibres compose over the parameter space. -/
theorem comp {W : Set (F × P)} {h : F × P → G} (hh : IsSmoothAlongFibres h W)
    (hg : IsSmoothAlongFibres f U) (hU : IsOpen U) (hW : IsOpen W)
    (hmap : MapsTo (fun q ↦ (f q, q.2)) U W) :
    IsSmoothAlongFibres (fun q ↦ h (f q, q.2)) U :=
  isSmoothAlongFibres_iff_forall.2 fun k ↦
    (hh.contDiffAlongFibres k).comp hU hW (hg.contDiffAlongFibres k) hmap

/-- The derivative along fibres is smooth along fibres. -/
theorem fibreDeriv (h : IsSmoothAlongFibres f U) (hU : IsOpen U) :
    IsSmoothAlongFibres (fibreDeriv f) U :=
  isSmoothAlongFibres_iff_forall.2 fun k ↦ (h.contDiffAlongFibres (k + 1)).fibreDeriv hU

/-- The derivative along fibres is the derivative of the slices. -/
theorem hasFDerivAt (h : IsSmoothAlongFibres f U) {q : E × P} (hq : q ∈ U) :
    HasFDerivAt (fun e ↦ f (e, q.2)) (Bordism.fibreDeriv f q) q.1 :=
  ((h.1 q hq).differentiableAt (by simp)).hasFDerivAt

end IsSmoothAlongFibres

end Canon.Bordism
