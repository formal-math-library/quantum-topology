/-
The framing of the component that arises at the birth of a 1-handle and a 2-handle in four-space.
-/
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Published5.Cerf.BirthCore
import Canon.Lemmas.Published5.Cerf.PlaneTurn
import Canon.Lemmas.Published5.Cerf.SolidTori
import Canon.Lemmas.Published5.Cerf.Turn
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The framing of the new component after a birth

A solid torus in a level in four-space and the gradient of the cutting function give a loop of
frames of `ℝ⁴`.  For the component that arises at the birth of a 1-handle and a 2-handle this loop
is not null-homotopic, but if the solid torus is turned once about its core, then it is.  So the
birth determines the framing modulo two, whatever the chart.

## Main definitions

* `Published5.Cerf.IsFraming L i A`: the loop `A` of frames along the component `i` of `L`.

## Main results

* `Published5.Cerf.BirthCore.not_nullhomotopic`: the loop for the new component.
* `Published5.Cerf.BirthCore.nullhomotopic_mul_loop`: the loop after one turn.
-/

open Function Manifold Metric Set
open Manifold.SaddleFlow (coord)
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Published5.Cerf

open PlaneTurn

variable (L : AttachingLink (EuclideanSpace ℝ (Fin 4))) (i : Fin L.numTubes)

/-- The solid tori of an attaching link in four-space are smooth. -/
theorem AttachingLink.contDiff_tube : ContDiff ℝ ∞ (L.tube i) := by
  have h := L.isTubeFamily.contMDiff i
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h

/-- The solid tori of an attaching link in four-space are immersed at the core. -/
theorem AttachingLink.fderiv_tube_injective (t : ℝ) : Injective (fderiv ℝ (L.tube i) (t, 0)) := by
  have h := L.isTubeFamily.mfderiv_injective i t 0 (by simp)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h

/-- The solid tori are tangent to the level. -/
theorem AttachingLink.fderiv_cut_fderiv_tube (p v : ℝ × ℂ) :
    fderiv ℝ L.cut (L.tube i p) (fderiv ℝ (L.tube i) p v) = 0 := by
  have h := fderiv_comp p (g := L.cut) (L.contMDiff_cut.contDiff.differentiable (by simp) _)
    ((L.contDiff_tube i).differentiable (by simp) p)
  rw [show L.cut ∘ L.tube i = fun _ => 0 from funext (L.isTubeFamily.apply_eq_zero i),
    fderiv_const_apply] at h
  exact (congrArg (fun φ => φ v) h).symm

/-- The gradient of the cutting function crosses the level. -/
theorem AttachingLink.fderiv_cut_gradient_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : L.cut x = 0) :
    0 < fderiv ℝ L.cut x (gradient L.cut x) := by
  have h : fderiv ℝ L.cut x ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := (L.isRegularValue_cut x hx).2 (1 : ℝ)
    rw [mfderiv_eq_fderiv, h] at hv
    exact zero_ne_one (α := ℝ) hv
  rw [gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
  have : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm (fderiv ℝ L.cut x) ≠ 0 := by
    simpa using h
  positivity

/-- The loop `A` consists of the frames along the component `i`, which are given by the solid torus
and by the gradient of the cutting function. -/
def IsFraming (A : C(Circle, injEndo)) : Prop :=
  ∀ (t : ℝ) (p : ℂ × ℂ), coord ((A (Circle.exp t) : ℂ × ℂ →L[ℝ] ℂ × ℂ) p) =
    fderiv ℝ (L.tube i) (t, 0) (p.1.re, p.2) + p.1.im • gradient L.cut (L.tube i (t, 0))

/-- Every component has a loop of frames. -/
theorem exists_isFraming : ∃ A, IsFraming L i A := by
  let B (t : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := coord.symm.toContinuousLinearMap ∘L
    (fderiv ℝ (L.tube i) (t, 0) ∘L ((Complex.reCLM ∘L .fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)) +
      (Complex.imCLM ∘L .fst ℝ ℂ ℂ).smulRight (gradient L.cut (L.tube i (t, 0))))
  have hB (t : ℝ) : Injective (B t) := by
    refine coord.symm.injective.comp ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
    have h1 : fderiv ℝ (L.tube i) (t, 0) (p.1.re, p.2) +
      p.1.im • gradient L.cut (L.tube i (t, 0)) = 0 := hp
    have h2 := congrArg (fderiv ℝ L.cut (L.tube i (t, 0))) h1
    rw [map_add, L.fderiv_cut_fderiv_tube, zero_add, map_smul, map_zero, smul_eq_mul] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right
      (L.fderiv_cut_gradient_pos (L.isTubeFamily.apply_eq_zero i _)).ne'
    rw [h3, zero_smul, add_zero, map_eq_zero_iff _ (L.fderiv_tube_injective i t),
      Prod.mk_eq_zero] at h1
    exact Prod.ext (Complex.ext h1.1 h3) h1.2
  have hc : Continuous B := by
    have h1 : Continuous fun t : ℝ => fderiv ℝ (L.tube i) (t, 0) :=
      ((L.contDiff_tube i).continuous_fderiv (by simp)).comp (by fun_prop)
    have h2 : Continuous fun t : ℝ => gradient L.cut (L.tube i (t, 0)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp
        ((L.contMDiff_cut.contDiff.continuous_fderiv (by simp)).comp
          ((L.contDiff_tube i).continuous.comp (by fun_prop)))
    exact continuous_const.clm_comp ((h1.clm_comp continuous_const).add
      ((ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp h2))
  have hp : Periodic (fun t => (⟨B t, hB t⟩ : injEndo)) (2 * Real.pi) := fun t => by
    have h1 : fderiv ℝ (L.tube i) (t + 2 * Real.pi, 0) = fderiv ℝ (L.tube i) (t, 0) := by
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := L.tube i) (x := (t, (0 : ℂ))) (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, add_zero] at h2
      rw [← h2]
      refine congrArg (fun f => fderiv ℝ f (t, (0 : ℂ))) (funext fun p => ?_)
      rw [Prod.add_def, add_zero]
      exact L.isTubeFamily.periodic i p.1 p.2
    refine Subtype.ext ?_
    simp only [B, h1, L.isTubeFamily.periodic]
  obtain ⟨A, hA⟩ := Circle.exists_continuousMap_comp_exp (hc.subtype_mk hB) hp
  refine ⟨A, fun t p => ?_⟩
  rw [hA]
  exact coord.apply_symm_apply _

/-- A family of injective endomorphisms of four-space as one of endomorphisms of `ℂ × ℂ`. -/
def pullFamily {X : Type*} [TopologicalSpace X]
    {φ : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hφ : Continuous φ)
    (h : ∀ x, Injective (φ x)) : C(X, injEndo) where
  toFun x := ⟨coord.symm.toContinuousLinearMap ∘L φ x ∘L coord.toContinuousLinearMap,
    coord.symm.injective.comp ((h x).comp coord.injective)⟩
  continuous_toFun := (continuous_const.clm_comp (hφ.clm_comp continuous_const)).subtype_mk _

namespace BirthCore

variable {L i} {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))}
  {r η δ : ℝ}

/-- Along the core, the derivatives of the chart and those of its inverse are null-homotopic loops,
which are inverse to each other. -/
theorem exists_loops (h : BirthCore L i c r η δ) : ∃ P Q : C(Circle, injEndo),
    P.Nullhomotopic ∧ Q.Nullhomotopic ∧ P * Q = 1 ∧ ∀ (t : ℝ) (p : ℂ × ℂ),
      coord ((Q (Circle.exp t) : ℂ × ℂ →L[ℝ] ℂ × ℂ) p) =
        fderiv ℝ c (L.tube i (t, 0)) (coord p) := by
  have hd := mDifferentiable_of_mem_maximalAtlas h.mem_maximalAtlas
  have hc : ContDiffOn ℝ ∞ c c.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas)
  have hc' : ContDiffOn ℝ ∞ c.symm c.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas)
  have h1 (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) :
      (fderiv ℝ c.symm x).comp (fderiv ℝ c (c.symm x)) = .id ℝ _ := by
    have h2 := hd.symm_comp_deriv (c.map_target (h.closedBall_subset x.2))
    rwa [c.right_inv (h.closedBall_subset x.2), mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h2
  have h2 (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) :
      (fderiv ℝ c (c.symm x)).comp (fderiv ℝ c.symm x) = .id ℝ _ := by
    have h2 := hd.comp_symm_deriv (h.closedBall_subset x.2)
    rwa [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h2
  have h3 : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r => fderiv ℝ c.symm x :=
    (hc'.continuousOn_fderiv_of_isOpen c.open_target (by simp)).comp_continuous
      continuous_subtype_val fun x => h.closedBall_subset x.2
  have h4 : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r =>
      fderiv ℝ c (c.symm x) :=
    (hc.continuousOn_fderiv_of_isOpen c.open_source (by simp)).comp_continuous
      (c.continuousOn_symm.comp_continuous continuous_subtype_val fun x => h.closedBall_subset x.2)
        fun x => c.map_target (h.closedBall_subset x.2)
  have hx (t : ℝ) : h.curve 0 t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r :=
    mem_closedBall_zero_iff.2 (h.core_mem t).1.le
  obtain ⟨x, hxt⟩ := Circle.exists_continuousMap_comp_exp (f := fun t =>
    (⟨h.curve 0 t, hx t⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r))
    ((h.contDiff_curve (by simp)).continuous.subtype_mk _)
    fun t => Subtype.ext (congrArg c (L.isTubeFamily.periodic i t 0))
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) :=
    (convex_closedBall 0 r).contractibleSpace ⟨_, hx 0⟩
  have hn : x.Nullhomotopic := (id_nullhomotopic _).comp_left x
  have h5 (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) : Injective (fderiv ℝ c.symm x) :=
    LeftInverse.injective fun v => congrArg (fun φ => φ v) (h2 x)
  have h6 (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) : Injective (fderiv ℝ c (c.symm x)) :=
    LeftInverse.injective fun v => congrArg (fun φ => φ v) (h1 x)
  refine ⟨(pullFamily h3 h5).comp x, (pullFamily h4 h6).comp x, hn.comp_right _, hn.comp_right _,
    ContinuousMap.ext fun z => Subtype.ext (ContinuousLinearMap.ext fun p => ?_), fun t p => ?_⟩
  · show coord.symm (fderiv ℝ c.symm (x z) (coord (coord.symm (fderiv ℝ c (c.symm (x z))
      (coord p))))) = p
    rw [coord.apply_symm_apply]
    exact (congrArg (fun φ => coord.symm (φ (coord p))) (h1 (x z))).trans
      (coord.symm_apply_apply p)
  · show coord (coord.symm (fderiv ℝ c (c.symm (x (Circle.exp t))) (coord p))) = _
    rw [coord.apply_symm_apply, hxt]
    exact congrArg (fun y => fderiv ℝ c y (coord p)) (c.left_inv (h.tube_mem_source (by simp) t))

/-- In the chart, the derivative of the cutting function is that of the model. -/
theorem fderiv_birthModel_fderiv (h : BirthCore L i c r η δ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (birthModel (-η)) (h.curve 0 t) (fderiv ℝ c (L.tube i (t, 0)) y) =
      fderiv ℝ L.cut (L.tube i (t, 0)) y := by
  have hs := h.tube_mem_source (w := 0) (by simp) t
  have h1 : L.cut =ᶠ[𝓝 (L.tube i (t, 0))] birthModel (-η) ∘ c := by
    have h2 : ∀ᶠ z in 𝓝 (L.tube i (t, 0)), ‖c z‖ < r :=
      (c.continuousAt hs).norm.eventually (isOpen_Iio.mem_nhds (h.core_mem t).1)
    filter_upwards [c.open_source.mem_nhds hs, h2] with z hz hz'
    have h3 := h.cut_symm (c z) (mem_closedBall_zero_iff.2 hz'.le)
    rwa [c.left_inv hz] at h3
  rw [h1.fderiv_eq, fderiv_comp _ ((contDiff_birthModel _).differentiable (by simp) _)
    ((mDifferentiable_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableAt
      hs).differentiableAt]
  rfl

/-- In the chart, the solid torus is differentiable at the core. -/
theorem hasFDerivAt_tube (h : BirthCore L i c r η δ) (t : ℝ) (j : Fin 4) :
    HasFDerivAt (fun p => c (L.tube i p) j) (EuclideanSpace.proj j ∘L
      fderiv ℝ c (L.tube i (t, 0)) ∘L fderiv ℝ (L.tube i) (t, 0)) (t, 0) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp _
    (((mDifferentiable_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableAt
      (h.tube_mem_source (by simp) t)).differentiableAt.hasFDerivAt.comp _
        ((L.contDiff_tube i).differentiable (by simp) _).hasFDerivAt)

/-- In the chart, the last two coordinates along the solid torus are those of the disc. -/
theorem fderiv_tube_apply (h : BirthCore L i c r η δ) (t : ℝ) (p : ℝ × ℂ) :
    fderiv ℝ c (L.tube i (t, 0)) (fderiv ℝ (L.tube i) (t, 0) p) 2 = δ * p.2.re ∧
      fderiv ℝ c (L.tube i (t, 0)) (fderiv ℝ (L.tube i) (t, 0) p) 3 = δ * p.2.im := by
  have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ < 1 :=
    continuous_snd.norm.continuousAt.eventually (isOpen_Iio.mem_nhds (by simp))
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => δ * p.2.re)
      (δ • (Complex.reCLM ∘L .snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.reCLM ∘L .snd ℝ ℝ ℂ).hasFDerivAt.const_mul δ
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => δ * p.2.im)
      (δ • (Complex.imCLM ∘L .snd ℝ ℝ ℂ)) (t, 0) :=
    (Complex.imCLM ∘L .snd ℝ ℝ ℂ).hasFDerivAt.const_mul δ
  have h4 := (h.hasFDerivAt_tube t 2).unique (h2.congr_of_eventuallyEq
    (h1.mono fun p hp => (h.curve_mem hp.le p.1).2.1))
  have h5 := (h.hasFDerivAt_tube t 3).unique (h3.congr_of_eventuallyEq
    (h1.mono fun p hp => (h.curve_mem hp.le p.1).2.2.1))
  exact ⟨congrArg (fun φ => φ p) h4, congrArg (fun φ => φ p) h5⟩

/-- In the chart, the derivative along the core is the velocity of the core. -/
theorem fderiv_tube_one (h : BirthCore L i c r η δ) (t : ℝ) (j : Fin 4) :
    fderiv ℝ c (L.tube i (t, 0)) (fderiv ℝ (L.tube i) (t, 0) (1, 0)) j =
      deriv (h.curve 0) t j :=
  HasDerivAt.unique ((h.hasFDerivAt_tube t j).comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))) (h.hasDerivAt_curve (by simp) j t)

/-- The derivative of the model along the core. -/
theorem fderiv_birthModel_curve (h : BirthCore L i c r η δ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (birthModel (-η)) (h.curve 0 t) y =
      (3 * h.curve 0 t 0 ^ 2 - η) * y 0 - 2 * h.curve 0 t 1 * y 1 := by
  rw [(hasFDerivAt_birthModel _ _).fderiv]
  simp [(h.core_mem t).2.1, (h.core_mem t).2.2.1, sub_eq_add_neg]

/-- The core in the chart is a simple closed curve in the plane of the first two coordinates, which
turns an odd number of times. -/
theorem exists_direction (h : BirthCore L i c r η δ) : ∃ u : C(Circle, Circle),
    Odd (Circle.degree u) ∧ ∀ t : ℝ, ∃ l : ℝ, 0 < l ∧
      (u (Circle.exp t) : ℂ) = l * ⟨deriv (h.curve 0) t 0, deriv (h.curve 0) t 1⟩ := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have hper : Periodic (h.curve 0) (2 * Real.pi) := fun t =>
    congrArg c (L.isTubeFamily.periodic i t 0)
  let g (t : ℝ) : ℂ := Complex.equivRealProdCLM.symm (h.curve 0 t 0, h.curve 0 t 1)
  let v (t : ℝ) : ℂ := Complex.equivRealProdCLM.symm (deriv (h.curve 0) t 0, deriv (h.curve 0) t 1)
  have hg (t : ℝ) : HasDerivAt g (v t) t :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((h.hasDerivAt_curve h0 0 t).prodMk (h.hasDerivAt_curve h0 1 t))
  have hv (t : ℝ) : v t ≠ 0 := fun h1 => by
    rcases h.deriv_ne_zero_or h0 t with h2 | h2
    · exact h2 ((h.hasDerivAt_curve h0 0 t).deriv.trans (congrArg Complex.re h1))
    · exact h2 ((h.hasDerivAt_curve h0 1 t).deriv.trans (congrArg Complex.im h1))
  obtain ⟨G, hG⟩ := Circle.exists_continuousMap_comp_exp
    (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt) fun t => by
      simp only [g, hper t]
  have hc := (h.contDiff_curve h0).continuous_deriv (by simp)
  obtain ⟨V, hV⟩ := Circle.exists_continuousMap_comp_exp (f := v)
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)) fun t => by
      simp only [v, ← deriv_comp_add_const, hper _]
  have hVz (z : Circle) : V z ≠ 0 := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact hV t ▸ hv t
  refine ⟨Circle.unitDirection V hVz, Circle.odd_degree_unitDirection_of_hasDerivAt (g := G)
    (fun z z' hz => ?_) V hVz fun t => ?_,
    fun t => ⟨‖v t‖⁻¹, inv_pos.2 (norm_pos_iff.2 (hv t)), ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    rw [hG, hG] at hz
    have h1 : h.curve 0 s = h.curve 0 t := by
      ext j
      fin_cases j
      · exact congrArg Complex.re hz
      · exact congrArg Complex.im hz
      · exact (h.core_mem s).2.1.trans (h.core_mem t).2.1.symm
      · exact (h.core_mem s).2.2.1.trans (h.core_mem t).2.2.1.symm
    obtain ⟨-, -, k, hk⟩ := L.isTubeFamily.injective i i s t 0 0 h0 h0
      (c.injOn (h.tube_mem_source h0 s) (h.tube_mem_source h0 t) h1)
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · rw [hV]
    exact (hg t).congr_of_eventuallyEq (.of_forall hG)
  · rw [Circle.coe_unitDirection, hV, div_eq_inv_mul, Complex.ofReal_inv]
    rfl

/-- In the chart, the frames along the core are a turn of the first factor, up to homotopy. -/
theorem exists_homotopic_turn (h : BirthCore L i c r η δ) (hδ : 0 < δ) {A Q : C(Circle, injEndo)}
    (hA : IsFraming L i A) (hQ : ∀ (t : ℝ) (p : ℂ × ℂ),
      coord ((Q (Circle.exp t) : ℂ × ℂ →L[ℝ] ℂ × ℂ) p) =
        fderiv ℝ c (L.tube i (t, 0)) (coord p)) :
    ∃ (u : C(Circle, Circle)) (K : injEndo), Odd (Circle.degree u) ∧ (K = 1 ∨ K = conjFst) ∧
      (Q * A).Homotopic (loop u 1 * ContinuousMap.const Circle K) := by
  obtain ⟨u, hu, hut⟩ := h.exists_direction
  let m (t : ℝ) : ℝ := 3 * h.curve 0 t 0 ^ 2 - η
  let n (t : ℝ) : ℝ := 2 * h.curve 0 t 1
  let f (t : ℝ) : ℝ := -(m t * deriv (h.curve 0) t 1 + n t * deriv (h.curve 0) t 0)
  have hv (t : ℝ) : m t * deriv (h.curve 0) t 0 - n t * deriv (h.curve 0) t 1 = 0 := by
    rw [← h.fderiv_tube_one, ← h.fderiv_tube_one, ← h.fderiv_birthModel_curve,
      h.fderiv_birthModel_fderiv, L.fderiv_cut_fderiv_tube]
  have hN (t : ℝ) : 0 < fderiv ℝ (birthModel (-η)) (h.curve 0 t)
      (fderiv ℝ c (L.tube i (t, 0)) (gradient L.cut (L.tube i (t, 0)))) :=
    (L.fderiv_cut_gradient_pos (L.isTubeFamily.apply_eq_zero i _)).trans_eq
      (h.fderiv_birthModel_fderiv t _).symm
  have hd (t : ℝ) : deriv (h.curve 0) t 0 ≠ 0 ∨ deriv (h.curve 0) t 1 ≠ 0 := by
    rw [← (h.hasDerivAt_curve (w := 0) (by simp) 0 t).deriv,
      ← (h.hasDerivAt_curve (w := 0) (by simp) 1 t).deriv]
    exact h.deriv_ne_zero_or (by simp) t
  have hf (t : ℝ) : f t ≠ 0 := fun h0 => by
    have h1 : 0 < deriv (h.curve 0) t 0 ^ 2 + deriv (h.curve 0) t 1 ^ 2 := by
      rcases hd t with h1 | h1 <;> positivity
    have hm : m t * (deriv (h.curve 0) t 0 ^ 2 + deriv (h.curve 0) t 1 ^ 2) = 0 := by
      linear_combination deriv (h.curve 0) t 0 * hv t - deriv (h.curve 0) t 1 * h0
    have hn : n t * (deriv (h.curve 0) t 0 ^ 2 + deriv (h.curve 0) t 1 ^ 2) = 0 := by
      linear_combination -deriv (h.curve 0) t 1 * hv t - deriv (h.curve 0) t 0 * h0
    refine (hN t).ne' ((h.fderiv_birthModel_curve t _).trans ?_)
    show m t * _ - n t * _ = 0
    rw [(mul_eq_zero.1 hm).resolve_right h1.ne', (mul_eq_zero.1 hn).resolve_right h1.ne', zero_mul,
      zero_mul, sub_zero]
  have hfc : Continuous f := by
    have h1 := (h.contDiff_curve (w := 0) (by simp)).continuous
    have h2 := (h.contDiff_curve (w := 0) (by simp)).continuous_deriv (by simp)
    fun_prop
  have hs : (∀ t, 0 < f t) ∨ ∀ t, f t < 0 := by
    by_contra! hn
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hn
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hfc ⟨a, ha⟩ ⟨b, hb⟩
    exact hf t ht
  obtain ⟨K, hK, hKf⟩ : ∃ K : injEndo, (K = 1 ∨ K = conjFst) ∧ ∀ (t : ℝ) (p : ℂ × ℂ),
      m t * (⟨deriv (h.curve 0) t 0, deriv (h.curve 0) t 1⟩ * ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).1).re -
      n t * (⟨deriv (h.curve 0) t 0, deriv (h.curve 0) t 1⟩ * ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).1).im =
        |f t| * p.1.im := by
    rcases hs with hs | hs
    · refine ⟨1, .inl rfl, fun t p => ?_⟩
      simp [abs_of_pos (hs t)]
      linear_combination p.1.re * hv t
    · refine ⟨conjFst, .inr rfl, fun t p => ?_⟩
      simp [abs_of_neg (hs t), conjFst]
      linear_combination p.1.re * hv t
  refine ⟨u, K, hu, hK, homotopic_of_injective fun s z =>
    (injective_iff_map_eq_zero (F := ℂ × ℂ →L[ℝ] ℂ × ℂ) _).2 fun p hp => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨l, hl, hlt⟩ := hut t
  have h1 : (1 - (s : ℝ)) • fderiv ℝ c (L.tube i (t, 0)) (fderiv ℝ (L.tube i) (t, 0) (p.1.re, p.2) +
      p.1.im • gradient L.cut (L.tube i (t, 0))) + (s : ℝ) • coord (u (Circle.exp t) *
        ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).1, ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).2) = 0 := by
    have h2 := congrArg coord hp
    rw [map_zero, add_apply, map_add, smul_apply, smul_apply, map_smul, map_smul] at h2
    have h3 : (((loop u 1 * ContinuousMap.const Circle K) (Circle.exp t) : injEndo) :
        ℂ × ℂ →L[ℝ] ℂ × ℂ) p = (u (Circle.exp t) * ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).1,
          ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).2) := Prod.ext rfl (one_mul _)
    rw [← h2, h3, ← hA, ← hQ]
    rfl
  have hpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < (1 - (s : ℝ)) * a + s * b :=
    convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  have h2 : p.1.im = 0 := by
    have h3 := congrArg (fderiv ℝ (birthModel (-η)) (h.curve 0 t)) h1
    rw [map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
      h.fderiv_birthModel_fderiv, L.fderiv_cut_fderiv_tube, zero_add, map_zero,
      h.fderiv_birthModel_curve t (coord _), hlt, Manifold.SaddleFlow.coord_apply_zero,
      Manifold.SaddleFlow.coord_apply_one, mul_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h3
    refine (mul_eq_zero.1 ?_).resolve_left (hpos (hN t) (mul_pos hl (abs_pos.2 (hf t)))).ne'
    linear_combination h3 - s * l * hKf t p
  have h3 : (K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p = p := by
    rcases hK with rfl | rfl
    · rfl
    · exact Prod.ext (Complex.conj_eq_iff_im.2 h2) rfl
  rw [h2, zero_smul, add_zero, h3, hlt] at h1
  have h4 (j : Fin 4) := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y j) h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h4
  have h5 : p.2 = 0 := by
    have h6 := h4 2
    have h7 := h4 3
    rw [(h.fderiv_tube_apply t _).1, Manifold.SaddleFlow.coord_apply_two] at h6
    rw [(h.fderiv_tube_apply t _).2, Manifold.SaddleFlow.coord_apply_three] at h7
    refine Complex.ext ((mul_eq_zero.1 ?_).resolve_left (hpos hδ one_pos).ne')
      ((mul_eq_zero.1 ?_).resolve_left (hpos hδ one_pos).ne')
    · linear_combination h6
    · linear_combination h7
  have h6 : p.1.re = 0 := by
    have h7 : (p.1.re, p.2) = p.1.re • ((1 : ℝ), (0 : ℂ)) := by simp [h5]
    have h8 := h4 0
    have h9 := h4 1
    rw [h7, map_smul, map_smul, PiLp.smul_apply, h.fderiv_tube_one] at h8 h9
    rw [Manifold.SaddleFlow.coord_apply_zero, mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, h2,
      smul_eq_mul] at h8
    rw [Manifold.SaddleFlow.coord_apply_one, mul_assoc, Complex.im_ofReal_mul, Complex.mul_im, h2,
      smul_eq_mul] at h9
    by_contra h10
    rcases hd t with h11 | h11
    · refine mul_ne_zero (hpos one_pos hl).ne' (mul_ne_zero h10 h11) ?_
      linear_combination h8
    · refine mul_ne_zero (hpos one_pos hl).ne' (mul_ne_zero h10 h11) ?_
      linear_combination h9
  exact Prod.ext (Complex.ext h6 h2) h5

/-- The frames along the new component are not null-homotopic. -/
theorem not_nullhomotopic (h : BirthCore L i c r η δ) (hδ : 0 < δ) {A : C(Circle, injEndo)}
    (hA : IsFraming L i A) : ¬ A.Nullhomotopic := fun hn => by
  obtain ⟨P, Q, hP, hQ, -, hQt⟩ := h.exists_loops
  obtain ⟨u, K, hu, hK, hQA⟩ := h.exists_homotopic_turn hδ hA hQt
  have hKK : K * K = 1 := by
    rcases hK with rfl | rfl
    · exact one_mul 1
    · exact Subtype.ext (ContinuousLinearMap.ext fun p => Prod.ext (Complex.conj_conj _) rfl)
  have h1 := nullhomotopic_mul (nullhomotopic_of_homotopic hQA.symm (nullhomotopic_mul hQ hn))
    (nullhomotopic_const K)
  refine not_nullhomotopic_loop_one hu ?_
  convert h1 using 1
  exact ContinuousMap.ext fun z => ((mul_assoc _ _ _).trans
    ((congrArg (loop u 1 z * ·) hKK).trans (mul_one _))).symm

/-- The frames along the new component are null-homotopic if the solid torus is turned once. -/
theorem nullhomotopic_mul_loop (h : BirthCore L i c r η δ) (hδ : 0 < δ) {A : C(Circle, injEndo)}
    (hA : IsFraming L i A) : (A * loop 1 (.id Circle)).Nullhomotopic := by
  obtain ⟨P, Q, hP, hQ, hPQ, hQt⟩ := h.exists_loops
  obtain ⟨u, K, hu, hK, hQA⟩ := h.exists_homotopic_turn hδ hA hQt
  have h1 := nullhomotopic_mul (nullhomotopic_loop_id hu) (nullhomotopic_const K)
  have h2 := homotopic_mul hQA (.refl (loop 1 (.id Circle)))
  have h3 : loop u 1 * ContinuousMap.const Circle K * loop 1 (.id Circle) =
      loop u (.id Circle) * ContinuousMap.const Circle K := by
    refine ContinuousMap.ext fun z => Subtype.ext (ContinuousLinearMap.ext fun p => ?_)
    have h4 : (K : ℂ × ℂ →L[ℝ] ℂ × ℂ) (((1 : Circle) : ℂ) * p.1, (z : ℂ) * p.2) =
        (((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).1, (z : ℂ) * ((K : ℂ × ℂ →L[ℝ] ℂ × ℂ) p).2) := by
      rw [Circle.coe_one, one_mul]
      rcases hK with rfl | rfl <;> rfl
    exact (congrArg (loop u 1 z : ℂ × ℂ →L[ℝ] ℂ × ℂ) h4).trans (Prod.ext rfl (one_mul _))
  have h4 := nullhomotopic_mul hP (nullhomotopic_of_homotopic (h3 ▸ h2) h1)
  convert h4 using 1
  refine ContinuousMap.ext fun z => ?_
  have h5 : P z * Q z = 1 := DFunLike.congr_fun hPQ z
  show A z * loop 1 (.id Circle) z = P z * (Q z * A z * loop 1 (.id Circle) z)
  rw [← mul_assoc, ← mul_assoc, h5, one_mul]

end BirthCore

/-- The frames along a component that is turned once. -/
theorem IsFraming.turn {L i} {k : Fin L.numTubes → ℤ} (hk : k i = 1) {A : C(Circle, injEndo)}
    (hA : IsFraming L i A) : IsFraming (L.withTubes (L.isTubeFamily.turn k)) i
      (A * loop 1 (.id Circle)) := fun t p => by
  have h1 : HasFDerivAt (Cerf.turn (k i)) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ContinuousLinearMap.mul ℝ ℂ (Circle.exp t)).comp (.snd ℝ ℝ ℂ))) (t, 0) := by
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℂ => Complex.exp ((k i * p.1 : ℝ) * Complex.I))
        (t, 0) := by fun_prop
    refine (hasFDerivAt_fst.prodMk (h2.hasFDerivAt.mul hasFDerivAt_snd)).congr_fderiv ?_
    ext <;> simp [hk, Circle.coe_exp]
  have h2 : fderiv ℝ (fun p => L.tube i (Cerf.turn (k i) p)) (t, 0) (p.1.re, p.2) =
      fderiv ℝ (L.tube i) (t, 0) (p.1.re, Circle.exp t * p.2) := by
    have h3 : Cerf.turn (k i) (t, 0) = (t, 0) := Prod.ext rfl (mul_zero _)
    have h4 := (L.contDiff_tube i).differentiable (by simp) (t, 0)
    rw [← h3] at h4
    have h5 := (h4.hasFDerivAt.comp _ h1).fderiv
    rw [h3] at h5
    exact congrArg (fun φ => φ (p.1.re, p.2)) h5
  have h6 : ((loop 1 (.id Circle) (Circle.exp t) : injEndo) : ℂ × ℂ →L[ℝ] ℂ × ℂ) p =
      (p.1, Circle.exp t * p.2) := Prod.ext (one_mul _) rfl
  refine (congrArg (fun q => coord ((A (Circle.exp t) : ℂ × ℂ →L[ℝ] ℂ × ℂ) q)) h6).trans ?_
  have h7 : (t, 0) = Cerf.turn (k i) (t, 0) := Prod.ext rfl (mul_zero _).symm
  rw [hA, ← h2]
  exact congrArg (fun q => _ + p.1.im • gradient L.cut (L.tube i q)) h7

end Published5.Cerf
