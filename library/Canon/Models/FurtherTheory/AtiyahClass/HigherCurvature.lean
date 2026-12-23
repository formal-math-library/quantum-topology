/-
The covariant derivatives of the (1,1)-part of the curvature of a connection of type (1, 0).
-/
import Canon.Models.FurtherTheory.AtiyahClass.ChartCalculus

/-!
# The higher covariant derivatives of the curvature

For a connection `Γ` the forms `curvatureForm Γ n`, of type `(0, 1)` with values in
`Hom (T^{⊗(n+2)}, T)`, are the tensors `R_{n+2}`: the first is the (1,1)-part of the curvature and
each next one is the covariant derivative of the one before.

* They are smooth forms on the manifold.
* They are totally symmetric if the connection has no torsion and no curvature of type `(2, 0)`.
* `∂̄R_{n+3} = ∇(∂̄R_{n+2}) + R_* R_{n+2}`.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.AtiyahClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {Γ : X → E →L[ℂ] E →L[ℂ] E}

/-- A bilinear map as a tensor with two covariant slots. -/
def bilinearTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E →L[ℂ] E) →L[ℂ] HomTensor E 2 :=
  (uncurryCLM E 1).comp (ContinuousLinearMap.compL ℂ E (E →L[ℂ] E) (HomTensor E 1)
    ((ContinuousMultilinearMap.ofSubsingletonₗᵢ (𝕜 := ℂ) (G := E) (G' := E)
      (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap))

/-- The values of a bilinear map as a tensor. -/
theorem bilinearTensor_apply (B : E →L[ℂ] E →L[ℂ] E) (v : Fin 2 → E) :
    bilinearTensor E B v = B (v 0) (v 1) := rfl

/-- `R_{n+2}` in the chart at `a`: the curvature, then repeated covariant derivatives. -/
def curvatureInChart (Γ : X → E →L[ℂ] E →L[ℂ] E) (a : X) :
    (n : ℕ) → E → E →L[ℝ] HomTensor E (n + 2)
  | 0 => fun z => ((bilinearTensor E).restrictScalars ℝ).comp (dbarAt (christoffelInChart Γ a) z)
  | n + 1 => nablaForm (christoffelInChart Γ a) (curvatureInChart Γ a n)

/-- `R_{n+2}` as a form on the manifold. -/
def curvatureForm (Γ : X → E →L[ℂ] E →L[ℂ] E) (n : ℕ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] HomTensor E (n + 2) := fun x =>
  show E [⋀^Fin 1]→L[ℝ] HomTensor E (n + 2) from
    ContinuousAlternatingMap.ofSubsingleton ℝ E (HomTensor E (n + 2)) (0 : Fin 1)
      (curvatureInChart Γ x n (extChartAt 𝓘(ℂ, E) x x))

/-- The connection has no torsion: the symbols of every chart are symmetric. -/
def IsTorsionFree (Γ : X → E →L[ℂ] E →L[ℂ] E) : Prop :=
  ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u v : E,
    christoffelInChart Γ a z u v = christoffelInChart Γ a z v u

/-- The curvature of type `(2, 0)` vanishes: `[∇, ∇] = 0`. -/
def IsFlatTwoZero (Γ : X → E →L[ℂ] E →L[ℂ] E) : Prop :=
  ∀ a : X, ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u v w : E,
    dholAt (christoffelInChart Γ a) z u v w +
        christoffelInChart Γ a z u (christoffelInChart Γ a z v w) =
      dholAt (christoffelInChart Γ a) z v u w +
        christoffelInChart Γ a z v (christoffelInChart Γ a z u w)

/-- The readings of `R_{n+2}` are smooth. -/
theorem contDiffOn_curvatureInChart (hΓ : IsConnectionOneZero Γ) (a : X) :
    ∀ n, ContDiffOn ℝ ∞ (curvatureInChart Γ a n) (extChartAt 𝓘(ℂ, E) a).target
  | 0 => contDiffOn_const.clm_comp (contDiffOn_dbarAt (isOpen_extChartAt_target a) (hΓ a))
  | n + 1 => contDiffOn_nablaForm (isOpen_extChartAt_target a) (hΓ a)
      (contDiffOn_curvatureInChart hΓ a n)

/-- The readings are differentiable. -/
theorem differentiableAt_curvatureInChart (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (n : ℕ) :
    DifferentiableAt ℝ (curvatureInChart Γ a n) z :=
  ((contDiffOn_curvatureInChart hΓ a n).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)

/-- The readings on a fixed vector are twice differentiable. -/
theorem contDiffAt_curvatureInChart_apply (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (n : ℕ) (u : E) :
    ContDiffAt ℝ 2 (fun y => curvatureInChart Γ a n y u) z :=
  (((contDiffOn_curvatureInChart hΓ a n).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).clm_apply contDiffAt_const).of_le
      (WithTop.coe_le_coe.2 le_top)

/-- The symbols are differentiable. -/
theorem differentiableAt_christoffelInChart (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    DifferentiableAt ℝ (christoffelInChart Γ a) z :=
  ((hΓ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)

/-- The first tensor in a chart is `∂̄` of the symbols. -/
theorem curvatureInChart_zero_apply (a : X) (z u : E) (v : Fin 2 → E) :
    curvatureInChart Γ a 0 z u v = dbarAt (christoffelInChart Γ a) z u (v 0) (v 1) := rfl

/-- The recursion: each tensor is the covariant derivative of the one before. -/
theorem curvatureInChart_succ_apply (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (n : ℕ) (u : E) :
    curvatureInChart Γ a (n + 1) z u =
      nabla (christoffelInChart Γ a) (fun y => curvatureInChart Γ a n y u) z :=
  nablaForm_apply (differentiableAt_curvatureInChart hΓ hz n) u

/-- The readings are conjugate linear in the argument of the form. -/
theorem curvatureInChart_I_smul (hΓ : IsConnectionOneZero Γ) (a : X) :
    ∀ (n : ℕ), ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u : E,
      curvatureInChart Γ a n z (I • u) = -(I • curvatureInChart Γ a n z u)
  | 0, z, _, u => by
    show bilinearTensor E (dbarAt _ z (I • u)) = -(I • bilinearTensor E (dbarAt _ z u))
    rw [show dbarAt (christoffelInChart Γ a) z (I • u) =
      -(I • dbarAt (christoffelInChart Γ a) z u) from conjLinearPart_I_smul _ u, map_neg, map_smul]
  | n + 1, z, hz, u => by
    rw [curvatureInChart_succ_apply hΓ hz, curvatureInChart_succ_apply hΓ hz, ← neg_smul,
      ← nabla_const_smul
        ((differentiableAt_curvatureInChart hΓ hz n).clm_apply (differentiableAt_const u))]
    have e : (fun y => curvatureInChart Γ a n y (I • u)) =ᶠ[𝓝 z]
        fun y => (-I) • curvatureInChart Γ a n y u :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target a).mem_nhds hz) fun y hy => by
        show curvatureInChart Γ a n y (I • u) = (-I) • curvatureInChart Γ a n y u
        rw [curvatureInChart_I_smul hΓ a n y hy u, neg_smul]
    have e0 : curvatureInChart Γ a n z (I • u) = (-I) • curvatureInChart Γ a n z u :=
      e.self_of_nhds
    rw [nabla, nabla, e.dholAt_eq, e0]

/-- The symbols of two charts, the derivative of the change of coordinates on the left. -/
theorem chartDeriv_christoffel {a b : X} {y : E} (hy : y ∈ chartOverlap (E := E) a b) (v w : E) :
    chartChangeDeriv a b y (christoffelInChart Γ a y v w) =
      fderiv ℂ (chartChangeDeriv a b) y v w + christoffelInChart Γ b (chartChange a b y)
        (chartChangeDeriv a b y v) (chartChangeDeriv a b y w) := by
  have e2 : fderiv ℂ (fderiv ℂ (chartChange a b)) y = fderiv ℂ (chartChangeDeriv a b) y :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hy) fun _ hy' => fderiv_chartChange hy')
  rw [christoffelInChart_eq_chartChange Γ hy, chartDeriv_inv' hy, e2]

/-- `∂̄` of the symbols is carried by a change of coordinates as a tensor. -/
theorem dbarAt_christoffel_intertwine (hΓ : IsConnectionOneZero Γ) {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) (u v w : E) :
    chartChangeDeriv a b z (dbarAt (christoffelInChart Γ a) z u v w) =
      dbarAt (christoffelInChart Γ b) (chartChange a b z) (chartChangeDeriv a b z u)
        (chartChangeDeriv a b z v) (chartChangeDeriv a b z w) := by
  have hb := chartChange_mem_overlap hz
  have hCa := differentiableAt_christoffelInChart hΓ hz.1
  have hCb := differentiableAt_christoffelInChart hΓ hb.1
  have hg := (contDiffAt_chartChange hz).differentiableAt (by simp)
  have hJC := contDiffAt_chartDeriv hz
  have hJ := hJC.differentiableAt (by simp)
  have hK : DifferentiableAt ℂ (fun y => fderiv ℂ (chartChangeDeriv a b) y v w) z :=
    (((hJC.fderiv_right (m := ω) le_rfl).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  let A : E → E → (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E := fun p q =>
    (ContinuousLinearMap.apply ℂ E q).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p)
  have hJR := hJ.restrictScalars ℝ
  have hc : DifferentiableAt ℝ (fun y => christoffelInChart Γ b (chartChange a b y)) z :=
    hCb.comp z (hg.restrictScalars ℝ)
  have hJv : ∀ p, DifferentiableAt ℂ (fun y => chartChangeDeriv a b y p) z :=
    fun p => hJ.clm_apply (differentiableAt_const p)
  have hCJ := differentiableAt_complexClm_apply hc ((hJv v).restrictScalars ℝ)
  have hCa' : DifferentiableAt ℝ (fun y => christoffelInChart Γ a y v w) z :=
    ((A v w).restrictScalars ℝ).differentiableAt.comp z hCa
  have hleft : dbarAt (fun y => chartChangeDeriv a b y (christoffelInChart Γ a y v w)) z u =
      chartChangeDeriv a b z (dbarAt (christoffelInChart Γ a) z u v w) := by
    rw [dbarAt_clm_apply hJR hCa', dbarAt_eq_zero hJ, zero_apply, zero_apply, zero_add,
      show dbarAt (fun y => christoffelInChart Γ a y v w) z u = _ from dbarAt_clm (A v w) hCa u]
    rfl
  rw [← hleft, Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy => chartDeriv_christoffel (Γ := Γ) hy v w),
    dbarAt_fun_add (hK.restrictScalars ℝ) (differentiableAt_complexClm_apply hCJ ((hJv w).restrictScalars ℝ)), add_apply,
    dbarAt_eq_zero hK, zero_apply, zero_add, dbarAt_clm_apply hCJ ((hJv w).restrictScalars ℝ),
    dbarAt_eq_zero (hJv w), zero_apply, map_zero, add_zero,
    dbarAt_clm_apply hc ((hJv v).restrictScalars ℝ), dbarAt_eq_zero (hJv v), zero_apply, map_zero,
    add_zero, dbarAt_comp_right hg hCb, fderiv_chartChange hz]

/-- The covariant derivative of forms is carried by changes of coordinates. -/
theorem nablaForm_intertwine {r : ℕ} {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b)
    {F G : E → E →L[ℝ] HomTensor E r} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G (chartChange a b z))
    (hI : ∀ u, G (chartChange a b z) (I • u) = -(I • G (chartChange a b z) u))
    (h : ∀ y ∈ chartOverlap (E := E) a b, ∀ u (w : Fin r → E),
      chartChangeDeriv a b y (F y u w) = G (chartChange a b y) (chartChangeDeriv a b y u)
        fun i => chartChangeDeriv a b y (w i))
    (u : E) (v : Fin (r + 1) → E) :
    chartChangeDeriv a b z (nablaForm (christoffelInChart Γ a) F z u v) =
      nablaForm (christoffelInChart Γ b) G (chartChange a b z) (chartChangeDeriv a b z u)
        fun i => chartChangeDeriv a b z (v i) := by
  let w : Fin r → E := Fin.tail v
  let J := chartChangeDeriv a b z
  have hg := (contDiffAt_chartChange hz).differentiableAt (by simp)
  have hJ := (contDiffAt_chartDeriv hz).differentiableAt (by simp)
  have hJp : ∀ p, DifferentiableAt ℂ (fun y => chartChangeDeriv a b y p) z :=
    fun p => hJ.clm_apply (differentiableAt_const p)
  have hcomp : DifferentiableAt ℝ (fun y => G (chartChange a b y)) z :=
    hG.comp z (hg.restrictScalars ℝ)
  have hJu := (hJp u).restrictScalars ℝ
  let f : E → HomTensor E r := fun y => G (chartChange a b y) (chartChangeDeriv a b y u)
  let g : E → Fin r → E := fun y i => chartChangeDeriv a b y (w i)
  have hf : DifferentiableAt ℝ f z := hcomp.clm_apply hJu
  have hgw : DifferentiableAt ℂ g z := differentiableAt_pi.2 fun i => hJp (w i)
  have hdJ : ∀ e p, fderiv ℂ (fun y => chartChangeDeriv a b y p) z e =
      fderiv ℂ (chartChangeDeriv a b) z e p := fun e p => by
    rw [(hJ.hasFDerivAt.clm_apply (hasFDerivAt_const p z)).fderiv]
    simp
  have hdu : ∀ e, fderiv ℝ (fun y => chartChangeDeriv a b y u) z e =
      fderiv ℂ (chartChangeDeriv a b) z e u := fun e => by
    rw [(hJp u).fderiv_restrictScalars ℝ, ← hdJ]
    rfl
  have hdf : ∀ e, dholAt f z e =
      dholAt (fun y => G y (J u)) (chartChange a b z) (J e) := fun e => by
    have h' := (hcomp.hasFDerivAt.clm_apply hJu.hasFDerivAt).fderiv
    have h1 : ∀ e', fderiv ℝ (fun y => G (chartChange a b y)) z e' =
        fderiv ℝ G (chartChange a b z) (J e') := fun e' => by
      rw [fderiv_fun_comp z hG (hg.restrictScalars ℝ), hg.fderiv_restrictScalars ℝ,
        fderiv_chartChange hz]
      rfl
    have h2 : ∀ e', fderiv ℝ (fun y => G y (J u)) (chartChange a b z) e' =
        fderiv ℝ G (chartChange a b z) e' (J u) := fun e' => by
      rw [(hG.hasFDerivAt.clm_apply (hasFDerivAt_const (J u) (chartChange a b z))).fderiv]
      simp
    rw [dholAt_apply, dholAt_apply, h2, h2]
    simp only [f, h', add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      hdu, h1, map_smul, smul_apply, hI, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul]
    simp only [J]
    module
  have hdg : ∀ e (i : Fin r), dholAt g z e i = fderiv ℂ (chartChangeDeriv a b) z e (w i) :=
    fun e i => by
      rw [dholAt_eq_fderiv hgw, fderiv_pi fun i => hJp (w i), ContinuousLinearMap.pi_apply, hdJ]
  have hFu : DifferentiableAt ℝ (fun y => F y u) z := hF.clm_apply (differentiableAt_const u)
  let A := ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => E) E w
  have hFuw : DifferentiableAt ℝ (fun y => F y u w) z :=
    (A.restrictScalars ℝ).differentiableAt.comp z hFu
  have hleft := dholAt_clm_apply (hJ.restrictScalars ℝ) hFuw (v 0)
  rw [Filter.EventuallyEq.dholAt_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy => h y hy u w),
    dholAt_multilinear_apply hf (hgw.restrictScalars ℝ), hdf, dholAt_eq_fderiv hJ,
    show dholAt (fun y => F y u w) z (v 0) = _ from dholAt_clm A hFu (v 0)] at hleft
  simp only [hdg] at hleft
  have hC : ∀ i, chartChangeDeriv a b z (christoffelInChart Γ a z (v 0) (w i)) = _ :=
    fun i => chartDeriv_christoffel (Γ := Γ) hz (v 0) (w i)
  have hterm : ∀ i, chartChangeDeriv a b z (F z u
      (Function.update w i (christoffelInChart Γ a z (v 0) (w i)))) =
      f z (Function.update (g z) i (fderiv ℂ (chartChangeDeriv a b) z (v 0) (w i))) +
        f z (Function.update (g z) i (christoffelInChart Γ b (chartChange a b z) (J (v 0))
          (J (w i)))) := fun i => by
    rw [h z hz, ← ContinuousMultilinearMap.map_update_add, ← hC]
    show G _ _ _ = f z _
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj, g]
  rw [nablaForm_apply hF, nablaForm_apply hG, nabla_apply, nabla_apply, map_sub, map_add,
    map_sum, chartDeriv_christoffel (Γ := Γ) hz, h z hz]
  simp only [show Fin.tail v = w from rfl, hterm, Finset.sum_add_distrib,
    show (Fin.tail fun i => chartChangeDeriv a b z (v i)) = g z from rfl]
  simp only [A, ContinuousMultilinearMap.apply_apply] at hleft
  simp only [f, g, J] at hleft ⊢
  rw [eq_sub_of_add_eq' hleft.symm]
  abel

/-- The tensors are carried by changes of coordinates. -/
theorem curvatureInChart_intertwine (hΓ : IsConnectionOneZero Γ) (a b : X) :
    ∀ (n : ℕ), ∀ y ∈ chartOverlap (E := E) a b, ∀ (u : E) (w : Fin (n + 2) → E),
      chartChangeDeriv a b y (curvatureInChart Γ a n y u w) =
        curvatureInChart Γ b n (chartChange a b y) (chartChangeDeriv a b y u)
          fun i => chartChangeDeriv a b y (w i)
  | 0, _, hy, u, w => dbarAt_christoffel_intertwine hΓ hy u (w 0) (w 1)
  | n + 1, _, hy, u, w =>
    nablaForm_intertwine hy (differentiableAt_curvatureInChart hΓ hy.1 n)
      (differentiableAt_curvatureInChart hΓ (chartChange_mem_overlap hy).1 n)
      (curvatureInChart_I_smul hΓ b n _ (chartChange_mem_overlap hy).1)
      (curvatureInChart_intertwine hΓ a b n) u w

/-- In every chart the form `R_{n+2}` is the iterated covariant derivative. -/
theorem homFormInChart_curvatureForm (hΓ : IsConnectionOneZero Γ) (n : ℕ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    homFormInChart a (curvatureForm Γ n) z = ContinuousAlternatingMap.ofSubsingleton ℝ E
      (HomTensor E (n + 2)) (0 : Fin 1) (curvatureInChart Γ a n z) := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
  rw [homFormInChart_apply _ hz, ← chartChangeDeriv_back (mem_chartOverlap_self hz)]
  show _ = curvatureInChart Γ a n z (v 0) w
  rw [← chartDeriv_inv (mem_chartOverlap_self hz) (curvatureInChart Γ a n z (v 0) w)]
  congr 1
  exact (curvatureInChart_intertwine hΓ a _ n z (mem_chartOverlap_self hz) (v 0) w).symm

/-- `R_{n+2}` is a smooth form of type `(0, 1)` with values in `Hom (T^{⊗(n+2)}, T)`. -/
theorem isSmoothHomForm_curvatureForm (hΓ : IsConnectionOneZero Γ) (n : ℕ) :
    IsSmoothHomForm (curvatureForm Γ n) := by
  refine ⟨fun x v j => ?_, fun a => ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    show curvatureInChart Γ x n _ (Function.update v 0 (I • v 0) 0) = -(I • _)
    rw [Function.update_self]
    exact curvatureInChart_I_smul hΓ x n _ (mem_extChartAt_target x) _
  · exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := HomTensor E (n + 2)) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
        (contDiffOn_curvatureInChart hΓ a n)).congr
      fun z hz => homFormInChart_curvatureForm hΓ n hz

/-- The first tensor is the (1,1)-part of the curvature. -/
theorem curvatureForm_zero (Γ : X → E →L[ℂ] E →L[ℂ] E) (x : X) (u : E) (v : Fin 2 → E) :
    (show E [⋀^Fin 1]→L[ℝ] HomTensor E 2 from curvatureForm Γ 0 x) (fun _ => u) v =
      atiyahForm Γ x (fun _ => u) (v 0) (v 1) := by
  show _ = antilinearPart (E := E) (V := E →L[ℂ] E →L[ℂ] E)
    (ContinuousAlternatingMap.ofSubsingleton ℝ E (E →L[ℂ] E →L[ℂ] E) (0 : Fin 1)
      (fderiv ℝ (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x))) (fun _ => u) (v 0) (v 1)
  rw [antilinearPart_ofSubsingleton]
  rfl

/-- `∂̄R_{n+2}` in a chart, on two arguments of the form. -/
def dbarCurvature (Γ : X → E →L[ℂ] E →L[ℂ] E) (a : X) (n : ℕ) (u v : E) (z : E) :
    HomTensor E (n + 2) :=
  dbarAt (fun y => curvatureInChart Γ a n y v) z u - dbarAt (fun y => curvatureInChart Γ a n y u) z v

/-- `∂̄` of the form `R_{n+2}`. -/
theorem homDolbeault_curvatureForm (hΓ : IsConnectionOneZero Γ) (n : ℕ) (x : X) (u v : E) :
    (show E [⋀^Fin 2]→L[ℝ] HomTensor E (n + 2) from homDolbeault (curvatureForm Γ n) x) ![u, v] =
      dbarCurvature Γ x n u v (extChartAt 𝓘(ℂ, E) x x) := by
  have hz := mem_extChartAt_target (I := 𝓘(ℂ, E)) x
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds hz
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := HomTensor E (n + 2)) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  have hR := differentiableAt_curvatureInChart hΓ hz n
  show antilinearPart (_root_.extDeriv (homFormInChart x (curvatureForm Γ n)) _) _ = _
  rw [Filter.EventuallyEq.extDeriv_eq (Filter.eventually_of_mem hn fun y hy =>
      show homFormInChart x (curvatureForm Γ n) y = L (curvatureInChart Γ x n y) from
        homFormInChart_curvatureForm hΓ n hy),
    antilinearPart_extDeriv (Filter.eventually_of_mem hn fun y hy w j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simpa [L] using curvatureInChart_I_smul hΓ x n y hy (w 0))
      (show DifferentiableAt ℝ (fun y => L (curvatureInChart Γ x n y))
        (extChartAt 𝓘(ℂ, E) x x) from L.differentiableAt.comp _ hR),
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hL : ∀ e (w : Fin 1 → E), dbarAt (fun y => L (curvatureInChart Γ x n y))
      (extChartAt 𝓘(ℂ, E) x x) e w =
      dbarAt (fun y => curvatureInChart Γ x n y (w 0)) (extChartAt 𝓘(ℂ, E) x x) e := fun e w => by
    have h1 : ∀ e', fderiv ℝ (fun y => L (curvatureInChart Γ x n y))
        (extChartAt 𝓘(ℂ, E) x x) e' w =
        fderiv ℝ (fun y => curvatureInChart Γ x n y (w 0)) (extChartAt 𝓘(ℂ, E) x x) e' :=
      fun e' => by
        rw [show (fun y => L (curvatureInChart Γ x n y)) = ⇑L ∘ curvatureInChart Γ x n from rfl,
          (L.hasFDerivAt.comp _ hR.hasFDerivAt).fderiv,
          (hR.hasFDerivAt.clm_apply (hasFDerivAt_const (w 0) _)).fderiv]
        simp [L]
    simp only [dbarAt_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, h1]
  rw [hL, hL]
  simp [dbarCurvature, Fin.removeNth, sub_eq_add_neg]

/-- The curvature is `∂̄`-closed. -/
theorem dbarCurvature_zero (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (u v : E) : dbarCurvature Γ a 0 u v z = 0 := by
  have hC := ((hΓ a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)).of_le
    (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)
  show dbarAt (fun y => bilinearTensor E (dbarAt (christoffelInChart Γ a) y v)) z u -
    dbarAt (fun y => bilinearTensor E (dbarAt (christoffelInChart Γ a) y u)) z v = 0
  rw [dbarAt_clm _ (differentiableAt_dbarAt_apply hC v),
    dbarAt_clm _ (differentiableAt_dbarAt_apply hC u), dbarAt_dbarAt_symm hC, sub_self]

/-- `R_* F`: the curvature acting as a derivation on a tensor, the direction in the new first
slot. -/
def curvatureAct (Γ : X → E →L[ℂ] E →L[ℂ] E) (a : X) (z u : E) {r : ℕ} (t : HomTensor E r) :
    HomTensor E (r + 1) :=
  uncurryCLM E r (symbolAct E r (dbarAt (christoffelInChart Γ a) z u) t)

/-- `∂̄R_{n+3} = ∇(∂̄R_{n+2}) + R_* R_{n+2}`, the last term antisymmetrised in the two arguments
of the form. -/
theorem dbarCurvature_succ (hΓ : IsConnectionOneZero Γ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (n : ℕ) (u v : E) :
    dbarCurvature Γ a (n + 1) u v z =
      nabla (christoffelInChart Γ a) (dbarCurvature Γ a n u v) z +
        (curvatureAct Γ a z u (curvatureInChart Γ a n z v) -
          curvatureAct Γ a z v (curvatureInChart Γ a n z u)) := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz
  have hC := differentiableAt_christoffelInChart hΓ hz
  have key : ∀ u v, dbarAt (fun y => curvatureInChart Γ a (n + 1) y v) z u =
      nabla (christoffelInChart Γ a) (fun y => dbarAt (fun x => curvatureInChart Γ a n x v) y u) z +
        curvatureAct Γ a z u (curvatureInChart Γ a n z v) := fun u v => by
    rw [Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem hn fun y hy =>
      curvatureInChart_succ_apply hΓ hy n v),
      dbarAt_nabla hC (contDiffAt_curvatureInChart_apply hΓ hz n v)]
    rfl
  have hd : ∀ u v : E, DifferentiableAt ℝ
      (fun y => dbarAt (fun x => curvatureInChart Γ a n x v) y u) z :=
    fun u v => differentiableAt_dbarAt_apply (contDiffAt_curvatureInChart_apply hΓ hz n v) u
  rw [dbarCurvature, key, key,
    show (dbarCurvature Γ a n u v) = fun y => dbarAt (fun x => curvatureInChart Γ a n x v) y u -
      dbarAt (fun x => curvatureInChart Γ a n x u) y v from rfl, nabla_fun_sub (hd u v) (hd v u)]
  abel

/-- The curvature of a connection without torsion is symmetric. -/
theorem isSymmetric_curvatureInChart_zero (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ)
    {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (u : E) :
    IsSymmetric (curvatureInChart Γ a 0 z u) := by
  refine isSymmetric_of_tail (r := 0) (fun b p v => ?_) fun b c w => ?_
  · congr 1
    exact funext fun i => congrArg v (Subsingleton.elim (α := Fin 1) _ _)
  · rw [curvatureInChart_zero_apply, curvatureInChart_zero_apply]
    let A : E → E → (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E := fun p q =>
      (ContinuousLinearMap.apply ℂ E q).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p)
    have hC := differentiableAt_christoffelInChart hΓ hz
    show dbarAt (christoffelInChart Γ a) z u b c = dbarAt (christoffelInChart Γ a) z u c b
    refine (dbarAt_clm (A b c) hC u).symm.trans ((?_ : _ = _).trans (dbarAt_clm (A c b) hC u))
    exact DFunLike.congr_fun (Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem
      ((isOpen_extChartAt_target a).mem_nhds hz) fun y hy => ht a y hy b c)) u

/-- The first covariant derivative of the curvature is symmetric in its first two slots: the
differential Bianchi identity. -/
theorem nabla_curvature_swap (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ)
    (hf : IsFlatTwoZero Γ) {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target)
    (u b c : E) (w : Fin 1 → E) :
    curvatureInChart Γ a 1 z u (Fin.cons b (Fin.cons c w)) =
      curvatureInChart Γ a 1 z u (Fin.cons c (Fin.cons b w)) := by
  set C := christoffelInChart Γ a
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz
  have hC := differentiableAt_christoffelInChart hΓ hz
  have hC2 : ContDiffAt ℝ 2 C z := ((hΓ a).contDiffAt hn).of_le (WithTop.coe_le_coe.2 le_top)
  let A : E → E → (E →L[ℂ] E →L[ℂ] E) →L[ℂ] E := fun p q =>
    (ContinuousLinearMap.apply ℂ E q).comp (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p)
  have h1 : ∀ e p q, dbarAt (fun y => dholAt C y e p q) z u =
      dholAt (fun y => dbarAt C y u) z e p q := fun e p q => by
    rw [← dbarAt_dholAt hC2 e u]
    exact dbarAt_clm (A p q) (differentiableAt_dholAt_apply hC2 e) u
  have hAd : ∀ p q, DifferentiableAt ℝ (fun y => C y p q) z := fun p q =>
    ((A p q).restrictScalars ℝ).differentiableAt.comp z hC
  have hCp : ∀ p, DifferentiableAt ℝ (fun y => C y p) z := fun p =>
    ((ContinuousLinearMap.apply ℂ (E →L[ℂ] E) p).restrictScalars ℝ).differentiableAt.comp z hC
  have h2 : ∀ e p q, dbarAt (fun y => C y e (C y p q)) z u =
      dbarAt C z u e (C z p q) + C z e (dbarAt C z u p q) := fun e p q => by
    rw [dbarAt_clm_apply (hCp e) (hAd p q),
      show dbarAt (fun y => C y e) z u = _ from
        dbarAt_clm (ContinuousLinearMap.apply ℂ (E →L[ℂ] E) e) hC u,
      show dbarAt (fun y => C y p q) z u = _ from dbarAt_clm (A p q) hC u]
    rfl
  have hd1 : ∀ e p q, DifferentiableAt ℝ (fun y => dholAt C y e p q) z := fun e p q =>
    ((A p q).restrictScalars ℝ).differentiableAt.comp z (differentiableAt_dholAt_apply hC2 e)
  have hd2 : ∀ e p q, DifferentiableAt ℝ (fun y => C y e (C y p q)) z := fun e p q =>
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).differentiableAt.comp z
      (hCp e)).clm_apply (hAd p q)
  have hb := DFunLike.congr_fun (Filter.EventuallyEq.dbarAt_eq (Filter.eventually_of_mem hn
    fun y hy => hf a y hy b c (w 0))) u
  rw [dbarAt_fun_add (hd1 _ _ _) (hd2 _ _ _), dbarAt_fun_add (hd1 _ _ _) (hd2 _ _ _), add_apply,
    add_apply, h1, h1, h2, h2] at hb
  have hR : ∀ e p q, dholAt (fun y => curvatureInChart Γ a 0 y u) z e ![p, q] =
      dholAt (fun y => dbarAt C y u) z e p q := fun e p q => by
    rw [show (fun y => curvatureInChart Γ a 0 y u) =
        fun y => bilinearTensor E (dbarAt C y u) from rfl,
      dholAt_clm _ (differentiableAt_dbarAt_apply hC2 u)]
    rfl
  have et : ∀ p, (Fin.cons p w : Fin 2 → E) = ![p, w 0] := fun p => by
    funext i; fin_cases i <;> rfl
  have key : ∀ (g : E → HomTensor E 2) (p q s : E), nabla C g z (Fin.cons p ![q, s]) =
      dholAt g z p ![q, s] + C z p (g z ![q, s]) - (g z ![C z p q, s] + g z ![q, C z p s]) :=
    fun g p q s => by
      rw [nabla_apply, Fin.sum_univ_two, Fin.cons_zero, Fin.tail_cons]
      congr 3 <;> (funext i; fin_cases i <;> simp)
  have hv : ∀ p q, curvatureInChart Γ a 0 z u ![p, q] = dbarAt C z u p q := fun _ _ => rfl
  rw [curvatureInChart_succ_apply hΓ hz, et, et, key, key, hR, hR, hv, hv, hv, hv, hv, hv,
    ht a z hz c b, ← sub_eq_zero]
  rw [← sub_eq_zero] at hb
  rw [← hb]
  abel

/-- Without torsion and without curvature of type `(2, 0)` every `R_{n+2}` is totally symmetric. -/
theorem isSymmetric_curvatureInChart (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ)
    (hf : IsFlatTwoZero Γ) (a : X) : ∀ (n : ℕ), ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target, ∀ u : E,
      IsSymmetric (curvatureInChart Γ a n z u)
  | 0, z, hz, u => isSymmetric_curvatureInChart_zero hΓ ht hz u
  | n + 1, z, hz, u => by
    have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz
    refine isSymmetric_of_tail (r := n + 1) (fun b => ?_) fun b c w => ?_
    · rw [curvatureInChart_succ_apply hΓ hz]
      exact isSymmetric_curryLeft_nabla
        ((differentiableAt_curvatureInChart hΓ hz n).clm_apply (differentiableAt_const u))
        (Filter.eventually_of_mem hn fun y hy =>
          isSymmetric_curvatureInChart hΓ ht hf a n y hy u) b
    · cases n with
      | zero => exact nabla_curvature_swap hΓ ht hf hz u b c w
      | succ m =>
        have e : (fun y => curvatureInChart Γ a (m + 1) y u) =ᶠ[𝓝 z]
            nabla (christoffelInChart Γ a) fun y => curvatureInChart Γ a m y u :=
          Filter.eventually_of_mem hn fun y hy => curvatureInChart_succ_apply hΓ hy m u
        have e0 : curvatureInChart Γ a (m + 1) z u =
            nabla (christoffelInChart Γ a) (fun y => curvatureInChart Γ a m y u) z := e.self_of_nhds
        rw [curvatureInChart_succ_apply hΓ hz, nabla, e.dholAt_eq, e0]
        exact nabla_nabla_swap (differentiableAt_christoffelInChart hΓ hz)
          (contDiffAt_curvatureInChart_apply hΓ hz m u) (ht a z hz) (hf a z hz) b c w

/-- Without torsion and without curvature of type `(2, 0)` the forms `R_{n+2}` take values in
`Hom (S^{n+2} T, T)`. -/
theorem isSymmetric_curvatureForm (hΓ : IsConnectionOneZero Γ) (ht : IsTorsionFree Γ)
    (hf : IsFlatTwoZero Γ) (n : ℕ) (x : X) (u : Fin 1 → E) :
    IsSymmetric ((show E [⋀^Fin 1]→L[ℝ] HomTensor E (n + 2) from curvatureForm Γ n x) u) :=
  isSymmetric_curvatureInChart hΓ ht hf x n _ (mem_extChartAt_target x) (u 0)

end FurtherTheory.AtiyahClass

end
