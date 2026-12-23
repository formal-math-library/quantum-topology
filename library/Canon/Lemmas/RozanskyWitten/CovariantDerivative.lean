/-
The covariant derivative of a representative of `Θ`.
-/
import Canon.Lemmas.RozanskyWitten.Symmetry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The covariant derivative of `Θ`

* `RozanskyWitten.nablaInChart σ Γ a`: the covariant derivative, of type `(1, 0)`, of the lowered
  curvature in the chart at `a`; it is a tensor valued one-form of rank four.
* For a symmetric slot its conjugate derivative is, up to a symmetric term, the sum over the three
  pairings of the slots of the contractions of `Θ` with itself.
-/

open scoped ContDiff Topology Manifold
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The value of a tensor on a tuple of vectors, as a function of both. -/
theorem hasFDerivAt_tensorApply
    (p : CovariantTensor (Coord m) r × (Fin r → Coord m)) :
    HasFDerivAt (fun q : CovariantTensor (Coord m) r × (Fin r → Coord m) => q.1 q.2)
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin r => Coord m) ℂ p.2).comp
          (ContinuousLinearMap.fst ℂ _ _) +
        ∑ i, (p.1.toContinuousLinearMap p.2 i).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => Coord m) i).comp
            (ContinuousLinearMap.snd ℂ _ _))) p :=
  (ContinuousLinearMap.fst ℂ (CovariantTensor (Coord m) r)
    (Fin r → Coord m)).hasFDerivAt.continuousMultilinearMap_apply fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => Coord m) i).comp
        (ContinuousLinearMap.snd ℂ (CovariantTensor (Coord m) r)
          (Fin r → Coord m))).hasFDerivAt

variable {f : E → CovariantTensor (Coord m) r} {g : E → Fin r → Coord m} {z : E}

theorem differentiableAt_tensorApply (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun y => f y (g y)) z :=
  DifferentiableAt.comp (g := fun q : CovariantTensor (Coord m) r × (Fin r → Coord m) => q.1 q.2)
    (f := fun y => (f y, g y)) z
    ((hasFDerivAt_tensorApply (f z, g z)).differentiableAt.restrictScalars ℝ) (hf.prodMk hg)

/-- The product rule for `∂̄` of the value of a tensor. -/
theorem dbarAt_tensorApply (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (u : E) :
    dbarAt (fun y => f y (g y)) z u =
      dbarAt f z u (g z) + ∑ i, f z (Function.update (g z) i (dbarAt g z u i)) := by
  have h := hasFDerivAt_tensorApply (f z, g z)
  rw [dbarAt_comp_left (Ψ := fun q : CovariantTensor (Coord m) r × (Fin r → Coord m) => q.1 q.2)
    (f := fun y => (f y, g y)) h.differentiableAt (hf.prodMk hg), h.fderiv, dbarAt_prodMk hf hg]
  simp

/-- The product rule for `∂` of the value of a tensor. -/
theorem dholAt_tensorApply (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (u : E) :
    dholAt (fun y => f y (g y)) z u =
      dholAt f z u (g z) + ∑ i, f z (Function.update (g z) i (dholAt g z u i)) := by
  have h := hasFDerivAt_tensorApply (f z, g z)
  rw [dholAt_comp_left (Ψ := fun q : CovariantTensor (Coord m) r × (Fin r → Coord m) => q.1 q.2)
    (f := fun y => (f y, g y)) h.differentiableAt (hf.prodMk hg), h.fderiv, dholAt_prodMk hf hg]
  simp

/-- The action of a linear map on a tensor as a derivation, as a function of the map. -/
def derivAction (t : CovariantTensor (Coord m) 3) :
    (Coord m →L[ℂ] Coord m) →L[ℂ] CovariantTensor (Coord m) 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ∑ i, t.compContinuousLinearMap fun j =>
        if j = i then A else ContinuousLinearMap.id ℂ (Coord m)
      map_add' := fun A B => by
        ext v
        simp only [sum_apply, add_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : ∀ C : Coord m →L[ℂ] Coord m,
            (fun j => (if j = i then C else ContinuousLinearMap.id ℂ (Coord m)) (v j)) =
              Function.update v i (C (v i)) := fun C => by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [hj]
        rw [e, e, e, add_apply, ContinuousMultilinearMap.map_update_add]
      map_smul' := fun c A => by
        ext v
        simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : ∀ C : Coord m →L[ℂ] Coord m,
            (fun j => (if j = i then C else ContinuousLinearMap.id ℂ (Coord m)) (v j)) =
              Function.update v i (C (v i)) := fun C => by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [hj]
        rw [e, e, smul_apply, ContinuousMultilinearMap.map_update_smul] }

theorem derivAction_apply (t : CovariantTensor (Coord m) 3) (A : Coord m →L[ℂ] Coord m)
    (v : Fin 3 → Coord m) :
    derivAction t A v = ∑ i, t (Function.update v i (A (v i))) := by
  show (∑ i, t.compContinuousLinearMap fun j =>
    if j = i then A else ContinuousLinearMap.id ℂ (Coord m)) v = _
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- The contraction of two tensors of rank three over their first slots. -/
def glueTensor (π : Fin m → Fin m → ℂ) (s t : CovariantTensor (Coord m) 3)
    (v : Fin 4 → Coord m) : ℂ :=
  ∑ p, ∑ q, π p q * (s ![EuclideanSpace.single p (1 : ℂ), v 0, v 1] *
    t ![EuclideanSpace.single q (1 : ℂ), v 2, v 3])

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

variable (σ Γ) in
/-- The covariant derivative of the lowered curvature in the chart at `a`. -/
def nablaValue (a : X) (z u : Coord m) : CovariantTensor (Coord m) 4 :=
  (dholAt (fun y => thetaInChart σ Γ a y u) z -
    (derivAction (thetaInChart σ Γ a z u)).comp (christoffelInChart Γ a z)).uncurryLeft

theorem nablaValue_apply (a : X) (z u : Coord m) (v : Fin 4 → Coord m) :
    nablaValue σ Γ a z u v = dholAt (fun y => thetaInChart σ Γ a y u) z (v 0) (Fin.tail v) -
      ∑ i, thetaInChart σ Γ a z u
        (Function.update (Fin.tail v) i (christoffelInChart Γ a z (v 0) (Fin.tail v i))) := by
  rw [nablaValue, ContinuousLinearMap.uncurryLeft_apply, sub_apply, sub_apply,
    ContinuousLinearMap.comp_apply, derivAction_apply]

variable (σ Γ) in
/-- The covariant derivative of the lowered curvature as a one-form in the chart at `a`. -/
def nablaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) (hΓ : IsConnectionOneZero Γ) (a : X)
    (z : Coord m) : Coord m →L[ℝ] CovariantTensor (Coord m) 4 :=
  haveI := Classical.propDecidable (z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target)
  if h : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target then
    LinearMap.toContinuousLinearMap
      { toFun := nablaValue σ Γ a z
        map_add' := fun u u' => by
          have hd := (contDiffAt_thetaInChart hσ hΓ h).differentiableAt (by simp)
          refine ContinuousMultilinearMap.ext fun v => ?_
          rw [add_apply, nablaValue_apply, nablaValue_apply, nablaValue_apply]
          simp only [map_add, add_apply, dholAt_apply, fderiv_fun_add
            (hd.clm_apply (differentiableAt_const u)) (hd.clm_apply (differentiableAt_const u')),
            smul_apply, sub_apply, Finset.sum_add_distrib]
          simp only [smul_eq_mul]
          ring
        map_smul' := fun c u => by
          have hd := (contDiffAt_thetaInChart hσ hΓ h).differentiableAt (by simp)
          refine ContinuousMultilinearMap.ext fun v => ?_
          rw [RingHom.id_apply, smul_apply, nablaValue_apply, nablaValue_apply]
          simp only [map_smul, smul_apply, dholAt_apply, fderiv_fun_const_smul
            (hd.clm_apply (differentiableAt_const u)), sub_apply, ← Finset.smul_sum]
          simp only [smul_eq_mul, Complex.real_smul]
          ring }
  else 0

theorem nablaInChart_apply (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u : Coord m) :
    nablaInChart σ Γ hσ hΓ a z u = nablaValue σ Γ a z u := by
  rw [nablaInChart, dif_pos hz]
  rfl

theorem nablaInChart_I_smul (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) (u : Coord m) :
    nablaInChart σ Γ hσ hΓ a z (I • u) = -(I • nablaInChart σ Γ hσ hΓ a z u) := by
  have hd := (contDiffAt_thetaInChart hσ hΓ hz).differentiableAt (by simp)
  have e : (fun y => thetaInChart σ Γ a y (I • u)) =
      fun y => ((-I) • ContinuousLinearMap.id ℂ (CovariantTensor (Coord m) 3))
        (thetaInChart σ Γ a y u) := by
    funext y
    rw [thetaInChart_I_smul]
    simp
  rw [nablaInChart_apply hσ hΓ hz, nablaInChart_apply hσ hΓ hz]
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [neg_apply, smul_apply, nablaValue_apply, nablaValue_apply, e,
    dholAt_clm _ (hd.clm_apply (differentiableAt_const u)), thetaInChart_I_smul]
  simp only [smul_apply, ContinuousLinearMap.id_apply, neg_apply,
    Finset.sum_neg_distrib, smul_eq_mul, neg_smul, ← Finset.mul_sum]
  ring

theorem contDiffOn_nablaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) (a : X) :
    ContDiffOn ℝ ∞ (nablaInChart σ Γ hσ hΓ a) (extChartAt 𝓘(ℂ, Coord m) a).target := by
  have ho := isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) a
  have hθ : ContDiffOn ℝ ∞ (thetaInChart σ Γ a) (extChartAt 𝓘(ℂ, Coord m) a).target := fun _ hz =>
    (contDiffAt_thetaInChart hσ hΓ hz).contDiffWithinAt
  have hC : ContDiffOn ℝ ∞ (christoffelInChart Γ a) (extChartAt 𝓘(ℂ, Coord m) a).target := hΓ a
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_tensor fun l => ?_
  refine ContDiffOn.congr (f := fun y => (2 : ℂ)⁻¹ *
      (fderiv ℝ (fun x => thetaInChart σ Γ a x u) y (EuclideanSpace.single (l 0) 1)
          (Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ)) -
        I * fderiv ℝ (fun x => thetaInChart σ Γ a x u) y (I • EuclideanSpace.single (l 0) 1)
          (Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ))) -
      ∑ i, thetaInChart σ Γ a y u (Function.update
        (Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ)) i
        (christoffelInChart Γ a y (EuclideanSpace.single (l 0) 1)
          ((Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ)) i)))) ?_ fun y hy => by
    rw [nablaInChart_apply hσ hΓ hy, nablaValue_apply, dholAt_apply]
    simp [Fin.tail]
  have hDf := (hθ.clm_apply (contDiffOn_const (c := u))).fderiv_of_isOpen (m := ∞) ho (by simp)
  have hev : ∀ e : Coord m, ContDiffOn ℝ ∞ (fun y => fderiv ℝ
      (fun x => thetaInChart σ Γ a x u) y e
        (Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ)))
      (extChartAt 𝓘(ℂ, Coord m) a).target := fun e =>
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ
      (Fin.tail fun q => EuclideanSpace.single (l q) (1 : ℂ))).restrictScalars
        ℝ).contDiff.comp_contDiffOn (hDf.clm_apply contDiffOn_const)
  refine (contDiffOn_const.mul ((hev _).sub (contDiffOn_const.mul (hev _)))).sub
    (ContDiffOn.sum fun i _ => ?_)
  let e := fun q => EuclideanSpace.single (l q) (1 : ℂ)
  have hR := ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ))
  have hw : ContDiffOn ℝ ∞ (fun y => christoffelInChart Γ a y (e 0) (Fin.tail e i))
      (extChartAt 𝓘(ℂ, Coord m) a).target :=
    ((ContinuousLinearMap.apply ℂ (Coord m) (Fin.tail e i)).comp
      (ContinuousLinearMap.apply ℂ (Coord m →L[ℂ] Coord m) (e 0))).restrictScalars
        ℝ |>.contDiff.comp_contDiffOn hC
  let B : CovariantTensor (Coord m) 3 →L[ℂ] Coord m →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun t => t.toContinuousLinearMap (Fin.tail e) i
        map_add' := fun s t => by ext w; rfl
        map_smul' := fun c t => by ext w; rfl }
  exact ((ContinuousLinearMap.restrictScalarsL ℂ (Coord m) ℂ ℝ ℝ).contDiff.comp_contDiffOn
    ((B.restrictScalars ℝ).contDiff.comp_contDiffOn (hθ.clm_apply contDiffOn_const))).clm_apply hw

theorem nablaInChart_eq_chartChange (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a b : X} {z : Coord m}
    (hz : z ∈ chartOverlap (E := Coord m) a b) (u : Coord m) (v : Fin 4 → Coord m) :
    nablaInChart σ Γ hσ hΓ a z u v = nablaInChart σ Γ hσ hΓ b (chartChange a b z)
      (chartChangeDeriv a b z u) fun i => chartChangeDeriv a b z (v i) := by
  have hb := chartChange_mem_overlap hz
  rw [nablaInChart_apply hσ hΓ hz.1, nablaInChart_apply hσ hΓ hb.1, nablaValue_apply,
    nablaValue_apply]
  let w := Fin.tail v
  let J := chartChangeDeriv a b z
  have hθa := (contDiffAt_thetaInChart hσ hΓ hz.1).differentiableAt (by simp)
  have hθb := (contDiffAt_thetaInChart hσ hΓ hb.1).differentiableAt (by simp)
  have hgC := (contDiffAt_chartChange hz).differentiableAt (by simp)
  have hJC := (contDiffAt_chartDeriv hz).differentiableAt (by simp)
  have e2 : fderiv ℂ (fderiv ℂ (chartChange a b)) z = fderiv ℂ (chartChangeDeriv a b) z :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hz) fun _ hy => fderiv_chartChange hy)
  let f : Coord m → CovariantTensor (Coord m) 3 := fun y =>
    thetaInChart σ Γ b (chartChange a b y) (chartChangeDeriv a b y u)
  let g : Coord m → Fin 3 → Coord m := fun y i => chartChangeDeriv a b y (w i)
  have hgw : DifferentiableAt ℂ g z :=
    differentiableAt_pi.2 fun i => hJC.clm_apply (differentiableAt_const _)
  have hcomp : DifferentiableAt ℝ (fun y => thetaInChart σ Γ b (chartChange a b y)) z :=
    hθb.comp z (hgC.restrictScalars ℝ)
  have hJu : DifferentiableAt ℝ (fun y => chartChangeDeriv a b y u) z :=
    (hJC.clm_apply (differentiableAt_const u)).restrictScalars ℝ
  have hf : DifferentiableAt ℝ f z := hcomp.clm_apply hJu
  have hdu : ∀ e : Coord m, fderiv ℝ (fun y => chartChangeDeriv a b y u) z e =
      fderiv ℂ (chartChangeDeriv a b) z e u := fun e => by
    rw [(hJC.clm_apply (differentiableAt_const u)).fderiv_restrictScalars ℝ,
      (hJC.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).fderiv]
    simp
  have hdf : ∀ e : Coord m, dholAt f z e =
      dholAt (fun y => thetaInChart σ Γ b y (J u)) (chartChange a b z) (J e) := fun e => by
    have h := (hcomp.hasFDerivAt.clm_apply hJu.hasFDerivAt).fderiv
    have h1 : ∀ e', fderiv ℝ (fun y => thetaInChart σ Γ b (chartChange a b y)) z e' =
        fderiv ℝ (thetaInChart σ Γ b) (chartChange a b z) (J e') := fun e' => by
      rw [fderiv_fun_comp z hθb (hgC.restrictScalars ℝ), hgC.fderiv_restrictScalars ℝ,
        fderiv_chartChange hz]
      rfl
    have h2 : ∀ e', fderiv ℝ (fun y => thetaInChart σ Γ b y (J u)) (chartChange a b z) e' =
        fderiv ℝ (thetaInChart σ Γ b) (chartChange a b z) e' (J u) := fun e' => by
      rw [(hθb.hasFDerivAt.clm_apply (hasFDerivAt_const (J u) (chartChange a b z))).fderiv]
      simp
    rw [dholAt_apply, dholAt_apply, h2, h2]
    simp only [f, h, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      hdu, h1, map_smul, smul_apply, thetaInChart_I_smul, smul_add, smul_neg, smul_smul,
      Complex.I_mul_I, neg_smul, one_smul]
    simp only [J]
    module
  have e : (fun y => thetaInChart σ Γ a y u w) =ᶠ[𝓝 z] fun y => f y (g y) :=
    Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy =>
      thetaInChart_eq_chartChange hΓ hy u w
  have hdg : ∀ (e' : Coord m) (i : Fin 3),
      dholAt g z e' i = fderiv ℂ (fderiv ℂ (chartChange a b)) z e' (w i) := fun e' i => by
    rw [dholAt_eq_fderiv hgw,
      fderiv_pi fun i => hJC.clm_apply (differentiableAt_const (w i)), ContinuousLinearMap.pi_apply,
      (hJC.hasFDerivAt.clm_apply (hasFDerivAt_const (w i) z)).fderiv, e2]
    simp
  have h0 : dholAt (fun y => thetaInChart σ Γ a y u) z (v 0) w =
      dholAt (fun y => thetaInChart σ Γ b y (J u)) (chartChange a b z) (J (v 0)) (g z) +
        ∑ i, thetaInChart σ Γ b (chartChange a b z) (J u)
          (Function.update (g z) i (fderiv ℂ (fderiv ℂ (chartChange a b)) z (v 0) (w i))) := by
    have hl := dholAt_clm (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ w)
      (hθa.clm_apply (differentiableAt_const u)) (v 0)
    simp only [ContinuousMultilinearMap.apply_apply] at hl
    rw [← hl, e.dholAt_eq, dholAt_tensorApply hf (hgw.restrictScalars ℝ), hdf]
    simp only [hdg]
    rfl
  have hC : ∀ i : Fin 3, J (christoffelInChart Γ a z (v 0) (w i)) =
      fderiv ℂ (fderiv ℂ (chartChange a b)) z (v 0) (w i) +
        christoffelInChart Γ b (chartChange a b z) (J (v 0)) (J (w i)) := fun i => by
    rw [christoffelInChart_eq_chartChange Γ hz]
    exact chartDeriv_inv' hz _
  have h1 : ∀ i : Fin 3, thetaInChart σ Γ a z u
      (Function.update w i (christoffelInChart Γ a z (v 0) (w i))) =
      thetaInChart σ Γ b (chartChange a b z) (J u)
          (Function.update (g z) i (fderiv ℂ (fderiv ℂ (chartChange a b)) z (v 0) (w i))) +
        thetaInChart σ Γ b (chartChange a b z) (J u)
          (Function.update (g z) i
            (christoffelInChart Γ b (chartChange a b z) (J (v 0)) (J (w i)))) := fun i => by
    rw [thetaInChart_eq_chartChange hΓ hz, ← ContinuousMultilinearMap.map_update_add, ← hC]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [J]
    · simp [hj, g]
  rw [show Fin.tail v = w from rfl, h0, Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_add_distrib]
  show _ = dholAt (fun y => thetaInChart σ Γ b y (J u)) (chartChange a b z) (J (v 0)) (g z) - _
  have et : (Fin.tail fun i => chartChangeDeriv a b z (v i)) = fun i : Fin 3 => chartChangeDeriv a b z (w i) :=
    rfl
  simp only [J, g, et]
  simp only [w, Fin.tail]
  ring

/-- The conjugate derivative of the covariant derivative is, up to a symmetric term, the sum of
the three contractions of the lowered curvature with itself. -/
theorem exists_symm_dbarAt_nablaInChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target)
    (hsym : ∀ (u : Coord m) (p : Equiv.Perm (Fin 3)) (v : Fin 3 → Coord m),
      thetaInChart σ Γ a z u (v ∘ p) = thetaInChart σ Γ a z u v) :
    ∃ S : Coord m → Coord m → (Fin 4 → Coord m) → ℂ, (∀ u w v, S u w v = S w u v) ∧
      ∀ u w (v : Fin 4 → Coord m), dbarAt (nablaInChart σ Γ hσ hΓ a) z u w v =
        S u w v + (glueTensor (bivectorInChart σ a z) (thetaInChart σ Γ a z u)
              (thetaInChart σ Γ a z w) v +
            glueTensor (bivectorInChart σ a z) (thetaInChart σ Γ a z u)
              (thetaInChart σ Γ a z w) ![v 0, v 2, v 1, v 3] +
            glueTensor (bivectorInChart σ a z) (thetaInChart σ Γ a z u)
              (thetaInChart σ Γ a z w) ![v 0, v 3, v 2, v 1]) := by
  have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) a).mem_nhds hz
  have hθ := contDiffAt_thetaInChart hσ hΓ hz
  have hθd := hθ.differentiableAt (by simp)
  refine ⟨fun u w v =>
    dholAt (fun y => dbarAt (thetaInChart σ Γ a) y u w) z (v 0) (Fin.tail v) -
      ∑ i, dbarAt (thetaInChart σ Γ a) z u w
        (Function.update (Fin.tail v) i (christoffelInChart Γ a z (v 0) (Fin.tail v i))),
    fun u w v => ?_, fun u w v => ?_⟩
  · dsimp only
    rw [Filter.EventuallyEq.dholAt_eq (f := fun y => dbarAt (thetaInChart σ Γ a) y u w)
      (g := fun y => dbarAt (thetaInChart σ Γ a) y w u) (Filter.eventually_of_mem hn fun y hy =>
        dbarAt_thetaInChart_symm hσ hΓ hy u w), dbarAt_thetaInChart_symm hσ hΓ hz u w]
  have hN := ((contDiffOn_nablaInChart hσ hΓ a).contDiffAt hn).differentiableAt (by simp)
  have hl := dbarAt_clm (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => Coord m) ℂ v)
    (hN.clm_apply (differentiableAt_const w)) u
  simp only [ContinuousMultilinearMap.apply_apply] at hl
  rw [dbarAt_apply_const hN, ← hl, Filter.EventuallyEq.dbarAt_eq
    (Filter.eventually_of_mem hn fun y hy => show nablaInChart σ Γ hσ hΓ a y w v = _ by
      rw [nablaInChart_apply hσ hΓ hy, nablaValue_apply])]
  have hθw : ContDiffAt ℝ 2 (fun y => thetaInChart σ Γ a y w) z :=
    ((hθ.of_le (WithTop.coe_le_coe.2 le_top)).clm_apply contDiffAt_const)
  have hd1 := differentiableAt_dholAt_apply hθw (v 0)
  have hA : DifferentiableAt ℝ
      (fun y => dholAt (fun x => thetaInChart σ Γ a x w) y (v 0) (Fin.tail v)) z :=
    differentiableAt_tensorApply hd1 (differentiableAt_const _)
  have hCd : ∀ i, DifferentiableAt ℝ (fun y =>
      christoffelInChart Γ a y (v 0) (Fin.tail v i)) z := fun i =>
    (((ContinuousLinearMap.apply ℂ (Coord m) (Fin.tail v i)).comp
      (ContinuousLinearMap.apply ℂ (Coord m →L[ℂ] Coord m)
        (v 0))).differentiableAt.restrictScalars ℝ).comp z
        ((contDiffAt_christoffel hΓ hz).differentiableAt (by simp))
  have hupd : ∀ i, DifferentiableAt ℝ (fun y => Function.update (Fin.tail v) i
      (christoffelInChart Γ a y (v 0) (Fin.tail v i))) z := fun i =>
    differentiableAt_pi.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hCd j
      · simp [hj]
  have hB : ∀ i, DifferentiableAt ℝ (fun y => thetaInChart σ Γ a y w (Function.update (Fin.tail v) i
      (christoffelInChart Γ a y (v 0) (Fin.tail v i)))) z := fun i =>
    differentiableAt_tensorApply (hθd.clm_apply (differentiableAt_const w)) (hupd i)
  have hsub : dbarAt (fun y =>
      dholAt (fun x => thetaInChart σ Γ a x w) y (v 0) (Fin.tail v) -
        ∑ i, thetaInChart σ Γ a y w (Function.update (Fin.tail v) i
          (christoffelInChart Γ a y (v 0) (Fin.tail v i)))) z u =
      dbarAt (fun y => dholAt (fun x => thetaInChart σ Γ a x w) y (v 0) (Fin.tail v)) z u -
        ∑ i, dbarAt (fun y => thetaInChart σ Γ a y w (Function.update (Fin.tail v) i
          (christoffelInChart Γ a y (v 0) (Fin.tail v i)))) z u := by
    simp only [dbarAt_apply, fderiv_fun_sub hA (DifferentiableAt.fun_sum fun i _ => hB i),
      fderiv_fun_sum fun i _ => hB i, sub_apply, sum_apply, Finset.smul_sum,
      smul_sub, smul_add, Finset.sum_add_distrib]
    abel
  have hA' : dbarAt (fun y => dholAt (fun x => thetaInChart σ Γ a x w) y (v 0) (Fin.tail v)) z u =
      dholAt (fun y => dbarAt (thetaInChart σ Γ a) y u w) z (v 0) (Fin.tail v) := by
    have h := dbarAt_clm (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ
      (Fin.tail v)) hd1 u
    simp only [ContinuousMultilinearMap.apply_apply] at h
    rw [h, dbarAt_dholAt hθw, Filter.EventuallyEq.dholAt_eq
      (f := fun y => dbarAt (fun x => thetaInChart σ Γ a x w) y u)
      (g := fun y => dbarAt (thetaInChart σ Γ a) y u w) (Filter.eventually_of_mem hn fun y hy =>
        (dbarAt_apply_const ((contDiffAt_thetaInChart hσ hΓ hy).differentiableAt (by simp))
          u w).symm)]
  have hB' : ∀ i, dbarAt (fun y => thetaInChart σ Γ a y w (Function.update (Fin.tail v) i
      (christoffelInChart Γ a y (v 0) (Fin.tail v i)))) z u =
      dbarAt (thetaInChart σ Γ a) z u w (Function.update (Fin.tail v) i
          (christoffelInChart Γ a z (v 0) (Fin.tail v i))) +
        thetaInChart σ Γ a z w (Function.update (Fin.tail v) i
          (dbarAt (christoffelInChart Γ a) z u (v 0) (Fin.tail v i))) := fun i => by
    rw [dbarAt_tensorApply (hθd.clm_apply (differentiableAt_const w)) (hupd i),
      ← dbarAt_apply_const hθd, Finset.sum_eq_single i]
    · congr 2
      rw [Function.update_idem, dbarAt_pi_apply (hupd i)]
      congr 1
      simp only [Function.update_self]
      exact dbarAt_clm ((ContinuousLinearMap.apply ℂ (Coord m) (Fin.tail v i)).comp
        (ContinuousLinearMap.apply ℂ (Coord m →L[ℂ] Coord m) (v 0)))
        ((contDiffAt_christoffel hΓ hz).differentiableAt (by simp)) u
    · intro j _ hj
      refine (thetaInChart σ Γ a z w).map_coord_zero j ?_
      rw [Function.update_self, dbarAt_pi_apply (hupd i)]
      simp only [Function.update_of_ne hj]
      rw [dbarAt_const]
      rfl
    · simp
  rw [hsub, hA', Finset.sum_congr rfl fun i _ => hB' i, Finset.sum_add_distrib]
  have key : ∀ (i : Fin 3) (c d : Coord m),
      (∀ R, ∃ p : Equiv.Perm (Fin 3), Function.update (Fin.tail v) i R = ![R, c, d] ∘ p) →
      thetaInChart σ Γ a z w (Function.update (Fin.tail v) i
          (dbarAt (christoffelInChart Γ a) z u (v 0) (Fin.tail v i))) =
        -glueTensor (bivectorInChart σ a z) (thetaInChart σ Γ a z u) (thetaInChart σ Γ a z w)
          ![v 0, Fin.tail v i, c, d] := fun i c d hperm => by
    obtain ⟨p, hp⟩ := hperm (dbarAt (christoffelInChart Γ a) z u (v 0) (Fin.tail v i))
    rw [hp, hsym]
    have hR := eq_sum_bivector (isUnit_det_twoFormInChart hσ hz)
      (dbarAt (christoffelInChart Γ a) z u (v 0) (Fin.tail v i))
    have hlin : ∀ R, thetaInChart σ Γ a z w ![R, c, d] =
        (thetaInChart σ Γ a z w).toContinuousLinearMap ![0, c, d] 0 R := fun R => by
      show _ = thetaInChart σ Γ a z w (Function.update _ 0 R)
      congr 1
      funext j
      fin_cases j <;> simp
    rw [hlin]
    nth_rewrite 1 [hR]
    rw [map_sum, glueTensor, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, ← hlin, smul_eq_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [thetaInChart_apply a z u]
    show bivectorInChart σ a z q p' * _ * _ = _
    rw [bivectorInChart_antisymm a z p' q]
    simp
    ring
  rw [Fin.sum_univ_three (f := fun i => thetaInChart σ Γ a z w (Function.update (Fin.tail v) i
      (dbarAt (christoffelInChart Γ a) z u (v 0) (Fin.tail v i)))),
    key 0 (v 2) (v 3) fun R => ⟨1, by funext j; fin_cases j <;> rfl⟩,
    key 1 (v 1) (v 3) fun R => ⟨Equiv.swap 0 1, by funext j; fin_cases j <;> rfl⟩,
    key 2 (v 2) (v 1) fun R => ⟨Equiv.swap 0 2, by funext j; fin_cases j <;> rfl⟩]
  have e0 : ![v 0, Fin.tail v 0, v 2, v 3] = v := by funext j; fin_cases j <;> rfl
  rw [e0]
  show _ = _ + (_ + glueTensor _ _ _ ![v 0, Fin.tail v 1, v 1, v 3] +
    glueTensor _ _ _ ![v 0, Fin.tail v 2, v 2, v 1])
  ring

end RozanskyWitten

end
