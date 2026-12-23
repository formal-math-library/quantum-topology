/-
The degree of spinors along a path and the zeros of the path.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ZeroSum
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.ChargeBetween
import Canon.Lemmas.SeibergWitten.SpinorFlow.CylinderAtlas
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Zeros
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderCharge

/-!
# Regular zeros of a path of spinors

The spinors without zeros at the ends of a path give flat connections, and the difference of their
Chern-Simons invariants, which is that of the degrees, is the charge of a connection on the product
with the line. The charge counts the zeros of the path.

## Main results

* `SeibergWitten.SpinorFlow.jacobianSign_eq`: the sign of a zero by the frame.
* `SeibergWitten.SpinorFlow.finsum_sign_eq`: the number of zeros.
-/

open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame gaugeGroup Form chernSimons chernSimons_gaugeTransform
  isConnection_gaugeTransform isConnection_trivial)
open Module Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP hiding gaugeGroup
open FurtherProofs
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- A quaternion as its real part and a vector of space. -/
def realAndVector : ℍ[ℝ] ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun q := (q.re, !₂[q.imI, q.imJ, q.imK])
  invFun p := ⟨p.1, p.2 0, p.2 1, p.2 2⟩
  map_add' p q := Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  map_smul' c q := Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  left_inv q := rfl
  right_inv p := Prod.ext rfl (by ext i; fin_cases i <;> rfl)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

theorem contMDiffAt_cylinderChart {p q : ℝ × M} (hq : q ∈ (cylinderChart e p).source) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ (cylinderChart e p) q :=
  contMDiffAt_fst.prodMk_space ((contMDiffAt_frameChart e
    ((mem_frameChart_source e).1 hq.2).1).comp q contMDiffAt_snd)

theorem contMDiffAt_cylinderChart_symm {p q : ℝ × M} (hq : q ∈ (cylinderChart e p).source) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (cylinderChart e p).symm (cylinderChart e p q) :=
  contDiff_fst.contDiffAt.contMDiffAt.prodMk
    ((contMDiffAt_frameChart_symm e ((mem_frameChart_source e).1 hq.2).1).comp
      (cylinderChart e p q) contDiff_snd.contDiffAt.contMDiffAt)

theorem frameDeriv_cylinderChart_self (p : ℝ × M) (l : Fin 4) :
    frameDeriv (cylinderFrame e.toFun) l (cylinderChart e p) p =
      (quaternionBasis.map realAndVector) l := by
  have h1 := (contMDiffAt_cylinderChart e
    ((isOrientedAtlas_cylinderChart e).mem_source p)).mdifferentiableAt (by simp)
  have h2 (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ⇑((quaternionBasis.map realAndVector).repr x) =
      ![x.1, x.2 0, x.2 1, x.2 2] := coe_quaternionBasis_repr (realAndVector.symm x)
  refine Fin.cases ?_ (fun i => ?_) l
  · rw [frameDeriv_cylinderFrame_zero h1]
    refine ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (frameChart e p.2 p.2))).deriv.trans
      (Eq.symm ?_)
    refine Basis.apply_eq_iff.2 (Finsupp.ext fun j => ?_)
    rw [h2]
    fin_cases j <;> simp
  · rw [frameDeriv_cylinderFrame_succ h1]
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (fun y => cylinderChart e p (p.1, y)) p.2 :=
      (contMDiffAt_const.prodMk_space (contMDiffAt_frameChart e
        (mem_chart_source _ p.2))).mdifferentiableAt (n := ∞) (by simp)
    have h4 := (frameDeriv_clm_apply e.toFun i (ContinuousLinearMap.fst ℝ ℝ _) h3).symm.trans
      (frameDeriv_fun_const e.toFun i p.1 p.2)
    have h5 := (frameDeriv_clm_apply e.toFun i (ContinuousLinearMap.snd ℝ ℝ _) h3).symm.trans
      (frameDeriv_frameChart_self e p.2 i)
    refine (Prod.ext (y := ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i)) h4 h5).trans
      (Eq.symm (Basis.apply_eq_iff.2 (Finsupp.ext fun j => ?_)))
    rw [h2]
    fin_cases i <;> fin_cases j <;> simp

/-- The sign of a zero is that of the determinant of the derivatives along the line and the
frame. -/
theorem jacobianSign_eq {v : ℝ × M → ℍ[ℝ]} {p : ℝ × M}
    (hv : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) v p) :
    SignedZeros.jacobianSign (cylinderChart e) (fun p => realAndVector (v p)) p =
      SignType.sign (quaternionBasis.det fun l => frameDeriv (cylinderFrame e.toFun) l v p) := by
  have h1 := (isOrientedAtlas_cylinderChart e).mem_source p
  let T : ℍ[ℝ] →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap realAndVector
  have h2 (l : Fin 4) : realAndVector (frameDeriv (cylinderFrame e.toFun) l v p) =
      (fderiv ℝ ((fun p => realAndVector (v p)) ∘ (cylinderChart e p).symm) (cylinderChart e p p) :
        _ →ₗ[ℝ] _) ((quaternionBasis.map realAndVector) l) := by
    rw [← frameDeriv_cylinderChart_self e p]
    refine (frameDeriv_clm_apply _ l T hv).symm.trans ?_
    refine mfderiv_eq_fderiv_comp_symm h1
      ((contMDiffAt_cylinderChart e h1).mdifferentiableAt (by simp))
      ((contMDiffAt_cylinderChart_symm e h1).mdifferentiableAt (by simp)) ?_ _
    exact T.differentiableAt.mdifferentiableAt.comp p hv
  have h3 := Basis.det_map quaternionBasis realAndVector
    fun l => realAndVector (frameDeriv (cylinderFrame e.toFun) l v p)
  simp only [Function.comp_def, LinearEquiv.symm_apply_apply] at h3
  rw [← h3]
  simp only [h2]
  rw [SignedZeros.jacobianSign]
  refine congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) ?_
  refine Eq.symm ((Basis.det_comp _ _ _).trans ?_)
  rw [Basis.det_self, mul_one]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The cylinder as a product with the line. -/
private theorem isProductPart : IsProductPart Unit e.toFun (cylinderFrame e.toFun) univ Prod.fst
    (fun _ => 1) (OpenPartialHomeomorph.refl (ℝ × M)) where
  source_eq := univ_prod_univ.symm
  target_eq := rfl
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  contMDiff_turn _ _ := contMDiff_const
  turn_mem _ := one_mem _
  mfderiv_eq p i _ := (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ).prod (𝓡 3))) _).trans (by
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl)
  height _ _ := rfl
  smul _ _ _ _ := rfl

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The charge of a path of connections which is constant and flat for `t ≤ 0` and for `t ≥ 1`. -/
private theorem charge_eq {C : ℝ → Form M} (hC : IsConnectionPath (𝓡 3) (1 : Unit → ℍ[ℝ]) C)
    (h0 : ∀ t ≤ 0, C t = C 0) (h1 : ∀ t ≥ 1, C t = C 1)
    (hf : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ i k y, PropertyP.curvature e.isFrame (C t) i k y = 0) :
    Integrable (energyDensity (isLocalFrameOn_cylinderFrame e.isFrame)
      (Fin.cons 0 fun i p => C p.1 i p.2)) (frameVolume (cylinderFrame e.toFun)) ∧
    charge (isLocalFrameOn_cylinderFrame e.isFrame) (Fin.cons 0 fun i p => C p.1 i p.2) =
      chernSimons e (C 1) - chernSimons e (C 0) := by
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  have := isLocallyFiniteMeasure_frameVolume he
  let B : Fin 4 → ℝ × M → ℍ[ℝ] := Fin.cons 0 fun i p => C p.1 i p.2
  have hB : IsConnectionOver (𝓡 3) (1 : Unit → ℍ[ℝ]) univ B :=
    { contMDiffAt := fun i p _ => Fin.cases contMDiffAt_const (fun i => hC.contMDiff i p) i
      re_eq_zero := fun i p _ => Fin.cases rfl (fun i => (hC.isConnection p.1 i).2.1 p.2) i
      smul := fun i g t y _ => Fin.cases (by simp [B])
        (fun i => (hC.isConnection t i).2.2 g y) i }
  have hBs (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (B i) := fun p =>
    hB.contMDiffAt i p (mem_univ _)
  have h2 (t : ℝ) (i : Fin 3) (y : M) :
      PropertyP.curvature he B 0 i.succ (t, y) = deriv (fun s => C s i y) t := by
    rw [curvature_cylinderFrame_zero_succ e.isFrame hBs]
    have h3 : covDeriv e.toFun (fun i y => B i.succ (t, y)) (fun y => B 0 (t, y)) i y = 0 := by
      rw [covDeriv, show (fun y => B 0 (t, y)) = fun _ => (0 : ℍ[ℝ]) from rfl, frameDeriv_fun_const]
      simp [B, Ring.lie_def]
    rw [h3, sub_zero]
    rfl
  have h3 (p : ℝ × M) (hp : p.1 ∉ Icc (0 : ℝ) 1) (i : Fin 3) :
      PropertyP.curvature he B 0 i.succ p = 0 := by
    rw [h2]
    rcases lt_or_ge p.1 0 with h | h
    · refine EventuallyEq.deriv_eq (f := fun _ => C 0 i p.2) ?_ |>.trans (deriv_const _ _)
      filter_upwards [gt_mem_nhds h] with t ht using by rw [h0 t ht.le]
    · refine EventuallyEq.deriv_eq (f := fun _ => C 1 i p.2) ?_ |>.trans (deriv_const _ _)
      filter_upwards [lt_mem_nhds (not_le.1 fun h' => hp ⟨h, h'⟩)] with t ht
      rw [h1 t ht.le]
  have h4 (p : ℝ × M) (hp : p.1 ∉ Icc (0 : ℝ) 1) (i k : Fin 3) :
      PropertyP.curvature he B i.succ k.succ p = 0 :=
    (curvature_cylinderFrame_succ_succ e.isFrame hBs i k p.1 p.2).trans
      (hf p.1 (fun h => hp (Ioo_subset_Icc_self h)) i k p.2)
  have hc : IsConnection (𝓘(ℝ, ℝ).prod (𝓡 3)) (1 : Unit → ℍ[ℝ]) B := fun i => ⟨hBs i,
    fun p => hB.re_eq_zero i p (mem_univ _), fun g p => hB.smul i g p.1 p.2 (mem_univ _)⟩
  have hi : Integrable (energyDensity he B) (frameVolume (cylinderFrame e.toFun)) := by
    refine hc.continuous_energyDensity.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))
      fun p hp => ?_)
    simp [energyDensity, h3 p fun h => hp ⟨h, mem_univ _⟩, h4 p fun h => hp ⟨h, mem_univ _⟩]
  refine ⟨hi, ?_⟩
  have h5 := hB.integral_chargeDensity_eq_chernSimons (u := fun _ => 1) (C := C)
    (a := -1) (b := 2) (fun _ => one_mem _) hC (fun t => (gaugeTransform_one _).symm)
    (fun t i y => by simpa [FarTopology.InstantonClosed.formVelocity] using (h2 t i y).symm)
    (by norm_num)
  have h6 (p : ℝ × M) (hp : p ∉ Prod.fst ⁻¹' Ioc (-1 : ℝ) 2) : chargeDensity he B p = 0 := by
    have h7 := h3 p fun h => hp ⟨lt_of_lt_of_le (by norm_num) h.1, h.2.trans one_le_two⟩
    simp [chargeDensity, h7]
  have h7 := ((isProductPart e).setIntegral_eq e.isFrame he
    (measurableSet_Ioc (a := (-1 : ℝ)) (b := 2)) (subset_univ _)
    measurable_fst (hi.mono' hc.continuous_chargeDensity.aestronglyMeasurable
      (ae_of_all _ fun p => abs_chargeDensity_le he B p)).integrableOn).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h6] at h7
  rw [intervalIntegral.integral_of_le (by norm_num)] at h5
  change charge he B = _
  rw [charge, h7]
  refine (congrArg _ h5).trans ?_
  rw [h0 (-1) (by norm_num), h1 2 (by norm_num), inv_mul_cancel_left₀ (by positivity)]

/-- **The zeros of a path of spinors**, counted with signs, are as many as the degree grows. -/
theorem finsum_sign_eq {v : ℝ × M → ℍ[ℝ]} {φ : Bool → M → ℍ[ℝ]}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hφ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ b)) (hφ0 : ∀ b y, φ b y ≠ 0)
    (hv0 : ∀ p : ℝ × M, p.1 ≤ 0 → v p = φ false p.2)
    (hv1 : ∀ p : ℝ × M, 1 ≤ p.1 → v p = φ true p.2)
    (hr : ∀ p, IsRegularAt (𝓘(ℝ, ℝ).prod (𝓡 3)) v p) :
    ∑ᶠ p ∈ {p | v p = 0}, (SignType.sign
      (quaternionBasis.det fun l => frameDeriv (cylinderFrame e.toFun) l v p) : ℝ) =
      spinorDegree e (φ true) - spinorDegree e (φ false) := by
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  let u : Bool → M → ℍ[ℝ] := fun b y => ‖φ b y‖⁻¹ • φ b y
  have hu (b : Bool) : u b ∈ gaugeGroup M :=
    ⟨fun y => (((contDiffAt_norm ℝ (hφ0 b y)).contMDiffAt.comp y (hφ b y)).inv₀
      (norm_ne_zero_iff.2 (hφ0 b y))).smul (hφ b y), fun y => norm_smul_inv_norm (hφ0 b y)⟩
  have hz : IsConnection (𝓡 3) (1 : Unit → ℍ[ℝ]) (0 : Form M) := fun i =>
    ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  -- the flat connections at the ends and a path between them
  let g : Bool → Form M := fun b => gaugeTransform e.toFun (u b) 0
  have hg (b : Bool) : IsConnection (𝓡 3) (1 : Unit → ℍ[ℝ]) (g b) := fun i =>
    ⟨(isConnection_gaugeTransform e (hu b) isConnection_trivial i).1,
      (isConnection_gaugeTransform e (hu b) isConnection_trivial i).2, fun _ _ => by simp⟩
  have hgf (b : Bool) (i k : Fin 3) (y : M) :
      PropertyP.curvature e.isFrame (g b) i k y = 0 := by
    rw [curvature_gaugeTransform e.isFrame (hu b).1
      (fun y => norm_ne_zero_iff.1 (((hu b).2 y).symm ▸ one_ne_zero)) fun i => (hz i).1,
      PropertyP.curvature_zero, mul_zero, zero_mul]
  let C : ℝ → Form M := fun t => g false + Real.smoothTransition t • (g true - g false)
  have hC0 (t : ℝ) (ht : t ≤ 0) : C t = g false := by
    simp [C, Real.smoothTransition.zero_of_nonpos ht]
  have hC1 (t : ℝ) (ht : 1 ≤ t) : C t = g true := by
    simp [C, Real.smoothTransition.one_of_one_le ht]
  have hC : IsConnectionPath (𝓡 3) (1 : Unit → ℍ[ℝ]) C := by
    have h := (hg false).line (a := g true - g false) fun i => ⟨(hg true i).1.sub (hg false i).1,
      fun y => by simp [(hg true i).2.1 y, (hg false i).2.1 y], fun _ _ => by simp⟩
    exact ⟨fun t => h.isConnection _, fun i => (h.contMDiff i).comp
      ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)⟩
  have h1 := charge_eq e hC (fun t ht => by rw [hC0 t ht, hC0 0 le_rfl])
    (fun t ht => by rw [hC1 t ht, hC1 1 le_rfl]) fun t ht i k y => by
      rcases le_or_gt t 0 with h | h
      · rw [hC0 t h, hgf]
      · rw [hC1 t (not_lt.1 fun h' => ht ⟨h, h'⟩), hgf]
  have h2 := charge_eq e hz.path (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ i k y => PropertyP.curvature_zero _ i k y
  -- the path of spinors brings the connections together outside a compact set
  have h3 (b : Bool) (p : ℝ × M) (hp : v =ᶠ[𝓝 p] fun p => φ b p.2) (hCp : C p.1 = g b)
      (i : Fin 4) : gaugeTransform (cylinderFrame e.toFun) (fun y => ‖v y‖⁻¹ • v y)
        (Fin.cons 0 fun i p => (0 : Form M) i p.2) i p =
        (Fin.cons 0 fun i p => C p.1 i p.2 : Fin 4 → ℝ × M → ℍ[ℝ]) i p := by
    have h : (fun y => ‖v y‖⁻¹ • v y) =ᶠ[𝓝 p] fun p => u b p.2 := by
      filter_upwards [hp] with q hq using by rw [hq]
    rw [gaugeTransform_congr h, gaugeTransform, frameDeriv_cylinderFrame_comp_snd (hu b).1]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [hCp, g, gaugeTransform]
  have h4 (p : ℝ × M) (hp : p ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M))ᶜ) (i : Fin 4) :
      gaugeTransform (cylinderFrame e.toFun) (fun y => ‖v y‖⁻¹ • v y)
        (Fin.cons 0 fun i p => (0 : Form M) i p.2) i p -
        (Fin.cons 0 fun i p => C p.1 i p.2 : Fin 4 → ℝ × M → ℍ[ℝ]) i p = 0 := by
    rw [sub_eq_zero]
    rcases lt_or_ge p.1 0 with h | h
    · refine h3 false p ?_ (hC0 _ h.le) i
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
        using hv0 q hq.le
    · have h' : 1 < p.1 := not_le.1 fun h' => hp ⟨⟨h, h'⟩, mem_univ _⟩
      refine h3 true p ?_ (hC1 _ h'.le) i
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h')] with q hq
        using hv1 q hq.le
  have h5 (r : ENNReal) (i : Fin 4) := (memLp_congr_ae (p := r) (μ := (frameVolume
    (cylinderFrame e.toFun)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set M))ᶜ)
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod .univ).compl fun p hp => h4 p hp i)).2
    MemLp.zero'
  have h6 := charge_sub_charge_eq_finsum he (isProductPart e).isExhaustion
    (A := Fin.cons 0 fun i p => (0 : Form M) i p.2) (B := Fin.cons 0 fun i p => C p.1 i p.2)
    (Fin.cases contMDiff_const fun i => contMDiff_const) (Fin.cases (fun _ => rfl) fun i _ => rfl)
    (Fin.cases contMDiff_const fun i => hC.contMDiff i)
    (Fin.cases (fun _ => rfl) fun i p => (hC.isConnection p.1 i).2.1 p.2) h2.1 h1.1 hv
    (L := Icc 0 1 ×ˢ univ) (isCompact_Icc.prod isCompact_univ) (fun p hp => ?_) hr (h5 2) (h5 4)
  · rw [← h6, h1.2, h2.2, sub_self, sub_zero, hC0 0 le_rfl, hC1 1 le_rfl]
    refine (congrArg₂ _ (chernSimons_gaugeTransform e isConnection_trivial (hu true))
      (chernSimons_gaugeTransform e isConnection_trivial (hu false))).trans ?_
    exact add_sub_add_left_eq_sub _ _ _
  · rcases lt_or_ge p.1 0 with h | h
    · exact hv0 p h.le ▸ hφ0 _ _
    · exact hv1 p (not_lt.1 fun h' => hp ⟨⟨h, h'.le⟩, mem_univ _⟩) ▸ hφ0 _ _

end SeibergWitten.SpinorFlow
