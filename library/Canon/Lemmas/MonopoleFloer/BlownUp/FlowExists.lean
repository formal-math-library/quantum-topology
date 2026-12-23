/-
The flow on the blow-up in Coulomb gauge exists.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.MonopoleFloer.BlownUp.BlownPerturbation
import Canon.Lemmas.MonopoleFloer.BlownUp.Phase
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FlowUnique

/-!
# The flow on the blow-up in Coulomb gauge exists

The vector field in Coulomb gauge is minus the free operator up to terms of order zero: the bilinear
part of the gradient, the perturbation and the multiples of the spinor by the rate.  The rate is the
scalar product of the spinor and its image under the perturbed Dirac operator divided by the square
of the norm, so it is a smooth function in the first order.  Hence the terms of order zero are
smooth in every order from the second on, where the spinor is not zero.

## Main definitions

* `MonopoleFloer.coulombRate J i A B m x`: the rate.
* `MonopoleFloer.coulombTerm J i B k k' c s Λ m x`: the terms of order zero.

## Main results

* `MonopoleFloer.extendedSection_coulombField`: the vector field in terms of sections.
* `MonopoleFloer.exists_contDiffOn_rate`: the rate is smooth.
* `MonopoleFloer.exists_isCoulombFlow`: **the flow exists**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul imQ imQ_re imQ_imI imQ_imJ imQ_imK)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The rate of a point of the blow-up, for the generator `J` of the constant gauge transformations,
the inclusion `i` in order zero, the free operator `A` and the bilinear part `B` of the gradient.
The vector `m` is the value of the perturbation at `x`. -/
def coulombRate (J i A : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) (m x : H) : ℝ :=
  (‖J (i x)‖ ^ 2)⁻¹ * ⟪-J (J (i x)), i (B (-J (J x)) (x - -J (J x)) + m) - A x⟫

/-- The terms of lower order of the flow on the blow-up, at a point with the rate `Λ`.  The vectors
are `k` and `k'`, the unit function in two orders, the value `c` of the gradient at zero and the
value `m` of the perturbation at `x`. -/
def coulombTerm (J i : H →L[ℝ] H) (B : H →L[ℝ] H →L[ℝ] H) (k k' c : H) (s Λ : ℝ) (m x : H) : H :=
  let z := -J (J x)
  let ν := ‖J (i x)‖
  ⟪k, i x⟫ • k' + c + ((((ν - 1) / ν) ^ 2 / 2) • B z z + B z (x - z)) + m +
    (-Λ + (s * Λ + (1 - s)) * ((ν - 1) / ν)) • z

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J i : H →L[ℝ] H)
  (B : H →L[ℝ] H →L[ℝ] H) {M : E × H → H} {U : Set (E × H)} (hM : ContDiffOn ℝ ∞ M U)
  (hU : ∀ p ∈ U, J (i p.2) ≠ 0)
include hM hU

/-- The rate is smooth where the spinor is not zero. -/
theorem contDiffOn_coulombRate (A : H →L[ℝ] H) :
    ContDiffOn ℝ ∞ (fun p : E × H => coulombRate J i A B (M p) p.2) U := by
  have hL : ∀ L : H →L[ℝ] H, ContDiffOn ℝ ∞ (fun p : E × H => L p.2) U := fun L =>
    (L.contDiff.comp contDiff_snd).contDiffOn
  have hz : ContDiffOn ℝ ∞ (fun p : E × H => -J (J p.2)) U := (hL (J ∘L J)).neg
  exact ((((hL (J ∘L i)).norm ℝ hU).pow 2).inv fun p hp =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hU p hp))).mul ((hL (J ∘L J ∘L i)).neg.inner ℝ
      ((i.contDiff.comp_contDiffOn (((B.contDiff.comp_contDiffOn hz).clm_apply
        (contDiff_snd.contDiffOn.sub hz)).add hM)).sub (hL A)))

/-- The terms of lower order are smooth where the spinor is not zero. -/
theorem contDiffOn_coulombTerm (k k' c : H) (s : ℝ) {Λ : E × H → ℝ} (hΛ : ContDiffOn ℝ ∞ Λ U) :
    ContDiffOn ℝ ∞ (fun p : E × H => coulombTerm J i B k k' c s (Λ p) (M p) p.2) U := by
  have hL : ∀ L : H →L[ℝ] H, ContDiffOn ℝ ∞ (fun p : E × H => L p.2) U := fun L =>
    (L.contDiff.comp contDiff_snd).contDiffOn
  have hz : ContDiffOn ℝ ∞ (fun p : E × H => -J (J p.2)) U := (hL (J ∘L J)).neg
  have hν : ContDiffOn ℝ ∞ (fun p : E × H => ‖J (i p.2)‖) U := (hL (J ∘L i)).norm ℝ hU
  have hB : ∀ {f g : E × H → H}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ContDiffOn ℝ ∞ (fun p => B (f p) (g p)) U := fun hf hg =>
    (B.contDiff.comp_contDiffOn hf).clm_apply hg
  have hx : ContDiffOn ℝ ∞ (fun p : E × H => p.2) U := contDiff_snd.contDiffOn
  have hρ : ContDiffOn ℝ ∞ (fun p : E × H => (‖J (i p.2)‖ - 1) / ‖J (i p.2)‖) U :=
    (hν.sub contDiffOn_const).div hν fun p hp => norm_ne_zero_iff.2 (hU p hp)
  exact ((((contDiffOn_const.inner ℝ (hL i)).smul contDiffOn_const).add contDiffOn_const).add
    ((((hρ.pow 2).div_const 2).smul (hB hz hz)).add (hB hz (hx.sub hz)))).add hM |>.add
      ((hΛ.neg.add (((contDiffOn_const.mul hΛ).add contDiffOn_const).mul hρ)).smul hz)

end Smooth

end Abstract

section Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

/-- The terms of the extended Hessian which depend on the pair, as an algebraic expression. -/
theorem pairTerm_apply (w v : FrameFields he SpinorPair) (y : Y) :
    pairTerm hn isSmoothMap_zero w v y = tripleValue (SeibergWitten.linearizationCross
      (direction he u y) ((2 : ℝ) • (extendedSection.symm ⇑w).2.2 y,
        (extendedSection.symm ⇑w).2.1 y) (valueTriple (v y))) := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 : ∀ {x : Field Y} (hx : IsSmoothField x),
      sliceOperator hn isSmoothMap_zero hx v y = tripleValue (SeibergWitten.linearizationSymbol he u
        y 0 0 (valueTriple (v y), fun k => valueTriple (frameDeriv e k v y))) +
          tripleValue (SeibergWitten.linearizationCross (direction he u y)
            ((2 : ℝ) • x.2 y, x.1 y) (valueTriple (v y))) := fun hx => by
    rw [← map_add]
    exact (extendedSection_pairHessian hn hx v.contMDiff y).trans (congrArg tripleValue
      (SeibergWitten.linearizationSymbol_eq_add_cross he u y _ _ _))
  have h2 : SeibergWitten.linearizationCross (direction he u y)
      ((2 : ℝ) • (0 : Field Y).2 y, (0 : Field Y).1 y) = 0 := by
    rw [show ((2 : ℝ) • (0 : Field Y).2 y, (0 : Field Y).1 y) =
      (0 : ℍ[ℝ] × (Fin 3 → ℝ)) from Prod.ext (smul_zero _) rfl, map_zero]
  have h3 : (pairTerm hn isSmoothMap_zero w v) y =
      sliceOperator hn isSmoothMap_zero (isSmoothExtended_symm w.contMDiff).2 v y -
        sliceOperator hn isSmoothMap_zero h0 v y := (sub_eq_add_neg _ _).symm
  rw [h3, h1, h1, h2, zero_apply, map_zero, add_zero, add_sub_cancel_left]

/-- The quadratic part of the gradient and the infinitesimal gauge transformation, in terms of the
extended Hessian. -/
theorem pairTerm_spinor {p v : FrameFields he SpinorPair} {x : Field Y} {ξ : Y → ℝ}
    (hp : ⇑p = extendedSection (0, (0, x.2))) (hv : ⇑v = extendedSection (ξ, x)) (c : ℝ) :
    ⇑((c / 2) • pairTerm hn isSmoothMap_zero p p + pairTerm hn isSmoothMap_zero p (v - p)) =
      extendedSection (0, (c • (quadraticPart he u x).1, (quadraticPart he u x).2 + fun y =>
        ξ y • spinorSMul (direction he u y) Complex.I (x.2 y))) := by
  funext y
  have h1 : extendedSection.symm ⇑p = (0, (0, x.2)) := by rw [hp, LinearEquiv.symm_apply_apply]
  have h2 : ∀ q : ℍ[ℝ], ∑ i, (x.1 y i / 2) • (imQ (Pi.single i 1) * q) =
      (1 / 2 : ℝ) • (imQ (x.1 y) * q) := fun q => by
    have h3 : imQ (x.1 y) = ∑ i, x.1 y i • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h3, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, smul_smul]; ring_nf
  have h4 : ∀ w : Extended Y, valueTriple (extendedSection w y) =
      ((2 : ℝ) • w.2.2 y, w.2.1 y, w.1 y) := fun w => by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · fin_cases k <;> simp [valueTriple_apply, extendedSection_apply, imQ_imI, imQ_imJ, imQ_imK]
    · simp [valueTriple_apply, extendedSection_apply, imQ_re]
  have h5 : imQ 0 = 0 := rfl
  rw [FrameFields.coe_add, FrameFields.coe_smul, Pi.add_apply, Pi.smul_apply, pairTerm_apply,
    pairTerm_apply, h1, FrameFields.coe_sub, Pi.sub_apply, hp, hv, map_sub, h4, h4]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · ext <;> simp [extendedSection_apply, tripleValue_apply,
      SeibergWitten.linearizationCross_apply, SeibergWitten.linearizationCrossFun, quadraticPart,
      SeibergWitten.quadraticPolar_im, SeibergWitten.spinorInner, SeibergWitten.clifford,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, SeibergWitten.cliffordCLM_apply,
      Quaternion.inner_def] <;> first | ring1 | exact .inr (by ring)
  · simp [extendedSection_apply, tripleValue_apply, SeibergWitten.linearizationCross_apply,
      SeibergWitten.linearizationCrossFun, quadraticPart, h2, h5, SeibergWitten.clifford,
      spinorSMul, mul_assoc]
    module

variable [MeasurableSpace Y] [BorelSpace Y]

/-- What the vector field in Coulomb gauge adds to the free operator. -/
theorem extendedSection_coulombField {v : FrameFields he SpinorPair} {x : Field Y} {ξ : Y → ℝ}
    (hv : ⇑v = extendedSection (ξ, x)) (hx : IsSmoothField x) (s : ℝ) (p : Field Y → Field Y)
    {ν : ℝ} (hν0 : ν ≠ 0) (hν : (blowUp e x).radius = ν) {Λ : ℝ}
    (hΛ : rate he u p (pairPoint e x) = Λ) :
    extendedSection (coulombField he u s p (ξ, x)) + ⇑(freeOperator hn v) =
      extendedSection (fun _ => ∫ z, ξ z ∂frameVolume e, gradient he u (fun _ => 0) 0) +
        extendedSection (0, (((ν - 1) / ν) ^ 2 • (quadraticPart he u x).1,
          (quadraticPart he u x).2 + fun y =>
            ξ y • spinorSMul (direction he u y) Complex.I (x.2 y))) +
        extendedSection (0, ((p (pairPoint e x).blowDown).1,
          (1 + (pairPoint e x).radius) • blownPerturbation p (pairPoint e x))) +
        (-Λ + (s * Λ + (1 - s)) * ((ν - 1) / ν)) • extendedSection (0, (0, x.2)) := by
  have h1 : ⇑(freeOperator hn v) = -extendedSection (pairHessian he u (fun _ => 0) 0 (ξ, x)) := by
    rw [← extendedSection.symm_apply_apply (ξ, x), ← hv]
    rfl
  have h2 := fieldDerivative_gradient_zero (he := he) (u := u) hx
  rw [h1, ← sub_eq_add_neg, ← map_sub, ← map_smul, ← map_add, ← map_add, ← map_add]
  have h3 : (pairPoint e x).blowDown = (x.1, ((ν - 1) / ν) • x.2) := by
    simp only [BlownUp.blowDown, pairPoint, hν, BlownUp.radius_mk, BlownUp.spinor_mk,
      BlownUp.form_mk, div_eq_mul_inv, mul_smul]
    rw [← hν]
    rfl
  have h4 : 1 + (pairPoint e x).radius = ν := by simp [pairPoint, hν]
  have h5 : (pairPoint e x).spinor = ν⁻¹ • x.2 := by rw [← hν]; rfl
  have h6 : (pairPoint e x).form = x.1 := rfl
  refine congrArg _ (Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_)))
  · simp [coulombField, pairHessian]
  · simp [coulombField, pairHessian, h2, blownGradient, h3, gradient, orbitDirection,
      SeibergWitten.im_quadratic_eq_cliffordCLM, quadraticPart]
    ring
  · have h7 := diracOperator_smul (he := he) (u := u) x.1 ν⁻¹ hx.2 y
    have h8 : spinorSMul (direction he u y) Complex.I 0 = 0 := zero_mul _
    simp [coulombField, pairHessian, h2, blownGradient, h5, h6, h7, h8, hΛ, spinorGradient,
      gradient, orbitDirection, quadraticPart, eq_sub_of_add_eq' h4]
    match_scalars
    all_goals field_simp
    ring

variable [CompactSpace Y]

/-- The rate on the blow-up as a scalar product of sections. -/
theorem rate_pairPoint {v w z : FrameFields he SpinorPair} {x : Field Y} {ξ : Y → ℝ}
    (hv : ⇑v = extendedSection (ξ, x)) (hz : ⇑z = extendedSection (0, (0, x.2)))
    (hx : IsSmoothField x) {p : Field Y → Field Y} (hw : ⇑w = extendedSection
      (0, ((p (pairPoint e x).blowDown).1,
        (1 + (pairPoint e x).radius) • blownPerturbation p (pairPoint e x))))
    {ν : ℝ} (hν0 : ν ≠ 0) (hν : (blowUp e x).radius = ν) :
    rate he u p (pairPoint e x) = (ν ^ 2)⁻¹ *
      ⟪z, pairTerm hn isSmoothMap_zero z (v - z) + w - freeOperator hn v⟫ := by
  have h1 : ⇑(freeOperator hn v) = -extendedSection (pairHessian he u (fun _ => 0) 0 (ξ, x)) := by
    rw [← extendedSection.symm_apply_apply (ξ, x), ← hv]
    rfl
  have h2 := fieldDerivative_gradient_zero (he := he) (u := u) hx
  have h3 := pairTerm_spinor hn hz hv 0
  rw [zero_div, zero_smul, zero_add] at h3
  have h4 : 1 + (pairPoint e x).radius = ν := by simp [pairPoint, hν]
  have h5 : (pairPoint e x).spinor = ν⁻¹ • x.2 := by rw [← hν]; rfl
  have h6 : ∀ y, ⟪x.2 y, spinorSMul (direction he u y) Complex.I (x.2 y)⟫ = 0 := fun y => by
    simp [spinorSMul, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [FrameFields.inner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h7 := diracOperator_smul (he := he) (u := u) x.1 ν⁻¹ hx.2 y
  have h8 := diracOperator_smul (he := he) (u := u) (0 : Y → Fin 3 → ℝ) 0 hx.2 y
  rw [zero_smul, zero_smul] at h8
  rw [FrameFields.coe_sub, FrameFields.coe_add, h1, h3, hw, hz, ← map_add, sub_neg_eq_add,
    ← map_add]
  beta_reduce
  rw [inner_extendedSection]
  have h9 : (pairPoint e x).form = x.1 := rfl
  have h10 : spinorSMul (direction he u y) Complex.I 0 = 0 := zero_mul _
  simp only [pairHessian, h2, spinorGradient, h4, h5, h7, h9, gradient, orbitDirection]
  simp [inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h6, h8, h10]
  field_simp
  ring

end Algebra

section Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include hu hu0

/-- **The rate is a smooth function** in every order from the second on. -/
theorem exists_contDiffOn_rate {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)}
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w) {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : TameFamily e.isFrame u E) :
    ∃ Λ : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) → ℝ,
      (∀ n, ContDiffOn ℝ ∞ (fun p : E × Completion (FrameFields e.isFrame SpinorPair) =>
        Λ n p.1 p.2) (univ ×ˢ {x | J x ≠ 0})) ∧
      ∀ n ε (v : FrameFields e.isFrame SpinorPair), (extendedSection.symm ⇑v).2.2 ≠ 0 →
        Λ n ε (hT.embed (n + 2) v) =
          rate e.isFrame u (q + Q.map ε) (pairPoint e.toFun (extendedSection.symm ⇑v).2) := by
  obtain ⟨M, hM, hMv⟩ := exists_contDiffOn_blownPerturbation hu hu0 hJ hq Q
  obtain ⟨B, hB, hBn⟩ := exists_isScaleBounded_pairTerm hu hu0 hn hT
  let i (n : ℕ) : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair) := hT.inclusion ^ n
  have hi : ∀ n v, i n (hT.embed n v) = (v : Completion _) := fun n v =>
    (congrArg (fun m => i n (hT.embed m v)) n.zero_add.symm).trans (hT.inclusion_pow_embed 0 n v)
  refine ⟨fun n ε x => coulombRate J (i (n + 2)) (i (n + 1) ∘L hT.baseMap)
    (SolvableOperator.scaleMap₂ (hBn (n + 2) (Nat.le_add_left 2 n))) (M n ε x) x, fun n => ?_,
    fun n ε v hv => ?_⟩
  · refine contDiffOn_coulombRate J _ _ (hM n) (fun p hp => ?_) _
    rw [phase_inclusion_pow hJ]
    exact fun h => hp.2 (hT.injective_inclusion_pow (n + 2) (h.trans (map_zero _).symm))
  · set x := (extendedSection.symm ⇑v).2
    have hvx : ⇑v = extendedSection ((extendedSection.symm ⇑v).1, x) :=
      (extendedSection.apply_symm_apply _).symm
    have hx : IsSmoothField x := (isSmoothExtended_symm v.contMDiff).2
    obtain ⟨w, hw, hMw⟩ := hMv ε v _ hv rfl
    let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, x.2))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hx.2⟩)
    have hz : ⇑z = extendedSection (0, 0, x.2) := rfl
    have hJz : ∀ n, -J (J (hT.embed n v)) = hT.embed n z := fun n => by
      rw [phase_phase hu0 hJ hz, neg_neg]
    have hν : (blowUp e.toFun x).radius = ‖J (v : Completion _)‖ := (norm_phase hu0 hJ v).symm
    have hν0 : ‖J (v : Completion _)‖ ≠ 0 := by
      rw [← hν]
      exact (Real.sqrt_pos.2 (integral_norm_sq_pos e.isFrame hx.2.continuous hv)).ne'
    have h2 : -J (J (v : Completion _)) = z := hJz 0
    rw [rate_pairPoint hn hvx hz hx hw hν0 hν]
    simp only [coulombRate, hJz, hi, h2, hMw, ← map_sub, SolvableOperator.scaleMap₂_embed,
      ← map_add, hB, ContinuousLinearMap.comp_apply, hT.baseMap_embed, ← Completion.coe_sub,
      Completion.inner_coe]

/-- **The flow on the blow-up in Coulomb gauge exists**, as a semilinear flow. -/
theorem exists_isCoulombFlow {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (Q : TameFamily e.isFrame u E)
    (s : ℝ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair)))
      (lam : ι → ℝ) (J : _) (N : _), IsCoulombFlow hT b lam J s (fun ε => q + Q.map ε) N := by
  obtain ⟨J, hJ⟩ := exists_phaseOperator hu0 hT
  obtain ⟨M, hM, hMv⟩ := exists_contDiffOn_blownPerturbation hu hu0 hJ hq Q
  obtain ⟨Λ, hΛ, hΛv⟩ := exists_contDiffOn_rate hu hu0 hJ hq Q
  obtain ⟨B, hB, hBn⟩ := exists_isScaleBounded_pairTerm hu hu0 hn hT
  obtain ⟨ι, b, f, lam, hb, hlam, hfin⟩ :=
    FarTopology.InstantonClosed.Cylinder.exists_eigenBasis hT.toRegularOperator
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  let k : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (1, 0))
    (contMDiff_extendedSection ⟨contMDiff_const, h0⟩)
  let c : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, gradient e.isFrame u (fun _ => 0) 0))
    (contMDiff_extendedSection ⟨contMDiff_const, isSmoothField_gradient e.isFrame hn h0⟩)
  let i (n : ℕ) : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair) := hT.inclusion ^ n
  have hi : ∀ n v, i n (hT.embed n v) = (v : Completion _) := fun n v =>
    (congrArg (fun m => i n (hT.embed m v)) n.zero_add.symm).trans (hT.inclusion_pow_embed 0 n v)
  refine ⟨ι, b, fun i => -lam i, J, fun n ε x => coulombTerm J (i (n + 2))
    (SolvableOperator.scaleMap₂ (hBn (n + 2) (Nat.le_add_left 2 n))) (k : Completion _)
    (hT.embed (n + 2) k) (hT.embed (n + 2) c) s (Λ n ε x) (M n ε x) x, ?_⟩
  refine ⟨fun i => ⟨f i, (hb i).symm, ?_⟩, fun r => ?_, hJ, fun n => ?_, fun ε v hv => ?_⟩
  · simpa using hlam i
  · simpa using hfin r
  · refine contDiffOn_coulombTerm J _ _ (hM n) (fun p hp => ?_) _ _ _ s (hΛ n)
    rw [phase_inclusion_pow hJ]
    exact fun h => hp.2 (hT.injective_inclusion_pow (n + 2) (h.trans (map_zero _).symm))
  · set x := (extendedSection.symm ⇑v).2
    set ξ := (extendedSection.symm ⇑v).1
    have hvx : ⇑v = extendedSection (ξ, x) := (extendedSection.apply_symm_apply _).symm
    have hx : IsSmoothField x := (isSmoothExtended_symm v.contMDiff).2
    obtain ⟨w, hw, hMw⟩ := hMv ε v _ hv rfl
    let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame (extendedSection (0, 0, x.2))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hx.2⟩)
    have hz : ⇑z = extendedSection (0, 0, x.2) := rfl
    have hJz : ∀ n, -J (J (hT.embed n v)) = hT.embed n z := fun n => by
      rw [phase_phase hu0 hJ hz, neg_neg]
    have hν : (blowUp e.toFun x).radius = ‖J (v : Completion _)‖ := (norm_phase hu0 hJ v).symm
    set ν := ‖J (v : Completion _)‖
    have hν0 : ν ≠ 0 := by
      rw [← hν]
      exact (Real.sqrt_pos.2 (integral_norm_sq_pos e.isFrame hx.2.continuous hv)).ne'
    have h1 := extendedSection_coulombField hn hvx hx s (q + Q.map ε) hν0 hν rfl
    set r := rate e.isFrame u (q + Q.map ε) (pairPoint e.toFun x)
    rw [← pairTerm_spinor hn hz hvx, ← hw, ← hz] at h1
    refine ⟨⟪k, v⟫ • k + c + ((((ν - 1) / ν) ^ 2 / 2) • pairTerm hn isSmoothMap_zero z z +
      pairTerm hn isSmoothMap_zero z (v - z)) + w +
        (-r + (s * r + (1 - s)) * ((ν - 1) / ν)) • z - freeOperator hn v, ?_, fun n => ?_⟩
    · have h2 : ⟪k, v⟫ = ∫ z, ξ z ∂frameVolume e.toFun := by
        rw [FrameFields.inner_def]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        beta_reduce
        rw [hvx, show ⇑k = extendedSection (1, 0) from rfl, inner_extendedSection]
        simp
      have h3 : ⟪k, v⟫ • ⇑k + ⇑c = extendedSection (fun _ => ∫ z, ξ z ∂frameVolume e.toFun,
          gradient e.isFrame u (fun _ => 0) 0) := by
        rw [h2, show ⇑k = extendedSection (1, 0) from rfl, ← map_smul, show ⇑c = extendedSection
          (0, gradient e.isFrame u (fun _ => 0) 0) from rfl, ← map_add]
        exact congrArg _ (Prod.ext (funext fun y => by simp) (by simp))
      rw [← h3] at h1
      rw [FrameFields.coe_sub, sub_eq_iff_eq_add]
      exact h1.symm
    · rw [sub_add_cancel]
      simp only [coulombTerm, hJz, hi, hMw, hΛv n ε v hv, ← map_sub,
        SolvableOperator.scaleMap₂_embed, hB, Completion.inner_coe]
      simp only [map_add, map_smul]
      rfl

end Flow

end MonopoleFloer
