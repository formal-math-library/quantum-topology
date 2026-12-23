/-
The gradient on the blow-up at points which converge, with hills.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLimits
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists
import Canon.Lemmas.MonopoleFloer.Push.Gradient
import Canon.Lemmas.MonopoleFloer.Push.PointLimits

/-!
# The gradient at converging points

The gradient of the functional on the blow-up, held as a pair, is continuous: if points converge in
all Sobolev norms, then so do the gradients there.  The perturbations may change with the points, by
small members of a family and by hills that are small at the points.

## Main definitions

* `MonopoleFloer.gradientPair`: the gradient, held as a pair.

## Main results

* `MonopoleFloer.gradientPair_gauge`: it is gauge equivariant.
* `MonopoleFloer.velocity_eq_neg_gradientPair`: it gives the velocity of a solution.
* `MonopoleFloer.TendsToPair.tendsto_gradientPair`: it is continuous.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul_add spinorSMul_smul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The gradient at a point of the blow-up, held as a pair: its component along the radius becomes a
multiple of the spinor. -/
def gradientPair (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (c : BlownUp Y) : Field Y :=
  ((blownGradient he u q c).1, (blownGradient he u q c).2.2 +
    (blownGradient he u q c).2.1 • c.spinor)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The velocity of a solution is the gradient with the other sign. -/
theorem velocity_eq_neg_gradientPair {γ : ℝ → BlownUp Y} {t : ℝ}
    (h : tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) :
    (velocity γ t).2 = -gradientPair he u q (γ t) := by
  simp only [velocity, h]
  refine Prod.ext rfl (funext fun y => ?_)
  simp [gradientPair, add_comm]

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The gradient is smooth. -/
theorem isSmoothField_gradientPair {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    IsSmoothField (gradientPair he u q c) := by
  have h := isSmoothField_slice (isSmoothFamily_blownGradient hu hu0 hq
    (isSmoothFamily_const (P := ℝ) hc) (r := fun _ => c.radius) contDiff_const).1 0
  exact ⟨h.1, h.2.add (((blownGradient he u q c).2.1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    hc.2)⟩

/-- The gradient is gauge equivariant. -/
theorem gradientPair_gauge {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) :
    gradientPair he u q (c.gauge (e := e) he u g) = turnField he u g (gradientPair he u q c) := by
  rw [gradientPair, blownGradient_gauge hu hu0 hq hg hc]
  refine Prod.ext rfl (funext fun y => ?_)
  simp only [turnTangent, gradientPair, turnField, Pi.add_apply, Pi.smul_apply, spinorSMul_add,
    spinorSMul_smul]
  rfl

variable [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The gradient is continuous on the blow-up**, also if hills get small. -/
theorem TendsToPair.tendsto_gradientPair (Q : TameFamily he u E) {ε : ℕ → E}
    (hε : Tendsto ε atTop (𝓝 0)) {κ : ℕ → ℝ → ℝ} (hκ : ∀ i, ContDiff ℝ ∞ (κ i))
    {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀)
    (hκ0 : Tendsto (fun i => κ i ((c i).radius ^ 2) * (c i).radius) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun i => fieldNorm e m (gradientPair he u (q + Q.map (ε i) + radialTerm e (κ i))
      (c i) - gradientPair he u q c₀)) atTop (𝓝 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ι, b, lam, J, N, hF⟩ := exists_isCoulombFlow (hT := hT) hu hu0 hq Q 1
  obtain ⟨ι', b', lam', J', N', hF'⟩ := exists_isCoulombFlow (hT := hT) hu hu0 hq Q 0
  choose R hR hJ using hF.exists_phase
  have hx := h.tendsto_embed hj hc hc₀
  set x : ℕ → FrameFields e.isFrame SpinorPair := fun i =>
    FurtherProofs.MonopoleKnot.pairSection e.isFrame (hc i).isSmoothField_toPair
  set x₀ := FurtherProofs.MonopoleKnot.pairSection e.isFrame hc₀.isSmoothField_toPair
  have hs {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : (extendedSection.symm
      ⇑(FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair)) =
        (0, c.toPair) := extendedSection.symm_apply_apply _
  have h0 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) : (extendedSection.symm
      ⇑(FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair)).2.2 ≠ 0 := by
    rw [hs hc]
    exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)
  choose w hw _ using fun i => hF.exists_value (ε i) (x i) (h0 (hc i))
  choose w' hw' _ using fun i => hF'.exists_value (ε i) (x i) (h0 (hc i))
  obtain ⟨w₀, hw₀, -⟩ := hF.exists_value 0 x₀ (h0 hc₀)
  obtain ⟨w₀', hw₀', -⟩ := hF'.exists_value 0 x₀ (h0 hc₀)
  have h1 (n : ℕ) := hF.tendsto_embed hu0 hε (hx (n + 3)) (h0 hc₀) (.of_forall hw) hw₀
  have h1' (n : ℕ) := hF'.tendsto_embed hu0 hε (hx (n + 3)) (h0 hc₀) (.of_forall hw') hw₀'
  let g (r k : ℝ) (w w' x : FrameFields e.isFrame SpinorPair) : FrameFields e.isFrame SpinorPair :=
    w + (r / (1 + r)) • R (R w') - ((r / (1 + r)) ^ 2 + k / (1 + r)) • R (R x)
  have hg {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {ε : E} {κ : ℝ → ℝ}
      (hκ : ContDiff ℝ ∞ κ) {w w' : FrameFields e.isFrame SpinorPair}
      (hw : ⇑w = extendedSection (coulombField e.isFrame u 1 (q + Q.map ε) (0, c.toPair)))
      (hw' : ⇑w' = extendedSection (coulombField e.isFrame u 0 (q + Q.map ε) (0, c.toPair))) :
      (extendedSection.symm ⇑(g c.radius (κ (c.radius ^ 2) * c.radius) w w'
        (FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair))).2 =
          gradientPair e.isFrame u (q + Q.map ε + radialTerm e.toFun κ) c := by
    have h2 (y : FrameFields e.isFrame SpinorPair) :
        extendedSection.symm ⇑(R (R y)) = (0, 0, -(extendedSection.symm ⇑y).2.2) := by
      rw [hR, LinearEquiv.symm_apply_apply, orbitDirection_one, hR, LinearEquiv.symm_apply_apply,
        orbitDirection_one]
      refine Prod.ext rfl (Prod.ext rfl (funext fun z => ?_))
      exact spinorSMul_I_I (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 z)) _
    have h3 : extendedSection.symm ⇑(g c.radius (κ (c.radius ^ 2) * c.radius) w w'
        (FurtherProofs.MonopoleKnot.pairSection e.isFrame hc.isSmoothField_toPair)) =
          extendedSection.symm ⇑w + (c.radius / (1 + c.radius)) • extendedSection.symm ⇑(R (R w')) -
            ((c.radius / (1 + c.radius)) ^ 2 + κ (c.radius ^ 2) * c.radius / (1 + c.radius)) •
              extendedSection.symm ⇑(R (R (FurtherProofs.MonopoleKnot.pairSection e.isFrame
                hc.isSmoothField_toPair))) := by
      simp only [← map_smul, ← map_add, ← map_sub]
      rfl
    rw [h3, h2, h2, hs hc, hw, hw', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    obtain ⟨-, h4⟩ := blownGradient_add_radialTerm hu hu0 (isTame_add hu hu0 hq (Q.isTame ε)) hκ hc
    have h5 : 1 + c.radius ≠ 0 := by linarith [hc.2.1]
    simp only [gradientPair, h4, coulombField, pairPoint_toPair hc]
    have h6 : (fun _ => 0 : Y → ℍ[ℝ]) = 0 := rfl
    refine Prod.ext ?_ ?_
    · simp only [Pi.zero_apply, integral_zero, add_zero, one_mul, sub_self, zero_mul, neg_mul,
        orbitDirection, zero_smul, Prod.mk_add_mk, sub_zero, zero_add, neg_add_rev, Prod.smul_mk,
        smul_zero, smul_add, smul_neg, Prod.mk_sub_mk, sub_neg_eq_add, Prod.fst_add, add_eq_left]
      funext y k
      simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      exact FrameHodge.frameDeriv_constant (0 : ℝ) k y
    · simp only [orbitDirection, Prod.fst_add, Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
      have h7 : c.toPair.2 = (1 + c.radius) • c.spinor := rfl
      simp only [one_mul, sub_self, zero_mul, add_zero, Pi.zero_apply, h7, Pi.smul_apply, zero_smul,
        h6, sub_zero, zero_add, neg_add_rev, smul_add, smul_neg, sub_neg_eq_add]
      match_scalars <;> field_simp <;> ring
  obtain ⟨A, hA⟩ := exists_fieldNorm_symm_le e.isFrame (m + 2)
  obtain ⟨B, hB⟩ := hj.exists_jetNorm_le (m + 2)
  have hAB (v : FrameFields e.isFrame SpinorPair) :
      fieldNorm e.toFun m (extendedSection.symm ⇑v).2 ≤ |A| * |B| * ‖hT.embed (m + 2) v‖ := by
    refine ((fieldNorm_mono (by omega) _).trans (hA v v.contMDiff)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left ((hB v).trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        (norm_nonneg _))) (abs_nonneg A))
  have h2 (r k : ℝ) (w w' x : FrameFields e.isFrame SpinorPair) (n : ℕ) :
      hT.embed n (g r k w w' x) = hT.embed n w + (r / (1 + r)) • J (J (hT.embed n w')) -
        ((r / (1 + r)) ^ 2 + k / (1 + r)) • J (J (hT.embed n x)) := by
    simp only [g, map_add, map_sub, map_smul, hJ]
  have h3 : Tendsto (fun i => hT.embed (m + 2) (g (c i).radius
      (κ i ((c i).radius ^ 2) * (c i).radius) (w i) (w' i) (x i))) atTop
        (𝓝 (hT.embed (m + 2) (g c₀.radius 0 w₀ w₀' x₀))) := by
    simp only [h2]
    have h4 : 1 + c₀.radius ≠ 0 := by linarith [hc₀.2.1]
    have h5 := h.tendsto_radius.div (h.tendsto_radius.const_add 1) h4
    have h6 := hκ0.div (h.tendsto_radius.const_add 1) h4
    exact ((h1 m).add (h5.smul ((J.continuous.comp J.continuous).continuousAt.tendsto.comp
      (h1' m)))).sub (((h5.pow 2).add h6).smul
        ((J.continuous.comp J.continuous).continuousAt.tendsto.comp (hx (m + 2))))
  have h4 := ((tendsto_iff_norm_sub_tendsto_zero.1 h3).const_mul (|A| * |B|))
  rw [mul_zero] at h4
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => ?_) h4
  have h5 : gradientPair e.isFrame u (q + Q.map (ε i) + radialTerm e.toFun (κ i)) (c i) -
      gradientPair e.isFrame u q c₀ = (extendedSection.symm ⇑(g (c i).radius
        (κ i ((c i).radius ^ 2) * (c i).radius) (w i) (w' i) (x i) -
          g c₀.radius 0 w₀ w₀' x₀)).2 := by
    have h6 := hg (hc i) (hκ i) (ε := ε i) (w := w i) (w' := w' i) (by rw [hw i, hs (hc i)])
      (by rw [hw' i, hs (hc i)])
    have h7 := hg hc₀ (κ := 0) contDiff_const (ε := 0) (w := w₀) (w' := w₀') (by rw [hw₀, hs hc₀])
      (by rw [hw₀', hs hc₀])
    have h8 : q + Q.map 0 + radialTerm e.toFun 0 = q := by
      rw [map_zero, add_zero]
      funext z
      simp [radialTerm]
    rw [h8, Pi.zero_apply, zero_mul] at h7
    rw [← h6, ← h7]
    exact congrArg Prod.snd (map_sub extendedSection.symm _ _).symm
  rw [h5, ← map_sub]
  exact hAB _

end MonopoleFloer
