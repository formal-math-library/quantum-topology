import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LowPart
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField

/-!
# The model as a low system

The centre of the model is a linear source, the lower zero of each pair is linear of index one, and
every orbit into one of these comes from the centre.

## Main results

* `Canon.DottedModel.isLowSystem`
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology Manifold

namespace Canon.DottedModel

open DottedBirth (Space shiftWidth)

variable {k : ℕ}

/-- The centre is a linear source. -/
theorem isLinearZero_zero (k : ℕ) : IsLinearZero (field k) 0 0 := by
  set r := exp (-6 : ℝ)
  refine ⟨Nat.zero_le _, OpenPartialHomeomorph.ofSet (ball 0 r) isOpen_ball,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ contMDiffOn_id contMDiffOn_id,
    by simpa using exp_pos (-6 : ℝ), by simp, fun x hx l => ?_⟩
  have hx' : ‖x‖ < r := mem_ball_zero_iff.1 hx
  have hf : field k x = x := by
    rw [field_eq_radial, fadeOut_eq_one, one_smul]
    · exact hx'.le.trans ((exp_le_one_iff.2 (by norm_num)).trans (by norm_num))
    · rintro j ⟨p, hp, rfl⟩
      rw [norm_place, exp_lt_exp] at hx'
      nlinarith [hp.1]
  rw [hf]
  change differential (𝓡 4) (𝓡 4) id x x l = _
  rw [show differential (𝓡 4) (𝓡 4) id x x = x from by
    change mfderiv (𝓡 4) (𝓡 4) id x x = x
    rw [mfderiv_eq_fderiv, fderiv_id]
    rfl]
  simp [morseSign]

/-- The linearising coordinates at the lower zero of a pair, in the pair's coordinates. -/
def lowCoords (p : Space) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p.2.1, (p.1 - 1) / (p.1 + 1), p.2.2.re, p.2.2.im]

/-- The point of a pair with given linearising coordinates at its lower zero. -/
def lowPoint (w : EuclideanSpace ℝ (Fin 4)) : Space :=
  ((1 + w 1) / (1 - w 1), w 0, ⟨w 2, w 3⟩)

/-- The points of a pair near its lower zero. -/
def lowNear : Set Space := {p | 1 / 2 < p.1 ∧ p.1 < 3 / 2 ∧ p.2.1 ^ 2 < 1 ∧ ‖p.2.2‖ < 1}

theorem isOpen_lowNear : IsOpen lowNear :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (f := fun p : Space => p.2.1 ^ 2) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const)))

theorem lowPoint_lowCoords {p : Space} (hp : p.1 ≠ -1) : lowPoint (lowCoords p) = p := by
  have h : p.1 + 1 ≠ 0 := fun e => hp (by linarith)
  refine Prod.ext ?_ (Prod.ext (by simp [lowPoint, lowCoords]) (Complex.ext ?_ ?_))
  · simp only [lowPoint, lowCoords, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring
  · simp [lowPoint, lowCoords]
  · simp [lowPoint, lowCoords]

theorem lowCoords_lowPoint {w : EuclideanSpace ℝ (Fin 4)} (hw : w 1 ≠ 1) :
    lowCoords (lowPoint w) = w := by
  have h : 1 - w 1 ≠ 0 := fun e => hw (by linarith)
  ext l
  fin_cases l <;> simp [lowPoint, lowCoords]
  field_simp
  ring

theorem contDiffAt_lowCoords {p : Space} (hp : p.1 ≠ -1) : ContDiffAt ℝ ∞ lowCoords p := by
  have h : p.1 + 1 ≠ 0 := fun e => hp (by linarith)
  refine contDiffAt_euclidean.2 fun l => ?_
  fin_cases l <;> simp [lowCoords]
  exacts [by fun_prop, (contDiffAt_fst.sub contDiffAt_const).div
    (contDiffAt_fst.add contDiffAt_const) h,
    (Complex.reCLM.contDiff.comp contDiff_snd.snd).contDiffAt,
    (Complex.imCLM.contDiff.comp contDiff_snd.snd).contDiffAt]

theorem contDiffAt_lowPoint {w : EuclideanSpace ℝ (Fin 4)} (hw : w 1 ≠ 1) :
    ContDiffAt ℝ ∞ lowPoint w := by
  have h : 1 - w 1 ≠ 0 := fun e => hw (by linarith)
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y i) w :=
    fun i => by fun_prop
  exact ((contDiffAt_const.add (hc 1)).div (contDiffAt_const.sub (hc 1)) h).prodMk
    ((hc 0).prodMk (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
      ((hc 2).prodMk (hc 3))))

/-- The linearising chart at the lower zero of a pair. -/
def lowChart (j : ℕ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) where
  toFun x := lowCoords (unplace j x)
  invFun w := place j (lowPoint w)
  source := chartSet ∩ unplace j ⁻¹' lowNear
  target := {w | w 1 < 1} ∩ lowPoint ⁻¹' lowNear
  map_source' x hx := by
    have h1 : (unplace j x).1 + 1 ≠ 0 := fun e => by
      have := hx.2.1
      linarith
    refine ⟨?_, ?_⟩
    · change lowCoords (unplace j x) 1 < 1
      simp only [lowCoords, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [div_lt_one (by have := hx.2.1; linarith)]
      linarith
    · rw [mem_preimage, lowPoint_lowCoords fun e => h1 (by linarith)]
      exact hx.2
  map_target' w hw := ⟨place_mem_chartSet j _, by rw [mem_preimage, unplace_place]; exact hw.2⟩
  left_inv' x hx := by
    rw [lowPoint_lowCoords fun e => by have := hx.2.1; linarith]
    exact place_unplace j hx.1
  right_inv' w hw := by
    rw [unplace_place]
    exact lowCoords_lowPoint (ne_of_lt hw.1)
  open_source := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_chartSet isOpen_lowNear
    exact fun x hx => (contDiffAt_unplace j hx).continuousAt.continuousWithinAt
  open_target := by
    refine ContinuousOn.isOpen_inter_preimage ?_ ?_ isOpen_lowNear
    · exact fun w hw => (contDiffAt_lowPoint (ne_of_lt hw)).continuousAt.continuousWithinAt
    · exact isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun x hx :=
    ((contDiffAt_lowCoords fun e => by have := hx.2.1; linarith).continuousAt.comp
      (contDiffAt_unplace j hx.1).continuousAt).continuousWithinAt
  continuousOn_invFun w hw :=
    ((contDiff_place j).continuous.continuousAt.comp
      (contDiffAt_lowPoint (ne_of_lt hw.1)).continuousAt).continuousWithinAt

/-- The chart linearises the field at the lower zero of the pair. -/
theorem isLinearChart_lowChart (j : Fin k) :
    IsLinearChart (field k) (lowPair j) 1 (lowChart j) := by
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (fun x hx => ((contDiffAt_lowCoords fun e => by
      have := hx.2.1
      linarith).comp x (contDiffAt_unplace j hx.1)).contMDiffAt.contMDiffWithinAt)
    (fun w hw => ((contDiff_place j).contDiffAt.comp w
      (contDiffAt_lowPoint (ne_of_lt hw.1))).contMDiffAt.contMDiffWithinAt), ⟨?_, ?_⟩, ?_,
    fun x hx l => ?_⟩
  · exact place_mem_chartSet _ _
  · rw [mem_preimage, lowPair, unplace_place]
    norm_num [lowNear]
  · change lowCoords (unplace j (lowPair j)) = 0
    rw [lowPair, unplace_place]
    ext l
    fin_cases l <;> simp [lowCoords]
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ lowNear, place j p = x := ⟨_, hx.2, place_unplace j hx.1⟩
  obtain ⟨hy1, hy2, hz, hv⟩ := hp
  have hR := pairRadius_pos
  have hR1 : 1 ≤ pairRadius := by
    have := shiftWidth_pos
    unfold pairRadius
    linarith
  have hfield : field k (place j p) = fderiv ℝ (place j) p
      ((p.1 ^ 2 - 1) / 2, -p.2.1, p.2.2) := by
    rw [field_place j (by linarith) (by nlinarith [norm_nonneg p.2.2]) (by linarith),
      DottedBirth.field_eq_of_cut_eq_one
        (DottedBirth.cut_eq_one (by nlinarith) (by linarith) (hv.le.trans hR1))]
  have hne : p.1 + 1 ≠ 0 := by linarith
  have hd : DifferentiableAt ℝ (fun x => lowCoords (unplace j x)) (place j p) :=
    ((contDiffAt_lowCoords fun e => by rw [unplace_place] at e; linarith).comp _
      (contDiffAt_unplace j (place_mem_chartSet _ _))).differentiableAt (by simp)
  have hcomp : HasFDerivAt lowCoords ((fderiv ℝ (fun x => lowCoords (unplace j x)) (place j p)).comp
      (fderiv ℝ (place j) p)) p := by
    refine (hd.hasFDerivAt.comp p
      (((contDiff_place j).differentiable (by simp)) p).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
    simp only [Function.comp_apply, unplace_place]
  have hl : HasFDerivAt (fun q => lowCoords q l) ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
      ((fderiv ℝ (fun x => lowCoords (unplace j x)) (place j p)).comp (fderiv ℝ (place j) p))) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp p hcomp
  have hval : differential (𝓡 4) (𝓡 4) (lowChart j) (place j p) (field k (place j p)) l =
      fderiv ℝ (fun q => lowCoords q l) p ((p.1 ^ 2 - 1) / 2, -p.2.1, p.2.2) := by
    rw [hl.fderiv, hfield]
    unfold differential
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hval, show lowChart j (place j p) = lowCoords p from by
    change lowCoords (unplace j (place j p)) = _
    rw [unplace_place]]
  fin_cases l
  · set L : Space →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
    rw [show (fun q : Space => lowCoords q ⟨0, by norm_num⟩) = L from rfl, L.fderiv]
    simp [L, lowCoords, morseSign]
  · have h : HasFDerivAt (fun q : Space => (q.1 - 1) * (q.1 + 1)⁻¹)
        ((p.1 - 1) • (-((p.1 + 1) ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) +
          (p.1 + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) p :=
      (hasFDerivAt_fst.sub_const 1).mul
        ((hasDerivAt_inv hne).comp_hasFDerivAt p (hasFDerivAt_fst.add_const 1))
    simp only [lowCoords, morseSign, PiLp.toLp_apply, div_eq_mul_inv]
    rw [show (fun q : Space => (!₂[q.2.1, (q.1 - 1) * (q.1 + 1)⁻¹, q.2.2.re, q.2.2.im] :
      EuclideanSpace ℝ (Fin 4)) ⟨1, by norm_num⟩) = fun q => (q.1 - 1) * (q.1 + 1)⁻¹ from rfl,
      h.fderiv]
    simp
    field_simp
    ring
  · set L : Space →L[ℝ] ℝ := Complex.reCLM.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
    rw [show (fun q : Space => lowCoords q ⟨2, by norm_num⟩) = L from rfl, L.fderiv]
    simp [L, lowCoords, morseSign]
  · set L : Space →L[ℝ] ℝ := Complex.imCLM.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))
    rw [show (fun q : Space => lowCoords q ⟨3, by norm_num⟩) = L from rfl, L.fderiv]
    simp [L, lowCoords, morseSign]

/-- The lower zero of a pair is linear of index one. -/
theorem isLinearZero_lowPair (j : Fin k) : IsLinearZero (field k) (lowPair j) 1 :=
  let h := isLinearChart_lowChart j
  ⟨by norm_num, lowChart j, h.mem_atlas, h.mem_source, h.map_center, h.differential_apply⟩

/-- An orbit into the lower zero of a pair comes from the centre. -/
theorem tendsto_atBot_of_tendsto_lowPair (j : Fin k) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ≠ lowPair j) (hlim : Tendsto (fun t => flow k t x) atTop (𝓝 (lowPair j))) :
    Tendsto (fun t => flow k t x) atBot (𝓝 0) := by
  have hsub : (coordBox (1 / 8) : Set (EuclideanSpace ℝ (Fin 4))) ⊆ (lowChart j).target :=
    fun w hw => by
    have h0 := abs_le.1 (hw 0)
    have h1 := abs_le.1 (hw 1)
    have h2 := abs_le.1 (hw 2)
    have h3 := abs_le.1 (hw 3)
    have hp : 0 < 1 - w 1 := by linarith
    refine ⟨by change w 1 < 1; linarith, ?_, ?_, ?_, ?_⟩
    · change 1 / 2 < (1 + w 1) / (1 - w 1)
      rw [lt_div_iff₀ hp]; linarith
    · change (1 + w 1) / (1 - w 1) < 3 / 2
      rw [div_lt_iff₀ hp]; linarith
    · change w 0 ^ 2 < 1
      nlinarith
    · change ‖(⟨w 2, w 3⟩ : ℂ)‖ < 1
      refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      nlinarith
  obtain ⟨T, hs, hb, hz⟩ := ((isLinearChart_lowChart j).tendsto_atTop_iff (isFlowOf_flow k)
    (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_field k)) (by norm_num : (0 : ℝ) < 1 / 8)
    hsub).1 hlim
  set w := lowChart j (flow k T x)
  have hw1 : w 1 = 0 := hz 1 (morseSign_eq_one_iff.2 (by simp))
  have hw2 : w 2 = 0 := hz 2 (morseSign_eq_one_iff.2 (by simp))
  have hw3 : w 3 = 0 := hz 3 (morseSign_eq_one_iff.2 (by simp))
  have hback : flow k T x = place j ((1, w 0, 0) : Space) := by
    rw [← (lowChart j).left_inv hs]
    change place j (lowPoint w) = _
    simp [lowPoint, hw1, hw2, hw3]
    rfl
  have hw0 : w 0 ≠ 0 := fun h0 => hx <| by
    have e : flow k T x = lowPair j := by rw [hback, h0]; rfl
    have h := congrArg (flow k (-T)) e
    rwa [← flow_add, neg_add_cancel, flow_zero, (isLinearChart_lowChart j).flow_center
      (isFlowOf_flow k) (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_field k))] at h
  rw [← tendsto_flow_atBot_shift T, hback]
  set q : Space := (1, w 0, 0)
  have hz1 : |w 0| ≤ 1 / 8 := hb 0
  have hq : q ∈ cylinder := ⟨by nlinarith [abs_le.1 hz1], by simp [q]; positivity⟩
  have he : (fun t => place j (DottedBirth.flow pairRadius t q)) =ᶠ[atBot]
      fun t => flow k t (place j q) :=
    (eventually_le_atBot 0).mono fun t ht => (flow_place_nonpos j hq (by norm_num [q]) ht).symm
  have hanti : Antitone fun t => (DottedBirth.flow pairRadius t q).2.1 ^ 2 := by
    refine antitone_of_deriv_nonpos
      (fun t => (DottedBirth.hasDerivAt_normalSq pairRadius q t).differentiableAt) fun t => ?_
    rw [(DottedBirth.hasDerivAt_normalSq pairRadius q t).deriv]
    nlinarith [DottedBirth.cut_nonneg (R := pairRadius) (DottedBirth.flow pairRadius t q),
      sq_nonneg (DottedBirth.flow pairRadius t q).2.1]
  rcases DottedBirth.tendsto_atBot_trichotomy pairRadius pairRadius_pos q with h | h | ⟨-, h, -⟩
  · refine Tendsto.congr' he (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp only [norm_place]
    exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-3) h)
  · have h2 : Tendsto (fun t => (DottedBirth.flow pairRadius t q).2.1 ^ 2) atBot (𝓝 0) := by
      simpa using (h.snd_nhds.fst_nhds).pow 2
    have hle := ge_of_tendsto h2 ((eventually_le_atBot 0).mono fun t ht => hanti ht)
    simp only [DottedBirth.flow_zero] at hle
    have := mul_self_pos.2 hw0
    nlinarith
  · exact absurd h hw0

/-- The model is a low system over the lower zeros of its pairs. -/
theorem isLowSystem (k : ℕ) :
    IsLowSystem (field k) (flow k) 0 (fun j : Fin k => lowPair j) where
  isFlow := isFlowOf_flow k
  contMDiff_field := contMDiff_vectorSpace_iff_contDiff.2 (contDiff_field k)
  source := isLinearZero_zero k
  saddle := isLinearZero_lowPair
  injective := lowPair_injective.comp Fin.val_injective
  branch := fun j _ => tendsto_atBot_of_tendsto_lowPair j

end Canon.DottedModel

end
