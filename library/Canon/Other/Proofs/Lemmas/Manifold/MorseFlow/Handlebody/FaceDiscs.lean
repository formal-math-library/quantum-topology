import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.EqualCountExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Complement

/-!
# The faces of the slabs seen from the source

In the coordinates of the basin of the source each face of a slab is, up to the length, a disc in
the flat disc at the distance of the thickness beside its saddle. No ray meets these flat discs
twice, and their germs at the centres are cone germs.

## Main definitions

* `HeegaardFlow.MiddleSurface.SaddleBands.faceVector`: the flat discs seen from the source.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.faceVector_ray`: they lie on distinct rays;
* `HeegaardFlow.MiddleSurface.SaddleBands.exists_invFun_slab_eq`: the faces of the slabs.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- The distance from the centre in a flat disc, against that in a face of a slab. -/
def faceProfile (ρ : ℝ) : ℝ := min (ρ / 2) ((1 / 2 + ρ) / 4)

theorem faceProfile_strictMono : StrictMono faceProfile := fun a b h =>
  lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))

theorem continuous_faceProfile : Continuous faceProfile := by unfold faceProfile; fun_prop

theorem faceProfile_bounds {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    0 ≤ faceProfile ρ ∧ faceProfile ρ ≤ 3 / 8 :=
  ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- The determinant of the flow box at a point of the first axis. -/
theorem det_fderiv_footSlab (σ : ℝ) :
    LinearMap.det (fderiv ℝ (HeegaardFlow.footSlab σ) 0).toLinearMap = -σ := by
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun l => EuclideanSpace.proj (𝕜 := ℝ) l
  have hd : HasFDerivAt (HeegaardFlow.footSlab σ)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![-σ • pr 0, pr 1, pr 2])) 0 := by
    rw [show HeegaardFlow.footSlab σ = fun z : EuclideanSpace ℝ (Fin 3) =>
      !₂[exp (-z 0) * σ, exp (z 0) * z 1, exp (z 0) * z 2] from
      funext (HeegaardFlow.footSlab_eq σ)]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp 0
      (f := fun z : EuclideanSpace ℝ (Fin 3) =>
        ![exp (-z 0) * σ, exp (z 0) * z 1, exp (z 0) * z 2]) (hasFDerivAt_pi.2 fun l => ?_)
    fin_cases l
    · exact ((pr 0).hasFDerivAt.fun_neg.exp.mul_const σ).congr_fderiv (by ext v; simp [pr])
    · exact ((pr 0).hasFDerivAt.exp.mul (pr 1).hasFDerivAt).congr_fderiv (by ext v; simp [pr])
    · exact ((pr 0).hasFDerivAt.exp.mul (pr 2).hasFDerivAt).congr_fderiv (by ext v; simp [pr])
  rw [hd.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, pr]

namespace HeegaardFlow.MiddleSurface.SaddleBands

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
  (B : m.SaddleBands)

/-- The two distances of the flat discs from their saddle. -/
def faceLevel (b : Bool) : ℝ := if b then B.thickness else -B.thickness

theorem abs_faceLevel (b : Bool) : |B.faceLevel b| = B.thickness := by
  cases b <;> simp [faceLevel, abs_of_pos B.thickness_pos]

theorem faceLevel_ne_zero (b : Bool) : B.faceLevel b ≠ 0 := by
  cases b <;> simp [faceLevel, B.thickness_pos.ne']

theorem faceLevel_injective : Injective B.faceLevel := fun b b' h => by
  have := B.thickness_pos
  cases b <;> cases b' <;> simp [faceLevel] at h ⊢ <;> linarith

/-- A point of a flat disc beside a saddle. -/
def facePoint (q : H.zeros 1) (b : Bool) (u : EuclideanSpace ℝ (Fin 2)) : M.carrier :=
  B.chartPoint q (B.faceLevel b) u

/-- The same in the coordinates of the basin. -/
def faceVector (E : EuclideanSpace ℝ (Fin 3) → M.carrier) (q : H.zeros 1) (b : Bool)
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  invFun E (B.facePoint q b u)

theorem axialPoint_zero_right (σ : ℝ) :
    axialPoint σ (0 : EuclideanSpace ℝ (Fin 2)) = GraphSplitting.axisPoint σ := by
  ext l; fin_cases l <;> simp [axialPoint, GraphSplitting.axisPoint]

/-- Off the centre the orbit of a point of a flat disc meets the tube. -/
theorem exists_flow_facePoint_eq (q : H.zeros 1) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hu2 : ‖u‖ ≤ B.radius q / 2) :
    H.flow (-log (2 * (‖u‖ / B.radius q))) (B.facePoint q b u) =
      B.chartPoint q (2 * (‖u‖ / B.radius q) * B.faceLevel b) (B.rimVector q u) := by
  have hr := B.radius_pos q
  have hn : ‖(B.radius q)⁻¹ • u‖ = ‖u‖ / B.radius q := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, div_eq_inv_mul]
  have hv : B.rimVector q ((B.radius q)⁻¹ • u) = B.rimVector q u := by
    rw [rimVector, rimVector, hn, smul_smul]
    congr 1
    field_simp [hr.ne', norm_ne_zero_iff.2 hu]
  have e := B.flow_chartPoint_lid q (σ := B.faceLevel b) (z := (B.radius q)⁻¹ • u)
    (B.abs_faceLevel b).le (smul_ne_zero (inv_ne_zero hr.ne') hu)
    (by rw [hn, div_le_iff₀ hr]; linarith)
  rwa [hn, hv, smul_inv_smul₀ hr.ne'] at e

theorem abs_scaled_faceLevel (q : H.zeros 1) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)}
    (hu2 : ‖u‖ ≤ B.radius q / 2) :
    |2 * (‖u‖ / B.radius q) * B.faceLevel b| ≤ B.thickness := by
  have hr := B.radius_pos q
  rw [abs_mul, B.abs_faceLevel, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left B.thickness_pos.le ?_
  rw [mul_div_assoc', div_le_one hr]
  linarith

theorem facePoint_mem_range_collar (q : H.zeros 1) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hu2 : ‖u‖ ≤ B.radius q / 2) : B.facePoint q b u ∈ range m.collar := by
  have h : B.chartPoint q (2 * (‖u‖ / B.radius q) * B.faceLevel b) (B.rimVector q u) ∈
      range m.collar :=
    (B.axialPoint_mem_chartDomain q (B.abs_scaled_faceLevel q b hu2) (B.norm_rimVector q hu)).2
  rw [← H.isFlow.neg_apply (-log (2 * (‖u‖ / B.radius q))) (B.facePoint q b u),
    B.exists_flow_facePoint_eq q b hu hu2]
  exact m.flow_mem_range h _

/-- The flat discs lie in the basin of the source. -/
theorem facePoint_mem_basin {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    (q : H.zeros 1) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)} (hu2 : ‖u‖ ≤ B.radius q / 2) :
    B.facePoint q b u ∈ range E ∧ B.facePoint q b u ≠ H.source := by
  have hr := B.radius_pos q
  by_cases hu : u = 0
  · obtain ⟨h1, h2⟩ := H.tendsto_atBot_axisPoint (B.isLinearChart q) hr (B.box_subset q) q.2
      (σ := B.faceLevel b) (B.abs_le_radius q (B.abs_faceLevel b).le) (B.faceLevel_ne_zero b)
    rw [hu, facePoint, chartPoint, axialPoint_zero_right]
    exact ⟨hE.mem_range_iff.2 h1, h2⟩
  have hcol := B.facePoint_mem_range_collar q b hu hu2
  have hsl : H.source ∈ H.lowGraph := .inl (H.mem_zeros_zero_iff.2 rfl)
  refine ⟨hE.mem_range_iff.2 ?_, fun e => (m.mem_range_iff.1 hcol).1 (e ▸ hsl)⟩
  refine (H.exists_tendsto_atBot_of_mem_lowPart
    (H.mem_lowPart_iff.2 (m.mem_range_iff.1 hcol).2)).resolve_right ?_
  rintro ⟨q', hq', hlim⟩
  have e := B.exists_flow_facePoint_eq q b hu hu2
  have hlim' := (H.toLinearZeroFlow.tendsto_atBot_flow_iff
    (s := -log (2 * (‖u‖ / B.radius q))) (x := B.facePoint q b u) (p := q')).2 hlim
  rw [e] at hlim'
  have hmem := B.axialPoint_mem_chartDomain q (B.abs_scaled_faceLevel q b hu2)
    (B.norm_rimVector q hu)
  have hfoot : m.foot (B.chartPoint q (2 * (‖u‖ / B.radius q) * B.faceLevel b) (B.rimVector q u)) ∈
      (B.core ⟨q', hq'⟩).range := by
    rw [B.range_core]
    exact (m.foot_mem_comingFrom_iff hmem.2).2 hlim'
  obtain ⟨a, ha⟩ := hfoot
  set v : EuclideanSpace ℝ (Fin 2) := !₂[B.radius ⟨q', hq'⟩ / 2 * cos (2 * π * a),
    B.radius ⟨q', hq'⟩ / 2 * sin (2 * π * a)]
  have hv : ‖v‖ = B.radius ⟨q', hq'⟩ / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, sqrt_eq_iff_eq_sq (by positivity)
      (by linarith [B.radius_pos ⟨q', hq'⟩])]
    simp only [v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (B.radius ⟨q', hq'⟩ / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * a)
  have ha' : m.foot (B.chartPoint ⟨q', hq'⟩ 0 v) =
      m.foot (B.chartPoint q (2 * (‖u‖ / B.radius q) * B.faceLevel b) (B.rimVector q u)) := by
    rw [← ha]
    change _ = m.foot ((B.chart _).symm (saddleTube _ _ (a, 0)))
    rw [chartPoint]
    congr 2
    ext l
    fin_cases l <;> simp [saddleTube, axialPoint, v]
  obtain ⟨-, hσ, -⟩ := B.foot_chartPoint_injective _ (σ := 0) (by simpa using B.thickness_pos.le)
    hv (B.abs_scaled_faceLevel q b hu2) (B.norm_rimVector q hu) ha'
  have : 0 < ‖u‖ / B.radius q := div_pos (norm_pos_iff.2 hu) hr
  exact B.faceLevel_ne_zero b (by nlinarith)

/-- No ray meets the flat discs twice. -/
theorem faceVector_ray {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    {q q' : H.zeros 1} {b b' : Bool} {u u' : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : 0 < a)
    (hu : ‖u‖ ≤ B.radius q / 2) (hu' : ‖u'‖ ≤ B.radius q' / 2)
    (h : B.faceVector E q b u = a • B.faceVector E q' b' u') : q = q' ∧ b = b' ∧ u = u' := by
  obtain ⟨⟨y, hy⟩, -⟩ := B.facePoint_mem_basin hE q b hu
  obtain ⟨⟨y', hy'⟩, -⟩ := B.facePoint_mem_basin hE q' b' hu'
  have hflow : B.facePoint q b u = H.flow (log a) (B.facePoint q' b' u') := by
    rw [faceVector, faceVector, ← hy, ← hy', leftInverse_invFun hE.injective,
      leftInverse_invFun hE.injective] at h
    rw [← hy, ← hy', h, ← exp_log ha, hE.map_exp_smul, log_exp]
  have haxis : ∀ {q : H.zeros 1} {b : Bool},
      Tendsto (fun t => H.flow t (B.facePoint q b 0)) atTop (𝓝 q.1) := fun {q b} => by
    rw [facePoint, chartPoint, axialPoint_zero_right]
    exact H.tendsto_atTop_axisPoint (B.isLinearChart q) (B.radius_pos q) (B.box_subset q)
      (B.abs_le_radius q (B.abs_faceLevel b).le)
  have haxisLow : ∀ {q : H.zeros 1} {b : Bool}, B.facePoint q b 0 ∈ H.lowGraph :=
    fun {q b} => .inr ⟨q.1, q.2, haxis⟩
  by_cases h0 : u = 0
  · have h0' : u' = 0 := by
      by_contra hne
      have := m.flow_mem_range (B.facePoint_mem_range_collar q' b' hne hu') (log a)
      rw [← hflow, h0] at this
      exact (m.mem_range_iff.1 this).1 haxisLow
    subst h0 h0'
    have hlim := haxis (q := q) (b := b)
    rw [hflow, H.toLinearZeroFlow.tendsto_atTop_flow_iff] at hlim
    obtain rfl : q = q' := Subtype.ext (tendsto_nhds_unique hlim haxis)
    refine ⟨rfl, B.faceLevel_injective ?_, rfl⟩
    rw [facePoint, facePoint, chartPoint, chartPoint, axialPoint_zero_right,
      axialPoint_zero_right] at hflow
    have hp := H.pos_of_flow_axisPoint (B.isLinearChart q) (B.box_subset q)
      (B.abs_le_radius q (B.abs_faceLevel b).le) (B.abs_le_radius q (B.abs_faceLevel b').le)
      (B.faceLevel_ne_zero b') hflow
    cases b <;> cases b' <;> simp [faceLevel] at hp ⊢ <;>
      nlinarith [mul_pos B.thickness_pos B.thickness_pos]
  · have h0' : u' ≠ 0 := fun e => by
      have hc := B.facePoint_mem_range_collar q b h0 hu
      rw [hflow, e] at hc
      exact (m.mem_range_iff.1 hc).1 ((H.flow_mem_lowGraph_iff _).2 haxisLow)
    have hm := B.axialPoint_mem_chartDomain q (B.abs_scaled_faceLevel q b hu)
      (B.norm_rimVector q h0)
    have hm' := B.axialPoint_mem_chartDomain q' (B.abs_scaled_faceLevel q' b' hu')
      (B.norm_rimVector q' h0')
    have hf : m.foot (B.chartPoint q (2 * (‖u‖ / B.radius q) * B.faceLevel b) (B.rimVector q u)) =
        m.foot (B.chartPoint q' (2 * (‖u'‖ / B.radius q') * B.faceLevel b')
          (B.rimVector q' u')) := by
      rw [← B.exists_flow_facePoint_eq q b h0 hu, ← B.exists_flow_facePoint_eq q' b' h0' hu',
        hflow, m.foot_flow (m.flow_mem_range (B.facePoint_mem_range_collar q' b' h0' hu') _),
        m.foot_flow (B.facePoint_mem_range_collar q' b' h0' hu'),
        m.foot_flow (B.facePoint_mem_range_collar q' b' h0' hu')]
    obtain ⟨rfl, hσ, hv⟩ := B.foot_chartPoint_injective q (B.abs_scaled_faceLevel q b hu)
      (B.norm_rimVector q h0) (B.abs_scaled_faceLevel q' b' hu') (B.norm_rimVector q' h0') hf
    have hr := B.radius_pos q
    have hn : ‖u‖ = ‖u'‖ := by
      have key : ∀ (x : ℝ) (c : Bool), 0 ≤ x →
          |2 * x * B.faceLevel c| = 2 * x * B.thickness := fun x c hx => by
        rw [abs_mul, B.abs_faceLevel, abs_of_nonneg (by linarith)]
      have e := congrArg abs hσ
      rw [key _ b (by positivity), key _ b' (by positivity)] at e
      have := mul_right_cancel₀ B.thickness_pos.ne' e
      field_simp at this
      linarith
    rw [hn] at hσ
    refine ⟨rfl, B.faceLevel_injective (mul_left_cancel₀ ?_ hσ), ?_⟩
    · have := norm_pos_iff.2 h0'
      positivity
    rw [rimVector, rimVector, hn] at hv
    exact smul_right_injective _ (div_ne_zero (half_pos hr).ne' (norm_ne_zero_iff.2 h0')) hv

theorem faceVector_ne_zero {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    (q : H.zeros 1) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ B.radius q / 2) :
    B.faceVector E q b u ≠ 0 := fun h => by
  obtain ⟨hm, hne⟩ := B.facePoint_mem_basin hE q b hu
  exact hne ((hE.invFun_eq_zero_iff hm).1 h)

theorem continuousOn_faceVector {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    (q : H.zeros 1) (b : Bool) :
    ContinuousOn (B.faceVector E q b) (ball 0 (B.radius q / 2)) := fun u hu => by
  have hu' := (mem_ball_zero_iff.1 hu).le
  refine (((hE.isLocalDiffeomorphAt_invFun
    (B.facePoint_mem_basin hE q b hu').1).contMDiffAt.continuousAt).comp
    (f := B.facePoint q b) ?_).continuousWithinAt
  exact ((B.chart q).continuousAt_symm (B.box_subset q (axialPoint_mem_coordBox
    (B.abs_le_radius q (B.abs_faceLevel b).le)
    (by linarith [B.radius_pos q])))).comp_of_eq (by fun_prop) rfl

/-- The germs at the centres of the flat discs are cone germs. -/
theorem footGerm_join {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (q : H.zeros 1) (b : Bool)
    (u : EuclideanSpace ℝ (Fin 2)) :
    footGerm E (B.chart q) (B.faceLevel b) (Cone.join (0, u)) = B.faceVector E q b u := by
  rw [faceVector, facePoint, chartPoint, footGerm]
  congr 2
  ext l
  fin_cases l <;> simp [footSlab_eq, axialPoint]

/-- A face of a slab lies over its flat disc. -/
theorem exists_invFun_slab_eq {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    {c : ℝ} (q : H.zeros 1) (b : Bool) {w : SlabDomain} (hw : (w.2 : ℝ) = if b then 1 else -1) :
    ∃ a : ℝ, 0 < a ∧ invFun E (B.slab q c w) = a • B.faceVector E q b
      ((B.radius q * (faceProfile ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ /
        ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)) • (w.1 : EuclideanSpace ℝ (Fin 2))) := by
  have hr := B.radius_pos q
  have hlev : (w.2 : ℝ) * B.slabHeight = B.faceLevel b / 2 := by
    rw [hw, slabHeight, faceLevel]
    cases b <;> simp [neg_div]
  suffices h : ∃ t : ℝ, B.slab q c w = H.flow t (B.facePoint q b
      ((B.radius q * (faceProfile ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ /
        ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)) • (w.1 : EuclideanSpace ℝ (Fin 2)))) by
    obtain ⟨t, ht⟩ := h
    refine ⟨exp t, exp_pos t, ?_⟩
    rw [ht, faceVector, hE.invFun_flow]
    refine (B.facePoint_mem_basin hE q b ?_).1
    obtain ⟨p0, p1⟩ := faceProfile_bounds (norm_nonneg (w.1 : EuclideanSpace ℝ (Fin 2)))
      (mem_closedBall_zero_iff.1 w.1.2)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, mul_assoc,
      abs_of_nonneg (div_nonneg p0 (norm_nonneg _))]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (3 / 8 : ℝ)) hr.le).trans (by linarith)
    by_cases hz : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 0
    · rw [hz, mul_zero]; norm_num
    · rwa [div_mul_cancel₀ _ hz]
  by_cases hz : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
  · refine ⟨log 2, ?_⟩
    have hb : ∀ σ : ℝ, |σ| ≤ B.thickness →
        axialPoint σ (0 : EuclideanSpace ℝ (Fin 2)) ∈ coordBox (B.radius q) := fun σ hσ =>
      axialPoint_mem_coordBox (B.abs_le_radius q hσ) (by simp [hr.le])
    have h2 : |B.faceLevel b / 2| ≤ B.thickness := by
      rw [abs_div, B.abs_faceLevel, abs_two]; linarith [B.thickness_pos]
    have e : linFlow 1 (log 2) (axialPoint (B.faceLevel b) (0 : EuclideanSpace ℝ (Fin 2))) =
        axialPoint (B.faceLevel b / 2) 0 := by
      rw [linFlow_axialPoint, smul_zero, exp_neg, exp_log two_pos]; ring_nf
    simp only [slab, hz, norm_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte, smul_zero,
      hlev, facePoint, chartPoint]
    rw [(B.isLinearChart q).flow_symm H.isFlow H.contMDiff_field (B.box_subset q)
      (hb _ (B.abs_faceLevel b).le) (e ▸ hb _ h2), e]
  · set z := (w.1 : EuclideanSpace ℝ (Fin 2))
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hp0 : 0 < faceProfile ‖z‖ := lt_min (by linarith) (by linarith)
    set u := (B.radius q * (faceProfile ‖z‖ / ‖z‖)) • z
    have hpos : 0 < B.radius q * (faceProfile ‖z‖ / ‖z‖) := by positivity
    have hu : u ≠ 0 := smul_ne_zero hpos.ne' hz
    have hnu : ‖u‖ / B.radius q = faceProfile ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]; field_simp
    have hu2 : ‖u‖ ≤ B.radius q / 2 := by
      have := (faceProfile_bounds hn.le (mem_closedBall_zero_iff.1 w.1.2)).2
      rw [← hnu, div_le_iff₀ hr] at this
      linarith
    have hrim : B.rimVector q u = B.rimVector q z := by
      rw [rimVector, rimVector, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul]
      congr 1
      field_simp
    have hσ : B.slabLevel w = 2 * faceProfile ‖z‖ * B.faceLevel b := by
      rw [slabLevel, hlev, faceProfile]
      split_ifs with h
      · rw [min_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith)]; ring
    refine ⟨B.slabTime q c w + -log (2 * faceProfile ‖z‖), ?_⟩
    have hP : B.chartPoint q (B.slabLevel w) (B.rimVector q z) ∈ range m.collar :=
      (B.axialPoint_mem_chartDomain q (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hz)).2
    rw [H.isFlow.map_add, ← hnu, B.exists_flow_facePoint_eq q b hu hu2, hnu, hrim, ← hσ,
      B.slab_eq_collar q c hz, ← m.collar_coords (m.flow_mem_range hP _), m.coords_flow hP,
      add_comm (B.slabTime q c w)]
    rfl

end HeegaardFlow.MiddleSurface.SaddleBands

end Canon
