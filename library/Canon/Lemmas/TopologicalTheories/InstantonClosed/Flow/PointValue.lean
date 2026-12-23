/-
The value of an additive homotopy invariant on the small cap pieces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.CapPiece
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.Manifold.FrameJacobianIntegral

/-!
# The value on small cap pieces

Let `f` be a map to `ℝ³` near `q` with a zero at `q` and positive Jacobian in the frame.  In a
chart the rescaled maps `f / r` are homotopic, for small `r` and among maps which lie outside the
unit ball off a small compact set, first to their linearisations, then, along a path of linear
maps of positive determinant, to the rescaled chart itself and finally, by a translation and a
dilation, to one fixed piece.  So a function of gauge transformations which is invariant under
homotopies takes near every point one value on all small cap pieces, and if the manifold is
connected there is one value altogether.

## Main results

* `FarTopology.InstantonClosed.exists_nhds_capPiece_value`: the value near a point.
* `FarTopology.InstantonClosed.exists_capPiece_value`: the value on a connected manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Metric Module InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

/-- Linear maps of a compact family without kernel are uniformly bounded below. -/
theorem exists_forall_mul_norm_le {Γ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hΓ : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Γ p.1 p.2)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, Γ t v = 0 → v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ≤ ‖Γ t v‖ := by
  obtain ⟨p, hp, hmin⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod (NormedSpace.sphere_nonempty.2 zero_le_one))
    hΓ.norm.continuousOn
  refine ⟨‖Γ p.1 p.2‖, norm_pos_iff.2 fun h => ?_, fun t ht v => ?_⟩
  · have := hinj _ hp.1 _ h
    have h1 := hp.2
    simp [this] at h1
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h := isMinOn_iff.1 hmin (t, ‖v‖⁻¹ • v) ⟨ht, by simp [norm_smul, hv]⟩
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at h
    rwa [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hv)] at h

/-- An endomorphism of positive determinant is joined to the identity by a smooth path of
endomorphisms without kernel. -/
theorem exists_linearPath {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < L.det) :
    ∃ Γ : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Γ p.1 p.2) ∧
      (∀ t v, Γ t v = 0 → v = 0) ∧ Γ 0 = ContinuousLinearMap.id ℝ _ ∧ Γ 1 = L := by
  set T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) with hT
  have hdetT : ∀ N : Matrix (Fin 3) (Fin 3) ℝ, (T N).det = N.det := fun N => by
    rw [ContinuousLinearMap.det, hT, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  obtain ⟨γ, hγs, hγd, hγ0, hγ1⟩ := FloerAnalysis.exists_smooth_path_of_det_pos
    (A := T.symm L) (by rwa [← hdetT, StarAlgEquiv.apply_symm_apply])
  refine ⟨fun t => T (γ t), contDiff_euclidean.2 fun i => ?_, fun t v hv => ?_,
    by simp [hγ0 0 le_rfl, ContinuousLinearMap.one_def],
    by simp [hγ1 1 le_rfl]⟩
  · simp only [hT, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => ((hγs i j).comp contDiff_fst).mul
      ((contDiff_euclidean.1 contDiff_snd) j)
  · by_contra hv0
    refine (hγd t).ne' ?_
    rw [← hdetT]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => hv0 (LinearMap.ker_eq_bot'.1 h v hv)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A : Type} {Φ : (M → ℍ[ℝ]) → A}

/-- **The value near a point**: near `p` every small cap piece of a map with positive Jacobian at
its zero is homotopic to one piece. -/
theorem exists_nhds_capPiece_value
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    (p : M) :
    ∃ W ∈ 𝓝 p, ∃ c : A, ∀ q ∈ W,
      (∃ (U : Set M) (f : M → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ q ∈ U ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f U ∧ f q = 0 ∧
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => frameDeriv e.toFun i f q) ∧
      ∀ (U : Set M) (f : M → EuclideanSpace ℝ (Fin 3)), IsOpen U → q ∈ U →
        ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f U → f q = 0 →
        0 < ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => frameDeriv e.toFun i f q) →
        ∃ U₀ ∈ 𝓝 q, ∀ U' : Set M, IsOpen U' → q ∈ U' → U' ⊆ U₀ →
          ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (capPiece U' fun y => r⁻¹ • f y) = c := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set φ := extChartAt (𝓡 3) p with hφ
  set d : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    b.det fun i => chartVectorField (e.toFun i) p y with hd
  have hd0 : ∀ y ∈ φ.target, d y ≠ 0 := fun y hy =>
    (toReal_chartDensity_eq_inv_abs_det b e.isFrame p hy).2
  -- the sign and the ball
  set σ : ℝ := if 0 < d (φ p) then 1 else -1 with hσ
  have hσσ : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσn : |σ| = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσp : 0 < σ * d (φ p) := by
    rw [hσ]
    split_ifs with h
    · simpa using h
    · simpa using lt_of_le_of_ne (not_lt.1 h) (hd0 _ (mem_extChartAt_target p))
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless p
  obtain ⟨R, hR, hRT⟩ : ∃ R > 0, closedBall (φ p) R ⊆ φ.target ∩ {y | 0 < σ * d y} := by
    refine nhds_basis_closedBall.mem_iff.1 (inter_mem (hT.mem_nhds (mem_extChartAt_target p)) ?_)
    exact ((((continuousOn_det_chartVectorField b e.isFrame p).continuousAt
      (hT.mem_nhds (mem_extChartAt_target p))).const_mul σ).eventually (lt_mem_nhds hσp))
  set O := φ.source ∩ φ ⁻¹' ball (φ p) R with hO
  have hOo : IsOpen O := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) isOpen_ball
  have hφs : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ O :=
    (contMDiffOn_extChartAt (I := 𝓡 3) (x := p)).mono fun y hy => by
      simpa [hφ] using hy.1
  have hKc : ∀ {a : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}, closedBall a ρ ⊆ ball (φ p) R →
      IsCompact (φ.symm '' closedBall a ρ) ∧ φ.symm '' closedBall a ρ ⊆ O := fun {a ρ} h => by
    have hT' : closedBall a ρ ⊆ φ.target := fun v hv =>
      (hRT (ball_subset_closedBall (h hv))).1
    refine ⟨(isCompact_closedBall a ρ).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hT'), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨φ.map_target (hT' hv), by
      show φ (φ.symm v) ∈ ball (φ p) R
      rw [φ.right_inv (hT' hv)]
      exact h hv⟩
  have hout : ∀ {a : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} {y : M}, y ∈ φ.source →
      y ∉ φ.symm '' closedBall a ρ → ρ < ‖φ y - a‖ := fun {a ρ y} hy hy' => by
    by_contra h
    exact hy' ⟨φ y, mem_closedBall_iff_norm.2 (not_lt.1 h), φ.left_inv hy⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) (R / 2),
    ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source p, mem_ball_self (half_pos hR)⟩,
    Φ (capPiece O fun y => (4 / R) • σ • (φ y - φ p)), fun q hq => ?_⟩
  set a := φ q with ha
  have haR : ‖a - φ p‖ < R / 2 := mem_ball_iff_norm.1 hq.2
  have haT : a ∈ φ.target := φ.map_source hq.1
  have haq : φ.symm a = q := φ.left_inv hq.1
  have haB : a ∈ ball (φ p) R := mem_ball_iff_norm.2 (by linarith)
  have hqO : q ∈ O := ⟨hq.1, haB⟩
  have hda : 0 < σ * d a := (hRT (ball_subset_closedBall haB)).2
  constructor
  · refine ⟨O, fun y => σ • (φ y - a), hOo, hqO,
      (contDiff_const_smul σ).contMDiff.comp_contMDiffOn (hφs.sub contMDiffOn_const),
      by simp [ha], ?_⟩
    have h := det_frameDeriv_extChartAt_symm (e := e.toFun) b p haT (F := fun y => σ • (φ y - a))
      (by
        rw [haq]
        exact (((contDiff_const_smul σ).contMDiff.comp_contMDiffOn
          (hφs.sub contMDiffOn_const)).contMDiffAt
          (hOo.mem_nhds hqO)).mdifferentiableAt (by simp))
    have hD : fderiv ℝ ((fun y => σ • (φ y - a)) ∘ φ.symm) a =
        σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      refine HasFDerivAt.fderiv ?_
      refine HasFDerivAt.congr_of_eventuallyEq
        (((hasFDerivAt_id a).sub_const a).const_smul σ) ?_
      filter_upwards [hT.mem_nhds haT] with v hv
      simp [φ.right_inv hv]
    rw [haq, hD] at h
    rw [h, ContinuousLinearMap.det]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
    calc (0 : ℝ) < σ * σ * (σ * d a) := by rw [hσσ, one_mul]; exact hda
      _ = σ ^ 3 * d a := by ring
  intro U f hUo hqU hf hfq hpos
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := f ∘ φ.symm with hg
  have hgd : DifferentiableAt ℝ g a :=
    (((contDiffOn_comp_extChartAt_symm_of_forall
      (fun x hx => hf.contMDiffAt (hUo.mem_nhds hx)) p).contDiffAt
        ((isOpen_target_inter_preimage_symm hUo p).mem_nhds ⟨haT, by
          show φ.symm a ∈ U
          rwa [haq]⟩))).differentiableAt (by simp)
  set B := fderiv ℝ g a with hB
  have hdetB : 0 < σ * B.det := by
    have h := det_frameDeriv_extChartAt_symm (e := e.toFun) b p haT (F := f)
      (by rw [haq]; exact (hf.contMDiffAt (hUo.mem_nhds hqU)).mdifferentiableAt (by simp))
    rw [haq] at h
    rw [h] at hpos
    change 0 < B.det * d a at hpos
    nlinarith [mul_pos hpos hda, hσσ]
  -- the path of linear maps
  have hdet' : 0 < (σ • B).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
    calc (0 : ℝ) < σ * σ * (σ * B.det) := by rw [hσσ, one_mul]; exact hdetB
      _ = σ ^ 3 * B.det := by ring
  obtain ⟨Γ, hΓs, hΓinj, hΓ0, hΓ1⟩ := exists_linearPath hdet'
  obtain ⟨c, hc, hcb⟩ := exists_forall_mul_norm_le hΓs.continuous fun t _ => hΓinj t
  have hcB : ∀ w, c * ‖w‖ ≤ ‖B w‖ := fun w => by
    have h := hcb 1 (right_mem_Icc.2 zero_le_one) w
    rwa [hΓ1, smul_apply, norm_smul, Real.norm_eq_abs, hσn, one_mul] at h
  -- the neighbourhood
  have hlin : ∀ᶠ v in 𝓝 a, ‖g v - g a - B (v - a)‖ ≤ c / 2 * ‖v - a‖ :=
    (hasFDerivAt_iff_isLittleO.1 hgd.hasFDerivAt).def (half_pos hc)
  rw [show g a = 0 by rw [hg, Function.comp_apply, haq, hfq]] at hlin
  obtain ⟨U₁, hU₁, hU₁o, haU₁⟩ := _root_.eventually_nhds_iff.1 hlin
  refine ⟨(O ∩ U) ∩ φ ⁻¹' U₁, inter_mem (inter_mem (hOo.mem_nhds hqO) (hUo.mem_nhds hqU))
    ((continuousAt_extChartAt' hq.1).preimage_mem_nhds (hU₁o.mem_nhds haU₁)),
    fun U' hU' hqU' hU's => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, closedBall a δ ⊆ φ.target ∩ φ.symm ⁻¹' U' :=
    nhds_basis_closedBall.mem_iff.1 ((isOpen_target_inter_preimage_symm hU' p).mem_nhds
      ⟨haT, by show φ.symm a ∈ U'; rwa [haq]⟩)
  have hU'O : U' ⊆ O := fun y hy => (hU's hy).1.1
  set K := φ.symm '' closedBall a δ with hK
  have hKU' : K ⊆ U' := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hδU hv).2
  have hKc' : IsCompact K := (isCompact_closedBall a δ).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono fun v hv => (hδU hv).1)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds
    (lt_min (mul_pos (half_pos hc) hδ) (div_pos hR four_pos)))] with r hr0 hr
  have hr0 : (0 : ℝ) < r := hr0
  have hri : ∀ {x : EuclideanSpace ℝ (Fin 3)}, r ≤ ‖x‖ → 1 ≤ ‖r⁻¹ • x‖ := fun {x} hx => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_eq_div,
      one_le_div hr0]
    exact hx
  have hrc : ∀ {y : M}, y ∈ O → y ∉ K → r ≤ c / 2 * ‖φ y - a‖ := fun {y} hy hy' =>
    (hr.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left (hout hy.1 hy').le (by linarith))
  have hst : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hs1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun z : ℝ × M => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hφO : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : ℝ × M => φ z.2 - a) (univ ×ˢ O) :=
    (hφs.comp contMDiffOn_snd fun z hz => hz.2).sub contMDiffOn_const
  -- to the linearisation
  have hstep1 := apply_capPiece_eq hhom hU' hKc' hKU'
    (F := fun s y => r⁻¹ • ((1 - Real.smoothTransition s) • f y +
      Real.smoothTransition s • B (φ y - a))) (by
      refine (contDiff_const_smul r⁻¹).contMDiff.comp_contMDiffOn (ContMDiffOn.add ?_ ?_)
      · exact (contMDiffOn_const.sub hs1.contMDiffOn).smul
          (hf.comp contMDiffOn_snd fun z hz => (hU's hz.2).1.2)
      · exact hs1.contMDiffOn.smul (B.contDiff.contMDiff.comp_contMDiffOn
          (hφO.mono (prod_mono le_rfl hU'O))))
    (fun s y hy hy' => by
      refine hri ((hrc (hU'O hy) hy').trans ?_)
      have h1 : ‖f y - B (φ y - a)‖ ≤ c / 2 * ‖φ y - a‖ := by
        have := hU₁ (φ y) (hU's hy).2
        simpa [hg, φ.left_inv (hU'O hy).1] using this
      have h2 : (1 - Real.smoothTransition s) • f y + Real.smoothTransition s • B (φ y - a) =
          B (φ y - a) + (1 - Real.smoothTransition s) • (f y - B (φ y - a)) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [h2]
      have h3 := norm_sub_le_norm_add (B (φ y - a))
        ((1 - Real.smoothTransition s) • (f y - B (φ y - a)))
      have h4 : ‖(1 - Real.smoothTransition s) • (f y - B (φ y - a))‖ ≤ c / 2 * ‖φ y - a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hst s).2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hst s).1)).trans h1
      linarith [hcB (φ y - a)])
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self, one_smul,
    zero_smul, add_zero, zero_add] at hstep1
  rw [hstep1, ← capPiece_eq_of_subset hU'O fun y hy hy' => hri ((hrc hy fun h => hy' (hKU' h)).trans
    (by linarith [hcB (φ y - a), mul_nonneg hc.le (norm_nonneg (φ y - a))]))]
  -- along the path of linear maps
  have hstep2 := apply_capPiece_eq hhom hOo hKc' (hKU'.trans hU'O)
    (F := fun s y => r⁻¹ • Γ (Real.smoothTransition s) (σ • (φ y - a)))
    ((contDiff_const_smul r⁻¹).contMDiff.comp_contMDiffOn (hΓs.contMDiff.comp_contMDiffOn
      (hs1.contMDiffOn.prodMk_space ((contDiff_const_smul σ).contMDiff.comp_contMDiffOn hφO))))
    (fun s y hy hy' => by
      refine hri ((hrc hy hy').trans ?_)
      have h := hcb _ (hst s) (σ • (φ y - a))
      rw [norm_smul, Real.norm_eq_abs, hσn, one_mul] at h
      linarith [mul_nonneg hc.le (norm_nonneg (φ y - a))])
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, hΓ0, hΓ1,
    ContinuousLinearMap.id_apply, smul_apply, map_smul, smul_smul σ σ, hσσ,
    one_smul] at hstep2
  rw [← hstep2]
  -- the translation and the dilation
  obtain ⟨hK₂, hK₂O⟩ := hKc (a := φ p) (ρ := 3 * R / 4) (closedBall_subset_ball (by linarith))
  have hstep3 := apply_capPiece_eq hhom hOo hK₂ hK₂O
    (F := fun s y => ((1 - Real.smoothTransition s) * r⁻¹ + Real.smoothTransition s * (4 / R)) •
      σ • (φ y - a + Real.smoothTransition s • (a - φ p))) (by
      exact ((((contMDiff_const.sub hs1).mul contMDiff_const).add
        (hs1.mul contMDiff_const)).contMDiffOn).smul
          ((contDiff_const_smul σ).contMDiff.comp_contMDiffOn
          (hφO.add (hs1.contMDiffOn.smul contMDiffOn_const))))
    (fun s y hy hy' => by
      have h4R : 4 / R ≤ r⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hr0, inv_div]
        exact hr.trans (min_le_right _ _)
      have hl : 4 / R ≤ (1 - Real.smoothTransition s) * r⁻¹ +
          Real.smoothTransition s * (4 / R) := by
        nlinarith [(hst s).1, (hst s).2]
      have h1 : R / 4 ≤ ‖φ y - a + Real.smoothTransition s • (a - φ p)‖ := by
        have h2 : φ y - a + Real.smoothTransition s • (a - φ p) =
            (φ y - φ p) - (1 - Real.smoothTransition s) • (a - φ p) := by
          simp only [sub_smul, one_smul]
          abel
        rw [h2]
        refine le_trans ?_ (norm_sub_norm_le _ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hst s).2)]
        nlinarith [hout hy.1 hy', norm_nonneg (a - φ p), (hst s).1, (hst s).2]
      have hR4 : (0 : ℝ) < 4 / R := by positivity
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hσn, one_mul,
        abs_of_pos (hR4.trans_le hl)]
      calc (1 : ℝ) = 4 / R * (R / 4) := by field_simp
        _ ≤ _ := mul_le_mul hl h1 (by positivity) (hR4.le.trans hl))
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self, one_mul,
    zero_mul, add_zero, zero_add, zero_smul, one_smul, sub_add_sub_cancel] at hstep3
  exact hstep3

/-- **The value on a connected manifold**: all small cap pieces of maps with positive Jacobian at
their zeros have one value. -/
theorem exists_capPiece_value [ConnectedSpace M]
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1)) :
    ∃ c : A, ∀ (q : M) (U : Set M) (f : M → EuclideanSpace ℝ (Fin 3)), IsOpen U → q ∈ U →
      ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f U → f q = 0 →
      0 < ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => frameDeriv e.toFun i f q) →
      ∃ U₀ ∈ 𝓝 q, ∀ U' : Set M, IsOpen U' → q ∈ U' → U' ⊆ U₀ →
        ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (capPiece U' fun y => r⁻¹ • f y) = c := by
  choose W hW c hc using exists_nhds_capPiece_value e hhom
  have huniq : ∀ p p' q, q ∈ W p → q ∈ W p' → c p = c p' := fun p p' q hp hp' => by
    obtain ⟨U, f, hU, hqU, hf, hfq, hpos⟩ := (hc p q hp).1
    obtain ⟨U₀, hU₀, h₀⟩ := (hc p q hp).2 U f hU hqU hf hfq hpos
    obtain ⟨U₁, hU₁, h₁⟩ := (hc p' q hp').2 U f hU hqU hf hfq hpos
    obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.1 (inter_mem hU₀ hU₁)
    obtain ⟨r, hr, hr'⟩ := ((h₀ V hVo hqV (hV.trans inter_subset_left)).and
      (h₁ V hVo hqV (hV.trans inter_subset_right))).exists
    exact hr.symm.trans hr'
  have hlc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun p =>
    mem_of_superset (hW p) fun q hq => huniq q p q (mem_of_mem_nhds (hW q)) hq
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  refine ⟨c p, fun q U f hU hqU hf hfq hpos => ?_⟩
  rw [hlc.apply_eq_of_preconnectedSpace p q]
  exact (hc q q (mem_of_mem_nhds (hW q))).2 U f hU hqU hf hfq hpos

end FarTopology.InstantonClosed
