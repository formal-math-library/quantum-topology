/-
Attaching links of a gradient-like field in a level given by the proof.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.Links5.Proofs.Cerf.MorseCut

/-!
# Attaching links of a given field in a given level

The proof's nodes of half a gradient-like field of a Morse function have cuts.  The zero level of
each of these is the level of an attaching link given by the Morse function and the field: the
attaching circles of the critical points of index two are followed to the level, and narrow enough
they are disjoint there.

## Main results

* `Links5.Cerf.exists_isFieldNode_of_cut`: the attaching link in a given level.
-/

open Set Filter Function Metric HandleCalculus.Cerf Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- An embedding of the plane by which the narrow side of a box becomes the solid torus
`|x|² = 2 + |y|²` over the closed unit disc. -/
theorem exists_torus_coordinate :
    ∃ η : ℂ → ℂ, ContDiff ℝ ∞ η ∧ Injective η ∧ (∀ w, Injective (fderiv ℝ η w)) ∧
      ∀ w, ‖w‖ ≤ 1 → squash (η w) = (4⁻¹ : ℝ) • √(2 + ‖w‖ ^ 2) • w := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (b := 3 / 2) (by norm_num)
  set G : ℂ → ℂ := fun w => (4⁻¹ : ℝ) • √(2 + ‖w‖ ^ 2) • w
  have hG : ContDiff ℝ ∞ G := ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun w => by positivity).smul contDiff_id).const_smul _)
  set L : ℂ → ℂ := fun y => (√(1 + √(1 + ‖(4 : ℝ) • y‖ ^ 2)))⁻¹ • (4 : ℝ) • y
  have hL : ContDiff ℝ ∞ L := by
    have h1 : ContDiff ℝ ∞ fun y : ℂ => (4 : ℝ) • y := contDiff_const_smul _
    have h2 : ContDiff ℝ ∞ fun y : ℂ => √(1 + ‖(4 : ℝ) • y‖ ^ 2) :=
      (contDiff_const.add (h1.norm_sq ℝ)).sqrt fun y => by positivity
    exact ((((contDiff_const.add h2).sqrt fun y => by positivity).inv
      fun y => by positivity).smul h1)
  have hLG : ∀ w, L (G w) = w := fun w => by
    have h1 : (4 : ℝ) • G w = √(2 + ‖w‖ ^ 2) • w := smul_inv_smul₀ (by norm_num) _
    have h2 : 1 + ‖√(2 + ‖w‖ ^ 2) • w‖ ^ 2 = (1 + ‖w‖ ^ 2) ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    simp only [L]
    rw [h1, h2, Real.sqrt_sq (by positivity), show 1 + (1 + ‖w‖ ^ 2) = 2 + ‖w‖ ^ 2 by ring,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hGlt : ∀ w, ‖w‖ < 3 / 2 → ‖G w‖ < 1 := fun w hw => by
    have h1 : ‖w‖ ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw.le 2
    have h2 : ‖G w‖ ^ 2 = (2 + ‖w‖ ^ 2) * ‖w‖ ^ 2 / 16 := by
      simp only [G, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [← abs_of_nonneg (norm_nonneg (G w)), ← sq_lt_one_iff_abs_lt_one, h2]
    nlinarith [sq_nonneg ‖w‖]
  have hs : ∀ w, squash (unsquash (G (ψ w))) = G (ψ w) := fun w => squash_unsquash (hGlt _ (hψb w))
  have hη : ContDiff ℝ ∞ fun w => unsquash (G (ψ w)) := contDiff_iff_contDiffAt.2 fun w =>
    ContDiffAt.comp (g := unsquash) w (contDiffAt_unsquash (hGlt _ (hψb w)))
      (hG.comp hψ).contDiffAt
  have hinv : ∀ w, σ (L (squash (unsquash (G (ψ w))))) = w := fun w => by rw [hs, hLG, hσψ]
  refine ⟨fun w => unsquash (G (ψ w)), hη, fun w w' h => ?_, fun w => ?_, fun w hw => ?_⟩
  · rw [← hinv w, ← hinv w']
    exact congrArg (fun z => σ (L (squash z))) h
  · refine injective_fderiv_of_leftInverse (K := fun z => σ (L (squash z))) ?_
      (hη.differentiable (by simp) w) (Eventually.of_forall hinv)
    refine DifferentiableAt.comp (g := σ) _ ?_
      ((hL.comp contDiff_squash).differentiable (by simp) _)
    show DifferentiableAt ℝ σ (L (squash (unsquash (G (ψ w)))))
    rw [hs, hLG]
    exact (hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)
  · show squash (unsquash (G (ψ w))) = _
    rw [hs, hψ1 w hw]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}

/-- At a critical point of index two a pseudo-gradient in normal form has a chart with the negative
coordinates first. -/
theorem exists_attaching_chart (h : Export.Manifold.IsPseudoGradient 4 f X) {p : M}
    (hp : Manifold.IsCriticalPoint (𝓡 4) f p) (hi : Manifold.morseIndexB (𝓡 4) f p = 2) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, p ∈ e.source ∧ e p = 0 ∧ ∀ x ∈ e.source,
      f x = f p - e x 0 ^ 2 - e x 1 ^ 2 + e x 2 ^ 2 + e x 3 ^ 2 ∧
        mfderiv (𝓡 4) (𝓡 4) e x (X x) = !₂[-2 * e x 0, -2 * e x 1, 2 * e x 2, 2 * e x 3] := by
  obtain ⟨i, e, he, hl⟩ := Manifold.exists_isMorseChart_of_normalForm h hp
  have h4 : IsMorseChart f p (min i 4) e := ⟨he.1, he.2.1, he.2.2.1,
    fun w hw => by simpa only [morseSign_min] using he.2.2.2 w hw⟩
  obtain rfl : i = 2 := by
    have := Manifold.morseIndexB_eq_of_isMorseChart (min_le_right _ _) h4
    omega
  refine ⟨e, he.1, he.2.1, he.2.2.1, fun x hx => ⟨?_, ?_⟩⟩
  · rw [he.2.2.2 x hx, Fin.sum_univ_four]
    simp [morseSign]
    ring
  · refine PiLp.ext fun l => (hl x hx l).trans ?_
    fin_cases l <;> simp [morseSign]

variable [CompactSpace M] [T2Space M] {φ : ℝ → M → M} {h : M → ℝ}

/-- The level of every cut of the proof for half a pseudo-gradient in normal form is that of an
attaching link of this field, and so is the part below it. -/
theorem exists_isFieldNode_of_cut (hX : Export.Manifold.IsPseudoGradient 4 f X)
    (hφ : IsFlowOf φ (half X)) (hh : IsFlowCut (half X) h)
    (hneg : ∀ p i, IsLinearZero (half X) p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero (half X) p i → 2 ≤ i → IsLinearZero (half X) q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ N : Published5.Cerf.AttachingLink M, Published5.Cerf.IsAttachingLinkOf f X N ∧
      (∀ x, N.cut x < 0 ↔ h x < 0) ∧ ∀ x, N.cut x = 0 ↔ h x = 0 := by
  obtain ⟨k, hk, hkn, hk0⟩ := exists_isPseudoGradient_of_cut hX hφ hh
  have hlink := isLinearZero_half_iff hk
  suffices H : ∃ N : Published5.Cerf.AttachingLink M,
      Published5.Cerf.IsAttachingLinkOf f X N ∧ N.cut = k by
    obtain ⟨N, hN, rfl⟩ := H
    exact ⟨N, hN, hkn, hk0⟩
  replace hneg : ∀ p i, IsLinearZero (half X) p i → (k p < 0 ↔ i ≤ 1) := fun p i h =>
    (hkn p).trans (hneg p i h)
  replace hh : IsFlowCut (half X) k := ⟨hk.isMorseFunction.contMDiff, fun x hx =>
    (isPseudoGradient_half hk).pos x fun hc => (hh.pos x ((hk0 x).1 hx)).ne' (by
      rw [(isPseudoGradient_half hk).eq_zero x hc, map_zero])⟩
  have hpg := isPseudoGradient_half hX
  have hlin := isLinearZero_half_iff hX
  have hf : Canon.IsMorseFunction (𝓡 4) f := Export.Manifold3.isMorseFunction_of_nondegenerate
    hX.isMorseFunction.contMDiff hX.isMorseFunction.nondegenerate
  have hzero : ∀ p, half X p = 0 → ∃ i, IsLinearZero (half X) p i := fun p hp =>
    ⟨_, (hlin p _).2 ⟨Manifold.isCriticalPoint_of_eq_zero hpg.pos hp, rfl⟩⟩
  have hfin :
      {q | Manifold.IsCriticalPoint (𝓡 4) f q ∧ Manifold.morseIndexB (𝓡 4) f q = 2}.Finite :=
    hf.finite_setOf_isCriticalPoint.subset fun q hq => hq.1
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin
    {q | Manifold.IsCriticalPoint (𝓡 4) f q ∧ Manifold.morseIndexB (𝓡 4) f q = 2}
    (h := hfin.to_subtype)
  set p := g.symm
  choose e he hpe hep hform using fun i => exists_attaching_chart hX (p i).2.1 (p i).2.2
  have hec : ∀ i, IsLinearChart (half X) (p i) 2 (e i) := fun i =>
    isLinearChart_half (he i) (hpe i) (hep i) fun x hx => (hform i x hx).2
  -- disjoint boxes in the charts
  obtain ⟨R, hR0, hRt, hdis⟩ := exists_disjoint_coordBox
    (Subtype.val_injective.comp p.injective) hpe hep
  set c : Fin m → ℂ × ℂ → M := fun i q => (e i).symm (boxCoords ((R i / 2) • q)) with hcdef
  have hc : ∀ i, IsFlowBox φ (c i) := fun i =>
    isFlowBox_chart hpg.contMDiff_field hφ (hec i) (hR0 i) (hRt i)
  have hc0 : ∀ i, c i 0 = p i := fun i => by
    simp only [hcdef, smul_zero, map_zero]
    rw [← hep i, (e i).left_inv (hpe i)]
  have hcdis : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain) :=
    fun i j hij => by
      refine (hdis hij).mono ?_ ?_ <;>
      · rintro _ ⟨q, hq, rfl⟩
        exact mem_image_of_mem _ (boxCoords_smul_mem_coordBox (hR0 _).le hq)
  obtain ⟨δ, hδ, hδ1, hcr, honce⟩ := exists_good_scale hh hφ hc hcdis fun i u hu =>
    box_core_crossed hpg hf hφ hzero hh hneg hno (hc i)
      ((hc0 i).symm ▸ (hlin _ _).2 (p i).2) hu
  -- their narrow sides in the coordinates of the solid tori
  set c' : Fin m → ℂ × ℂ → M := fun i q => c i (q.1, δ • q.2)
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < δ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ hq
  have htubes := isTubeSystem_sideTube hh hφ (fun i => isFlowBox_scale (hc i) hδ hδ1)
    (fun i q h1 h2 => hcr i (q.1, δ • q.2) h1 (hlt q h2)) fun i j q q' h1 h2 h1' h2' t ht => by
      obtain ⟨hij, e⟩ := honce i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hlt q h2) h1' (hlt q' h2')
        t ht
      simp only [Prod.mk.injEq] at e
      exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  obtain ⟨η, hη, hηi, hηd, hηw⟩ := exists_torus_coordinate
  have hT := htubes.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl) (fun _ => hη)
    (fun _ => hηi) fun _ => hηd
  simp only [zero_add, one_mul] at hT
  have hne : ∀ x, k x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx h0 =>
    (hh.pos x hx).ne' (by rw [differential, h0]; rfl)
  have hball : ∀ i, closedBall 0 (R i) ⊆ (e i).target := fun i y hy => hRt i fun l =>
    (PiLp.norm_apply_le y l).trans (mem_closedBall_zero_iff.1 hy)
  have hδR : ∀ i, 2 * (R i / 2 * √δ / 2) ≤ R i := fun i => by
    have := Real.sqrt_le_one.2 hδ1
    nlinarith [hR0 i]
  have hδ0 : ∀ i, 0 < R i / 2 * √δ / 2 := fun i => by
    have := hR0 i
    positivity
  refine ⟨{
    cut := k
    contMDiff_cut := hh.contMDiff
    isRegularValue_cut := fun x hx => ⟨hh.contMDiff.mdifferentiable (by simp) x,
      LinearMap.surjective (R := ℝ) (M := EuclideanSpace ℝ (Fin 4)) fun h0 =>
        hne x hx (ContinuousLinearMap.coe_injective h0)⟩
    isCompact_nonpos := (isClosed_le hh.contMDiff.continuous continuous_const).isCompact
    isNondegenerate_of_neg := fun q hq _ => hk.isMorseFunction.nondegenerate q hq
    index_le_one_of_neg := fun q hq h0 => (hneg q _ ((hlink q _).2 ⟨hq, rfl⟩)).1 h0
    numTubes := m
    tube := _
    isTubeFamily := isTubeFamily_of_isTubeSystem hT },
    ⟨hX, fun x hx => ?_, fun q hq hi => ?_, fun q hq hi => ?_, p,
    fun i => ⟨e i, he i, R i / 2 * √δ / 2, hpe i, hep i, hform i, hδ0 i,
      (closedBall_subset_closedBall (hδR i)).trans (hball i), fun t w hw => ?_⟩⟩, rfl⟩
  · have := hh.pos x hx
    rw [half, map_smul] at this
    exact pos_of_mul_pos_right this (by norm_num)
  · exact (hneg q _ ((hlin q _).2 ⟨hq, rfl⟩)).2 hi
  · have h0 := (hlin q _).2 ⟨hq, rfl⟩
    refine (hh.ne_zero_of_field_eq_zero h0.field_eq_zero).lt_or_gt.resolve_left fun hlt => ?_
    have := (hneg q _ h0).1 hlt
    omega
  · obtain ⟨τ, hτ⟩ := exists_flow_attaching (hec i) hφ hpg.contMDiff_field (half_pos (hR0 i))
      (hδ0 i) (by linarith) (hδR i) (hball i) t (v := δ • squash (η w)) (w := w)
      ((hlt (0, squash (η w)) (norm_squash_lt_one _)).le.trans hδ1) hw (by
        rw [hηw w hw, div_pow, mul_pow, Real.sq_sqrt hδ.le]
        module)
    set y := c' i (boxSide (t, η w))
    have hγ : IsMIntegralCurve (I := 𝓡 4) (fun s => φ (s * 2) (crossPoint φ k y)) X := by
      have e : (2 : ℝ) • half X = X :=
        funext fun x => smul_inv_smul₀ (two_ne_zero (α := ℝ)) (toModel X x)
      exact e ▸ (hφ.isIntegralCurve (crossPoint φ k y)).comp_mul 2
    refine ⟨_, hγ, ⟨0, by simp only [zero_mul, hφ.map_zero]; rfl⟩,
      (τ + IsFlowCut.crossTime φ k y) / 2, ?_⟩
    show φ ((τ + IsFlowCut.crossTime φ k y) / 2 * 2) (φ (-IsFlowCut.crossTime φ k y) y) = _
    rw [div_mul_cancel₀ _ two_ne_zero, ← hφ.map_add, add_neg_cancel_right, ← hτ]
    rfl

end Links5.Cerf
