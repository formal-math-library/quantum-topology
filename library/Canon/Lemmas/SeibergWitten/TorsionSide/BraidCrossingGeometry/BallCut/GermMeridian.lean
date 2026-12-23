/-
Small circles about a point of a link carried to meridians.
-/
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.GermTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass

/-!
# Small circles carried to meridians

Let a map be smooth with a smooth inverse near a point of a link `L₀`, preserve orientation there
and carry the component through the point along a component of a link `L'` at positive speed.  In
oriented tubes its second coordinate has a differential across the axis of positive determinant,
so it carries the small circles about the point to loops homotopic, in the complement of `L'`, to
the meridian of that component.

## Main results

* `SeibergWitten.TorsionSide.BallCut.eventually_homotopic_meridian`: the small circles.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- A map of the plane with differential `A` at a fixed origin, of non-zero determinant, is closer
to `A` than `A` is to zero near the origin. -/
theorem eventually_norm_sub_lt {ψ : ℂ → ℂ} {A : ℂ →L[ℝ] ℂ} (hψ : HasFDerivAt ψ A 0)
    (h0 : ψ 0 = 0) (hA : LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → ‖A w - ψ w‖ < ‖A w‖ := by
  set B := A.toContinuousLinearEquivOfDetNeZero hA with hB
  set C : ℝ := 2 * (‖(B.symm : ℂ →L[ℝ] ℂ)‖ + 1) with hC
  have hC0 : 0 < C := by positivity
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hψ).def (inv_pos.2 hC0)
  filter_upwards [ho] with w hw hw0
  rw [zero_add, h0, sub_zero] at hw
  have h1 : ‖w‖ ≤ ‖(B.symm : ℂ →L[ℝ] ℂ)‖ * ‖A w‖ := by
    have h := (B.symm : ℂ →L[ℝ] ℂ).le_opNorm (A w)
    rwa [show (B.symm : ℂ →L[ℝ] ℂ) (A w) = w from B.symm_apply_apply w] at h
  have h2 : 0 < ‖A w‖ := norm_pos_iff.2 fun e => hw0 (by
    rw [← B.symm_apply_apply w, show B w = 0 from e, map_zero])
  rw [norm_sub_rev]
  refine hw.trans_lt ((inv_mul_lt_iff₀ hC0).2 ?_)
  nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {L' : Link (𝓡 3) Y m} {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y}

/-- **Small circles go to meridians.** -/
theorem eventually_homotopic_meridian (T : Tube L₀) (hT : T.PreservesOrientation o)
    (T' : Tube L') (hT' : T'.PreservesOrientation oY) {g : M → Y} {i : Fin n} {j : Fin m}
    {t₀ r : ℝ} {θ : ℝ → ℝ} (hr : 0 < r) (hθ : HasDerivAt θ r t₀)
    (hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (L₀ i t₀))
    (hor : o.PreservesAt oY g (L₀ i t₀))
    (haxis : ∀ᶠ t in 𝓝 t₀, g (L₀ i t) = L' j (θ t)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c : C(Circle, L'.complement),
      (∀ z, (c z : Y) = g (T i (t₀, ε • (z : ℂ)))) →
        c.Homotopic ((punctEnd T' j).comp ((zeroSection Torus ℝ).comp meridianCurve)) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  set oE := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex with hoE
  -- the coordinates
  set s := θ t₀ with hs
  let a : ℝ × ℂ → ℝ × ℂ := fun y => (t₀ + r⁻¹ * y.1, y.2)
  have ha : ContDiff ℝ ∞ a :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have had : ∀ y, HasFDerivAt a ((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)) y := fun y =>
    ((hasFDerivAt_fst.const_smul r⁻¹).const_add t₀).prodMk hasFDerivAt_snd
  have hTi : T i (a 0) = L₀ i t₀ := by simp [a, T.core]
  obtain ⟨Φq, hq0, hΦq⟩ := T'.isLocalDiffeomorphAt_self j (s, 0)
  obtain ⟨Φg, hg0, hΦg⟩ := hloc
  let h : ℝ × ℂ → Y := fun y => g (T i (a y))
  let f : ℝ × ℂ → ℝ × ℂ := fun y => Φq.symm (h y)
  have hh0 : h 0 = T' j (s, 0) := by
    show g (T i (a 0)) = _
    rw [hTi, haxis.self_of_nhds, T'.core]
  have hhs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h 0 :=
    ContMDiffAt.comp (f := fun y => T i (a y)) 0
      (by rw [hTi]; exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φg, hg0, hΦg⟩)
      ((T.contMDiff_self i).comp ha.contMDiff).contMDiffAt
  have hh0' : h 0 ∈ Φq.target := by
    rw [hh0, hΦq hq0]
    exact Φq.map_source hq0
  have hqf : ∀ᶠ y in 𝓝 (0 : ℝ × ℂ), T' j (f y) = h y ∧ ContinuousAt f y := by
    have hTc : Continuous fun y => T i (a y) := (T.continuous i).comp ha.continuous
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ × ℂ), T i (a y) ∈ Φg.source :=
      hTc.continuousAt.eventually (Φg.open_source.mem_nhds
        (show T i (a 0) ∈ Φg.source by rwa [hTi]))
    filter_upwards [hhs.continuousAt.eventually (Φq.open_target.mem_nhds hh0'), h1] with y hy hy1
    refine ⟨?_, ContinuousAt.comp ?_ ?_⟩
    · show T' j (Φq.symm (h y)) = h y
      exact (hΦq (Φq.toPartialEquiv.map_target hy)).trans (Φq.toPartialEquiv.right_inv hy)
    · exact Φq.symm.contMDiffOn.continuousOn.continuousAt (Φq.open_target.mem_nhds hy)
    · exact ContinuousAt.comp (f := fun y => T i (a y))
        (IsLocalDiffeomorphAt.contMDiffAt ⟨Φg, hy1, hΦg⟩).continuousAt hTc.continuousAt
  have hfs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f 0 :=
    (Φq.symm.contMDiffOn.contMDiffAt (Φq.open_target.mem_nhds hh0')).comp 0 hhs
  obtain ⟨D, hfd⟩ : ∃ D, HasFDerivAt f D (0 : ℝ × ℂ) :=
    ⟨_, ((contMDiffAt_iff_contDiffAt.1 hfs).differentiableAt (by simp)).hasFDerivAt⟩
  -- the axis
  have hfaxis : ∀ᶠ x : ℝ in 𝓝 0, f (x, 0) = (θ (t₀ + r⁻¹ * x), 0) := by
    have t1 : Tendsto (fun x : ℝ => t₀ + r⁻¹ * x) (𝓝 0) (𝓝 t₀) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 t₀ (by simp)
    have t2 : Tendsto (fun x : ℝ => ((θ (t₀ + r⁻¹ * x), 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (s, 0)) :=
      (hθ.continuousAt.tendsto.comp t1).prodMk_nhds tendsto_const_nhds
    filter_upwards [t1.eventually haxis, t2.eventually (Φq.open_source.mem_nhds hq0)]
      with x hx hx'
    show Φq.symm (g (T i (t₀ + r⁻¹ * x, 0))) = _
    rw [T.core, hx, ← T'.core, hΦq hx']
    exact Φq.left_inv hx'
  have hf0 : f 0 = (s, 0) := by simpa [hs, Prod.mk_zero_zero] using hfaxis.self_of_nhds
  have hD1 : D (1, 0) = (1, 0) := by
    have h1 : HasFDerivAt (fun x : ℝ => f (x, 0)) (D.comp (ContinuousLinearMap.inl ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (g := f) (f := ContinuousLinearMap.inl ℝ ℝ ℂ) 0 (by rwa [map_zero])
        (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    have hrx : HasDerivAt (fun x : ℝ => θ (t₀ + r⁻¹ * x)) (r * (r⁻¹ * 1)) 0 :=
      HasDerivAt.comp (h₂ := θ) (h := fun x : ℝ => t₀ + r⁻¹ * x) 0
        (by rwa [mul_zero, add_zero]) (((hasDerivAt_id' (0 : ℝ)).const_mul r⁻¹).const_add t₀)
    have h2 : HasDerivAt (fun x : ℝ => f (x, 0)) ((r * (r⁻¹ * 1), 0) : ℝ × ℂ) 0 :=
      (hrx.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))).congr_of_eventuallyEq
        (by filter_upwards [hfaxis] with x hx using hx)
    have h := h1.hasDerivAt.unique h2
    rwa [mul_one, mul_inv_cancel₀ hr.ne'] at h
  -- the determinant
  have hTa : oE.PreservesAt o (fun y => T i (a y)) 0 :=
    Manifold.Orientation.PreservesAt.comp (g := T i) (f := a) (hT i _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [(had 0).fderiv]
        have e : (((r⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℂ)) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
            LinearMap.prodMap (r⁻¹ • LinearMap.id) LinearMap.id := by
          ext v <;> simp
        change 0 < LinearMap.det _
        rw [e, LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_smul,
          LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
        exact inv_pos.2 hr))
      (((T.contMDiff_self i) _).mdifferentiableAt (by simp))
      (ha.contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
  have hhor : oE.PreservesAt oY h 0 :=
    Manifold.Orientation.PreservesAt.comp (g := g) (f := fun y => T i (a y))
      (by rwa [hTi]) hTa
      (by rw [hTi]; exact IsLocalDiffeomorphAt.mdifferentiableAt ⟨Φg, hg0, hΦg⟩ (by simp))
      (((T.contMDiff_self i).comp ha.contMDiff).mdifferentiableAt (by simp))
  have hdet : 0 < LinearMap.det (D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) := by
    have hf : oE.PreservesAt oE f 0 := (hT' j (f 0)).of_comp_left
      (hhor.congr_of_eventuallyEq (by filter_upwards [hqf] with y hy using hy.1.symm))
      ((T'.contMDiff_self j).mdifferentiableAt (by simp)) (hfs.mdifferentiableAt (by simp))
    rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff f 0 _ _).1 hf with hd | hd
    · rw [← hfd.fderiv]
      exact hd.1
    · exact absurd hd.2 (Module.Ray.ne_neg_self _)
  -- across the axis
  set A₁ : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) with hA₁
  have hA₁det : 0 < LinearMap.det (A₁ : ℂ →ₗ[ℝ] ℂ) := by
    rwa [hA₁, det_block_eq D hD1]
  have hψ : HasFDerivAt (fun w : ℂ => (f (0, w)).2) A₁ 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (0 : ℂ)
      (HasFDerivAt.comp (g := f) (f := ContinuousLinearMap.inr ℝ ℝ ℂ) 0 (by rwa [map_zero])
        (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt)
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family A₁ hA₁det
  have hw : Tendsto (fun w : ℂ => ((0, w) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hw.eventually hqf).and
    (eventually_norm_sub_lt hψ (by simp [Prod.mk_zero_zero, hf0]) hA₁det.ne'))
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε c hc
  have hεz : ∀ z : Circle, ε • (z : ℂ) ∈ Metric.ball (0 : ℂ) ρ := fun z => by
    rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε.1.le]
    exact hε.2
  have hεz0 : ∀ z : Circle, ε • (z : ℂ) ≠ 0 := fun z =>
    smul_ne_zero hε.1.ne' (Circle.coe_ne_zero z)
  have hne : ∀ z : Circle, ∀ u : ℝ, u ≤ 1 → 0 ≤ u →
      (f (0, ε • (z : ℂ))).2 + u • (A₁ (ε • (z : ℂ)) - (f (0, ε • (z : ℂ))).2) ≠ 0 :=
    fun z u hu hu0 e => by
    have hlt := (hball _ (hεz z)).2 (hεz0 z)
    have e1 : A₁ (ε • (z : ℂ)) = (1 - u) • (A₁ (ε • (z : ℂ)) - (f (0, ε • (z : ℂ))).2) := by
      rw [sub_smul, one_smul]
      linear_combination (norm := module) e
    have e2 : ‖A₁ (ε • (z : ℂ))‖ ≤ ‖A₁ (ε • (z : ℂ)) - (f (0, ε • (z : ℂ))).2‖ := by
      conv_lhs => rw [e1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    linarith
  -- the complement of the axis and its map
  let Q : C({y : ℝ × ℂ // y.2 ≠ 0}, L'.complement) :=
    ⟨fun y => ⟨T' j y.1, (Link.mem_complement L' _).2 fun k t e => by
      rw [← T'.core k t] at e
      exact y.2 (T'.injective e).2.1.symm⟩,
      ((T'.continuous j).comp continuous_subtype_val).subtype_mk _⟩
  have hf2 : ∀ z : Circle, (f (0, ε • (z : ℂ))).2 ≠ 0 := fun z => by
    simpa using hne z 0 zero_le_one le_rfl
  have hcf : Continuous fun z : Circle => f (0, ε • (z : ℂ)) :=
    continuous_iff_continuousAt.2 fun z => ((hball _ (hεz z)).1.2).comp
      (f := fun z : Circle => ((0 : ℝ), ε • (z : ℂ)))
      (continuous_const.prodMk (continuous_subtype_val.const_smul ε)).continuousAt
  let c₀ : C(Circle, {y : ℝ × ℂ // y.2 ≠ 0}) :=
    ⟨fun z => ⟨f (0, ε • (z : ℂ)), hf2 z⟩, hcf.subtype_mk _⟩
  have hAne : ∀ (u : ℝ) {w : ℂ}, w ≠ 0 → A u w ≠ 0 := fun u w hw e => hw
    (((A u).toContinuousLinearEquivOfDetNeZero (hA u).ne').injective
      (e.trans (map_zero _).symm))
  let c₁ : C(Circle, {y : ℝ × ℂ // y.2 ≠ 0}) :=
    ⟨fun z => ⟨(0, ε • A₁ (z : ℂ)), smul_ne_zero hε.1.ne'
      (hA0 ▸ hAne 0 (Circle.coe_ne_zero z))⟩,
      (continuous_const.prodMk ((A₁.continuous.comp continuous_subtype_val).const_smul ε)
        ).subtype_mk _⟩
  let c₂ : C(Circle, {y : ℝ × ℂ // y.2 ≠ 0}) :=
    ⟨fun z => ⟨(0, (z : ℂ)), Circle.coe_ne_zero z⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have h01 : c₀.Homotopic c₁ := ⟨{
    toFun := fun p => ⟨((1 - (p.1 : ℝ)) * (f (0, ε • (p.2 : ℂ))).1,
      (f (0, ε • (p.2 : ℂ))).2 +
        (p.1 : ℝ) • (A₁ (ε • (p.2 : ℂ)) - (f (0, ε • (p.2 : ℂ))).2)),
      hne p.2 p.1 p.1.2.2 p.1.2.1⟩
    continuous_toFun := by
      have hp : Continuous fun p : I × Circle => f (0, ε • (p.2 : ℂ)) := hcf.comp continuous_snd
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hp.fst
        ).prodMk (hp.snd.add ((continuous_subtype_val.comp continuous_fst).smul
          ((A₁.continuous.comp ((continuous_subtype_val.comp continuous_snd).const_smul ε)).sub
            hp.snd)))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Prod.ext (by simp [c₀]) (by simp [c₀]))
    map_one_left := fun z => Subtype.ext (Prod.ext (by simp [c₁])
      (by
        show _ + (1 : ℝ) • (A₁ (ε • (z : ℂ)) - _) = ε • A₁ (z : ℂ)
        rw [one_smul, add_sub_cancel, map_smul])) }⟩
  have hpos : ∀ u : I, 0 < (1 - (u : ℝ)) * ε + u := fun u => by
    rcases u.2.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact hε.1
    · linarith [mul_nonneg (sub_nonneg.2 u.2.2) hε.1.le]
  have h12 : c₁.Homotopic c₂ := ⟨{
    toFun := fun p => ⟨(0, ((1 - (p.1 : ℝ)) * ε + p.1) • A p.1 (p.2 : ℂ)), smul_ne_zero
      (ne_of_gt (hpos p.1)) (hAne _ (Circle.coe_ne_zero p.2))⟩
    continuous_toFun := by
      have hu : Continuous fun p : I × Circle => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact (continuous_const.prodMk ((((continuous_const.sub hu).mul continuous_const).add
        hu).smul (hAs.continuous.comp (hu.prodMk
          (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (Prod.ext rfl (by simp [c₁, hA0]))
    map_one_left := fun z => Subtype.ext (Prod.ext rfl (by
      show ((1 - (1 : ℝ)) * ε + 1) • A 1 (z : ℂ) = (z : ℂ)
      simp [hA1])) }⟩
  have hc0 : c = Q.comp c₀ := ContinuousMap.ext fun z => Subtype.ext (by
    rw [hc z]
    refine Eq.trans ?_ (hball _ (hεz z)).1.1.symm
    simp [h, a])
  have hc2 : (punctEnd T' j).comp ((zeroSection Torus ℝ).comp meridianCurve) = Q.comp c₂ :=
    ContinuousMap.ext fun z => Subtype.ext (by
      show punctMap T' j (((1 : Circle), z), 0) = T' j (0, (z : ℂ))
      simp [punctMap])
  rw [hc0, hc2]
  exact (ContinuousMap.Homotopic.refl Q).comp (h01.trans h12)

end SeibergWitten.TorsionSide.BallCut

end
