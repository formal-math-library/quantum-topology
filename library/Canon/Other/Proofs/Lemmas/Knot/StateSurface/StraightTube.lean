import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.RibbonFraming
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Straightening

/-!
# The Seifert framed tube that straightens a sweep about the knot

In the coordinates of the ribbon along a knot in standard position a sweep gives for each point of
the knot and each radius one direction. If the directions turn `d` times along the knot, a tube
in which they become straight is Seifert framed when the straight directions turn `writhe + d`
times about its core.

## Main results

* `Canon.StateSurface.Crossings.exists_seifertTube_straight`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.StateSurface.Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

/-- In a thin enough solid torus the coordinates of the ribbon are a tube whose middle alone goes to
the knot. -/
theorem exists_ribbonBall : ∃ δ > 0,
    IsOpenEmbedding (fun p : Circle × ball (0 : ℂ) δ => X.ribbonMap (p.1, p.2)) ∧
      (∀ v, (circlePlane v).2 ∈ ball (0 : ℂ) δ →
        IsOrientationPreservingAt (fun u => X.ribbonMap (circlePlane u)) v) ∧
      range (fun z => toSphereThree (X.ribbonMap (z, 0))) = K.1.sphereImage ∧
      ∀ z x, x ≠ 0 → ‖x‖ < δ → toSphereThree (X.ribbonMap (z, x)) ∉ K.1.sphereImage := by
  obtain ⟨δ, ⟨hemb, hor⟩, hδ⟩ := (X.eventually_ribbonTube.and self_mem_nhdsWithin).exists
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hcore : range (fun z => X.ribbonMap (z, 0)) = K.1.image := by
    refine subset_antisymm (range_subset_iff.2 fun z => ?_) fun q hq => ?_
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp, ribbonMap_zero]
      exact mem_iUnion.2 ⟨i, _, by rw [Knot.curve_apply]⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      exact ⟨Circle.exp (2 * Real.pi * t), by rw [Knot.curve_apply, ← X.ribbonMap_zero t]⟩
  refine ⟨δ, hδ, hemb, fun v hv => (hor v hv).2,
    by rw [Link.sphereImage, ← hcore, ← range_comp]; rfl,
    fun z x hx hxδ h => ?_⟩
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨z', rfl⟩ := hcore.symm ▸ hq
  have := hemb.injective (a₁ := (z, ⟨x, mem_ball_zero_iff.2 hxδ⟩))
    (a₂ := (z', ⟨0, mem_ball_self hδ⟩)) (toSphereThree_injective he).symm
  exact hx (congrArg (fun p : Circle × ball (0 : ℂ) δ => (p.2 : ℂ)) this)

variable {δ : ℝ}
  (hmiss : ∀ z x, x ≠ 0 → ‖x‖ < δ → toSphereThree (X.ribbonMap (z, x)) ∉ K.1.sphereImage)

include hmiss

/-- The loop at distance `r` in the directions `u` as a curve in the complement. -/
def ribbonLoop (r : C(Circle, ℝ)) (hr : ∀ z, r z ∈ Ioo 0 δ) (u : C(Circle, Circle)) :
    C(Circle, ↥(K.1.sphereImage)ᶜ) :=
  ⟨fun z => ⟨toSphereThree (X.ribbonMap (z, (r z : ℂ) * (u z : ℂ))), hmiss z _
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (hr z).1.ne') (Circle.coe_ne_zero _)) (by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hr z).1.le]
      exact (hr z).2)⟩,
    (continuous_toSphereThree.comp (X.continuous_ribbonMap.comp (continuous_id.prodMk
      ((Complex.continuous_ofReal.comp r.continuous).mul
        (continuous_subtype_val.comp u.continuous))))).subtype_mk _⟩

/-- Loops with homotopic directions at small distances are homotopic in the complement. -/
theorem ribbonLoop_homotopic {r r' : C(Circle, ℝ)} (hr : ∀ z, r z ∈ Ioo 0 δ)
    (hr' : ∀ z, r' z ∈ Ioo 0 δ) {u u' : C(Circle, Circle)} (h : u.Homotopic u') :
    (X.ribbonLoop hmiss r hr u).Homotopic (X.ribbonLoop hmiss r' hr' u') := by
  obtain ⟨H⟩ := h
  let ρ : unitInterval × Circle → ℝ := fun p => (1 - (p.1 : ℝ)) * r p.2 + p.1 * r' p.2
  have hρ : ∀ p, ρ p ∈ Ioo 0 δ := fun p => convex_Ioo 0 δ (hr p.2) (hr' p.2)
    (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)
  refine ⟨{
    toFun := fun p => ⟨toSphereThree (X.ribbonMap (p.2, (ρ p : ℂ) * (H p : ℂ))), hmiss p.2 _
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ p).1.ne') (Circle.coe_ne_zero _)) (by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (hρ p).1.le]
        exact (hρ p).2)⟩
    continuous_toFun := (continuous_toSphereThree.comp (X.continuous_ribbonMap.comp
      (continuous_snd.prodMk ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_subtype_val.comp (map_continuous H)))))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [ρ, ribbonLoop])
    map_one_left := fun z => Subtype.ext (by simp [ρ, ribbonLoop]) }⟩

omit hmiss

/-- For angles on the spheres of a gauge, any number of turns and a thin enough squeeze, the
straightening followed by the coordinates of the ribbon is an orientation-preserving tube about
the knot. -/
theorem eventually_tube_straightening (N : Gauge) {e : Circle × ℝ → Circle}
    (he : ∀ q : Circle × ℝ, 0 < q.2 → ContinuousAt e q) (a : ℤ) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    IsOpenEmbedding (fun p => toSphereThree (X.ribbonMap (N.straightening e δ a p))) ∧
      IsOrientationPreservingTube (fun p : SolidTorus =>
        toSphereThree (X.ribbonMap (N.straightening e δ a (p.1, p.2)))) ∧
      tubeCore (fun p : SolidTorus =>
        toSphereThree (X.ribbonMap (N.straightening e δ a (p.1, p.2)))) = K.1.sphereImage := by
  obtain ⟨δ₀, hδ₀, hemb, hor, hcore, -⟩ := X.exists_ribbonBall
  filter_upwards [N.eventually_norm_straightening_lt hδ₀, self_mem_nhdsWithin] with δ hsmall hδ
  let G : Circle × ℂ → Circle × ball (0 : ℂ) δ₀ := fun p =>
    ((N.straightening e δ a p).1, ⟨_, mem_ball_zero_iff.2 (hsmall e a p)⟩)
  have hval : ∀ p, ((G p).1, ((G p).2 : ℂ)) = N.straightening e δ a p := fun p => by simp only [G]
  have hι : IsOpenEmbedding fun p : Circle × ball (0 : ℂ) δ₀ => (p.1, (p.2 : ℂ)) :=
    IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal
  have hG : IsOpenEmbedding G := .of_comp G hι (by
    rw [Function.comp_def, funext hval]
    exact N.isOpenEmbedding_straightening he a)
  have hf : IsOpenEmbedding (fun p => toSphereThree (X.ribbonMap (N.straightening e δ a p))) := by
    have h := isOpenEmbedding_toSphereThree.comp (hemb.comp hG)
    simp only [Function.comp_def, hval] at h
    exact h
  refine ⟨hf, ⟨_, hf, fun p => rfl, fun v _ => ?_⟩, ?_⟩
  · show IsOrientationPreservingAt (fun u =>
      ofSphereThree (toSphereThree (X.ribbonMap (N.straightening e δ a (circlePlane u))))) v
    simp only [ofSphereThree_toSphereThree, ← N.circlePlane_straighteningLift]
    have hΨ := N.isOrientationPreservingAt_straightening he hδ a v
    have hΨc : Continuous (N.straighteningLift e δ a) := by
      have := ((N.isOpenEmbedding_straightening (δ := δ) he a).continuous.comp
        circlePlane.continuous).snd
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 0
      · exact Complex.continuous_re.comp this
      · exact Complex.continuous_im.comp this
    set w := N.straighteningLift e δ a v
    have hw : (circlePlane w).2 ∈ ball (0 : ℂ) δ₀ := by
      rw [N.circlePlane_straighteningLift]
      exact mem_ball_zero_iff.2 (hsmall e a _)
    have hopen : IsOpen {u | (circlePlane u).2 ∈ ball (0 : ℂ) δ₀} :=
      isOpen_ball.preimage circlePlane.continuous.snd
    refine IsOrientationPreservingAt.comp (g := fun u => X.ribbonMap (circlePlane u))
      (hor w hw) hΨ hΨc.continuousAt
      (Eventually.of_forall fun _ =>
        (X.continuous_ribbonMap.comp circlePlane.continuous).continuousAt)
      ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hw),
      nhdsWithin_le_nhds (ball_mem_nhds w Real.pi_pos), self_mem_nhdsWithin] with y hy hy' hne h
    refine hne (injOn_circlePlane w hy' (mem_ball_self Real.pi_pos) ?_)
    have := hemb.injective (a₁ := ((circlePlane y).1, ⟨_, hy⟩))
      (a₂ := ((circlePlane w).1, ⟨_, hw⟩)) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext h1 (congrArg Subtype.val h2)
  · rw [← hcore, tubeCore]
    exact congrArg range (funext fun z => by simp [SolidTorus.core, N.straightening_zero])

/-- Small loops that turn back by the writhe are null-homologous in the complement. -/
theorem eventually_isNullHomologousCurve_ribbonLoop : ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ (hmiss : ∀ z x, x ≠ 0 → ‖x‖ < δ → toSphereThree (X.ribbonMap (z, x)) ∉ K.1.sphereImage)
      (r : C(Circle, ℝ)) (hr : ∀ z, r z ∈ Ioo 0 δ) (u : C(Circle, Circle)),
      (⟨fun z => z ^ (-D.writhe), by fun_prop⟩ : C(Circle, Circle)).Homotopic u →
      IsNullHomologousCurve (X.ribbonLoop hmiss r hr u) := by
  obtain ⟨δ₀, hδ₀, -, -, -, hmiss₀⟩ := X.exists_ribbonBall
  -- some turned push-off of the tube over the ribbon is null-homologous
  let N : Gauge := ⟨fun x => ‖x‖, continuous_norm, fun x hx => norm_pos_iff.2 hx,
    fun r x hr => by simp [abs_of_nonneg hr]⟩
  obtain ⟨δ₁, ⟨hf, -, hK⟩, hδ₁, hδ₁'⟩ :=
    ((X.eventually_tube_straightening N (e := fun _ => 1) (fun _ _ => continuousAt_const) 0).and
      (Ioo_mem_nhdsGT hδ₀)).exists
  set τ : SolidTorus → SphereThree := fun p =>
    toSphereThree (X.ribbonMap (N.straightening (fun _ => 1) δ₁ 0 (p.1, p.2))) with hτdef
  have hτ : IsTube τ := ⟨_, hf, fun _ => rfl⟩
  obtain ⟨n, hn⟩ := hτ.exists_isNullHomologousCurve_torusCurve
  let c : C(↥(tubeCore τ)ᶜ, ↥(K.1.sphereImage)ᶜ) :=
    ⟨fun x => ⟨x.1, hK ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hr₁ : ∀ _ : Circle, δ₁ * (√2)⁻¹ ∈ Ioo 0 δ₀ := fun _ => ⟨by positivity,
    lt_of_le_of_lt (mul_le_of_le_one_right hδ₁.le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))) hδ₁'⟩
  let P : ℤ → C(Circle, Circle) := fun k => ⟨fun z => z ^ k, by fun_prop⟩
  have hnull : IsNullHomologousCurve
      (X.ribbonLoop hmiss₀ (ContinuousMap.const _ (δ₁ * (√2)⁻¹)) hr₁ (P n)) := by
    convert hn.comp c using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    show toSphereThree (X.ribbonMap (z, _)) = τ (SolidTorus.boundaryMap (z ^ (1 : ℤ), z ^ n))
    simp only [hτdef, Gauge.straightening, SolidTorus.boundaryMap, N.twistFun_one, zpow_zero,
      zpow_one, Circle.coe_one, one_mul, Gauge.univBall_apply hδ₁]
    simp [P, Circle.norm_coe, one_add_one_eq_two]
  -- so it turns back by the writhe
  obtain rfl : n = -D.writhe := by
    obtain ⟨ρ, h, hρ⟩ :=
      ((X.eventually_turns_eq_of_isNullHomologousCurve n).and (Ioo_mem_nhdsGT hδ₀)).exists
    exact h _ (fun z => rfl) (hnull.of_homotopic
      (X.ribbonLoop_homotopic hmiss₀ hr₁ (r' := ContinuousMap.const _ ρ) (fun _ => hρ) (.refl _)))
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ hmiss r hr u hu
  have h := hnull.of_homotopic (X.ribbonLoop_homotopic hmiss₀ hr₁ (r' := r)
    (fun z => ⟨(hr z).1, (hr z).2.trans hδ.2⟩) hu)
  exact h

/-- For a sweep of directions on the spheres of a gauge that turns `d` times along the knot there
is a thin Seifert-framed, orientation-preserving tube about the knot, a straightening of the
ribbon, in whose discs the sweep is straight, at an angle that turns `writhe + d` times. -/
theorem exists_seifertTube_straight (N : Gauge) {e : Circle × ℝ → Circle}
    (he : ∀ q : Circle × ℝ, 0 < q.2 → ContinuousAt e q) {d : ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u₀ : C(Circle, Circle)} (hu₀ : ∀ z, u₀ z = e (z, r₀))
    (hd : (⟨fun z => z ^ d, by fun_prop⟩ : C(Circle, Circle)).Homotopic u₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Circle × ℂ → Circle × ℂ, IsOpenEmbedding f ∧ (∀ p, (f p).1 = p.1 ∧ ‖(f p).2‖ < ε) ∧
      (∀ z, f (z, 0) = (z, 0)) ∧ (∃ δ > 0, f = N.straightening e δ (-D.writhe - d)) ∧
      (∀ z w, w ≠ 0 → (f (z, w)).2 ≠ 0 ∧
        (Gauge.direction (f (z, w)).2 = e (z, N (f (z, w)).2) ↔
          Gauge.direction w = z ^ (D.writhe + d))) ∧
      IsOpenEmbedding (fun p => toSphereThree (X.ribbonMap (f p))) ∧
      ∃ τ : SolidTorus → SphereThree,
        (∀ p, τ p = toSphereThree (X.ribbonMap (f (p.1, p.2)))) ∧ IsTube τ ∧
          IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ tubeCore τ = K.1.sphereImage := by
  obtain ⟨δ₀, hδ₀, -, -, -, hmiss₀⟩ := X.exists_ribbonBall
  obtain ⟨δ₁, hnull, hδ₁⟩ :=
    (X.eventually_isNullHomologousCurve_ribbonLoop.and (Ioo_mem_nhdsGT hδ₀)).exists
  have hmiss : ∀ z x, x ≠ 0 → ‖x‖ < δ₁ → toSphereThree (X.ribbonMap (z, x)) ∉ K.1.sphereImage :=
    fun z x hx hxδ => hmiss₀ z x hx (hxδ.trans hδ₁.2)
  set a : ℤ := -D.writhe - d with ha
  obtain ⟨δ, ⟨hf, ho, hK⟩, hsmall, hδ⟩ := ((X.eventually_tube_straightening N he a).and
    ((N.eventually_norm_straightening_lt (lt_min hε hδ₁.1)).and self_mem_nhdsWithin)).exists
  have hδ : 0 < δ := hδ
  set τ : SolidTorus → SphereThree := fun p =>
    toSphereThree (X.ribbonMap (N.straightening e δ a (p.1, p.2))) with hτdef
  have hτ : IsTube τ := ⟨_, hf, fun _ => rfl⟩
  refine ⟨N.straightening e δ a, N.isOpenEmbedding_straightening he a,
    fun p => ⟨rfl, (hsmall e a p).trans_le (min_le_left _ _)⟩, N.straightening_zero e δ a,
    ⟨δ, hδ, rfl⟩, fun z w hw => ?_, hf, τ, fun _ => rfl, hτ, ho, ⟨hτ, ?_⟩, hK⟩
  · have h := N.direction_straightening_eq_iff (e := e) hδ a z hw
    rwa [ha, neg_sub, sub_neg_eq_add, add_comm] at h
  -- the longitude runs at a small distance in a direction that turns back by the writhe
  let y : C(Circle, ℂ) := ⟨fun z => ((δ * (√2)⁻¹ : ℝ) : ℂ) * ((z ^ a : Circle) : ℂ),
    continuous_const.mul (continuous_subtype_val.comp
      (continuous_zpow a : Continuous fun z : Circle => z ^ a))⟩
  have hy : ∀ z, y z ≠ 0 := fun z => mul_ne_zero
    (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero _)
  have hNy : ∀ z, 0 < N (y z) := fun z => N.pos _ (hy z)
  let v : C(Circle, Circle) := ⟨fun z => e (z, N (y z)) * z ^ a, Continuous.mul
    (continuous_iff_continuousAt.2 fun z => ContinuousAt.comp'
      (f := fun z : Circle => (z, N (y z))) (he _ (hNy z))
      (continuous_id.prodMk (N.continuous.comp y.continuous)).continuousAt) (continuous_zpow a)⟩
  let r : C(Circle, ℝ) := ⟨fun z => N (y z) / N (v z : ℂ),
    (N.continuous.comp y.continuous).div
      (N.continuous.comp (continuous_subtype_val.comp v.continuous))
      fun z => (N.pos _ (Circle.coe_ne_zero _)).ne'⟩
  have hx : ∀ z : Circle, (N.straightening e δ a (z, 1)).2 = (r z : ℂ) * (v z : ℂ) := fun z => by
    have hyz : ((z ^ a : Circle) : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) δ 1 = y z := by
      rw [Gauge.univBall_apply hδ]
      simp [y, one_add_one_eq_two, mul_comm]
    have hdir : Gauge.direction (y z) = z ^ a :=
      Gauge.direction_ofReal_mul (show 0 < δ * (√2)⁻¹ by positivity) _
    show (if _ = 0 then (0 : ℂ) else _) = _
    simp only [hyz, if_neg (hy z), hdir]
    rfl
  have hr : ∀ z, r z ∈ Ioo 0 δ₁ := fun z => by
    have hr0 : 0 < r z := div_pos (hNy z) (N.pos _ (Circle.coe_ne_zero _))
    refine ⟨hr0, ?_⟩
    have := (hsmall e a (z, 1)).trans_le (min_le_right _ _)
    rwa [hx, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr0.le] at this
  have hv : (⟨fun z => z ^ (-D.writhe), by fun_prop⟩ : C(Circle, Circle)).Homotopic v := by
    obtain ⟨H⟩ := hd
    -- the radius is carried to the one whose degree is given
    let ρ : unitInterval × Circle → ℝ := fun p => (1 - (p.1 : ℝ)) * r₀ + p.1 * N (y p.2)
    have hρ : ∀ p, 0 < ρ p := fun p => by
      have := convex_Ioi (0 : ℝ) (mem_Ioi.2 hr₀) (mem_Ioi.2 (hNy p.2))
        (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)
      exact this
    have h1 : (⟨fun z => z ^ (-D.writhe), by fun_prop⟩ : C(Circle, Circle)).Homotopic
        ⟨fun z => u₀ z * z ^ a, by fun_prop⟩ :=
      ⟨{  toFun := fun p => H p * p.2 ^ a
          continuous_toFun := (map_continuous H).mul ((continuous_zpow a).comp continuous_snd)
          map_zero_left := fun z => by simp [← zpow_add, ha]
          map_one_left := fun z => by simp }⟩
    have h2 : (⟨fun z => u₀ z * z ^ a, by fun_prop⟩ : C(Circle, Circle)).Homotopic v :=
      ⟨{  toFun := fun p => e (p.2, ρ p) * p.2 ^ a
          continuous_toFun := (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp'
            (f := fun p : unitInterval × Circle => (p.2, ρ p)) (he _ (hρ p))
            (continuous_snd.prodMk ((by fun_prop : Continuous fun p : unitInterval × Circle =>
              (1 - (p.1 : ℝ)) * r₀).add ((continuous_subtype_val.comp continuous_fst).mul
                ((N.continuous.comp y.continuous).comp continuous_snd)))).continuousAt).mul
              ((continuous_zpow a).comp continuous_snd)
          map_zero_left := fun z => by simp [ρ, hu₀]
          map_one_left := fun z => by simp [ρ, v] }⟩
    exact h1.trans h2
  let c : C(↥(K.1.sphereImage)ᶜ, ↥(tubeCore τ)ᶜ) :=
    ⟨fun x => ⟨x.1, hK.symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  convert (hnull hmiss r hr v hv).comp c using 1
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show τ (SolidTorus.boundaryMap (z, 1)) = toSphereThree (X.ribbonMap (z, _))
  rw [← hx]
  rfl

end Canon.StateSurface.Crossings
