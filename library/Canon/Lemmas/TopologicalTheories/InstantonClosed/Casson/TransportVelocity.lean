/-
The velocities of the transports of a family of flat connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatExtension
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatMatch
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.VelocityPeriod
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# Velocities of transports

A family of connections flat on an open set, smooth in the parameter, has there gauges smooth in
the parameter, so the transports along a path in the set are a development of the family.  Their
derivative is the transport times the period of the velocity.  For a single connection the period
of a covariant derivative is the change of the function against the transport.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_isPureGaugeFamily`: gauges smooth in the parameter.
* `FarTopology.InstantonClosed.Casson.isDevelopmentFamily_toFun`: the transports.
* `FarTopology.InstantonClosed.Casson.hasDerivAt_toFun`: their derivative.
* `FarTopology.InstantonClosed.Casson.period_eq_of_isPrimitiveOn`: periods of derivatives.
* `FarTopology.InstantonClosed.Casson.period_congr`: periods are local to the open set.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℝ → Form M} {U : Set M}

/-- A ball chart about a point inside an open set. -/
theorem exists_ballChart_subset (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ ι : EuclideanSpace ℝ (Fin 3) → M,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι ∧
        Function.Injective ι ∧ ι 0 = x ∧ range ι ⊆ U := by
  obtain ⟨ι₀, hι₀, hinj₀, h0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hι₀.contMDiff.continuous) 0
    (show ι₀ 0 ∈ U by rwa [h0])
  let φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  have hsrc : ∀ z, z ∈ φ.source := fun z => by simp [φ]
  have hφt : ∀ z, φ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := fun z => by
    have := φ.map_source (hsrc z)
    rwa [OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hr] at this
  refine ⟨ι₀ ∘ φ, fun z => ?_, hinj₀.comp fun p q h => φ.injOn (hsrc p) (hsrc q) h,
    by simp [φ, h0], range_subset_iff.2 fun z => hball (hφt z)⟩
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
    ((Manifold.partialDiffeomorphUnivBall
      (0 : EuclideanSpace ℝ (Fin 3)) hr).isLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ∞ (by simp [Manifold.partialDiffeomorphUnivBall])) (hι₀ _)

/-- **Gauges smooth in the parameter** near a point where the family is flat. -/
theorem exists_isPureGaugeFamily (hA : ∀ w, IsConnection (A w)) (hs : IsSmoothPath A)
    (hU : IsOpen U) (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0) {x : M}
    (hx : x ∈ U) :
    ∃ (V : Set M) (g : ℝ × M → ℍ[ℝ]), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      IsPureGaugeFamily e A (univ ×ˢ V) g := by
  obtain ⟨ι, hι, hinj, h0, hιU⟩ := exists_ballChart_subset hU hx
  have hemb := hι.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  have : SimplyConnectedSpace (range ι) :=
    hemb.toIsEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hV : IsOpen (range ι) := hemb.isOpen_range
  choose h hn hsm he using fun w => exists_pureGauge_of_isSimplyConnected (e := e) (hA w) hV
    fun y hy => hflat w y (hιU hy)
  have hz : IsConnection (0 : Form M) := fun a => ⟨contMDiff_const, fun _ => rfl⟩
  obtain ⟨H, hH, hHh⟩ := exists_matchNear e (W := ℝ) (B := fun _ => 0) hι hinj hV subset_rfl
    (fun a => contMDiff_const) (fun _ => hz) hs hA (v := fun _ => 1) contDiff_const
  -- the gauge with the value one at the centre
  let k : ℝ → M → ℍ[ℝ] := fun w y => star (h w (ι 0)) * h w y
  have hkn : ∀ w y, ‖k w y‖ = 1 := fun w y => by
    rw [norm_mul, norm_star, hn, hn, one_mul]
  have hks : ∀ w, ∀ y ∈ range ι, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (k w) y := fun w y hy =>
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
      (contMDiffAt_const.prodMk_space (hsm w y hy))
  have hkd : ∀ w, ∀ y ∈ range ι, ∀ a, e.deriv a (k w) y = k w y * A w a y := fun w y hy a => by
    have hd : e.deriv a (k w) y = star (h w (ι 0)) * e.deriv a (h w) y :=
      Manifold.frameDeriv_clm_apply e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (h w (ι 0))))
        ((hsm w y hy).mdifferentiableAt (by simp))
    rw [hd, he w y hy a]
    simp only [k, mul_assoc]
    rw [← mul_assoc (h w y), Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn]
    simp
  have hk : ∀ w, IsMatchOn e (range ι) 0 (A w) (k w) := fun w =>
    ⟨fun y hy => (hks w y hy).contMDiffWithinAt, fun y _ => hkn w y, fun y hy a => by
      have hne : k w y ≠ 0 := fun hh => by simpa [hh] using hkn w y
      simp only [gaugeTransform, hkd w y hy a, Pi.zero_apply, mul_zero, zero_mul, zero_add,
        inv_mul_cancel_left₀ hne]⟩
  have hHk : ∀ w, ∀ y ∈ range ι, H (w, y) = k w y := fun w y hy => hHh w (k w) (hk w)
    (by
      show star (h w (ι 0)) * h w (ι 0) = 1
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
      simp) y hy
  refine ⟨range ι, H, hV, ⟨0, h0⟩, hιU, hH, fun q hq => ?_⟩
  rw [hHk q.1 q.2 hq.2]
  refine ⟨hkn _ _, fun a => ?_⟩
  rw [deriv_congr_germ e a (f' := k q.1) (eventually_of_mem (hV.mem_nhds hq.2) (hHk q.1)),
    hkd q.1 q.2 hq.2 a]

variable {X : Type} [TopologicalSpace X] {j : X → M} {τ : ℝ → PathTransport X (unitary ℍ[ℝ])}

/-- **The transports are a development**, smooth in the parameter. -/
theorem isDevelopmentFamily_toFun (hA : ∀ w, IsConnection (A w)) (hs : IsSmoothPath A)
    (hU : IsOpen U) (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0)
    (hj : Continuous j) (hjU : ∀ x, j x ∈ U) (hτ : ∀ w, IsFlatTransport e (A w) j (τ w)) {a b : X}
    (p : Path a b) :
    IsDevelopmentFamily e A (p.map hj) (fun w t => ((τ w).toFun (p.subpath 0 t) : ℍ[ℝ])) ∧
      ∀ t, ContDiff ℝ ∞ fun w => ((τ w).toFun (p.subpath 0 t) : ℍ[ℝ]) := by
  classical
  set v : ℝ → I → ℍ[ℝ] := fun w t => ((τ w).toFun (p.subpath 0 t) : ℍ[ℝ]) with hv
  choose V g hV hxV hVU hg using fun t : I =>
    exists_isPureGaugeFamily (e := e) hA hs hU hflat (x := j (p t)) (hjU _)
  choose δ hδ hδV using fun t : I => Metric.isOpen_iff.1
    ((hV t).preimage (hj.comp p.continuous)) t (hxV t)
  have hsl : ∀ t (y : M), y ∈ V t → ContDiff ℝ ∞ fun w => g t (w, y) := fun t y hy =>
    contMDiff_iff_contDiff.1 fun w =>
      (hg t).contMDiffAt_time (isOpen_univ.prod (hV t)) (q := (w, y)) ⟨trivial, hy⟩
  have hgn : ∀ t w (y : M), y ∈ V t → star (g t (w, y)) * g t (w, y) = 1 ∧
      g t (w, y) * star (g t (w, y)) = 1 := fun t w y hy => by
    rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      ((hg t).2 (w, y) ⟨trivial, hy⟩).1]
    simp
  -- the value from that at a nearby time
  have key : ∀ t₀ t : I, t ∈ Metric.ball t₀ (δ t₀) → ∀ w,
      v w t = v w t₀ * star (g t₀ (w, j (p t₀))) * g t₀ (w, j (p t)) := fun t₀ t ht w => by
    have hsub : ∀ s, j (p.subpath t₀ t s) ∈ V t₀ := fun s => by
      obtain ⟨r, hr, hrs⟩ : p.subpath t₀ t s ∈ p '' uIcc t₀ t :=
        p.range_subpath t₀ t ▸ mem_range_self s
      rw [← hrs]
      refine hδV t₀ ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
      refine lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ?_) ht
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨h1, h2⟩)
    obtain ⟨k, hk⟩ : ∃ k : M → unitary ℍ[ℝ], ∀ y ∈ V t₀, (k y : ℍ[ℝ]) = g t₀ (w, y) := by
      obtain ⟨k, hk⟩ := exists_unitary_eq
        (g := fun y => if y ∈ V t₀ then g t₀ (w, y) else 1) fun y => by
          split_ifs with hy
          exacts [((hg t₀).2 (w, y) ⟨trivial, hy⟩).1, norm_one]
      exact ⟨k, fun y hy => (hk y).trans (if_pos hy)⟩
    have hku : IsUnitGauge e (A w) (V t₀) k := by
      refine ⟨fun y hy => ?_, fun y hy c => ?_⟩
      · exact (((hg t₀).contMDiffAt_slice (isOpen_univ.prod (hV t₀)) (q := (w, y))
          ⟨trivial, hy⟩).congr_of_eventuallyEq
          (eventually_of_mem ((hV t₀).mem_nhds hy) hk)).contMDiffWithinAt
      · rw [deriv_congr_germ e c (f' := fun z => g t₀ (w, z))
          (eventually_of_mem ((hV t₀).mem_nhds hy) hk), hk y hy,
          ((hg t₀).2 (w, y) ⟨trivial, hy⟩).2 c, ← mul_assoc, (hgn t₀ w y hy).1, one_mul]
    have h1 : ((τ w).toFun (p.subpath t₀ t) : ℍ[ℝ]) =
        star (g t₀ (w, j (p t₀))) * g t₀ (w, j (p t)) := by
      rw [hτ w (hV t₀) hku _ hsub]
      show star (k (j (p t₀)) : ℍ[ℝ]) * (k (j (p t)) : ℍ[ℝ]) = _
      rw [hk _ (hxV t₀), hk (j (p t)) (hδV t₀ ht)]
    simp only [hv]
    rw [← (τ w).map_subpath_mul p 0 t₀ t, Submonoid.coe_mul, h1, mul_assoc]
  have hstar : ContDiff ℝ ∞ (star : ℍ[ℝ] → ℍ[ℝ]) := LinearTransport.contDiff_quaternion_star
  have hsm : ∀ t, ContDiff ℝ ∞ fun w => v w t := by
    have hloc : IsLocallyConstant fun t => ContDiff ℝ ∞ fun w => v w t :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => by
        filter_upwards [Metric.ball_mem_nhds t₀ (hδ t₀)] with t ht
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · have h2 : (fun w => v w t₀) =
              fun w => v w t * star (g t₀ (w, j (p t))) * g t₀ (w, j (p t₀)) := funext fun w => by
            simp only [key t₀ t ht w, mul_assoc]
            rw [← mul_assoc (g t₀ (w, j (p t))), (hgn t₀ w (j (p t)) (hδV t₀ ht)).2, one_mul,
              (hgn t₀ w _ (hxV t₀)).1, mul_one]
          rw [h2]
          exact (h.mul (hstar.comp (hsl t₀ _ (hδV t₀ ht)))).mul (hsl t₀ _ (hxV t₀))
        · rw [funext (key t₀ t ht)]
          exact (h.mul (hstar.comp (hsl t₀ _ (hxV t₀)))).mul (hsl t₀ _ (hδV t₀ ht))
    intro t
    rw [hloc.apply_eq_of_preconnectedSpace t 0]
    simp only [hv, Path.subpath_self, PathTransport.map_refl]
    exact contDiff_const
  refine ⟨fun t₀ => ⟨(univ ×ˢ V t₀) ∩ univ ×ˢ univ,
    fun q => v q.1 t₀ * star (g t₀ (q.1, j (p t₀))) * g t₀ q,
    (isOpen_univ.prod (hV t₀)).inter (isOpen_univ.prod isOpen_univ),
    ⟨⟨trivial, hxV t₀⟩, trivial, trivial⟩,
    (hg t₀).const_mul (isOpen_univ.prod (hV t₀))
      (fun w _ => ((hsm t₀).mul (hstar.comp (hsl t₀ _ (hxV t₀)))).contMDiff.contMDiffAt)
      (fun w _ => by
        rw [norm_mul]
        simp only [Function.comp_apply]
        rw [norm_star, ((hg t₀).2 (w, j (p t₀)) ⟨trivial, hxV t₀⟩).1, mul_one]
        exact CStarRing.norm_coe_unitary _), ?_⟩, hsm⟩
  filter_upwards [continuousAt_snd.preimage_mem_nhds (x := ((0 : ℝ), t₀))
    (Metric.ball_mem_nhds t₀ (hδ t₀))] with q hq
  exact key t₀ q.2 hq q.1

/-- **The derivative of the transports** is the transport times the period of the velocity. -/
theorem hasDerivAt_toFun [T2Space M] (hA : ∀ w, IsConnection (A w)) (hs : IsSmoothPath A)
    (hU : IsOpen U)
    (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0) (hj : Continuous j)
    (hjU : ∀ x, j x ∈ U) (hτ : ∀ w, IsFlatTransport e (A w) j (τ w)) {a b : X} (p : Path a b) :
    HasDerivAt (fun w => ((τ w).toFun p : ℍ[ℝ]))
      ((τ 0).toFun p * period e (A 0) (formVelocity A 0) (p.map hj)) 0 := by
  obtain ⟨hdev, hsm⟩ := isDevelopmentFamily_toFun hA hs hU hflat hj hjU hτ p
  have h1 : ∀ w, (τ w).toFun (p.subpath 0 1) = (τ w).toFun p := fun w => by
    rw [Path.subpath_zero_one, PathTransport.map_cast]
  have hd : DifferentiableAt ℝ (fun w => ((τ w).toFun p : ℍ[ℝ])) 0 := by
    simp only [← h1]
    exact (hsm 1).differentiable (by simp) 0
  have h := hdev.period_eq (hA 0)
    (Eventually.of_forall fun w => by simp [Path.subpath_self, PathTransport.map_refl])
    fun c x => hasDerivAt_formVelocity hs 0 c x
  simp only [h1] at h
  refine hd.hasDerivAt.congr_deriv ?_
  rw [h, ← mul_assoc, (Unitary.mem_iff.1 ((τ 0).toFun p).2).2, one_mul]

variable {A₀ A₁ b₀ b₁ : Form M}

/-- The velocity of a flat family is closed. -/
theorem starCovCurl_formVelocity_eq_zero (hs : IsSmoothPath A)
    (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0) {x : M} (hx : x ∈ U) (a : Fin 3) :
    starCovCurl e (A 0) (formVelocity A 0) a x = 0 :=
  (hasDerivAt_starCurvature (e := e) hs 0 a x).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (Eventually.of_forall fun w => hflat w x hx a))

/-- **The period of a covariant derivative**: the change of the function against the transport. -/
theorem period_eq_of_isPrimitiveOn (hA : IsConnection A₀) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A₀ a x = 0) (hj : Continuous j) (hjU : ∀ x, j x ∈ U)
    {τ₀ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A₀ j τ₀) {φ : M → ℍ[ℝ]}
    (hφ : IsPrimitiveOn e A₀ b₀ U φ) {a b : X} (p : Path a b) :
    period e A₀ b₀ (p.map hj) =
      φ (j b) - star (τ₀.toFun p : ℍ[ℝ]) * φ (j a) * (τ₀.toFun p : ℍ[ℝ]) := by
  obtain ⟨hdev, -⟩ := isDevelopmentFamily_toFun (A := fun _ => A₀) (τ := fun _ => τ₀)
    (fun _ => hA) (fun c => (hA c).1.comp contMDiff_snd) hU (fun _ => hflat) hj hjU (fun _ => hτ) p
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  set v : I → ℍ[ℝ] := fun t => φ (j (p t)) -
    star (τ₀.toFun (p.subpath 0 t) : ℍ[ℝ]) * φ (j a) * (τ₀.toFun (p.subpath 0 t) : ℍ[ℝ]) with hv
  have hprim : IsPrimitiveAlong e A₀ b₀ (p.map hj) v := fun t => by
    obtain ⟨O, g, hO, ht, hg, hev⟩ := hdev t
    refine ⟨{y | ((0 : ℝ), y) ∈ O} ∩ U,
      φ + (-1 : ℝ) • fun y => star (g (0, y)) * φ (j a) * g (0, y),
      (hO.preimage (continuous_const.prodMk continuous_id)).inter hU, ⟨ht, hjU _⟩,
      fun y hy => ?_, ?_⟩
    · obtain ⟨hn, hd⟩ := hg.2 (0, y) hy.1
      have hone : star (g (0, y)) * g (0, y) = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn]
        simp
      have hgy : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => g (0, z)) y :=
        hg.contMDiffAt_slice hO (q := (0, y)) hy.1
      have hgs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => star (g (0, z))) y := by
        simpa only [← hS, Function.comp_def] using S.contDiff.contDiffAt.comp_contMDiffAt hgy
      have hgc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => star (g (0, z)) * φ (j a)) y :=
        (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
          (hgs.prodMk_space (contMDiffAt_const (c := φ (j a))))
      have hψ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
          (fun z => star (g (0, z)) * φ (j a) * g (0, z)) y :=
        (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt (hgc.prodMk_space hgy)
      have hψ' := hψ.mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
      refine ⟨(hφ y hy.2).1.add ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul hψ),
        ?_, fun c => ?_⟩
      · show (φ y + (-1 : ℝ) • (star (g (0, y)) * φ (j a) * g (0, y))).re = 0
        rw [Quaternion.re_add, Quaternion.re_smul, re_star_mul_mul hone, (hφ y hy.2).2.1,
          (hφ _ (hjU a)).2.1, smul_zero, add_zero]
      · rw [covDeriv_add_apply c ((hφ y hy.2).1.mdifferentiableAt (by simp))
          (hψ'.const_smul (-1 : ℝ)), covDeriv_smul_apply c _ hψ', (hφ y hy.2).2.2 c]
        have hpar : covDeriv e A₀ (fun z => star (g (0, z)) * φ (j a) * g (0, z)) c y = 0 := by
          simp only [covDeriv]
          rw [e.deriv_fun_mul c (hgc.mdifferentiableAt (by simp))
              (hgy.mdifferentiableAt (by simp)),
            e.deriv_fun_mul c (hgs.mdifferentiableAt (by simp)) mdifferentiableAt_const,
            e.deriv_star c (hgy.mdifferentiableAt (by simp)), hd c,
            show e.deriv c (fun _ => φ (j a)) y = 0 from
              Manifold.frameDeriv_fun_const e.toFun c (φ (j a)) y,
            star_mul, Quaternion.star_eq_neg.2 ((hA c).2 y), Ring.lie_def]
          noncomm_ring
        rw [hpar, smul_zero, add_zero]
    · filter_upwards [((continuous_const.prodMk continuous_id).tendsto' t ((0 : ℝ), t)
        rfl).eventually hev] with t' ht'
      simp only [hv]
      rw [show (τ₀.toFun (p.subpath 0 t') : ℍ[ℝ]) = g (0, p.map hj t') from ht']
      simp [sub_eq_add_neg]
  rw [period_eq hA hprim (by simp [hv, Path.subpath_self, PathTransport.map_refl, p.source])]
  simp only [hv, Path.subpath_zero_one, PathTransport.map_cast, p.target]

/-- Forms which agree on an open set have the same periods along the paths in it. -/
theorem period_congr (hA : IsConnection A₀) (hA' : IsConnection A₁) (hU : IsOpen U)
    (hAA : ∀ x ∈ U, ∀ a, A₀ a x = A₁ a x) (hbb : ∀ x ∈ U, ∀ a, b₀ a x = b₁ a x) {x y : M}
    {p : Path x y} (hp : ∀ t, p t ∈ U) : period e A₀ b₀ p = period e A₁ b₁ p := by
  have key : ∀ {C C' c c' : Form M} {v : I → ℍ[ℝ]}, (∀ z ∈ U, ∀ a, C a z = C' a z) →
      (∀ z ∈ U, ∀ a, c a z = c' a z) → IsPrimitiveAlong e C c p v →
      IsPrimitiveAlong e C' c' p v := fun {_ _ _ _} {v} hC hc h t => by
    obtain ⟨V, ψ, hV, ht, hψ, hev⟩ := h t
    refine ⟨V ∩ U, ψ, hV.inter hU, ⟨ht, hp t⟩, fun z hz => ?_, hev⟩
    obtain ⟨h1, h2, h3⟩ := hψ z hz.1
    refine ⟨h1, h2, fun a => ?_⟩
    have h4 := h3 a
    simp only [covDeriv] at h4 ⊢
    rwa [hC z hz.2 a, hc z hz.2 a] at h4
  by_cases hex : ∃ v, IsPrimitiveAlong e A₀ b₀ p v ∧ v 0 = 0
  · obtain ⟨v, hv, h0⟩ := hex
    rw [period_eq hA hv h0, period_eq hA' (key hAA hbb hv) h0]
  · have hex' : ¬ ∃ v, IsPrimitiveAlong e A₁ b₁ p v ∧ v 0 = 0 := fun ⟨v, hv, h0⟩ => hex
      ⟨v, key (fun z hz a => (hAA z hz a).symm) (fun z hz a => (hbb z hz a).symm) hv, h0⟩
    rw [period, period, dif_neg hex, dif_neg hex']

end FarTopology.InstantonClosed.Casson

end
