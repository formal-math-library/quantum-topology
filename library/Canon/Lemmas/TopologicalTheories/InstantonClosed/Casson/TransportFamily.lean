/-
The transports of a continuous family of flat connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.Manifold.BallChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Transports of continuous families

Two pure gauges of nearby connections differ on the left by a factor whose derivatives along the
frame are small.  So pure gauges of a family of connections continuous in a parameter move
continuously as soon as their values at one point do, and the transports along every path of an
open set where all members are flat are continuous in the parameter.

## Main results

* `FarTopology.InstantonClosed.Casson.continuousOn_gauge`: the continuity of gauges.
* `FarTopology.InstantonClosed.Casson.exists_gaugeFamily`: gauges on simply connected open sets.
* `FarTopology.InstantonClosed.Casson.continuous_toFun`: the transports.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {Q : Type*}
  [TopologicalSpace Q] {A : Q → Form M}

/-- The quotient of two pure gauges has the derivatives of the difference of the connections. -/
theorem deriv_gauge_quotient {B : Form M} (hB : IsConnection B) {C : Form M} {N : Set M}
    (hN : IsOpen N) {h k : M → unitary ℍ[ℝ]} (hh : IsUnitGauge e C N h)
    (hk : IsUnitGauge e B N k) (a : Fin 3) {y : M} (hy : y ∈ N) :
    e.deriv a (fun w => (h w : ℍ[ℝ]) * star (k w : ℍ[ℝ])) y =
      (h y : ℍ[ℝ]) * (C a y - B a y) * star (k y : ℍ[ℝ]) := by
  have hd : ∀ {h : M → unitary ℍ[ℝ]} {C : Form M}, IsUnitGauge e C N h →
      e.deriv a (fun w => (h w : ℍ[ℝ])) y = (h y : ℍ[ℝ]) * C a y := fun {h C} hh => by
    rw [hh.2 y hy a, ← mul_assoc, (Unitary.mem_iff.1 (h y).2).2, one_mul]
  rw [deriv_mul_star a ((hh.1.contMDiffAt (hN.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hk.1.contMDiffAt (hN.mem_nhds hy)).mdifferentiableAt (by simp)), hd hh, hd hk, star_mul,
    Quaternion.star_eq_neg.2 ((hB a).2 y)]
  noncomm_ring

/-- **Pure gauges move continuously** with the connection and one of their values. -/
theorem continuousOn_gauge (hA : ∀ q, IsConnection (A q)) {N : Set M} (hN : IsOpen N)
    (hNc : IsPreconnected N)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ N))
    {h : Q → M → unitary ℍ[ℝ]} (hh : ∀ q, IsUnitGauge e (A q) N (h q)) {x : M} (hx : x ∈ N)
    (h₀ : Continuous fun q => (h q x : ℍ[ℝ])) :
    ContinuousOn (fun p : Q × M => (h p.1 p.2 : ℍ[ℝ])) (univ ×ˢ N) := by
  rintro ⟨q₀, y₀⟩ ⟨-, hy₀⟩
  let Good : M → Prop := fun y =>
    Tendsto (fun q => (h q y : ℍ[ℝ])) (𝓝 q₀) (𝓝 (h q₀ y : ℍ[ℝ]))
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  have hloc : ∀ y ∈ N, ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ y' ∈ V, Good y' → ∀ ε > (0 : ℝ),
      ∀ᶠ q in 𝓝 q₀, ∀ z ∈ V, ‖(h q z : ℍ[ℝ]) - h q₀ z‖ < ε := by
    intro y hy
    obtain ⟨V, K, C, hV, hyV, -, hKN, hK, hC, hle⟩ :=
      Manifold.exists_norm_sub_le_of_frameDeriv e.isFrame hN hy
    refine ⟨V, hV, hyV, fun y' hy' hgood ε hε => ?_⟩
    set η : ℝ := ε / (C + 2)
    have hη : 0 < η := by positivity
    have hev : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ K, ∀ a, ‖A q a z - A q₀ a z‖ < η := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => eventually_all.2 fun a => ?_
      have hc : ContinuousAt (fun p : Q × M => A p.1 a p.2 - A q₀ a p.2) (q₀, z) :=
        ((hAc a).sub ((hAc a).comp (f := fun p : Q × M => (q₀, p.2)) (by fun_prop)
          fun p hp => ⟨trivial, hp.2⟩)).continuousAt
            ((isOpen_univ.prod hN).mem_nhds ⟨trivial, hKN hz⟩)
      exact hc.norm.eventually (Iio_mem_nhds (by simpa using hη))
    filter_upwards [hev, hgood.eventually (Metric.ball_mem_nhds _ hη)] with q hq hq' z hz
    rw [dist_eq_norm] at hq'
    have hu : ∀ w, star (h q₀ w : ℍ[ℝ]) * (h q₀ w : ℍ[ℝ]) = 1 := fun w =>
      (Unitary.mem_iff.1 (h q₀ w).2).1
    let g : M → ℍ[ℝ] := fun w => (h q w : ℍ[ℝ]) * star (h q₀ w : ℍ[ℝ])
    have hgd : ∀ w, (h q w : ℍ[ℝ]) - h q₀ w = (g w - 1) * (h q₀ w : ℍ[ℝ]) := fun w => by
      simp only [g, sub_mul, mul_assoc, hu w, mul_one, one_mul]
    have hn : ∀ w, ‖(h q w : ℍ[ℝ]) - h q₀ w‖ = ‖g w - 1‖ := fun w => by
      rw [hgd, norm_mul, CStarRing.norm_coe_unitary, mul_one]
    have hgm : ∀ w ∈ K, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g w := fun w hw => by
      refine (((hh q).1.contMDiffAt (hN.mem_nhds (hKN hw))).mdifferentiableAt (by simp)).mul ?_
      simpa only [← hS, Function.comp_def] using S.differentiableAt.mdifferentiableAt.comp w
        (((hh q₀).1.contMDiffAt (hN.mem_nhds (hKN hw))).mdifferentiableAt (by simp))
    have hb := hle g η hη.le hgm (fun w hw a => by
      show ‖e.deriv a g w‖ ≤ η
      rw [deriv_gauge_quotient (hA q₀) hN (hh q) (hh q₀) a (hKN hw), norm_mul, norm_mul,
        norm_star, CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, one_mul, mul_one]
      exact (hq w hw a).le) z hz y' hy'
    rw [hn] at hq' ⊢
    have h3 : ‖g z - 1‖ ≤ ‖g z - g y'‖ + ‖g y' - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : (C + 2) * η = ε := by
      simp only [η]
      field_simp
    linarith
  have hall : ∀ y ∈ N, Good y := by
    have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hNc
    have hlc : IsLocallyConstant fun y : N => Good y.1 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      obtain ⟨V, hV, hyV, hV'⟩ := hloc y y.2
      have hstep : ∀ z ∈ V, ∀ z' ∈ V, Good z → Good z' := fun z hz z' hz' hg =>
        Metric.tendsto_nhds.2 fun ε hε => (hV' z hz hg ε hε).mono fun q hq => by
          rw [dist_eq_norm]
          exact hq z' hz'
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hV.mem_nhds hyV)] with y' hy'
      exact propext ⟨hstep _ hy' _ hyV, hstep _ hyV _ hy'⟩
    intro y hy
    have heq := hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩
    simp only at heq
    rw [heq]
    exact h₀.tendsto q₀
  obtain ⟨V, hV, hyV, hV'⟩ := hloc y₀ hy₀
  refine Metric.tendsto_nhds.2 fun ε hε => Eventually.filter_mono nhdsWithin_le_nhds ?_
  have hc : ContinuousAt (fun p : Q × M => (h q₀ p.2 : ℍ[ℝ])) (q₀, y₀) :=
    ContinuousAt.comp (g := fun y => (h q₀ y : ℍ[ℝ]))
      ((hh q₀).1.continuousOn.continuousAt (hN.mem_nhds hy₀)) continuousAt_snd
  filter_upwards [(continuous_fst.tendsto (q₀, y₀)).eventually
      (hV' y₀ hyV (hall y₀ hy₀) (ε / 2) (half_pos hε)),
    (continuous_snd.tendsto (q₀, y₀)).eventually (hV.mem_nhds hyV),
    Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)] with p hp hpV hp₀
  rw [dist_eq_norm] at hp₀ ⊢
  calc ‖(h p.1 p.2 : ℍ[ℝ]) - h q₀ y₀‖
      ≤ ‖(h p.1 p.2 : ℍ[ℝ]) - h q₀ p.2‖ + ‖(h q₀ p.2 : ℍ[ℝ]) - h q₀ y₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith [hp p.2 hpV]

/-- **The gauges of a continuous flat family** on a simply connected open set, normalised at a
point. -/
theorem exists_gaugeFamily (hA : ∀ q, IsConnection (A q)) {N : Set M} (hN : IsOpen N)
    (hNs : IsSimplyConnected N)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ N))
    (hflat : ∀ q, ∀ z ∈ N, ∀ a, starCurvature e (A q) a z = 0) {x : M} (hx : x ∈ N) :
    ∃ h : Q → M → unitary ℍ[ℝ], (∀ q, IsUnitGauge e (A q) N (h q) ∧ h q x = 1) ∧
      ContinuousOn (fun p : Q × M => (h p.1 p.2 : ℍ[ℝ])) (univ ×ˢ N) := by
  have := hNs.simplyConnectedSpace
  have key : ∀ q, ∃ h : M → unitary ℍ[ℝ], IsUnitGauge e (A q) N h ∧ h x = 1 := fun q => by
    obtain ⟨g, hn, hg, he⟩ := exists_pureGauge_of_isSimplyConnected (hA q) hN (hflat q)
    obtain ⟨h₀, hh₀⟩ := exists_unitary_eq hn
    have hs : ∀ z ∈ N, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => (h₀ w : ℍ[ℝ])) z := fun z hz => by
      simpa only [hh₀] using hg z hz
    refine ⟨fun z => (h₀ x)⁻¹ * h₀ z, ⟨fun z hz => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ]))
      |>.comp_contMDiffAt
        (contMDiffAt_const.prodMk_space (hs z hz))).contMDiffWithinAt, fun z hz a => ?_⟩,
      inv_mul_cancel _⟩
    have hd : e.deriv a (fun w => (((h₀ x)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * (h₀ w : ℍ[ℝ])) z =
        (((h₀ x)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * e.deriv a (fun w => (h₀ w : ℍ[ℝ])) z :=
      Manifold.frameDeriv_clm_apply e.toFun a
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] (((h₀ x)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]))
        ((hs z hz).mdifferentiableAt (by simp))
    simp only [Submonoid.coe_mul, hd, star_mul, mul_assoc]
    rw [← mul_assoc (star (((h₀ x)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])),
      (Unitary.mem_iff.1 ((h₀ x)⁻¹).2).1, one_mul, funext hh₀, hh₀]
    exact he z hz a
  choose h hh h1 using key
  refine ⟨h, fun q => ⟨hh q, h1 q⟩, continuousOn_gauge hA hN
    hNs.isPathConnected.isConnected.isPreconnected hAc hh hx ?_⟩
  simp only [h1]
  exact continuous_const

variable {U : Set M}

/-- Near each point of an open set of flatness the gauges of a family. -/
theorem exists_gaugeFamily_nhds (hA : ∀ q, IsConnection (A q)) (hU : IsOpen U)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hflat : ∀ q, ∀ z ∈ U, ∀ a, starCurvature e (A q) a z = 0) {x : M} (hx : x ∈ U) :
    ∃ (N : Set M) (h : Q → M → unitary ℍ[ℝ]), IsOpen N ∧ IsSimplyConnected N ∧ x ∈ N ∧ N ⊆ U ∧
      (∀ q, IsUnitGauge e (A q) N (h q)) ∧
      ContinuousOn (fun p : Q × M => (h p.1 p.2 : ℍ[ℝ])) (univ ×ˢ N) := by
  obtain ⟨i, hi, hinj, h0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0
    (show i 0 ∈ U by rwa [h0])
  have hemb : Topology.IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
  have hsc : IsSimplyConnected (i '' Metric.ball 0 r) := by
    refine hemb.isEmbedding.isSimplyConnected_image.2 ?_
    have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).contractibleSpace
      ⟨0, Metric.mem_ball_self hr⟩
    exact inferInstanceAs (SimplyConnectedSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r))
  have hsub : i '' Metric.ball 0 r ⊆ U := image_subset_iff.2 hball
  obtain ⟨h, hh, hc⟩ := exists_gaugeFamily hA (hemb.isOpenMap _ Metric.isOpen_ball) hsc
    (fun a => (hAc a).mono (prod_mono_right hsub)) (fun q z hz => hflat q z (hsub hz))
    (x := x) ⟨0, Metric.mem_ball_self hr, h0⟩
  exact ⟨_, h, hemb.isOpenMap _ Metric.isOpen_ball, hsc, ⟨0, Metric.mem_ball_self hr, h0⟩, hsub,
    fun q => (hh q).1, hc⟩

/-- **The transport along a path moves continuously** with the connection. -/
theorem continuous_toFun (hA : ∀ q, IsConnection (A q)) (hU : IsOpen U)
    (hAc : ∀ a, ContinuousOn (fun p : Q × M => A p.1 a p.2) (univ ×ˢ U))
    (hflat : ∀ q, ∀ z ∈ U, ∀ a, starCurvature e (A q) a z = 0)
    {τ : Q → PathTransport U (unitary ℍ[ℝ])} (hτ : ∀ q, IsFlatTransport e (A q) Subtype.val (τ q))
    {a b : U} (p : Path a b) : Continuous fun q => ((τ q).toFun p : ℍ[ℝ]) := by
  choose N h hN _ hxN _ hh hc using fun x : U => exists_gaugeFamily_nhds hA hU hAc hflat x.2
  have hq : ∀ x, ∀ z ∈ N x, Continuous fun q => (h x q z : ℍ[ℝ]) := fun x z hz =>
    (hc x).comp_continuous (continuous_id.prodMk continuous_const) fun q => ⟨trivial, hz⟩
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x : U => (hN x).preimage (continuous_subtype_val.comp p.continuous))
    fun s _ => mem_iUnion.2 ⟨p s, hxN (p s)⟩
  have key : ∀ m, Continuous fun q => ((τ q).toFun (p.subpath 0 (t m)) : ℍ[ℝ]) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      simp only [PathTransport.map_refl, Submonoid.coe_one]
      exact continuous_const
    | succ m ih =>
      obtain ⟨x, hx⟩ := ht m
      have hmem : ∀ s, (p.subpath (t m) (t (m + 1)) s : M) ∈ N x := fun s => by
        have hs : p.subpath (t m) (t (m + 1)) s ∈ range (p.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le p _ _ (htmono (Nat.le_succ m))] at hs
        obtain ⟨r, hr, hrs⟩ := hs
        rw [← hrs]
        exact hx hr
      have hstep : ∀ q, ((τ q).toFun (p.subpath (t m) (t (m + 1))) : ℍ[ℝ]) =
          star (h x q (p (t m)) : ℍ[ℝ]) * h x q (p (t (m + 1))) := fun q => by
        rw [hτ q (hN x) (hh x q) _ hmem]
        rfl
      simp only [← PathTransport.map_subpath_mul _ p 0 (t m) (t (m + 1)), Submonoid.coe_mul, hstep]
      exact ih.mul ((hq x _ (by simpa using hmem 0)).star.mul (hq x _ (by simpa using hmem 1)))
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one] at h1
  simp only [PathTransport.map_cast] at h1
  exact h1

end FarTopology.InstantonClosed.Casson

end
