/-
The path transport of a connection in a frame over a compact space where it is flat.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatLocal

/-!
# The transport of a flat connection over a compact space

Let a connection in a frame be flat near the image of a map of a compact space.  Its local
potentials `h`, with `A = h⁻¹ dh`, are then the potentials of one path transport on the space: a
side of a splitting, the surface at a height, or a loop.  Its holonomy homomorphism is the
holonomy: on a closed curve the inverse of the transport is the solution of `u' = -A (c') u`.

* `FarTopology.InstantonClosed.Casson.IsFlatTransport`: the notion.
* `FarTopology.InstantonClosed.Casson.exists_isFlatTransport`: existence.
* `FarTopology.InstantonClosed.Casson.IsFlatTransport.comap`, `IsFlatTransport.gauge`: naturality.
* `FarTopology.InstantonClosed.Casson.IsFlatTransport.coe_inv_eq`: the transport along a curve.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The unit quaternion valued function `h` is a pure gauge of `A` on the set `V`. -/
def IsUnitGauge (A : Form M) (V : Set M) (h : M → unitary ℍ[ℝ]) : Prop :=
  ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (h y : ℍ[ℝ])) V ∧
    ∀ x ∈ V, ∀ a, A a x = star (h x : ℍ[ℝ]) * e.deriv a (fun y => (h y : ℍ[ℝ])) x

/-- The path transport `τ` is the transport of `A` over `X`: the pure gauges of `A` on open sets
are its potentials on their preimages. -/
def IsFlatTransport (A : Form M) (j : X → M) (τ : PathTransport X (unitary ℍ[ℝ])) : Prop :=
  ∀ ⦃V : Set M⦄, IsOpen V → ∀ ⦃h : M → unitary ℍ[ℝ]⦄, IsUnitGauge e A V h →
    τ.IsPotentialOn (j ⁻¹' V) (h ∘ j)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A unit map as a map to the unitary group. -/
theorem exists_unitary_eq {g : M → ℍ[ℝ]} (hg : ∀ x, ‖g x‖ = 1) :
    ∃ h : M → unitary ℍ[ℝ], ∀ x, (h x : ℍ[ℝ]) = g x :=
  ⟨fun x => ⟨g x, Unitary.mem_iff.2 ⟨by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg x]; simp, by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg x]; simp⟩⟩, fun _ => rfl⟩

variable {e} {A : Form M} {j : X → M}

/-- Near a point of flatness there is a pure gauge. -/
theorem exists_isUnitGauge (hA : IsConnection A) {x : M}
    (hflat : ∀ᶠ y in 𝓝 x, ∀ a, starCurvature e A a y = 0) :
    ∃ (V : Set M) (h : M → unitary ℍ[ℝ]), IsOpen V ∧ x ∈ V ∧ IsUnitGauge e A V h := by
  obtain ⟨U, hUflat, hU, hxU⟩ := eventually_nhds_iff.1 hflat
  obtain ⟨V, g, hV, hxV, -, hn, hsm, he⟩ := exists_pureGauge_nhds hA hU hUflat hxU
  obtain ⟨h, hh⟩ := exists_unitary_eq hn
  exact ⟨V, h, hV, hxV, fun y hy => by simpa only [hh] using (hsm y hy).contMDiffWithinAt,
    fun y hy a => by simpa only [hh] using he y hy a⟩

/-- Two pure gauges have locally constant quotients. -/
theorem IsUnitGauge.eventually_mul_inv_eq (hA : IsConnection A) {V V' : Set M} (hV : IsOpen V)
    (hV' : IsOpen V') {h h' : M → unitary ℍ[ℝ]} (hh : IsUnitGauge e A V h)
    (hh' : IsUnitGauge e A V' h') {x : M} (hx : x ∈ V) (hx' : x ∈ V') :
    ∀ᶠ y in 𝓝 x, h' y * (h y)⁻¹ = h' x * (h x)⁻¹ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N, hNo, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
    ((hV.inter hV').mem_nhds (x := x) ⟨hx, hx'⟩)
  obtain ⟨c, -, hc⟩ := exists_eq_const_mul_of_pureGauge hA hNo hNc.isConnected.isPreconnected
    (g := fun y => (h y : ℍ[ℝ])) (g' := fun y => (h' y : ℍ[ℝ]))
    (fun y _ => CStarRing.norm_coe_unitary _) (fun y _ => CStarRing.norm_coe_unitary _)
    (fun y hy => (hh.1.contMDiffAt (hV.mem_nhds (hNsub hy).1)).mdifferentiableAt (by simp))
    (fun y hy => (hh'.1.contMDiffAt (hV'.mem_nhds (hNsub hy).2)).mdifferentiableAt (by simp))
    (fun y hy => hh.2 y (hNsub hy).1) (fun y hy => hh'.2 y (hNsub hy).2)
  filter_upwards [hNo.mem_nhds hxN] with y hy
  have key : ∀ z ∈ N, ((h' z * (h z)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = c := fun z hz => by
    show (h' z : ℍ[ℝ]) * star (h z : ℍ[ℝ]) = c
    rw [hc z hz, mul_assoc, (Unitary.mem_iff.1 (h z).2).2, mul_one]
  exact Subtype.ext ((key y hy).trans (key x hxN).symm)

variable {τ : PathTransport X (unitary ℍ[ℝ])}

/-- A path transport is the transport of `A` as soon as near every point some pure gauge is a
potential of it. -/
theorem IsFlatTransport.of_forall_exists (hA : IsConnection A) (hj : Continuous j)
    (hτ : ∀ x : X, ∃ (V : Set M) (h : M → unitary ℍ[ℝ]), IsOpen V ∧ j x ∈ V ∧
      IsUnitGauge e A V h ∧ τ.IsPotentialOn (j ⁻¹' V) (h ∘ j)) :
    IsFlatTransport e A j τ := by
  intro V hV f hf
  choose U h hUo hxU hh hp using hτ
  refine PathTransport.isPotentialOn_of_cover (fun x => (hUo x).preimage hj)
    (fun x => ⟨x, hxU x⟩) hp (hV.preimage hj) fun i x hx => ?_
  exact (hj.continuousAt.eventually ((hh i).eventually_mul_inv_eq hA (hUo i) hV hf hx.2 hx.1))
    |>.filter_mono nhdsWithin_le_nhds

/-- **The transport of a flat connection over a compact space.** -/
theorem exists_isFlatTransport [CompactSpace X] (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0) :
    ∃ τ : PathTransport X (unitary ℍ[ℝ]), IsFlatTransport e A j τ := by
  choose V h hV hxV hh using fun x => exists_isUnitGauge hA (hflat x)
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn (fun x => j ⁻¹' V x)
    (fun x => (hV x).preimage hj) (fun x => ⟨x, hxV x⟩) (fun x => h x ∘ j) fun i k x hx =>
      hj.continuousAt.eventually ((hh i).eventually_mul_inv_eq hA (hV i) (hV k) (hh k) hx.1 hx.2)
  exact ⟨τ, .of_forall_exists hA hj fun x => ⟨V x, h x, hV x, hxV x, hh x, hτ x⟩⟩

/-- The transport is unique. -/
theorem IsFlatTransport.unique (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0)
    {τ' : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A j τ)
    (hτ' : IsFlatTransport e A j τ') : τ = τ' := by
  choose V h hV hxV hh using fun x => exists_isUnitGauge hA (hflat x)
  exact PathTransport.eq_of_forall_isPotentialOn (fun x => (hV x).preimage hj)
    (fun x => ⟨x, hxV x⟩) (fun x => hτ (hV x) (hh x)) fun x => hτ' (hV x) (hh x)

/-- The transport pulls back along maps. -/
theorem IsFlatTransport.comap (hτ : IsFlatTransport e A j τ) (f : C(Y, X)) :
    IsFlatTransport e A (j ∘ f) (τ.comap f) :=
  fun _ hV _ hh _ _ γ hγ => hτ hV hh (γ.map f.continuous) hγ

/-- Forms which agree near the image have the same transports. -/
theorem IsFlatTransport.congr (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0)
    (hτ : IsFlatTransport e A j τ) {A' : Form M} (hA' : IsConnection A')
    (heq : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, A' a y = A a y) : IsFlatTransport e A' j τ := by
  refine .of_forall_exists hA' hj fun x => ?_
  obtain ⟨V, h, hV, hxV, hh⟩ := exists_isUnitGauge hA (hflat x)
  obtain ⟨U, hUeq, hU, hxU⟩ := eventually_nhds_iff.1 (heq x)
  have hVU : IsUnitGauge e A (V ∩ U) h :=
    ⟨hh.1.mono inter_subset_left, fun y hy => hh.2 y hy.1⟩
  exact ⟨V ∩ U, h, hV.inter hU, ⟨hxV, hxU⟩,
    ⟨hVU.1, fun y hy a => (hUeq y hy.2 a).trans (hVU.2 y hy a)⟩, hτ (hV.inter hU) hVU⟩

/-- **Gauge transforms.** -/
theorem IsFlatTransport.gauge (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0)
    (hτ : IsFlatTransport e A j τ) {k : M → unitary ℍ[ℝ]}
    (hk : (fun y => (k y : ℍ[ℝ])) ∈ gaugeGroup M) :
    IsFlatTransport e (gaugeTransform e (fun y => (k y : ℍ[ℝ])) A) j (τ.gauge (k ∘ j)) := by
  refine .of_forall_exists (isConnection_gaugeTransform e hk hA) hj fun x => ?_
  obtain ⟨V, h, hV, hxV, hh⟩ := exists_isUnitGauge hA (hflat x)
  refine ⟨V, fun y => h y * k y, hV, hxV, ⟨?_, fun y hy a => ?_⟩, fun a b γ hγ => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      (hh.1.prodMk_space hk.1.contMDiffOn)
  · have hd := e.deriv_fun_mul a ((hh.1.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
      (mdifferentiableAt_of_mem_gaugeGroup hk y)
    simp only [Submonoid.coe_mul, hd, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hk, hh.2 y hy a,
      star_mul, mul_add, mul_assoc]
    rw [← mul_assoc (star (h y : ℍ[ℝ])) (h y : ℍ[ℝ]), (Unitary.mem_iff.1 (h y).2).1, one_mul]
    abel
  · rw [PathTransport.gauge_toFun, hτ hV hh γ hγ]
    simp only [Function.comp_apply]
    group

/-- **The transport along a curve.**  The inverse of the transport along a smooth curve, run at
the speed of `[0, 2π]`, is the value at `2π` of the solution of `u' = -A (c') u`. -/
theorem IsFlatTransport.coe_inv_eq (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0)
    (hτ : IsFlatTransport e A j τ) {a b : X} (p : Path a b) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (hpc : ∀ s : unitInterval, j (p s) = c (2 * Real.pi * s))
    {u : ℝ → ℍ[ℝ]} (hu : ∀ r, HasDerivAt u (-(alongCurve e A c r) * u r) r) (hu0 : u 0 = 1)
    (hun : ∀ r, ‖u r‖ = 1) :
    ((τ.toFun p)⁻¹ : unitary ℍ[ℝ]) = (u (2 * Real.pi) : ℍ[ℝ]) := by
  choose w hw using fun r : ℝ => show ∃ q : unitary ℍ[ℝ], (q : ℍ[ℝ]) = star (u r) from
    ⟨⟨star (u r), Unitary.mem_iff.2 ⟨by
      rw [star_star, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hun r]; simp, by
      rw [star_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hun r]; simp⟩⟩,
      rfl⟩
  set P : C(unitInterval, X) := ⟨p, p.continuous⟩
  choose V h hV hxV hh using fun s : unitInterval => exists_isUnitGauge hA (hflat (P s))
  have hpot : (τ.comap P).IsPotentialOn univ fun s : unitInterval => w (2 * Real.pi * s) := by
    refine PathTransport.isPotentialOn_of_cover
      (fun s => (hV s).preimage (hj.comp P.continuous)) (fun s => ⟨s, hxV s⟩)
      (fun s => (hτ.comap P) (hV s) (hh s)) isOpen_univ fun i s hs => ?_
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hcs : c (2 * Real.pi * s) ∈ V i := by rw [← hpc s]; exact hs.2
    have hev : ∀ᶠ r in 𝓝 (2 * Real.pi * (s : ℝ)), HasDerivAt
        (fun r => (h i (c r) : ℍ[ℝ]) * u r) 0 r := by
      filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds ((hV i).mem_nhds hcs)] with r hr
      have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c r := (hc r).mdifferentiableAt one_ne_zero
      have hhd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => (h i y : ℍ[ℝ])) (c r) :=
        ((hh i).1.contMDiffAt ((hV i).mem_nhds hr)).mdifferentiableAt (by simp)
      have hd : DifferentiableAt ℝ ((fun y => (h i y : ℍ[ℝ])) ∘ c) r :=
        mdifferentiableAt_iff_differentiableAt.1 (hhd.comp r hcd)
      refine (hd.hasDerivAt.mul (hu r)).congr_deriv ?_
      rw [← fderiv_apply_one_eq_deriv, Manifold.fderiv_comp_eq_sum_coeff e.isFrame hcd hhd]
      simp only [Function.comp_apply, alongCurve, Finset.sum_mul, neg_mul, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [(hh i).2 _ hr b, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc (h i (c r) : ℍ[ℝ]), ← mul_assoc (h i (c r) : ℍ[ℝ]),
        (Unitary.mem_iff.1 (h i (c r)).2).2, one_mul]
      exact add_neg_cancel _
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hlin : Continuous fun r : unitInterval => 2 * Real.pi * (r : ℝ) :=
      continuous_const.mul continuous_subtype_val
    filter_upwards [hlin.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)] with r hr
    have hconst : (h i (c (2 * Real.pi * r)) : ℍ[ℝ]) * u (2 * Real.pi * r) =
        (h i (c (2 * Real.pi * s)) : ℍ[ℝ]) * u (2 * Real.pi * s) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 (by
        simpa using (convex_ball _ ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
          (fun x hx => (hball x hx).hasDerivWithinAt) (fun x _ => by simp)
          (Metric.mem_ball_self hε) hr))
    apply Subtype.ext
    show (w (2 * Real.pi * r) : ℍ[ℝ]) * star (h i (j (P r)) : ℍ[ℝ]) =
      (w (2 * Real.pi * s) : ℍ[ℝ]) * star (h i (j (P s)) : ℍ[ℝ])
    rw [hw, hw, show j (P r) = c (2 * Real.pi * r) from hpc r,
      show j (P s) = c (2 * Real.pi * s) from hpc s, ← star_mul, ← star_mul, hconst]
  let q : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h1 := hpot q fun _ => mem_univ _
  rw [show (τ.comap P).toFun q = τ.toFun p from τ.toFun_congr _ _ fun _ => rfl] at h1
  rw [h1, mul_inv_rev, inv_inv]
  show star (w (2 * Real.pi * (1 : unitInterval)) : ℍ[ℝ]) *
    (w (2 * Real.pi * (0 : unitInterval)) : ℍ[ℝ]) = _
  simp [hw, hu0]

end FarTopology.InstantonClosed.Casson
