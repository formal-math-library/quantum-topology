/-
Proper holomorphic functions over round annuli and discs.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface
import Canon.Lemmas.StableMappingClass.Moduli.Necks.FiniteCover
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Topology.Separation.Lemmas

/-!
# Proper functions over annuli and discs

Over a round annulus without critical values a proper holomorphic function on an open piece of a
Riemann surface is a disjoint union of power maps of annuli; over a disc whose centre is the only
critical value it is a disjoint union of power maps of discs, one round each point over the
centre.

## Main results

* `StableMappingClass.Moduli.exists_annuli`: the pieces over an annulus.
* `StableMappingClass.Moduli.exists_discs`: the pieces over a disc.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {F : X → ℂ}
  {S : Set X}

/-- Where a power lies in an annulus. -/
theorem pow_mem_ring_iff_rpow {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℂ) :
    u ^ k ∈ ring a b ↔ u ∈ ring (a ^ ((k : ℝ)⁻¹)) (b ^ ((k : ℝ)⁻¹)) := by
  have hiff : ∀ {c : ℝ}, 0 ≤ c → ∀ x : ℝ, 0 ≤ x →
      (c < x ^ k ↔ c ^ ((k : ℝ)⁻¹) < x) ∧ (x ^ k < c ↔ x < c ^ ((k : ℝ)⁻¹)) := fun {c} hc x hx => by
    have hs : (c ^ ((k : ℝ)⁻¹)) ^ k = c := Real.rpow_inv_natCast_pow hc hk.ne'
    have hs0 : 0 ≤ c ^ ((k : ℝ)⁻¹) := Real.rpow_nonneg hc _
    constructor
    · conv_lhs => rw [← hs]
      exact pow_lt_pow_iff_left₀ hs0 hx hk.ne'
    · conv_lhs => rw [← hs]
      exact pow_lt_pow_iff_left₀ hx hs0 hk.ne'
  simp only [ring, mem_ofPred, norm_pow]
  exact and_congr (hiff ha _ (norm_nonneg u)).1 (hiff hb _ (norm_nonneg u)).2

/-- A function on an open set that is a local diffeomorphism and proper over an open set of the
plane is a covering there with finite fibres. -/
theorem isCoveringMapOn_of_isCompact_preimage {W : Set ℂ} (hW : IsOpen W)
    (hF : ∀ x ∈ S, F x ∈ W → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω F x)
    (hK : ∀ K ⊆ W, IsCompact K → IsCompact (S ∩ F ⁻¹' K))
    {O : TopologicalSpace.Opens X} (hO : (O : Set X) = S ∩ F ⁻¹' W) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun x : O => F x) ∧
      IsCoveringMapOn (fun x : O => F x) W ∧
      ∀ w ∈ W, ((fun x : O => F x) ⁻¹' {w}).Finite := by
  have hmem : ∀ x : O, (x : X) ∈ S ∧ F x ∈ W := fun x => hO.subset x.2
  have hd : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun x : O => F x) := fun x =>
    IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorph_subtype_val O x)
      (hF _ (hmem x).1 (hmem x).2)
  let q : O → W := fun x => ⟨F x, (hmem x).2⟩
  have hqc : Continuous q := hd.contMDiff.continuous.subtype_mk _
  have hql : IsLocalHomeomorph q :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : W → ℂ))
      hd.isLocalHomeomorph hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph hqc
  have hproper : IsProperMap q := isProperMap_iff_isCompact_preimage.2 ⟨hqc, fun K hKc => by
    rw [Subtype.isCompact_iff]
    have h : Subtype.val '' (q ⁻¹' K) = S ∩ F ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hmem y).1, q y, hy, rfl⟩
      · rintro ⟨hx, w, hw, hwx⟩
        exact ⟨⟨x, hO.symm.subset ⟨hx, mem_preimage.2 (hwx ▸ w.2)⟩⟩,
          mem_preimage.2 (by rwa [show q ⟨x, _⟩ = w from Subtype.ext hwx.symm]), rfl⟩
    rw [h]
    exact hK _ (by rintro _ ⟨w, -, rfl⟩; exact w.2) (Subtype.isCompact_iff.1 hKc)⟩
  have hdisc : ∀ w, (q ⁻¹' {w}).Finite := fun w =>
    (hproper.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph q subset_rfl fun x _ => by
        obtain ⟨φ, hφ, h⟩ := hql x
        exact ⟨φ, hφ, h.symm⟩)
  refine ⟨hd, IsCoveringMapOn.of_isCoveringMap_subtype hW (fun x => (hmem x).2)
    (isCoveringMap_iff_isCoveringMapOn_univ.2
      (hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w _ => hdisc w)
        (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hql))), fun w hw => ?_⟩
  convert hdisc ⟨w, hw⟩ using 1
  ext x
  simp [q, Subtype.ext_iff]

/-- **The pieces over an annulus.**  Over `t < |w| < 1` a proper local diffeomorphism is a
disjoint union of power maps of annuli. -/
theorem exists_annuli (hS : IsOpen S) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (hF : ∀ x ∈ S, F x ∈ ring t 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω F x)
    (hK : ∀ K ⊆ ring t 1, IsCompact K → IsCompact (S ∩ F ⁻¹' K)) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (A : Fin m → ℂ → X),
      (∀ i, 0 < k i) ∧
      (∀ i, ∀ u ∈ ring (t ^ ((k i : ℝ)⁻¹)) 1, F (A i u) = u ^ k i) ∧
      (∀ i, ∀ u ∈ ring (t ^ ((k i : ℝ)⁻¹)) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (A i) u) ∧
      (∀ i, InjOn (A i) (ring (t ^ ((k i : ℝ)⁻¹)) 1)) ∧
      Pairwise (Disjoint on fun i => A i '' ring (t ^ ((k i : ℝ)⁻¹)) 1) ∧
      ⋃ i, A i '' ring (t ^ ((k i : ℝ)⁻¹)) 1 = S ∩ F ⁻¹' ring t 1 := by
  classical
  have hSo : IsOpen (S ∩ F ⁻¹' ring t 1) := isOpen_iff_mem_nhds.2 fun x hx =>
    inter_mem (hS.mem_nhds hx.1)
      ((hF x hx.1 hx.2).contMDiffAt.continuousAt.preimage_mem_nhds
        ((isOpen_ring _ _).mem_nhds hx.2))
  let O : TopologicalSpace.Opens X := ⟨_, hSo⟩
  obtain ⟨hd, hcov, hfin⟩ :=
    isCoveringMapOn_of_isCompact_preimage (isOpen_ring t 1) hF hK (O := O) rfl
  rcases isEmpty_or_nonempty O with hO | hO
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [iUnion_of_empty]
    exact (eq_empty_of_forall_notMem fun x hx => hO.false ⟨x, hx⟩).symm
  obtain ⟨m, k, Φ, hk, hpΦ, hc, hinj, -, hdisj, hU⟩ :=
    exists_power_parametrisation ht ht1 hcov hfin
  have hdom : ∀ i, {u : ℂ | u ^ k i ∈ ring t 1} = ring (t ^ ((k i : ℝ)⁻¹)) 1 := fun i =>
    ext fun u => by simpa using pow_mem_ring_iff_rpow (hk i) ht zero_le_one u
  simp only [hdom] at hc hinj hdisj hU
  refine ⟨m, k, fun i u => Φ i u, hk,
    fun i u hu => hpΦ i u ((hdom i).symm.subset hu), fun i u hu => ?_,
    fun i u hu v hv h => hinj i hu hv (Subtype.ext h), fun i j hij => ?_, ?_⟩
  · have hu0 : u ≠ 0 := ne_zero_of_mem_ring (Real.rpow_nonneg ht _) hu
    refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) X ?_ (isLocalDiffeomorph_subtype_val O _)
    refine isLocalDiffeomorphAt_lift rfl (hd _)
      ((hc i).continuousAt ((isOpen_ring _ _).mem_nhds hu)) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => v ^ k i) (Eventually.of_forall fun v => contDiffAt_id.pow _) ?_) ?_
    · simp [(hk i).ne', hu0]
    · filter_upwards [(isOpen_ring _ _).mem_nhds hu] with v hv
      exact (hpΦ i v ((hdom i).symm.subset hv)).symm
  · simpa [onFun, ← image_image, disjoint_image_iff Subtype.val_injective] using hdisj hij
  · have himg : ∀ i, (fun u => (Φ i u : X)) '' ring (t ^ ((k i : ℝ)⁻¹)) 1 =
        Subtype.val '' (Φ i '' ring (t ^ ((k i : ℝ)⁻¹)) 1) := fun i =>
      (image_image (g := Subtype.val) (f := Φ i) _).symm
    simp only [himg, ← image_iUnion, hU]
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · exact fun hx => ⟨⟨x, hx⟩, hx.2, rfl⟩

/-- A preconnected set inside a disjoint union of open sets is inside one of them. -/
theorem exists_subset_of_isPreconnected {α β : Type*} [TopologicalSpace α] {s : Set α}
    {I : Set β} {T : β → Set α} (hs : IsPreconnected s) (hne : s.Nonempty)
    (hT : ∀ b ∈ I, IsOpen (T b)) (hd : ∀ b ∈ I, ∀ b' ∈ I, ∀ y, y ∈ T b → y ∈ T b' → b = b')
    (hsub : ∀ y ∈ s, ∃ b ∈ I, y ∈ T b) : ∃ b ∈ I, s ⊆ T b := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨b, hb, hyb⟩ := hsub y₀ hy₀
  refine ⟨b, hb, hs.subset_left_of_subset_union (hT b hb)
    (isOpen_biUnion (s := I \ {b}) fun b' hb' => hT b' hb'.1) ?_ (fun y hy => ?_) ⟨y₀, hy₀, hyb⟩⟩
  · refine Set.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨b', hb', hy''⟩ := mem_iUnion₂.1 hy'
    exact hb'.2 (hd b hb b' hb'.1 y hy hy'').symm
  · obtain ⟨b', hb', hy'⟩ := hsub y hy
    by_cases h : b' = b
    · exact Or.inl (h ▸ hy')
    · exact Or.inr (mem_biUnion (x := b') ⟨hb', h⟩ hy')

/-- **The pieces over a disc.**  Over the unit disc a proper function whose only critical value is
the centre is a disjoint union of power maps of discs, centred at the points over the centre. -/
theorem exists_discs [Nonempty X] (hS : IsOpen S) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F S)
    (hreg : ∀ x ∈ S, F x ∈ ring 0 1 → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω F x)
    (hne : ∀ x ∈ S, F x = 0 → ¬∀ᶠ y in 𝓝 x, F y = F x)
    (hK : ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → IsCompact (S ∩ F ⁻¹' K)) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (A : Fin m → ℂ → X),
      (∀ i, 0 < k i) ∧ (∀ i, ∀ u ∈ ball (0 : ℂ) 1, F (A i u) = u ^ k i) ∧
      (∀ i, ∀ u ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (A i) u) ∧
      (∀ i, InjOn (A i) (ball 0 1)) ∧ Pairwise (Disjoint on fun i => A i '' ball 0 1) ∧
      ⋃ i, A i '' ball 0 1 = S ∩ F ⁻¹' ball 0 1 := by
  classical
  obtain ⟨m, k, A, hk, hFA, hAd, hAi, hAdisj, hAU⟩ := exists_annuli hS le_rfl zero_lt_one hreg
    fun K hKs => hK K (hKs.trans fun u hu => mem_ball_zero_iff.2 hu.2)
  have hz : ∀ i, (0 : ℝ) ^ ((k i : ℝ)⁻¹) = 0 := fun i =>
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (hk i).ne'))
  simp only [hz] at hFA hAd hAi hAdisj hAU
  -- the points over the centre
  set Z := S ∩ F ⁻¹' {0}
  choose! κ V ζ hκ hVo hxV hVS hζd hζi hζ0 hζF using fun x (hx : x ∈ Z) =>
    Necks.exists_power hS hF hx.1 (hne x hx.1 hx.2)
  have hZfin : Z.Finite := by
    refine (hK {0} (singleton_subset_iff.2 (mem_ball_self one_pos)) isCompact_singleton).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x hx
    rw [inf_principal_eq_bot]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hVo x hx).mem_nhds (hxV x hx)),
      self_mem_nhdsWithin] with y hy hyx hy'
    have hyF : F y = 0 := hy'.2
    refine hyx (hζi x hx hy (hxV x hx) ?_)
    rw [hζ0 x hx]
    have h := hζF x hx y hy
    rw [hyF, show F x = 0 from hx.2, zero_add] at h
    exact eq_zero_of_pow_eq_zero h.symm
  obtain ⟨U, hU, hUd⟩ := hZfin.t2_separation
  have : Nonempty (OpenPartialHomeomorph X ℂ) := ⟨chartAt ℂ (Classical.arbitrary X)⟩
  choose! e he hes _ hec using fun x (hx : x ∈ Z) => Necks.exists_chart_of_injOn
    ((hVo x hx).inter (hU x).2) ((hζd x hx).mono inter_subset_left)
    ((hζi x hx).mono inter_subset_left) ⟨x, hxV x hx, (hU x).1⟩
  have hex : ∀ x ∈ Z, x ∈ (e x).source ∧ e x x = 0 := fun x hx =>
    ⟨hes x hx ▸ ⟨hxV x hx, (hU x).1⟩, (hec x hx x).trans (hζ0 x hx)⟩
  have heF : ∀ x ∈ Z, ∀ y ∈ (e x).source, y ∈ S ∧ F y = e x y ^ κ x := fun x hx y hy => by
    rw [hes x hx] at hy
    rw [hec x hx, hζF x hx y hy.1, show F x = 0 from hx.2, zero_add]
    exact ⟨hVS x hx hy.1, rfl⟩
  -- a small disc over which the coordinates see everything
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < 1 ∧
      (∀ x ∈ Z, ball (0 : ℂ) (c ^ ((κ x : ℝ)⁻¹)) ⊆ (e x).target) ∧
      S ∩ F ⁻¹' ball 0 c ⊆ ⋃ x ∈ Z, (e x).source := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      (Filter.Eventually.and ?_ ?_)
    · refine (eventually_all_finite hZfin).2 fun x hx => ?_
      obtain ⟨η, hη, hηT⟩ := Metric.isOpen_iff.1 (e x).open_target 0
        ((hex x hx).2 ▸ (e x).map_source (hex x hx).1)
      have hlim : Tendsto (fun c : ℝ => c ^ ((κ x : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
        have h0 : (0 : ℝ) < (κ x : ℝ)⁻¹ := by
          have := Nat.pos_of_ne_zero (hκ x hx)
          positivity
        have := (Real.continuous_rpow_const h0.le).tendsto 0
        rw [Real.zero_rpow h0.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      filter_upwards [hlim.eventually_lt_const hη] with c hc
      exact (ball_subset_ball hc.le).trans hηT
    · set R := (S ∩ F ⁻¹' closedBall 0 (1 / 2)) \ (⋃ x ∈ Z, (e x).source) with hR
      have hRc : IsCompact R := (hK _ (closedBall_subset_ball (by norm_num))
        (isCompact_closedBall _ _)).diff (isOpen_biUnion fun x _ => (e x).open_source)
      have hRd : IsClosed (F '' R) :=
        (hRc.image_of_continuousOn (hF.continuousOn.mono fun y hy => hy.1.1)).isClosed
      have h0 : (0 : ℂ) ∉ F '' R := by
        rintro ⟨y, ⟨⟨hyS, -⟩, hy⟩, hy0⟩
        exact hy (mem_biUnion (x := y) ⟨hyS, hy0⟩ (hex y ⟨hyS, hy0⟩).1)
      obtain ⟨η, hη, hηR⟩ := Metric.isOpen_iff.1 hRd.isOpen_compl 0 h0
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hη (by norm_num : (0 : ℝ) < 1 / 2)))]
        with c hc y hy
      by_contra hy'
      rw [mem_Iio, lt_min_iff] at hc
      exact hηR (mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hy.2).trans hc.1))
        ⟨y, ⟨⟨hy.1, ball_subset_closedBall (ball_subset_ball hc.2.le hy.2)⟩, hy'⟩, rfl⟩
  obtain ⟨c, ⟨hc1, hcT, hcZ⟩, hc0 : 0 < c⟩ := (hsmall.and self_mem_nhdsWithin).exists
  -- connected punctured discs on both sides
  have hscale : ∀ {j : ℕ}, 0 < j → ∀ w : ℂ,
      w ∈ ring 0 (c ^ ((j : ℝ)⁻¹)) ↔ w ≠ 0 ∧ ‖w ^ j‖ < c := by
    intro j hj w
    simp only [ring, mem_ofPred, norm_pos_iff, norm_pow]
    refine and_congr_right fun _ => ?_
    conv_rhs => rw [← Real.rpow_inv_natCast_pow hc0.le hj.ne']
    exact (pow_lt_pow_iff_left₀ (norm_nonneg w) (Real.rpow_nonneg hc0.le _) hj.ne').symm
  have hsub : ∀ {j : ℕ}, 0 < j → ring 0 (c ^ ((j : ℝ)⁻¹)) ⊆ ring 0 1 := fun {j} hj w hw =>
    ⟨hw.1, hw.2.trans (Real.rpow_lt_one hc0.le hc1 (by positivity))⟩
  have hconn : ∀ {j : ℕ}, 0 < j → IsPreconnected (ring 0 (c ^ ((j : ℝ)⁻¹))) := by
    intro j hj
    rw [show ring 0 (c ^ ((j : ℝ)⁻¹)) = ball (0 : ℂ) (c ^ ((j : ℝ)⁻¹)) \ {0} by
      ext w; simp [ring, norm_pos_iff, and_comm]]
    exact Necks.isPreconnected_sdiff_finite (convex_ball _ _) isOpen_ball (finite_singleton 0)
  let T : X → Set X := fun x => (e x).symm '' ring 0 (c ^ ((κ x : ℝ)⁻¹))
  let G : Fin m → Set X := fun i => A i '' ring 0 (c ^ ((k i : ℝ)⁻¹))
  have hTG : ∀ y, (∃ x ∈ Z, y ∈ T x) ↔ y ∈ S ∧ F y ≠ 0 ∧ ‖F y‖ < c := by
    intro y
    constructor
    · rintro ⟨x, hx, w, hw, rfl⟩
      have hwt := hcT x hx (mem_ball_zero_iff.2 hw.2)
      obtain ⟨h1, h2⟩ := heF x hx _ ((e x).map_target hwt)
      rw [(e x).right_inv hwt] at h2
      obtain ⟨h3, h4⟩ := (hscale (Nat.pos_of_ne_zero (hκ x hx)) w).1 hw
      exact ⟨h1, h2 ▸ pow_ne_zero _ h3, h2 ▸ h4⟩
    · rintro ⟨hy, hy0, hyc⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcZ ⟨hy, mem_ball_zero_iff.2 hyc⟩)
      have h2 := (heF x hx y hyx).2
      refine ⟨x, hx, e x y, (hscale (Nat.pos_of_ne_zero (hκ x hx)) _).2
        ⟨fun h => hy0 ?_, h2 ▸ hyc⟩, (e x).left_inv hyx⟩
      rw [h2, h, zero_pow (hκ x hx)]
  have hGS : ∀ y, (∃ i, y ∈ G i) ↔ y ∈ S ∧ F y ≠ 0 ∧ ‖F y‖ < c := by
    intro y
    constructor
    · rintro ⟨i, u, hu, rfl⟩
      have hu' := hsub (hk i) hu
      obtain ⟨h3, h4⟩ := (hscale (hk i) u).1 hu
      have h5 := hAU.subset (mem_iUnion.2 ⟨i, u, hu', rfl⟩)
      exact ⟨h5.1, hFA i u hu' ▸ pow_ne_zero _ h3, hFA i u hu' ▸ h4⟩
    · rintro ⟨hy, hy0, hyc⟩
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 (hAU.symm.subset
        ⟨hy, norm_pos_iff.2 hy0, hyc.trans hc1⟩)
      rw [hFA i u hu] at hy0 hyc
      exact ⟨i, u, (hscale (hk i) u).2 ⟨ne_zero_of_mem_ring le_rfl hu, hyc⟩, rfl⟩
  have hTo : ∀ x ∈ Z, IsOpen (T x) := fun x hx =>
    (e x).isOpen_image_symm_of_subset_target (isOpen_ring _ _)
      fun w hw => hcT x hx (mem_ball_zero_iff.2 hw.2)
  have hTd : ∀ x ∈ Z, ∀ y, y ∈ T x → y ∈ (e x).source := by
    rintro x hx _ ⟨w, hw, rfl⟩
    exact (e x).map_target (hcT x hx (mem_ball_zero_iff.2 hw.2))
  have hTuniq : ∀ x ∈ Z, ∀ x' ∈ Z, ∀ y, y ∈ T x → y ∈ T x' → x = x' := by
    intro x hx x' hx' y hy hy'
    by_contra hne'
    exact Set.disjoint_left.1 (hUd hx hx' hne') ((hes x hx ▸ hTd x hx y hy).2)
      ((hes x' hx' ▸ hTd x' hx' y hy').2)
  have hGo : ∀ i, IsOpen (G i) := fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    have h : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (A i) (ring 0 1) := fun v => hAd i v v.2
    rw [← h.isLocalHomeomorphOn.map_nhds_eq (hsub (hk i) hu)]
    exact image_mem_map ((isOpen_ring _ _).mem_nhds hu)
  have hGne : ∀ i, (G i).Nonempty ∧ IsPreconnected (G i) := fun i => by
    have hr : 0 < c ^ ((k i : ℝ)⁻¹) := Real.rpow_pos_of_pos hc0 _
    refine ⟨⟨_, mem_image_of_mem _ (x := ((c ^ ((k i : ℝ)⁻¹) / 2 : ℝ) : ℂ)) ?_⟩,
      (hconn (hk i)).image _ fun u hu => ((hAd i u (hsub (hk i) hu)).contMDiffAt.continuousAt
        ).continuousWithinAt⟩
    simp [ring, abs_of_pos hr, hr, hr.ne']
  have hTne : ∀ x ∈ Z, (T x).Nonempty ∧ IsPreconnected (T x) := fun x hx => by
    have hr : 0 < c ^ ((κ x : ℝ)⁻¹) := Real.rpow_pos_of_pos hc0 _
    refine ⟨⟨_, mem_image_of_mem _ (x := ((c ^ ((κ x : ℝ)⁻¹) / 2 : ℝ) : ℂ)) ?_⟩,
      (hconn (Nat.pos_of_ne_zero (hκ x hx))).image _ ((e x).continuousOn_symm.mono
        fun w hw => hcT x hx (mem_ball_zero_iff.2 hw.2))⟩
    simp [ring, abs_of_pos hr, hr, hr.ne']
  have hGuniq : ∀ i j y, y ∈ G i → y ∈ G j → i = j := fun i j y hy hy' => by
    by_contra hij
    exact Set.disjoint_left.1 (hAdisj hij) (image_mono (hsub (hk i)) hy)
      (image_mono (hsub (hk j)) hy')
  -- one punctured disc round each point over the centre
  have hGT : ∀ i, ∃ x ∈ Z, G i ⊆ T x := fun i =>
    exists_subset_of_isPreconnected (hGne i).2 (hGne i).1 hTo hTuniq fun y hy =>
      (hTG y).2 ((hGS y).1 ⟨i, hy⟩)
  choose π hπ hGπ using hGT
  have heq : ∀ i, T (π i) = G i := fun i => by
    obtain ⟨j, -, hj⟩ := exists_subset_of_isPreconnected (I := univ) (hTne _ (hπ i)).2
      (hTne _ (hπ i)).1 (fun j _ => hGo j) (fun a _ b _ => hGuniq a b)
      fun y hy => by
        obtain ⟨j, hj⟩ := (hGS y).2 ((hTG y).1 ⟨_, hπ i, hy⟩)
        exact ⟨j, mem_univ j, hj⟩
    obtain ⟨y, hy⟩ := (hGne i).1
    obtain rfl := hGuniq i j y hy (hj (hGπ i hy))
    exact Subset.antisymm hj (hGπ i)
  have hπi : Injective π := fun i j hij => by
    obtain ⟨y, hy⟩ := (hGne i).1
    exact hGuniq i j y hy (heq j ▸ hij ▸ hGπ i hy)
  have hπs : ∀ x ∈ Z, ∃ i, π i = x := fun x hx => by
    obtain ⟨y, hy⟩ := (hTne x hx).1
    obtain ⟨i, hi⟩ := (hGS y).2 ((hTG y).1 ⟨x, hx, hy⟩)
    exact ⟨i, hTuniq _ (hπ i) x hx y (hGπ i hi) hy⟩
  -- in the coordinate of its point each piece is a rotation
  have hrot : ∀ i, ∃ ξ : ℂ, ξ ≠ 0 ∧ ‖ξ‖ = 1 ∧
      ∀ u ∈ ring 0 (c ^ ((k i : ℝ)⁻¹)), A i u = (e (π i)).symm (ξ * u) := by
    intro i
    set x := π i
    set Ω := ring 0 (c ^ ((k i : ℝ)⁻¹))
    have hAT : ∀ u ∈ Ω, A i u ∈ (e x).source := fun u hu =>
      hTd x (hπ i) _ (hGπ i (mem_image_of_mem _ hu))
    have hpow : ∀ u ∈ Ω, e x (A i u) ^ κ x = u ^ k i := fun u hu =>
      (heF x (hπ i) _ (hAT u hu)).2.symm.trans (hFA i u (hsub (hk i) hu))
    have hκx := Nat.pos_of_ne_zero (hκ x (hπ i))
    -- both count the preimages of one value
    set w₀ : ℂ := ((c / 2 : ℝ) : ℂ)
    have hw₀ : w₀ ≠ 0 ∧ ‖w₀‖ < c := by
      refine ⟨by simp [w₀, hc0.ne'], ?_⟩
      simp [w₀, abs_of_pos hc0, hc0]
    have hroot : ∀ {j : ℕ}, 0 < j → ∀ u : ℂ, u ^ j = w₀ → u ∈ ring 0 (c ^ ((j : ℝ)⁻¹)) :=
      fun hj u hu => (hscale hj u).2
        ⟨fun h => hw₀.1 (by rw [← hu, h, zero_pow hj.ne']), hu ▸ hw₀.2⟩
    have hbij : BijOn (fun u => e x (A i u)) {u | u ^ k i = w₀} {v | v ^ κ x = w₀} := by
      refine ⟨fun u hu => (hpow u (hroot (hk i) u hu)).trans hu, fun u hu v hv h => ?_,
        fun v hv => ?_⟩
      · exact hAi i (hsub (hk i) (hroot (hk i) u hu)) (hsub (hk i) (hroot (hk i) v hv))
          ((e x).injOn (hAT u (hroot (hk i) u hu)) (hAT v (hroot (hk i) v hv)) h)
      · have hvr := hroot hκx v hv
        obtain ⟨u, hu, hu'⟩ : (e x).symm v ∈ G i := heq i ▸ mem_image_of_mem _ hvr
        have he : e x (A i u) = v := by
          rw [hu', (e x).right_inv (hcT x (hπ i) (mem_ball_zero_iff.2 hvr.2))]
        exact ⟨u, (hpow u hu).symm.trans (he ▸ hv), he⟩
    have hkκ : k i = κ x := by
      have h := (hbij.injOn.encard_image).symm
      rw [hbij.image_eq, encard_pow_eq (hk i) hw₀.1, encard_pow_eq hκx hw₀.1] at h
      exact_mod_cast h
    have hquot : MapsTo (fun u => e x (A i u) / u) Ω {v | v ^ k i = 1} := fun u hu => by
      change (e x (A i u) / u) ^ k i = 1
      have hu0 : u ≠ 0 := ne_zero_of_mem_ring le_rfl hu
      rw [div_pow, hkκ, hpow u hu, hkκ, div_self (pow_ne_zero _ hu0)]
    have hfin : {v : ℂ | v ^ k i = 1}.Finite :=
      finite_of_encard_eq_coe (encard_pow_eq (hk i) one_ne_zero)
    have hcont : ContinuousOn (fun u => e x (A i u) / u) Ω := fun u hu =>
      ((((e x).continuousAt (hAT u hu)).comp
        (hAd i u (hsub (hk i) hu)).contMDiffAt.continuousAt).div
        continuousAt_id (ne_zero_of_mem_ring le_rfl hu)).continuousWithinAt
    have hsing := (Set.Countable.isTotallyDisconnected hfin.countable) _ hquot.image_subset
      ((hconn (hk i)).image _ hcont)
    have hr : 0 < c ^ ((k i : ℝ)⁻¹) := Real.rpow_pos_of_pos hc0 _
    have hu₁ : ((c ^ ((k i : ℝ)⁻¹) / 2 : ℝ) : ℂ) ∈ Ω := by
      simp [Ω, ring, abs_of_pos hr, hr, hr.ne']
    have hξ := hquot hu₁
    refine ⟨_, fun h => ?_, Complex.norm_eq_one_of_pow_eq_one hξ (hk i).ne', fun u hu => ?_⟩
    · have hξ' := hξ.out
      rw [h, zero_pow (hk i).ne'] at hξ'
      exact zero_ne_one hξ'
    · dsimp only
      rw [← hsing (mem_image_of_mem _ hu) (mem_image_of_mem _ hu₁),
        div_mul_cancel₀ _ (ne_zero_of_mem_ring le_rfl hu), (e x).left_inv (hAT u hu)]
  choose ξ hξ0 hξ1 hAξ using hrot
  let B : Fin m → ℂ → X := fun i u => if u = 0 then π i else A i u
  have hBA : ∀ i, EqOn (B i) (A i) (ring 0 1) := fun i u hu =>
    if_neg (ne_zero_of_mem_ring le_rfl hu)
  have hball : ∀ u : ℂ, u ∈ ball (0 : ℂ) 1 → u = 0 ∨ u ∈ ring 0 1 := fun u hu =>
    (eq_or_ne u 0).imp_right fun h => ⟨norm_pos_iff.2 h, mem_ball_zero_iff.1 hu⟩
  have himg : ∀ i, B i '' ball 0 1 = insert (π i) (A i '' ring 0 1) := fun i => by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hball u hu with rfl | hu'
      · exact Or.inl (if_pos rfl)
      · exact Or.inr ⟨u, hu', (hBA i hu').symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨0, mem_ball_self one_pos, if_pos rfl⟩
      · exact ⟨u, mem_ball_zero_iff.2 hu.2, hBA i hu⟩
  have hπA : ∀ i j, π i ∉ A j '' ring 0 1 := by
    rintro i j ⟨u, hu, h⟩
    have h0 : F (A j u) = 0 := by rw [h]; exact (hπ i).2
    rw [hFA j u hu] at h0
    exact pow_ne_zero _ (ne_zero_of_mem_ring le_rfl hu) h0
  refine ⟨m, k, B, hk, fun i u hu => ?_, fun i u hu => ?_, fun i u hu v hv h => ?_,
    fun i j hij => ?_, ?_⟩
  · rcases hball u hu with rfl | hu'
    · simp only [B, if_true, zero_pow (hk i).ne']
      exact (hπ i).2
    · rw [hBA i hu']
      exact hFA i u hu'
  · rcases hball u hu with rfl | hu'
    · have hx := hπ i
      have hes0 : (e (π i)).symm 0 = π i := by
        rw [← (hex _ hx).2, (e (π i)).left_inv (hex _ hx).1]
      have h0 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (e (π i)).symm (ξ i * 0) :=
        ⟨{ toPartialEquiv := (e (π i)).symm.toPartialEquiv
           open_source := (e (π i)).open_target
           open_target := (e (π i)).open_source
           contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas (he _ hx)
           contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas (he _ hx) },
          by simpa using (hex _ hx).2 ▸ (e (π i)).map_source (hex _ hx).1, fun _ _ => rfl⟩
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp 𝓘(ℂ) X
        (isLocalDiffeomorphAt_of_deriv_ne_zero (h := fun v => ξ i * v) (u := 0)
          (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id)
          (by simpa using hξ0 i)) h0) ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (Real.rpow_pos_of_pos hc0 ((k i : ℝ)⁻¹))] with v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simpa [B] using hes0
      · simp only [Function.comp_apply, B, if_neg hv0]
        exact (hAξ i v ⟨norm_pos_iff.2 hv0, mem_ball_zero_iff.1 hv⟩).symm
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hAd i u hu') ?_
      filter_upwards [(isOpen_ring 0 1).mem_nhds hu'] with v hv using (hBA i hv).symm
  · rcases hball u hu with rfl | hu' <;> rcases hball v hv with rfl | hv'
    · rfl
    · rw [hBA i hv', show B i 0 = π i from if_pos rfl] at h
      exact absurd ⟨v, hv', h.symm⟩ (hπA i i)
    · rw [hBA i hu', show B i 0 = π i from if_pos rfl] at h
      exact absurd ⟨u, hu', h⟩ (hπA i i)
    · rw [hBA i hu', hBA i hv'] at h
      exact hAi i hu' hv' h
  · simp only [onFun, himg, Set.disjoint_left, mem_insert_iff]
    rintro y (rfl | hy) (hy' | hy')
    · exact hij (hπi hy')
    · exact hπA i j hy'
    · exact hπA j i (hy' ▸ hy)
    · exact Set.disjoint_left.1 (hAdisj hij) hy hy'
  · ext y
    simp only [himg, mem_iUnion, mem_insert_iff]
    constructor
    · rintro ⟨i, rfl | hy⟩
      · exact ⟨(hπ i).1, mem_ball_zero_iff.2 (by rw [(hπ i).2, norm_zero]; exact one_pos)⟩
      · have h := hAU.subset (mem_iUnion.2 ⟨i, hy⟩)
        exact ⟨h.1, mem_ball_zero_iff.2 h.2.2⟩
    · rintro ⟨hy, hyb⟩
      rcases hball _ hyb with h0 | hr
      · obtain ⟨i, hi⟩ := hπs y ⟨hy, h0⟩
        exact ⟨i, Or.inl hi.symm⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU.symm.subset ⟨hy, hr⟩)
        exact ⟨i, Or.inr hi⟩

end StableMappingClass.Moduli
