import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Ball
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowSurgery
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# Dotted balls in low parts

A dotted ball in the low part of a flow is a ball of the flow modelled on the ball less the pushed
discs of a zero-framed unlink, filling the low part with the later orbits of its sphere, whose
orbits exhibit the zero surgery. The low part of a low system in dimension four has one as soon as
the model has one.

## Main definitions

* `Canon.IsDottedData`: such a dotted ball.
* `Canon.IsModelData`: one in the model, with the corner map.

## Main results

* `Canon.IsLowSystem.exists_isDottedData_of_isModelData`
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology Manifold

namespace Canon

open FlowHandle DottedModel

/-- A dotted ball in the part `low` of `φ`: the ball less the pushed flat discs of a zero-framed
unlink, embedded so that its collar consists of orbits, filling with the later orbits of its sphere
that part, whose orbits exhibit the zero surgery. -/
structure IsDottedData {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : ManifoldOrientation (𝓡 4) M) (φ : ℝ → M → M) (low : Set M) (U : SpatialFramedLink)
    (Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (Ψ : EuclideanSpace ℝ (Fin 4) → M) (κ : SphereThree → M)
    (s : Fin U.numComponents → ℝ × ℂ → M) : Prop where
  link_eq : U.toLink = Link.unlink U.numComponents
  framing : ∀ i, U.framingNumber i = 0
  discs : U.toLink.IsSpanningDiscs Finset.univ Δ
  tubeFramings : U.toLink.HasTubeFramings τ U.framingNumber
  flowBall : IsFlowBall φ U.toLink.sphereImage (U.toLink.dottedBall Finset.univ Δ) Ψ κ
  positive : ∀ x ∈ U.toLink.dottedBall Finset.univ Δ,
    PreservesOrientationAt (standardOrientation 4) o Ψ x
  neg_mem : ∀ q ∉ U.toLink.sphereImage, ∀ t < 0,
    φ t (κ q) ∈ Ψ '' U.toLink.dottedBall Finset.univ Δ
  image_union : Ψ '' U.toLink.dottedBall Finset.univ Δ ∪
    {x | ∃ q ∉ U.toLink.sphereImage, ∃ t ≥ 0, φ t (κ q) = x} = low
  surgery : IsFlowSurgery φ U.toLink τ κ s
  core_mem : ∀ i t, s i (t, 0) ∈ low

/-- A dotted ball in the low part of the model with `k` pairs: the corner map `C` carries the ball
less the pushed discs onto the unit ball less the bowls, fixing the collar, and the solid tori `s`
exhibit the surgery, their points keeping away from the centre. -/
structure IsModelData (k : ℕ) (U : SpatialFramedLink)
    (Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (C : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (s : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 4)) : Prop where
  numComponents : U.numComponents = k
  link_eq : U.toLink = Link.unlink U.numComponents
  framing : ∀ i, U.framingNumber i = 0
  discs : U.toLink.IsSpanningDiscs Finset.univ Δ
  tubeFramings : U.toLink.HasTubeFramings τ U.framingNumber
  sphereImage_eq : U.toLink.sphereImage = rims k
  isOpen : IsOpen (U.toLink.dottedBall Finset.univ Δ)
  smooth : ∀ x ∈ U.toLink.dottedBall Finset.univ Δ,
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ C x ∧
      PreservesOrientationAt (standardOrientation 4) (standardOrientation 4) C x
  injOn : InjOn C (U.toLink.dottedBall Finset.univ Δ)
  image_eq : C '' U.toLink.dottedBall Finset.univ Δ =
    {y | ‖y‖ < 1 ∧ ∀ j : Fin k, y ∉ pairBowl j}
  collar : ∀ x, (√2)⁻¹ < ‖x‖ → ‖x‖ < 1 →
    C x = x ∧ (x ∈ U.toLink.dottedBall Finset.univ Δ ↔ ∀ j : Fin k, x ∉ pairBowl j)
  surgery : IsFlowSurgery (flow k) U.toLink τ
    (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) s
  away : ∃ ε, 0 < ε ∧ ∀ i w,
    ε ≤ ‖s i w‖ ∧ s i w ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j)
  crossing : ∀ x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j), x ≠ 0 →
    (∀ j : Fin k, ¬ Tendsto (fun t => flow k t x) atTop (𝓝 (lowPair j))) →
      x ∈ surgeryOrbits (flow k) U.toLink
        (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) s
  core_escape : ∀ i t, ∀ j : Fin k,
    ¬ Tendsto (fun a => flow k a (s i (t, 0))) atTop (𝓝 (lowPair j))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p : M}
  {k : ℕ} {v : Fin k → M}

/-- The low part of a low system over `k` saddles has a dotted ball as soon as the model with `k`
pairs has one; the orbits crossing its section or through a core are then those of the low part
other than the source and those into the saddles. -/
theorem IsLowSystem.exists_isDottedData_of_isModelData (h : IsLowSystem X φ p v)
    (o : ManifoldOrientation (𝓡 4) M) {U : SpatialFramedLink}
    {Δ : Fin U.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {τ : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {C : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {s : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hD : IsModelData k U Δ τ C s) :
    ∃ Ψ κ s', IsDottedData o φ (lowBasin φ p v) U Δ τ Ψ κ s' ∧
      ∀ x ∈ lowBasin φ p v, (x ∈ surgeryOrbits φ U.toLink κ s' ↔
        x ≠ p ∧ ∀ u, ¬ Tendsto (fun t => φ t x) atTop (𝓝 (v u))) := by
  obtain ⟨ε₀, hε₀, haway⟩ := hD.away
  set ε := min ε₀ radialRadius
  obtain ⟨e, e', K, ⟨he, he', hl, hr⟩, hLo, hed, hed', he0, hev, ⟨-, -, hKN, -⟩, hflow, hescape⟩ :=
    (DottedModel.isLowSystem k).exists_diffeo (m := 3) (by norm_num) h (standardOrientation 4) o
      (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) (lt_min hε₀ radialRadius_pos))
  set L := lowBasin (flow k) 0 (fun j : Fin k => lowPair j)
  have hlim : ∀ x t z, Tendsto (fun s => φ s x) atBot (𝓝 z) →
      Tendsto (fun s => φ s (φ t x)) atBot (𝓝 z) := fun x t z H =>
    (H.comp (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun s =>
      h.isFlow.map_add s t x
  have hlow : ∀ x ∈ lowBasin φ p v, ∀ t, φ t x ∈ lowBasin φ p v := fun x hx t =>
    hx.imp (hlim x t p) (Exists.imp fun u => hlim x t (v u))
  have hc : IsModelConjugacy k o φ (lowBasin φ p v) ε K e e' :=
    ⟨min_le_right _ _, hKN, he, he', hl, hr, hLo, hed, hflow⟩
  obtain ⟨hball, hpos, hneg, hunion⟩ := hc.isFlowBall h.isFlow hlow hD.isOpen
    (fun x hx => hx.1) hD.smooth hD.injOn hD.image_eq hD.collar
  set κ : SphereThree → M := fun q => e q
  have hsK : ∀ i w, s i w ∉ K := fun i w hK =>
    (mem_ball_zero_iff.1 (hKN hK)).not_ge ((min_le_left _ _).trans (haway i w).1)
  have hqK : ∀ q : SphereThree, (q : EuclideanSpace ℝ (Fin 4)) ∉ K := fun q hK => by
    have := mem_ball_zero_iff.1 (hKN hK)
    rw [norm_eq_of_mem_sphere] at this
    exact absurd (this.trans_le (min_le_right _ _)) (radialRadius_lt_one.not_gt)
  -- along an orbit between two points outside `K` the map commutes with the flows
  have hmove : ∀ a x y, x ∈ L → x ∉ K → y ∈ L → y ∉ K → flow k a x = y → φ a (e x) = e y := by
    intro a x y hx hxK hy hyK hxy
    rcases le_total 0 a with ha | ha
    · rw [← hflow x hx hxK a ha, hxy]
    · have hyx : flow k (-a) y = x := by
        rw [← hxy, ← DottedModel.flow_add k, neg_add_cancel, DottedModel.flow_zero]
      rw [← hyx, hflow y hy hyK (-a) (neg_nonneg.2 ha), h.isFlow.apply_neg]
  have hback : ∀ a x y, x ∈ L → x ∉ K → y ∈ L → y ∉ K → φ a (e x) = e y → flow k a x = y := by
    intro a x y hx hxK hy hyK hxy
    rcases le_total 0 a with ha | ha
    · rw [← hflow x hx hxK a ha] at hxy
      exact hl.injOn (flow_mem_lowBasin hx a) hy hxy
    · have hyx : φ (-a) (e y) = e x := by rw [← hxy, h.isFlow.neg_apply]
      rw [← hflow y hy hyK (-a) (neg_nonneg.2 ha)] at hyx
      rw [← hl.injOn (flow_mem_lowBasin hy (-a)) hx hyx, ← DottedModel.flow_add k,
        add_neg_cancel, DottedModel.flow_zero]
  have hqL : ∀ q : SphereThree, q ∉ U.toLink.sphereImage → (q : EuclideanSpace ℝ (Fin 4)) ∈ L :=
    fun q hq => notMem_rims_iff.1 (hD.sphereImage_eq ▸ hq)
  rw [← hD.sphereImage_eq] at hball hneg hunion
  refine ⟨e ∘ C, κ, fun i => e ∘ s i, ⟨hD.link_eq, hD.framing, hD.discs, hD.tubeFramings, hball,
    hpos, hneg, hunion, ⟨hD.surgery.tubes, hball.isLocalDiffeomorphAt_orbit, hball.injOn_orbit,
      fun i q => ?_, fun i t z => ?_, fun i t u r hr' => ?_, fun i j t u a hau => ?_,
      fun i t a hmem => ?_⟩, fun i t => he (haway i (t, 0)).2⟩,
    fun x hx => ⟨fun hxS => ?_, fun hxpv => ?_⟩⟩
  · obtain ⟨a, w⟩ := q
    -- shifted into positive time
    have hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞
        (fun q => e (flow k q.1 (s i q.2))) ((1 : ℝ), w) :=
      (hD.surgery.solid_localDiffeomorph i (1, w)).comp (K := 𝓡 4) (P := M) (g := e)
        (hg := (hed _ (flow_mem_lowBasin (haway i w).2 1)).1)
    have hnear : (fun q : ℝ × ℝ × ℂ => φ q.1 (e (s i q.2))) =ᶠ[𝓝 ((1 : ℝ), w)]
        fun q => e (flow k q.1 (s i q.2)) := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (one_pos : (0 : ℝ) < 1))] with q hq
      exact (hflow _ (haway i q.2).2 (hsK i q.2) q.1 hq.le).symm
    let T : (ℝ × ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℂ), 𝓘(ℝ, ℝ × ℝ × ℂ)⟯ (ℝ × ℝ × ℂ) :=
      { toFun := fun q => (q.1 - (a - 1), q.2)
        invFun := fun q => (q.1 + (a - 1), q.2)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        contMDiff_toFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
        contMDiff_invFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff }
    have hT : T ((a, w) : ℝ × ℝ × ℂ) = ((1 : ℝ), w) := Prod.ext (sub_sub_cancel a 1) rfl
    refine (((T.isLocalDiffeomorph (a, w)).comp (K := 𝓡 4) (P := M)
      (g := fun q : ℝ × ℝ × ℂ => φ q.1 (e (s i q.2)))
      (hg := hT.symm ▸ hP.congr_of_eventuallyEq hnear)).comp (K := 𝓡 4) (P := M) (g := φ (a - 1))
        (hg := h.isFlow.isLocalDiffeomorph_time (a - 1) _)).congr_of_eventuallyEq
          (.of_forall fun q => ?_)
    change φ q.1 (e (s i q.2)) = φ (a - 1) (φ (q.1 - (a - 1)) (e (s i q.2)))
    rw [← h.isFlow.map_add, add_sub_cancel]
  · exact congrArg e (hD.surgery.solid_periodic i t z)
  · obtain ⟨a, ha⟩ := hD.surgery.gluing i t u r hr'
    have hmem := haway i (t, r * unitPoint u)
    set q := toSphereThree (τ i (u, r * unitPoint t))
    have hq : (q : EuclideanSpace ℝ (Fin 4)) ∈ L := by
      have := flow_mem_lowBasin hmem.2 (-a)
      rwa [ha, ← DottedModel.flow_add k, neg_add_cancel, DottedModel.flow_zero] at this
    exact ⟨a, (hmove a q _ hq (hqK q) hmem.2 (hsK i _) ha.symm).symm⟩
  · exact hD.surgery.core_eq_imp i j t u a
      (hback a _ _ (haway i (t, 0)).2 (hsK i _) (haway j (u, 0)).2 (hsK j _) hau)
  · obtain ⟨q, hq, hqe⟩ := hmem
    exact hD.surgery.core_notMem i t a ⟨q, hq, (hback a _ _ (haway i (t, 0)).2 (hsK i _)
      (hqL q hq) (hqK q) hqe.symm).symm⟩
  · obtain ⟨z, hz, a, rfl⟩ := hxS
    suffices hzv : z ≠ p ∧ ∀ u, ¬ Tendsto (fun t => φ t z) atTop (𝓝 (v u)) from
      ⟨fun H => hzv.1 (by rw [← h.isFlow.neg_apply a z, H, h.flow_source]),
        fun u H => hzv.2 u ((h.isFlow.tendsto_atTop_iff_flow a).1 H)⟩
    have hvL : ∀ u, v u ∈ lowBasin φ p v := fun u => .inr ⟨u, by
      simp only [h.flow_saddle u]; exact tendsto_const_nhds⟩
    rcases hz with ⟨q, hq, rfl⟩ | hz
    · have hfix : ∀ y q' a, q' ∉ U.toLink.sphereImage → (∀ t, φ t y = y) → φ a (κ q') ≠ y :=
        fun y q' a hq' hy H => one_ne_zero (add_eq_left.1 (Prod.ext_iff.1 (hball.injOn_orbit
          (mk_mem_prod (mem_univ (a + 1)) (show q' ∈ U.toLink.sphereImageᶜ from hq'))
          (mk_mem_prod (mem_univ a) (show q' ∈ U.toLink.sphereImageᶜ from hq'))
          (by simp only [orbitMap, add_comm a 1, h.isFlow.map_add, H, hy]))).1)
      refine ⟨fun H => hfix p q 0 hq h.flow_source (by rw [h.isFlow.map_zero, H]), fun u H => ?_⟩
      rcases hunion.ge (hvL u) with ⟨y, hy, hyu⟩ | ⟨q', hq', t, -, ht⟩
      · obtain ⟨Φ, hΦ, hΦe⟩ := hball.isLocalDiffeomorphAt y hy
        have hn := Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ
          (inter_mem (hball.isOpen.mem_nhds hy) (Φ.open_source.mem_nhds hΦ))
        rw [show Φ.toOpenPartialHomeomorph y = v u from (hΦe hΦ).symm.trans hyu] at hn
        obtain ⟨t, ⟨w, ⟨hw, hwΦ⟩, hwt⟩, ht⟩ :=
          ((H.eventually hn).and (eventually_gt_atTop 0)).exists
        exact (hball.orbit_neg w hw q hq t ((hΦe hwΦ).trans hwt)).not_gt ht
      · exact hfix _ q' t hq' (h.flow_saddle u) ht
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨hεc, hc⟩ := haway i (t, 0)
      refine ⟨fun H => hε₀.not_ge ?_, fun u H => hD.core_escape i t u ?_⟩
      · simpa [hl.injOn hc (.inl (DottedModel.isLowSystem k).tendsto_source) (H.trans he0.symm)]
          using hεc
      · have hH := (hed' _ (hvL u)).contMDiffAt.continuousAt.tendsto.comp H
        rw [← hev u, hl (.inr ⟨u, by
          simp only [(DottedModel.isLowSystem k).flow_saddle u]; exact tendsto_const_nhds⟩)] at hH
        refine hH.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with b hb
        change e' (φ b (e (s i (t, 0)))) = flow k b (s i (t, 0))
        rw [← hflow _ hc (hsK i _) b hb, hl (flow_mem_lowBasin hc b)]
  · obtain ⟨hxp, hxv⟩ := hxpv
    -- move forward out of the image of `K`
    obtain ⟨T, hy⟩ : ∃ T, φ T x ∉ e '' K := by
      by_cases hxK : x ∈ e '' K
      · obtain ⟨T, -, hT⟩ := hescape x hxK hxp
        exact ⟨T, hT⟩
      · exact ⟨0, by rwa [h.isFlow.map_zero]⟩
    set y := φ T x
    have hyL : y ∈ lowBasin φ p v := hlow x hx T
    have hx' : e' y ∈ L := he' hyL
    have hxK' : e' y ∉ K := fun H => hy ⟨_, H, hr hyL⟩
    have hne : e' y ≠ 0 := fun H => hxp (by
      have : y = p := by rw [← hr hyL, H, he0]
      rw [← h.isFlow.neg_apply T x, show φ T x = p from this, h.flow_source])
    obtain ⟨z, hz, a, hza⟩ := hD.crossing _ hx' hne fun j hj => hxv j (by
      rw [← h.isFlow.tendsto_atTop_iff_flow T, ← hev j]
      have hjL : lowPair (j : ℕ) ∈ L := .inr ⟨j, by
        simp only [(DottedModel.isLowSystem k).flow_saddle j]
        exact tendsto_const_nhds⟩
      refine ((hed _ hjL).1.contMDiffAt.continuousAt.tendsto.comp hj).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      change e (flow k t (e' y)) = φ t y
      rw [hflow _ hx' hxK' t ht, hr hyL])
    suffices key : ∀ z, z ∈ L → z ∉ K → flow k a z = e' y → φ (a - T) (e z) = x by
      rcases hz with ⟨q, hq, rfl⟩ | hz
      · exact ⟨κ q, .inl ⟨q, hq, rfl⟩, a - T, key _ (hqL q hq) (hqK q) hza⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact ⟨e (s i (t, 0)), .inr (mem_iUnion.2 ⟨i, t, rfl⟩), a - T,
          key _ (haway i (t, 0)).2 (hsK i _) hza⟩
    intro z hzL hzK hza
    rw [sub_eq_add_neg, add_comm, h.isFlow.map_add, hmove a z _ hzL hzK hx' hxK' hza, hr hyL]
    exact h.isFlow.neg_apply T x

end Canon

end
