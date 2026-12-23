import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralInjective
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.PullbackCovering
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# A torus end seen by a hyperbolic manifold forbids Seifert fibrations

Let a manifold map to a hyperbolic manifold of finite volume, onto on fundamental groups, with a
torus end that the map keeps injective on fundamental groups. A Seifert fibration would lift to
the pulled back covering, where the end is a slab of space. Deep fibres stay in the slab, and they
give an open set of space with a fibration that has fibres arbitrarily far away and convex sets
each holding the fibres through the one before, which is impossible.

## Main results

* `Canon.not_isSeifertFibred_of_torusEnd`
-/

noncomputable section

open MeasureTheory Set Topology Filter Metric

namespace Canon

open UpperHalfSpace3

variable {M : Type*} [TopologicalSpace M] {F : Set (Set M)} {e : Torus × Ioc (0 : ℝ) 1 → M}

namespace TorusEnd

/-- The part of a torus end below a level. -/
def below (e : Torus × Ioc (0 : ℝ) 1 → M) (s : ℝ) : Set M := e '' {t | (t.2 : ℝ) < s}

/-- The part of a torus end up to a level. -/
def upTo (e : Torus × Ioc (0 : ℝ) 1 → M) (s : ℝ) : Set M := e '' {t | (t.2 : ℝ) ≤ s}

theorem isOpen_below (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) {s : ℝ} (hs : s ≤ 1) :
    IsOpen (below e s) := by
  obtain ⟨V, hV, hVs⟩ := he.isEmbedding.isInducing.isOpen_iff.1
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
      IsOpen {t : Torus × Ioc (0 : ℝ) 1 | (t.2 : ℝ) < s})
  rw [show below e s = V ∩ below e 1 from ?_]
  · exact hV.inter ho
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(Set.ext_iff.1 hVs t).2 ht, t, lt_of_lt_of_le ht hs, rfl⟩
  · rintro ⟨hy, t, -, rfl⟩
    exact ⟨t, (Set.ext_iff.1 hVs t).1 hy, rfl⟩

theorem isClosed_upTo (he : IsClosedEmbedding e) (s : ℝ) : IsClosed (upTo e s) :=
  he.isClosedMap _ (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

/-- The fibres that meet the torus at one level of an end do not come arbitrarily deep. -/
theorem exists_bound (he : IsClosedEmbedding e) (hF : IsSeifertFibration F)
    (s : Ioc (0 : ℝ) 1) :
    ∃ b, 0 < b ∧ ∀ C ∈ F, ∀ z, e (z, s) ∈ C → ∀ t, e t ∈ C → b ≤ (t.2 : ℝ) := by
  obtain ⟨K, hK, hKC⟩ := hF.exists_isCompact_saturation
    ((isCompact_range (continuous_id.prodMk continuous_const :
      Continuous fun z : Torus => (z, s))).image he.continuous)
  rcases (e ⁻¹' K).eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun C hC z hz t ht => absurd (hKC C hC ⟨_, hz, _, ⟨z, rfl⟩, rfl⟩ ht)
      (hK0 ▸ notMem_empty t : t ∉ e ⁻¹' K)⟩
  obtain ⟨u, -, hu⟩ := (he.isCompact_preimage hK).exists_isMinOn hne
    (f := fun t => (t.2 : ℝ)) (continuous_subtype_val.comp continuous_snd).continuousOn
  exact ⟨u.2, u.2.2.1, fun C hC z hz t ht => hu (hKC C hC ⟨_, hz, _, ⟨z, rfl⟩, rfl⟩ ht)⟩

/-- The fibres that come deep into a torus end stay below a given level. -/
theorem exists_level (he : IsClosedEmbedding e) (ho : IsOpen (below e 1))
    (hF : IsSeifertFibration F) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ a, 0 < a ∧ a < s ∧ ∀ C ∈ F, (C ∩ upTo e a).Nonempty → C ⊆ below e s := by
  obtain ⟨b, hb, hbC⟩ := exists_bound he hF ⟨s, hs⟩
  refine ⟨min b s / 2, half_pos (lt_min hb hs.1),
    (half_lt_self (lt_min hb hs.1)).trans_le (min_le_right _ _), fun C hC hCa => ?_⟩
  obtain ⟨_, hyC, t, ht, rfl⟩ := hCa
  have hCm : ∀ z, e (z, ⟨s, hs⟩) ∉ C := fun z hz => by
    have hle : b ≤ (t.2 : ℝ) := hbC C hC z hz t hyC
    have ht' : (t.2 : ℝ) ≤ min b s / 2 := ht
    linarith [min_le_left b s, half_lt_self (lt_min hb hs.1)]
  obtain ⟨c⟩ := hF.2.1 C hC
  have : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace C := c.symm.surjective.connectedSpace c.symm.continuous
  refine (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_left_of_subset_union
    (isOpen_below he ho hs.2) (isClosed_upTo he s).isOpen_compl
    (disjoint_compl_right.mono_left (image_mono fun u hu => le_of_lt (show (u.2 : ℝ) < s from hu)))
    ?_ ⟨e t, hyC, t, lt_of_le_of_lt (show (t.2 : ℝ) ≤ _ from ht)
      ((half_lt_self (lt_min hb hs.1)).trans_le (min_le_right _ _)), rfl⟩
  intro y hy
  by_cases h : y ∈ upTo e s
  · obtain ⟨⟨z, u⟩, hu, rfl⟩ := h
    rcases (show (u : ℝ) ≤ s from hu).lt_or_eq with hlt | heq
    · exact Or.inl ⟨(z, u), hlt, rfl⟩
    · exact absurd hy ((show u = ⟨s, hs⟩ from Subtype.ext heq) ▸ hCm z)
  · exact Or.inr h

/-- The union of the fibres inside an open set is open. -/
theorem isOpen_fibres_subset [T2Space M] (hM : manifoldInterior 3 M = univ)
    (hF : IsSeifertFibration F) {O : Set M} (hO : IsOpen O) :
    IsOpen {y | ∀ C ∈ F, y ∈ C → C ⊆ O} := by
  refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
  obtain ⟨C, ⟨hC, hyC⟩, -⟩ := hF.1.2 y
  obtain ⟨p, k, φ, -, -, hφ, hrange, hcore, hfib⟩ :=
    SeifertEuclidean.exists_tube_of_manifoldInterior hM hF hC hO (hy C hC hyC)
  refine ⟨φ '' SolidTorus.openPart, ?_,
    SeifertEuclidean.isOpen_image_openPart_of_manifoldInterior hM hφ.continuous
      hφ.injective.injOn, ?_⟩
  · rintro _ ⟨t, -, rfl⟩ C' hC' htC'
    rw [(hF.1.2 _).unique ⟨hC', htC'⟩
      ⟨hfib t, mem_image_of_mem φ (self_mem_fibredSolidTorusFiber t)⟩]
    exact (image_subset_range _ _).trans hrange
  · obtain ⟨z, rfl⟩ : y ∈ range (φ ∘ SolidTorus.core) := hcore ▸ hyC
    exact ⟨SolidTorus.core z, by simp [SolidTorus.core, SolidTorus.openPart], rfl⟩

/-- The open slab of space that covers the inner part of a torus end. -/
def slab : Set SeifertEuclidean.Space := {v | 0 < v 2 ∧ v 2 < 1}

theorem isOpen_slab : IsOpen slab :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const)

/-- A point of the slab as a point over the torus end. -/
def slabCover : C(slab, EndCover) :=
  ⟨fun v => ((v.1 0, v.1 1), ⟨v.1 2, v.2.1, v.2.2.le⟩), by fun_prop⟩

theorem slabCover_injective : Function.Injective slabCover := fun v w h => by
  simp only [slabCover, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h.1.1, h.1.2, congrArg Subtype.val h.2]

theorem slabCover_mk (v : EndCover) (hv : (v.2 : ℝ) < 1) :
    slabCover ⟨!₂[v.1.1, v.1.2, (v.2 : ℝ)],
      ⟨by simpa using v.2.2.1, by simpa using hv⟩⟩ = v := by
  simp [slabCover]

theorem isOpen_image_slabCover {B : Set slab} (hB : IsOpen B) : IsOpen (slabCover '' B) := by
  let f : EndCover → SeifertEuclidean.Space := fun v => !₂[v.1.1, v.1.2, (v.2 : ℝ)]
  have hf : Continuous f := by fun_prop
  obtain ⟨B', hB', rfl⟩ := isOpen_induced_iff.1 hB
  rw [show slabCover '' (Subtype.val ⁻¹' B') =
    {v : EndCover | (v.2 : ℝ) < 1} ∩ f ⁻¹' B' from ?_]
  · exact (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
      (hB'.preimage hf)
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.2.2, show f (slabCover w) ∈ B' from ?_⟩
    have hfw : f (slabCover w) = w.1 := by
      ext i
      fin_cases i <;> simp [f, slabCover]
    rw [hfw]
    exact hw
  · rintro ⟨hv, hvB⟩
    exact ⟨_, hvB, slabCover_mk v hv⟩

/-- The inner part of a torus end is open over the slab. -/
theorem isOpen_image_endExp (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) {B : Set slab}
    (hB : IsOpen B) : IsOpen (e '' (endExp '' (slabCover '' B))) := by
  have hexp : IsOpenMap endExp := by
    have : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    exact (this.prodMap this).prodMap IsOpenMap.id
  obtain ⟨V, hV, hV'⟩ := he.isEmbedding.isInducing.isOpen_iff.1
    (hexp _ (isOpen_image_slabCover hB))
  rw [show e '' (endExp '' (slabCover '' B)) = V ∩ below e 1 from ?_]
  · exact hV.inter ho
  rw [below, ← hV', ← image_preimage_inter]
  refine congrArg (e '' ·) (inter_eq_left.2 ?_).symm
  rw [hV']
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact w.2.2

variable {X : Type*} [TopologicalSpace X]

/-- An injective lift of the inner part of a torus end to a covering is an open embedding. -/
theorem isOpenEmbedding_lift (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) {π : X → M}
    (hπ : IsCoveringMap π) {Ψ : C(slab, X)} (hΨ : ∀ v, π (Ψ v) = e (endExp (slabCover v)))
    (hinj : Function.Injective Ψ) : IsOpenEmbedding Ψ := by
  refine .of_continuous_injective_isOpenMap Ψ.continuous hinj fun B hB => ?_
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨f, hf, hfπ⟩ := hπ.isLocalHomeomorph (Ψ v)
  set B' := B ∩ Ψ ⁻¹' f.source
  have himage : IsOpen (e '' (endExp '' (slabCover '' B'))) :=
    isOpen_image_endExp he ho (hB.inter (f.open_source.preimage Ψ.continuous))
  refine ⟨Ψ '' B', image_mono inter_subset_left, ?_, v, ⟨hv, hf⟩, rfl⟩
  rw [show Ψ '' B' = f.source ∩ f ⁻¹' (e '' (endExp '' (slabCover '' B'))) from ?_]
  · exact f.continuousOn.isOpen_inter_preimage f.open_source himage
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.2, _, ⟨_, mem_image_of_mem _ hw, rfl⟩, by rw [← hfπ, hΨ]⟩
  · rintro ⟨hy, _, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hyw⟩
    exact ⟨w, hw, f.injOn hw.2 hy (by rw [← hfπ, hΨ, hyw, hfπ])⟩

/-- A connected set over the inner part of a torus end that meets the lifted slab lies in it. -/
theorem subset_range_lift (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) {π : X → M}
    (hπ : IsCoveringMap π) {Ψ : C(slab, X)} (hΨ : ∀ v, π (Ψ v) = e (endExp (slabCover v)))
    (hinj : Function.Injective Ψ) {D : Set X} (hD : IsPreconnected D)
    (hDe : D ⊆ π ⁻¹' below e 1) (hne : (D ∩ range Ψ).Nonempty) : D ⊆ range Ψ := by
  refine hD.subset_left_of_subset_union (v := π ⁻¹' below e 1 \ range Ψ)
    (isOpenEmbedding_lift he ho hπ hΨ hinj).isOpen_range ?_ disjoint_sdiff_right
    (fun y hy => (em (y ∈ range Ψ)).imp id fun h => ⟨hDe hy, h⟩) hne
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro y ⟨⟨t, ht, hty⟩, hy⟩
  obtain ⟨w, rfl⟩ := endExp_surjective t
  obtain ⟨v, rfl⟩ : ∃ v, slabCover v = w := ⟨_, slabCover_mk w ht⟩
  obtain ⟨f, hf, hfπ⟩ := hπ.isLocalHomeomorph y
  have hc : Continuous fun v : slab => e (endExp (slabCover v)) :=
    he.continuous.comp (endExp.continuous.comp slabCover.continuous)
  -- a ball of the slab over which the sheet at `y` is defined
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((isOpen_slab.isOpenMap_subtype_val _
    (f.open_target.preimage hc))) v.1 ⟨v, by rw [mem_preimage, hty, hfπ]; exact f.map_source hf,
      rfl⟩
  have hBs : ball v.1 r ⊆ slab := fun u hu => by
    obtain ⟨u', -, rfl⟩ := hball hu
    exact u'.2
  have hBt : ∀ u : slab, (u : SeifertEuclidean.Space) ∈ ball v.1 r →
      e (endExp (slabCover u)) ∈ f.target := fun u hu => by
    obtain ⟨u', hu', h⟩ := hball hu
    rwa [← Subtype.ext h]
  set B : Set slab := Subtype.val ⁻¹' ball v.1 r
  have hB : IsPreconnected B :=
    ((convex_ball v.1 r).isPreconnected).preimage_of_isOpenMap Subtype.val_injective
      isOpen_slab.isOpenMap_subtype_val (by simpa using hBs)
  refine ⟨f.source ∩ f ⁻¹' (e '' (endExp '' (slabCover '' B))), ?_, ?_, hf,
    _, ⟨_, ⟨v, mem_ball_self hr, rfl⟩, rfl⟩, by rw [hty, hfπ]⟩
  · rintro z ⟨hz, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hzu⟩
    refine ⟨?_, fun ⟨u₁, hu₁⟩ => hy ?_⟩
    · show π z ∈ below e 1
      rw [hfπ, ← hzu]
      exact ⟨_, u.2.2, rfl⟩
    -- two lifts of the ball agree at one point, so everywhere
    obtain ⟨n, hn⟩ := exists_eq_endShift (w := slabCover u) (w' := slabCover u₁)
      (he.injective (by rw [← hΨ, hu₁, hfπ, hzu]))
    have hsn : ∀ a : slab, ((endShift n (slabCover a)).2 : ℝ) < 1 := fun a => a.2.2
    let g : C(slab, slab) := ⟨fun a =>
      ⟨!₂[(endShift n (slabCover a)).1.1, (endShift n (slabCover a)).1.2,
        ((endShift n (slabCover a)).2 : ℝ)], by simpa [endShift, slabCover] using a.2.1,
        by simpa using hsn a⟩,
      (Continuous.subtype_mk (by have := continuous_endShift n; fun_prop) _)⟩
    have hg : ∀ a, slabCover (g a) = endShift n (slabCover a) := fun a => slabCover_mk _ (hsn a)
    have heq : EqOn (Ψ ∘ g) (fun a => f.symm (e (endExp (slabCover a)))) B := by
      refine hπ.isSeparatedMap.eqOn_of_comp_eqOn hπ.isLocalHomeomorph.isLocallyInjective hB
        (Ψ.continuous.comp g.continuous).continuousOn
        (f.continuousOn_symm.comp hc.continuousOn fun a ha => hBt a ha) (fun a ha => ?_) hu ?_
      · simp only [Function.comp_apply]
        rw [hΨ, hg, endExp_endShift, hfπ, f.right_inv (hBt a ha)]
      · simp only [Function.comp_apply]
        rw [show g u = u₁ from slabCover_injective ((hg u).trans hn.symm), hu₁, hzu, f.left_inv hz]
    exact ⟨g v, by
      rw [← Function.comp_apply (f := Ψ), heq (mem_ball_self hr)]
      simp [hty, hfπ, f.left_inv hf]⟩
  · exact f.continuousOn.isOpen_inter_preimage f.open_source
      (isOpen_image_endExp he ho (isOpen_ball.preimage continuous_subtype_val))

/-- A torus end that stays injective on fundamental groups in the base of a simply connected
covering lifts injectively, over the slab, to the pullback of that covering. -/
theorem exists_lift {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E]
    [SimplyConnectedSpace E] {q : E → Y} (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (r : C(M, Y)) {e : C(Torus × Ioc (0 : ℝ) 1, M)} (he : Function.Injective e)
    (hinj : ∀ p, Function.Injective (FundamentalGroup.map (r.comp e) p)) :
    ∃ Ψ : C(slab, {y : M × E // r y.1 = q y.2}),
      (∀ v, (Ψ v).1.1 = e (endExp (slabCover v))) ∧ Function.Injective Ψ := by
  let w₀ : EndCover := ((0, 0), ⟨1, by norm_num⟩)
  obtain ⟨p₀, hp₀⟩ := hqs (r (e (endExp w₀)))
  obtain ⟨L, ⟨-, hL'⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ((r.comp e).comp endExp) w₀ p₀ hp₀
  have hL : ∀ w, q (L w) = r (e (endExp w)) := fun w => congrFun hL' w
  refine ⟨⟨fun v => ⟨(e (endExp (slabCover v)), L (slabCover v)), (hL _).symm⟩, by fun_prop⟩,
    fun v => rfl, fun v₁ v₂ h => slabCover_injective ?_⟩
  have hLw : L (slabCover v₁) = L (slabCover v₂) :=
    congrArg (fun y : {y : M × E // r y.1 = q y.2} => y.1.2) h
  have hww : endExp (slabCover v₂) = endExp (slabCover v₁) :=
    (he (congrArg (fun y : {y : M × E // r y.1 = q y.2} => y.1.1) h)).symm
  let γ : Path (slabCover v₁) (slabCover v₂) := PathConnectedSpace.somePath _ _
  let c : Path (endExp (slabCover v₁)) (endExp (slabCover v₁)) :=
    (γ.map endExp.continuous).cast rfl hww.symm
  let d : Path (L (slabCover v₁)) (L (slabCover v₁)) := (γ.map L.continuous).cast rfl hLw
  have hnull : (c.map (r.comp e).continuous).Homotopic (Path.refl _) := by
    have key : ∀ {y : Y} (h : q (L (slabCover v₁)) = y),
        ((d.map hq.continuous).cast h.symm h.symm).Homotopic (Path.refl y) := by
      rintro _ rfl
      have h3 := (SimplyConnectedSpace.paths_homotopic d (Path.refl _)).map ⟨q, hq.continuous⟩
      rwa [show (Path.refl (L (slabCover v₁))).map hq.continuous =
        Path.refl (q (L (slabCover v₁))) from Path.ext rfl] at h3
    rw [show c.map (r.comp e).continuous = (d.map hq.continuous).cast (hL _).symm (hL _).symm from
      Path.ext (funext fun t => (hL _).symm)]
    exact key (hL _)
  have h4 : c.Homotopic (Path.refl _) := Path.Homotopic.Quotient.exact
    (hinj _ (show FundamentalGroup.map (r.comp e) (endExp (slabCover v₁))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) =
      FundamentalGroup.map (r.comp e) (endExp (slabCover v₁)) 1 by
        rw [map_one]; exact Path.Homotopic.Quotient.eq.2 hnull))
  -- the coordinates of a null-homotopic loop lift to loops
  have hturn : ∀ (k : C(Torus × Ioc (0 : ℝ) 1, Circle)) (ℓ : C(unitInterval, ℝ)),
      (∀ t, Circle.exp (ℓ t) = k (c t)) → ℓ 0 = ℓ 1 := fun k ℓ hℓ => by
    have h0 : k (endExp (slabCover v₁)) = Circle.exp (ℓ 0) := by rw [hℓ, c.source]
    have h1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := (c.map k.continuous).toContinuousMap)
      (γ₁ := ((Path.refl (endExp (slabCover v₁))).map k.continuous).toContinuousMap) (h4.map k)
      (ℓ 0) (by simp [h0]) (by simp [h0])
    rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff'
        (γ := (c.map k.continuous).toContinuousMap) (Γ := ℓ) _).2 ⟨funext fun t => hℓ t, rfl⟩,
      ← (Circle.isCoveringMap_exp.eq_liftPath_iff'
        (γ := ((Path.refl (endExp (slabCover v₁))).map k.continuous).toContinuousMap)
        (e := ℓ 0) (Γ := .const _ (ℓ 0)) _).2
        ⟨funext fun t => h0.symm, rfl⟩] at h1
    exact h1.symm
  have e1 := hturn ⟨fun t => t.1.1, by fun_prop⟩ ⟨fun t => (γ t).1.1, by fun_prop⟩ fun t => rfl
  have e2 := hturn ⟨fun t => t.1.2, by fun_prop⟩ ⟨fun t => (γ t).1.2, by fun_prop⟩ fun t => rfl
  simp only [ContinuousMap.coe_mk, γ.source, γ.target] at e1 e2
  exact Prod.ext (Prod.ext e1 e2) (congrArg Prod.snd hww).symm

section Lifted

variable {π : X → M} {Ψ : C(slab, X)} {F' : Set (Set X)}
  (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) (hπ : IsCoveringMap π)
  (hΨ : ∀ v, π (Ψ v) = e (endExp (slabCover v))) (hinj : Function.Injective Ψ)
  (hpre : ∀ D ∈ F', IsPreconnected D) (hproj : ∀ D ∈ F', ∃ C ∈ F, D ⊆ π ⁻¹' C)

include he hΨ hproj hpre ho hπ hinj in
/-- A fibre upstairs that comes deep into the slab stays in it. -/
theorem exists_of_mem_fibre {s b : ℝ} (hs : s ≤ 1)
    (hC : ∀ C ∈ F, (C ∩ upTo e b).Nonempty → C ⊆ below e s) {D : Set X} (hD : D ∈ F') {a : slab}
    (ha : Ψ a ∈ D) (hab : a.1 2 ≤ b) {y : X} (hy : y ∈ D) :
    ∃ v : slab, Ψ v = y ∧ v.1 2 < s := by
  obtain ⟨C, hCF, hsub⟩ := hproj D hD
  have hCs := hC C hCF ⟨_, hsub ha, _, show ((endExp (slabCover a)).2 : ℝ) ≤ b from hab,
    (hΨ a).symm⟩
  obtain ⟨v, rfl⟩ := subset_range_lift he ho hπ hΨ hinj (hpre D hD)
    (hsub.trans (preimage_mono (hCs.trans (image_mono fun u hu =>
      lt_of_lt_of_le (show (u.2 : ℝ) < s from hu) hs)))) ⟨_, ha, mem_range_self a⟩ hy
  obtain ⟨u, hu, hu'⟩ := hCs (hsub hy)
  rw [hΨ] at hu'
  obtain rfl := he.injective hu'
  exact ⟨v, rfl, hu⟩

include he hΨ ho hπ hinj in
/-- A deep closed part of the slab stays closed upstairs. -/
theorem isClosed_image_le [LocallyConnectedSpace X] {s : ℝ} (hs : s < 1) :
    IsClosed (Ψ '' {a | a.1 2 ≤ s}) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  have hyu : π y ∈ upTo e s := closure_minimal (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, ha, (hΨ a).symm⟩) ((isClosed_upTo he _).preimage hπ.continuous) hy
  obtain ⟨u, hu, hu'⟩ := hyu
  -- a connected neighbourhood of `y` meets the slab, so lies in it
  obtain ⟨N, hN, hNo, hyN, hNc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance y
      (π ⁻¹' below e 1) ((ho.preimage hπ.continuous).mem_nhds ⟨u, lt_of_le_of_lt hu hs, hu'⟩)
  obtain ⟨z, hzN, a, -, rfl⟩ := mem_closure_iff.1 hy N hNo hyN
  obtain ⟨b, rfl⟩ := subset_range_lift he ho hπ hΨ hinj hNc.isPreconnected hN
    ⟨_, hzN, mem_range_self a⟩ hyN
  rw [hΨ] at hu'
  obtain rfl := he.injective hu'
  exact ⟨b, hu, rfl⟩

/-- A compact convex part of space at positive heights up to a level. -/
def box (R b c : ℝ) : Set SeifertEuclidean.Space := closedBall 0 R ∩ {a | b ≤ a 2 ∧ a 2 ≤ c}

theorem isCompact_box (R b c : ℝ) : IsCompact (box R b c) :=
  (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
      (isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const))

theorem convex_box (R b c : ℝ) : Convex ℝ (box R b c) :=
  (convex_closedBall _ _).inter
    ((convex_halfSpace_ge (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.isLinear _).inter
      (convex_halfSpace_le (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.isLinear _))

include he hΨ hproj hpre ho hπ hinj in
/-- The fibres through a compact deep part of the slab lie in a compact part of it. -/
theorem exists_box [LocallyConnectedSpace X] (hF' : IsSeifertFibration F') {s b : ℝ} (hs : s < 1)
    (hC : ∀ C ∈ F, (C ∩ upTo e b).Nonempty → C ⊆ below e s) {Q : Set SeifertEuclidean.Space}
    (hQ : IsCompact Q) (hQs : Q ⊆ slab) (hQb : ∀ a ∈ Q, a 2 ≤ b) :
    ∃ R b₀ : ℝ, 0 < b₀ ∧ ∀ D ∈ F', ∀ a : slab, a.1 ∈ Q → Ψ a ∈ D → ∀ v : slab, Ψ v ∈ D →
      v.1 ∈ box R b₀ s := by
  obtain ⟨K, hK, hKD⟩ := hF'.exists_isCompact_saturation
    ((IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hQ (by simpa using hQs)).image
      Ψ.continuous)
  set J : Set SeifertEuclidean.Space :=
    Subtype.val '' (Ψ ⁻¹' (K ∩ Ψ '' {a | a.1 2 ≤ s})) with hJ
  have hJc : IsCompact J :=
    ((isOpenEmbedding_lift he ho hπ hΨ hinj).isInducing.isCompact_preimage'
      (hK.inter_right (isClosed_image_le he ho hπ hΨ hinj hs))
      (inter_subset_right.trans (image_subset_range _ _))).image continuous_subtype_val
  obtain ⟨b₀, hb₀, hb₀le⟩ : ∃ b₀, 0 < b₀ ∧ ∀ a ∈ J, b₀ ≤ a 2 := by
    rcases J.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun a ha => absurd ha (h0 ▸ notMem_empty a)⟩
    obtain ⟨a, ⟨a', -, rfl⟩, hmin⟩ := hJc.exists_isMinOn hne
      (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn
    exact ⟨a'.1 2, a'.2.1, fun c hc => hmin hc⟩
  obtain ⟨R, hR⟩ := hJc.isBounded.subset_closedBall (0 : SeifertEuclidean.Space)
  refine ⟨R, b₀, hb₀, fun D hD a haQ haD v hvD => ?_⟩
  obtain ⟨v', hv', hvs⟩ := exists_of_mem_fibre he ho hπ hΨ hinj hpre hproj hs.le hC hD haD
    (hQb _ haQ) hvD
  obtain rfl := hinj hv'
  have hmem : v'.1 ∈ J := ⟨v', ⟨hKD D hD ⟨_, haD, a, haQ, rfl⟩ hvD, v', hvs.le, rfl⟩, rfl⟩
  exact ⟨hR hmem, hb₀le _ hmem, hvs.le⟩

include he hΨ hproj hpre ho hπ hinj in
/-- A fibre at a given height stays far away inside the slab if it passes far enough out. -/
theorem exists_far [LocallyConnectedSpace X] (hF : IsSeifertFibration F)
    (hF' : IsSeifertFibration F') {s b h : ℝ} (hh : h ∈ Ioc (0 : ℝ) b) (hb : b < 1) (hs : s < 1)
    (hC : ∀ C ∈ F, (C ∩ upTo e b).Nonempty → C ⊆ below e s)
    (hC' : ∀ C ∈ F, (C ∩ upTo e h).Nonempty → C ⊆ below e b) (R : ℝ) :
    ∃ t : ℝ, ∀ a : slab, a.1 = !₂[t, 0, h] → ∀ D ∈ F', Ψ a ∈ D → ∀ v : slab, Ψ v ∈ D →
      R ≤ ‖v.1‖ := by
  have hhI : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1, hh.2.trans hb.le⟩
  obtain ⟨b₁, hb₁, hbC⟩ := exists_bound he hF ⟨h, hhI⟩
  obtain ⟨R', b₂, -, hbox⟩ := exists_box he ho hπ hΨ hinj hpre hproj hF' hs hC
    (isCompact_box R b₁ b) (fun a ha => ⟨hb₁.trans_le ha.2.1, ha.2.2.trans_lt hb⟩)
    fun a ha => ha.2.2
  refine ⟨|R'| + 1, fun a ha D hD haD v hvD => le_of_not_gt fun hlt => ?_⟩
  have hah : a.1 2 = h := by simp [ha]
  obtain ⟨C, hCF, hsub⟩ := hproj D hD
  obtain ⟨v', hv', hvb⟩ := exists_of_mem_fibre he ho hπ hΨ hinj hpre hproj hb.le hC' hD haD
    hah.le hvD
  obtain rfl := hinj hv'
  have hez : e (endExp (slabCover a)) = e ((endExp (slabCover a)).1, ⟨h, hhI⟩) :=
    congrArg e (Prod.ext rfl (Subtype.ext hah))
  have hb₁v : b₁ ≤ v'.1 2 := hbC C hCF (endExp (slabCover a)).1
    (hez ▸ hΨ a ▸ hsub haD) (endExp (slabCover v')) (hΨ v' ▸ hsub hvD)
  have hnorm : ‖a.1‖ ≤ R' := mem_closedBall_zero_iff.1
    (hbox D hD v' ⟨mem_closedBall_zero_iff.2 hlt.le, hb₁v, hvb.le⟩ hvD a haD).1
  have h0 : |a.1 0| ≤ ‖a.1‖ := by simpa using PiLp.norm_apply_le a.1 0
  rw [show a.1 0 = |R'| + 1 by simp [ha], abs_of_nonneg (by positivity)] at h0
  linarith [le_abs_self R']

include he hΨ hproj hpre ho hπ hinj in
/-- A lifted torus end leaves no room for a fibration upstairs. -/
theorem false_of_lift [T2Space M] [T2Space X] [LocallyConnectedSpace X]
    (hM : manifoldInterior 3 M = univ) (hX : manifoldInterior 3 X = univ)
    (hF : IsSeifertFibration F) (hF' : IsSeifertFibration F') : False := by
  have hlevel : ∀ a : Ioc (0 : ℝ) 1, ∃ b : Ioc (0 : ℝ) 1, (b : ℝ) < a ∧
      ∀ C ∈ F, (C ∩ upTo e b).Nonempty → C ⊆ below e a := fun a => by
    obtain ⟨b, hb, hba, hC⟩ := exists_level he ho hF a.2
    exact ⟨⟨b, hb, hba.le.trans a.2.2⟩, hba, hC⟩
  choose down hdown hdownC using hlevel
  let lev : ℕ → Ioc (0 : ℝ) 1 := fun i => down^[i] ⟨1, by norm_num⟩
  have hlev : ∀ i, lev (i + 1) = down (lev i) := fun i => Function.iterate_succ_apply' down i _
  have hlt : ∀ i, (lev (i + 1) : ℝ) < lev i := fun i => hlev i ▸ hdown _
  have hlt1 : ∀ i, (lev (i + 1) : ℝ) < 1 := fun i => (hlt i).trans_le (lev i).2.2
  have hlevC : ∀ i, ∀ C ∈ F, (C ∩ upTo e (lev (i + 1))).Nonempty → C ⊆ below e (lev i) :=
    fun i => hlev i ▸ hdownC (lev i)
  have hmono : ∀ i j, i ≤ j → (lev j : ℝ) ≤ lev i := fun i j h =>
    antitone_nat_of_succ_le (f := fun i => (lev i : ℝ)) (fun i => (hlt i).le) h
  -- the open set of the slab in which the fibres are whole
  let W : Set M := {y | ∀ C ∈ F, y ∈ C → C ⊆ below e 1}
  set S₀ : Set SeifertEuclidean.Space := Subtype.val '' (Ψ ⁻¹' (π ⁻¹' W))
  have hS₀ : IsOpen S₀ := isOpen_slab.isOpenMap_subtype_val _
    (((isOpen_fibres_subset hM hF ho).preimage hπ.continuous).preimage Ψ.continuous)
  let v₀ : SeifertEuclidean.Space := !₂[0, 0, (lev 6 : ℝ)]
  set L₁ : Set SeifertEuclidean.Space := {a | 0 < a 2 ∧ a 2 ≤ (lev 1 : ℝ)}
  have hlow : L₁ ⊆ S₀ := fun a ha => by
    have hin : a ∈ slab := ⟨ha.1, ha.2.trans_lt (hlt1 0)⟩
    refine ⟨⟨a, hin⟩, fun C hC haC => ?_, rfl⟩
    rw [hΨ] at haC
    exact (hlevC 0 C hC ⟨_, haC, _, ha.2, rfl⟩).trans
      (image_mono fun u hu => lt_of_lt_of_le (show (u.2 : ℝ) < lev 0 from hu) (lev 0).2.2)
  have hv₀L : v₀ ∈ L₁ :=
    ⟨by simpa [v₀] using (lev 6).2.1, by simpa [v₀] using hmono 1 6 (by norm_num)⟩
  set S := connectedComponentIn S₀ v₀
  have hlowS : L₁ ⊆ S :=
    ((convex_halfSpace_gt (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.isLinear (0 : ℝ)).inter
      (convex_halfSpace_le (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.isLinear
        _)).isPreconnected.subset_connectedComponentIn hv₀L hlow
  have hS : IsOpen S := hS₀.connectedComponentIn
  have hSsub : S ⊆ slab := (connectedComponentIn_subset _ _).trans (by
    rintro _ ⟨a, -, rfl⟩
    exact a.2)
  set ι : S → X := Ψ ∘ inclusion hSsub
  have hopen := isOpenEmbedding_lift he ho hπ hΨ hinj
  have hι : IsOpenEmbedding ι :=
    hopen.comp (IsOpenEmbedding.inclusion hSsub (hS.preimage continuous_subtype_val))
  have hsat : ∀ D ∈ F', (D ∩ range ι).Nonempty → D ⊆ range ι := by
    rintro D hD ⟨_, haD, a, rfl⟩
    obtain ⟨C, hC, hsub⟩ := hproj D hD
    obtain ⟨a₀, ha₀, ha₀a⟩ := connectedComponentIn_subset _ _ a.2
    obtain rfl : inclusion hSsub a = a₀ := Subtype.ext ha₀a.symm
    have hCW : C ⊆ W := fun y hy C' hC' hy' => by
      rw [(hF.1.2 y).unique ⟨hC', hy'⟩ ⟨hC, hy⟩]
      exact ha₀ C hC (hsub haD)
    have hrange : D ⊆ range Ψ := subset_range_lift he ho hπ hΨ hinj (hpre D hD)
      (hsub.trans (preimage_mono fun y hy => hCW hy C hC hy hy)) ⟨_, haD, mem_range_self _⟩
    have hpre' : IsPreconnected (Subtype.val '' (Ψ ⁻¹' D)) :=
      (hopen.isInducing.isPreconnected_image.1 (by
        rw [image_preimage_eq_inter_range, inter_eq_left.2 hrange]
        exact hpre D hD)).image _ continuous_subtype_val.continuousOn
    intro y hy
    obtain ⟨c, rfl⟩ := hrange hy
    have hcS : c.1 ∈ S := by
      rw [show S = connectedComponentIn S₀ a.1 from connectedComponentIn_eq a.2]
      exact hpre'.subset_connectedComponentIn ⟨inclusion hSsub a, haD, rfl⟩
        (image_mono fun c' hc' => hCW (hsub hc')) ⟨c, hy, rfl⟩
    exact ⟨⟨c.1, hcS⟩, rfl⟩
  have hF₁ := SeifertEuclidean.isSeifertFibration_preimage hX hF' hι hsat
  -- fibres arbitrarily far away
  have hfar : ∀ R : ℝ, ∃ D ∈ {D : Set S | D.Nonempty ∧ ∃ C ∈ F', ι ⁻¹' C = D},
      ∀ a ∈ D, R ≤ ‖(a : SeifertEuclidean.Space)‖ := fun R => by
    obtain ⟨t, ht⟩ := exists_far he ho hπ hΨ hinj hpre hproj hF hF'
      ⟨(lev 6).2.1, (hlt 5).le⟩ (hlt1 4) (hlt1 3) (hlevC 4) (hlevC 5) R
    have hfS : (!₂[t, 0, (lev 6 : ℝ)] : SeifertEuclidean.Space) ∈ S :=
      hlowS ⟨by simpa using (lev 6).2.1, by simpa using hmono 1 6 (by norm_num)⟩
    obtain ⟨D, ⟨hD, hfD⟩, -⟩ := hF'.1.2 (ι ⟨_, hfS⟩)
    exact ⟨ι ⁻¹' D, ⟨⟨_, hfD⟩, D, hD, rfl⟩, fun a ha =>
      ht (inclusion hSsub ⟨_, hfS⟩) rfl D hD hfD (inclusion hSsub a) ha⟩
  -- the convex sets
  have hstep : ∀ Q i, IsCompact Q → Q ⊆ slab → (∀ a ∈ Q, a 2 ≤ (lev (i + 2) : ℝ)) → Q.Nonempty →
      ∃ Q', IsCompact Q' ∧ Convex ℝ Q' ∧ Q'.Nonempty ∧ Q' ⊆ slab ∧
        (∀ a ∈ Q', a 2 ≤ (lev (i + 1) : ℝ)) ∧ ∀ D ∈ F',
          ∀ a : slab, a.1 ∈ Q → Ψ a ∈ D → ∀ v : slab, Ψ v ∈ D → v.1 ∈ Q' := by
    intro Q i hQ hQs hQle ⟨a, ha⟩
    obtain ⟨R, b₀, hb₀, hbox⟩ := exists_box he ho hπ hΨ hinj hpre hproj hF' (hlt1 i)
      (hlevC (i + 1)) hQ hQs hQle
    obtain ⟨D, ⟨hD, haD⟩, -⟩ := hF'.1.2 (Ψ ⟨a, hQs ha⟩)
    exact ⟨box R b₀ (lev (i + 1)), isCompact_box _ _ _, convex_box _ _ _,
      ⟨a, hbox D hD ⟨a, hQs ha⟩ ha haD ⟨a, hQs ha⟩ haD⟩,
      fun c hc => ⟨hb₀.trans_le hc.2.1, hc.2.2.trans_lt (hlt1 i)⟩, fun c hc => hc.2.2, hbox⟩
  have hv₀ : ({v₀} : Set SeifertEuclidean.Space) ⊆ slab :=
    singleton_subset_iff.2 (hSsub (hlowS hv₀L))
  have hv₀l : ∀ a ∈ ({v₀} : Set SeifertEuclidean.Space), a 2 ≤ (lev 5 : ℝ) := by
    simpa [v₀] using (hlt 5).le
  obtain ⟨Q₁, hQ₁c, hQ₁v, hQ₁n, hQ₁s, hQ₁l, h₀₁⟩ :=
    hstep {v₀} 3 isCompact_singleton hv₀ hv₀l (singleton_nonempty _)
  obtain ⟨Q₂, hQ₂c, hQ₂v, hQ₂n, hQ₂s, hQ₂l, h₁₂⟩ := hstep Q₁ 2 hQ₁c hQ₁s hQ₁l hQ₁n
  obtain ⟨Q₃, hQ₃c, hQ₃v, hQ₃n, hQ₃s, hQ₃l, h₂₃⟩ := hstep Q₂ 1 hQ₂c hQ₂s hQ₂l hQ₂n
  have hQS : ∀ Q : Set SeifertEuclidean.Space, Q ⊆ slab → ∀ j, 1 ≤ j →
      (∀ a ∈ Q, a 2 ≤ (lev j : ℝ)) → Q ⊆ S := fun Q hQ j hj hQl a ha =>
    hlowS ⟨(hQ ha).1, (hQl a ha).trans (hmono 1 j hj)⟩
  refine SeifertEuclidean.false_of_saturated_convex hS hF₁
    (fun p k ψ hk hpk hψ hfib => SeifertEuclidean.multiplicity_eq_one hS
      isPreconnected_connectedComponentIn hF₁ hfar hk hpk hψ hfib)
    ![{v₀}, Q₁, Q₂, Q₃] (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · fin_cases i <;> simp [hQ₁c, hQ₂c, hQ₃c]
  · fin_cases i <;> simp [convex_singleton, hQ₁v, hQ₂v, hQ₃v]
  · fin_cases i <;> simp [hQ₁n, hQ₂n, hQ₃n]
  · fin_cases i
    exacts [hQS _ hv₀ 5 (by norm_num) hv₀l, hQS _ hQ₁s 4 (by norm_num) hQ₁l,
      hQS _ hQ₂s 3 (by norm_num) hQ₂l, hQS _ hQ₃s 2 (by norm_num) hQ₃l]
  · rintro _ ⟨-, D, hD, rfl⟩ a ha haQ c hc
    fin_cases i
    exacts [h₀₁ D hD (inclusion hSsub a) haQ ha (inclusion hSsub c) hc,
      h₁₂ D hD (inclusion hSsub a) haQ ha (inclusion hSsub c) hc,
      h₂₃ D hD (inclusion hSsub a) haQ ha (inclusion hSsub c) hc]

end Lifted

end TorusEnd

open TorusEnd in
/-- A manifold without boundary that maps to an orientable hyperbolic manifold of finite volume,
onto on fundamental groups and injectively on the group of one of its torus ends, is not Seifert
fibred. -/
theorem not_isSeifertFibred_of_torusEnd [ConnectedSpace M] (hM : manifoldInterior 3 M = univ)
    {Y : Type*} [TopologicalSpace Y] {v : ℝ} (hY : HasHyperbolicVolume Y v)
    (hYo : IsOrientableManifold 3 Y) (r : C(M, Y)) (x : M)
    (hr : Function.Surjective (FundamentalGroup.map r x)) (e : C(Torus × Ioc (0 : ℝ) 1, M))
    (he : IsClosedEmbedding e) (ho : IsOpen (e '' {t | (t.2 : ℝ) < 1}))
    (hinj : ∀ p, Function.Injective (FundamentalGroup.map (r.comp e) p)) :
    ¬IsSeifertFibred M := by
  rintro ⟨hMo, F, hF⟩
  have := hMo.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := hMo.1.t2Space
  obtain ⟨-, Γ, hΓ, s, hs, hsv⟩ := hY
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  set q := φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have hq : IsQuotientCoveringMap q Γ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  -- the fibration lifts to the pulled back covering
  let := pullbackMulAction hq r
  have hπ := isQuotientCoveringMap_pullback_fst hq r
  set π := fun y : {y : M × UpperHalfSpace3 // r y.1 = q y.2} => y.1.1
  have := UpperHalfSpace3.pathConnectedSpace
  have := UpperHalfSpace3.simplyConnectedSpace
  have := pathConnectedSpace_pullback hq r x hr
  have hroots := hΓ.fibreRoots_subset_one hYo hs (hsv ▸ ENNReal.ofReal_ne_top) hπ hF
  have hP : manifoldInterior 3 {y : M × UpperHalfSpace3 // r y.1 = q y.2} = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨f, hf, hfπ⟩ := hπ.isCoveringMap.isLocalHomeomorph y
      obtain ⟨c, hc⟩ : π y ∈ manifoldInterior 3 M := hM ▸ mem_univ _
      exact ⟨f.trans c, hf, show f y ∈ c.source from congrFun hfπ y ▸ hc⟩
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isCoveringMap.isLocalHomeomorph
  obtain ⟨Ψ, hΨ, hΨinj⟩ := exists_lift hq.isCoveringMap hq.surjective r he.injective hinj
  refine false_of_lift (F' := SeifertCovering.liftedFibres π F) he ho hπ.isCoveringMap hΨ hΨinj
    ?_ ?_ hM hP hF (SeifertCovering.isSeifertFibration_lift hπ hroots hF)
  · rintro _ ⟨C, -, y, hy, rfl⟩
    exact (isPathConnected_pathComponentIn (F := π ⁻¹' C) hy).isConnected.isPreconnected
  · rintro _ ⟨C, hC, y, -, rfl⟩
    exact ⟨C, hC, pathComponentIn_subset (F := π ⁻¹' C)⟩

end Canon

end
