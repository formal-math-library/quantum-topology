/-
Limits of transition maps between two approximations.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Containment
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Limits of transition maps

Let curves `D a` approximate `C` by `h a` and `C'` by `h' a`.  The transition maps carry a point
`x` off the special points of `C` to the point `y` off those of `C'` with `h' a y = h a x`.  Along
a subsequence they converge near each such point; the limit is continuous, holomorphic, and
inverse to the limit of the transition maps the other way.

## Main definitions

* `StableMappingClass.Moduli.IsTransition`: transition maps.
* `StableMappingClass.Moduli.TendsToLocally`: convergence of maps near the points of a set.

## Main results

* `StableMappingClass.Moduli.IsTransition.exists_subseq_tendstoLocally`
* `StableMappingClass.Moduli.IsTransition.eq_of_tendstoLocally`
* `StableMappingClass.Moduli.IsTransition.mdifferentiableAt`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Convergence

variable {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : Filter α}
  {f : α → X → Y} {F : X → Y} {U : Set X}

/-- The maps `f a` tend to `F` **near the points** of `U`: round each point of `U` they eventually
go into any neighbourhood of its image. -/
def TendsToLocally (f : α → X → Y) (l : Filter α) (F : X → Y) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ V ∈ 𝓝 (F x), ∃ N ∈ 𝓝 x, ∀ᶠ a in l, MapsTo (f a) N V

/-- Convergence near points is convergence at them. -/
theorem TendsToLocally.tendsto (h : TendsToLocally f l F U) {x : X} (hx : x ∈ U) :
    Tendsto (fun a => f a x) l (𝓝 (F x)) := by
  refine tendsto_def.2 fun V hV => ?_
  obtain ⟨N, hN, hev⟩ := h x hx V hV
  exact hev.mono fun a ha => ha (mem_of_mem_nhds hN)

/-- A limit near the points of an open set is continuous there. -/
theorem TendsToLocally.continuousAt [NeBot l] [RegularSpace Y] (h : TendsToLocally f l F U)
    (hU : IsOpen U) {x : X} (hx : x ∈ U) : ContinuousAt F x := by
  refine tendsto_def.2 fun V hV => ?_
  obtain ⟨W, hW, hWc, hWV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨N, hN, hev⟩ := h x hx W hW
  filter_upwards [hN, hU.mem_nhds hx] with v hv hvU
  exact hWV (hWc.mem_of_tendsto (h.tendsto hvU) (hev.mono fun a ha => ha hv))

end Convergence

variable {g n : ℕ} {α : Type*} {C C' : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
  {z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ} {l : Filter α}
  {D : α → StableNodalCurve g n} {h : ∀ a, C.carrier → (D a).carrier}
  {h' : ∀ a, C'.carrier → (D a).carrier}

/-- The maps `f a` are **transition maps** from `h a` to `h' a`: on each compact set off the
special points they eventually go into a fixed core of `z'` and satisfy `h' a ∘ f a = h a`. -/
def IsTransition (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ)
    (l : Filter α) (h : ∀ a, C.carrier → (D a).carrier)
    (h' : ∀ a, C'.carrier → (D a).carrier) (f : α → C.carrier → C'.carrier) : Prop :=
  ∀ K : Set C.carrier, IsCompact K → Disjoint K (range (specialPoint C)) →
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ a in l, MapsTo (f a) K (core z' δ) ∧ EqOn (h' a ∘ f a) (h a) K

/-- A point off the special points has a compact neighbourhood off them. -/
theorem exists_isCompact_nhds_off (C : StableNodalCurve g n) {x : C.carrier}
    (hx : x ∉ range (specialPoint C)) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ Disjoint K (range (specialPoint C)) := by
  have := C.compactSpace
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset
    ((finite_range (specialPoint C)).isClosed.isOpen_compl.mem_nhds hx)
  exact ⟨K, hK, hKc.isCompact, disjoint_left.2 fun y hy => hKU hy⟩

/-- Approximations along a finer filter are approximations. -/
theorem IsApproximation.comp {β : Type*} {l' : Filter β} {φ : β → α}
    (H : IsApproximation C z l D h) (hφ : Tendsto φ l' l) :
    IsApproximation C z l' (fun b => D (φ b)) fun b => h (φ b) := by
  obtain ⟨hz, r, ε, hr, hε, hD⟩ := H
  exact ⟨hz, r ∘ φ, ε ∘ φ, hr.comp hφ, hε.comp hφ, hφ.eventually hD⟩

/-- **Transition maps exist.** -/
theorem exists_isTransition (H : IsApproximation C z l D h) (H' : IsApproximation C' z' l D h') :
    ∃ f : α → C.carrier → C'.carrier, IsTransition z' l h h' f := by
  have := nonempty_carrier C'
  obtain ⟨r, ε, hr, -, hD⟩ := H'.exists_bounds
  refine ⟨fun a x => invFunOn (h' a) (core z' (r a)) (h a x), fun K hK hKs => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := H.exists_eventually_subset H' hK hKs
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hsub, hD,
    (tendsto_nhds_of_tendsto_nhdsWithin hr).eventually (gt_mem_nhds hδ.1)] with a ha hDa hra
  obtain ⟨U, -, -, -, hKU, -, hinj, -⟩ := hDa
  have key : ∀ x ∈ K, ∃ y ∈ core z' δ, h' a y = h a x ∧
      invFunOn (h' a) (core z' (r a)) (h a x) = y := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := ha (mem_image_of_mem _ hx)
    exact ⟨y, hy, hyx, hyx ▸ (hinj.mono hKU).leftInvOn_invFunOn (core_antitone hra.le hy)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, -, he⟩ := key x hx
    show invFunOn (h' a) (core z' (r a)) (h a x) ∈ core z' δ
    rwa [he]
  · obtain ⟨y, -, hyx, he⟩ := key x hx
    rw [comp_apply, he, hyx]

namespace IsTransition

variable {f : α → C.carrier → C'.carrier} {f' : α → C'.carrier → C.carrier}

/-- Transition maps along a finer filter. -/
theorem comp {β : Type*} {l' : Filter β} {φ : β → α} (hf : IsTransition z' l h h' f)
    (hφ : Tendsto φ l' l) :
    IsTransition z' l' (fun b => h (φ b)) (fun b => h' (φ b)) fun b => f (φ b) :=
  fun K hK hKs => (hf K hK hKs).imp fun _ hδ => ⟨hδ.1, hφ.eventually hδ.2⟩

/-- **Transition maps are equicontinuous** off the special points. -/
theorem exists_eventually_mapsTo (hf : IsTransition z' l h h' f) (H : IsApproximation C z l D h)
    (H' : IsApproximation C' z' l D h') {x₀ : C.carrier} (hx₀ : x₀ ∉ range (specialPoint C))
    {N' : C'.carrier → Set C'.carrier} (hN' : ∀ y, N' y ∈ 𝓝 y) :
    ∃ B ∈ 𝓝 x₀, ∀ᶠ a in l, ∃ y, MapsTo (f a) B (N' y) := by
  obtain ⟨B, hB, δ, hδ, hev⟩ := H.exists_nhds_eventually_subset H' hx₀ hN'
  obtain ⟨K, hK, hKc, hKs⟩ := exists_isCompact_nhds_off C hx₀
  obtain ⟨δ₁, hδ₁, hev₁⟩ := hf K hKc hKs
  refine ⟨B ∩ K, inter_mem hB hK, ?_⟩
  filter_upwards [hev, hev₁, H'.eventually_openCore (ρ := min δ δ₁ / 2)
    (half_pos (lt_min hδ.1 hδ₁.1)) (by linarith [min_le_left δ δ₁, hδ.1, hδ.2]) one_pos]
    with a ⟨y, hy⟩ ⟨hmaps, heq⟩ h0
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨w, ⟨hwN, hwc⟩, hwx⟩ := hy (mem_image_of_mem _ hx.1)
  have hlt : ∀ {δ'}, min δ δ₁ ≤ δ' → min δ δ₁ / 2 < δ' := fun h' =>
    (half_lt_self (lt_min hδ.1 hδ₁.1)).trans_le h'
  rwa [h0.2.1 (core_subset_openCore z' (hlt (min_le_right _ _)) (hmaps hx.2))
    (core_subset_openCore z' (hlt (min_le_left _ _)) hwc) ((heq hx.2).trans hwx.symm)]

/-- Transition maps the two ways are eventually inverse at each point. -/
theorem eventually_apply_apply (hf : IsTransition z' l h h' f) (hf' : IsTransition z l h' h f')
    (H : IsApproximation C z l D h) (H' : IsApproximation C' z' l D h') {x : C.carrier}
    (hx : x ∉ range (specialPoint C)) : ∀ᶠ a in l, f' a (f a x) = x := by
  have := C.compactSpace
  have := C'.compactSpace
  obtain ⟨δ, hδ, hev⟩ := hf {x} isCompact_singleton (disjoint_singleton_left.2 hx)
  obtain ⟨δ', hδ', hev'⟩ := hf' (core z' δ) (H'.coordinates.isClosed_core hδ.2.le).isCompact
    (H'.coordinates.disjoint_core_range hδ.1)
  obtain ⟨ρ, hρ, hxρ⟩ := H.coordinates.exists_subset_openCore isCompact_singleton
    (disjoint_singleton_left.2 hx)
  filter_upwards [hev, hev', H.eventually_openCore (ρ := min δ' ρ / 2)
    (half_pos (lt_min hδ'.1 hρ.1)) (by linarith [min_le_left δ' ρ, hδ'.1, hδ'.2]) one_pos]
    with a ⟨hm, he⟩ ⟨hm', he'⟩ h0
  have h1 : f a x ∈ core z' δ := hm rfl
  have h2 : f' a (f a x) ∈ openCore z (min δ' ρ / 2) := core_subset_openCore z
    ((half_lt_self (lt_min hδ'.1 hρ.1)).trans_le (min_le_left _ _)) (hm' h1)
  exact h0.2.1 h2 (openCore_antitone z ((half_le_self (lt_min hδ'.1 hρ.1).le).trans
    (min_le_right _ _)) (hxρ rfl)) ((he' h1).trans (he rfl))

/-- **A subsequence of transition maps converges** near each point off the special points. -/
theorem exists_subseq_tendstoLocally {D : ℕ → StableNodalCurve g n}
    {h : ∀ m, C.carrier → (D m).carrier} {h' : ∀ m, C'.carrier → (D m).carrier}
    {f : ℕ → C.carrier → C'.carrier} (hf : IsTransition z' atTop h h' f)
    (H : IsApproximation C z atTop D h) (H' : IsApproximation C' z' atTop D h') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : C.carrier → C'.carrier,
      TendsToLocally (fun m => f (φ m)) atTop F (range (specialPoint C))ᶜ ∧
      MapsTo F (range (specialPoint C))ᶜ (range (specialPoint C'))ᶜ := by
  have := C.compactSpace
  have := C'.compactSpace
  have := nonempty_carrier C'
  have : SecondCountableTopology C.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ C.carrier
  have : SecondCountableTopology C'.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ C'.carrier
  let : MetricSpace C'.carrier := TopologicalSpace.metrizableSpaceMetric C'.carrier
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense C.carrier
  have : Countable Q := hQc.to_subtype
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq fun m (q : Q) => f m q
  have hq : ∀ q : Q, Tendsto (fun m => f (φ m) q) atTop (𝓝 (L q)) := tendsto_pi_nhds.1 hL
  have key : ∀ x ∉ range (specialPoint C), ∀ ε > 0, ∃ B ∈ 𝓝 x,
      ∀ᶠ m in atTop, ∃ y, MapsTo (f (φ m)) B (ball y ε) := fun x hx ε hε =>
    ((hf.exists_eventually_mapsTo H H' hx fun y => ball_mem_nhds y hε)).imp fun B hB =>
      ⟨hB.1, hφ.tendsto_atTop.eventually hB.2⟩
  have hcau : ∀ x ∉ range (specialPoint C), CauchySeq fun m => f (φ m) x := by
    intro x hx
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨B, hB, hev⟩ := key x hx (ε / 6) (by linarith)
    obtain ⟨q, hqB, hqQ⟩ := hQd.inter_open_nonempty _ isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 hB⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hev.and ((hq ⟨q, hqQ⟩).eventually
      (ball_mem_nhds _ (show (0 : ℝ) < ε / 6 by linarith))))
    refine ⟨M, fun m hm k hk => ?_⟩
    have hbd : ∀ m ≥ M, dist (f (φ m) x) (L ⟨q, hqQ⟩) < ε / 2 := fun m hm => by
      obtain ⟨⟨y, hy⟩, hd⟩ := hM m hm
      have h1 : dist (f (φ m) x) y < ε / 6 := hy (mem_of_mem_nhds hB)
      have h2 : dist (f (φ m) q) y < ε / 6 := hy (interior_subset hqB)
      have h3 : dist (f (φ m) q) (L ⟨q, hqQ⟩) < ε / 6 := hd
      linarith [dist_triangle (f (φ m) x) y (f (φ m) q),
        dist_triangle (f (φ m) x) (f (φ m) q) (L ⟨q, hqQ⟩), dist_comm y (f (φ m) q)]
    linarith [dist_triangle_right (f (φ m) x) (f (φ k) x) (L ⟨q, hqQ⟩), hbd m hm, hbd k hk]
  refine ⟨φ, hφ, fun x => limUnder atTop fun m => f (φ m) x, fun x hx V hV => ?_, fun x hx => ?_⟩
  · have hlim := (hcau x hx).tendsto_limUnder
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨B, hB, hev⟩ := key x hx (ε / 4) (by linarith)
    refine ⟨B, hB, ?_⟩
    filter_upwards [hev, hlim.eventually (ball_mem_nhds _ (show (0 : ℝ) < ε / 2 by linarith))]
      with m ⟨y, hy⟩ hm v hv
    refine hεV (mem_ball.2 ?_)
    linarith [dist_triangle (f (φ m) v) y (f (φ m) x),
      dist_triangle (f (φ m) v) (f (φ m) x) (limUnder atTop fun m => f (φ m) x),
      mem_ball.1 (hy hv), mem_ball.1 (hy (mem_of_mem_nhds hB)), dist_comm y (f (φ m) x),
      mem_ball.1 hm]
  · obtain ⟨δ, hδ, hev⟩ := (hf.comp hφ.tendsto_atTop) {x} isCompact_singleton
      (disjoint_singleton_left.2 hx)
    exact disjoint_left.1 (H'.coordinates.disjoint_core_range hδ.1)
      ((H'.coordinates.isClosed_core hδ.2.le).mem_of_tendsto (hcau x hx).tendsto_limUnder
        (hev.mono fun m hm => hm.1 rfl))

variable {F : C.carrier → C'.carrier} {F' : C'.carrier → C.carrier}

/-- **The limits of the transition maps the two ways are inverse.** -/
theorem eq_of_tendstoLocally [NeBot l] (hf : IsTransition z' l h h' f)
    (hf' : IsTransition z l h' h f') (H : IsApproximation C z l D h)
    (H' : IsApproximation C' z' l D h') (hF : TendsToLocally f l F (range (specialPoint C))ᶜ)
    (hF' : TendsToLocally f' l F' (range (specialPoint C'))ᶜ)
    (hFm : MapsTo F (range (specialPoint C))ᶜ (range (specialPoint C'))ᶜ) {x : C.carrier}
    (hx : x ∈ (range (specialPoint C))ᶜ) : F' (F x) = x := by
  refine eq_of_nhds_neBot (neBot_iff.2 fun hbot => ?_)
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.disjoint_iff.1 (disjoint_iff.2 hbot)
  obtain ⟨N, hN, hev⟩ := hF' (F x) (hFm hx) V hV
  obtain ⟨a, ha, haN, hax⟩ := (hev.and (((hF.tendsto hx).eventually hN).and
    (hf.eventually_apply_apply hf' H H' hx))).exists
  exact disjoint_left.1 hVW (ha haN) (hax.symm ▸ mem_of_mem_nhds hW)

/-- **A limit of transition maps is holomorphic.** -/
theorem mdifferentiableAt [NeBot l] (hf : IsTransition z' l h h' f)
    (H : IsApproximation C z l D h) (H' : IsApproximation C' z' l D h')
    (hF : TendsToLocally f l F (range (specialPoint C))ᶜ)
    (hFm : MapsTo F (range (specialPoint C))ᶜ (range (specialPoint C'))ᶜ) {x₀ : C.carrier}
    (hx₀ : x₀ ∈ (range (specialPoint C))ᶜ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x₀ := by
  have := C.compactSpace
  have := C'.compactSpace
  obtain ⟨hz, r, ε, hr, hε, hD⟩ := H
  obtain ⟨hz', r', ε', hr', hε', hD'⟩ := H'
  set e := chartAt ℂ x₀
  set y₀ := F x₀
  set e' := chartAt ℂ y₀
  set c := e x₀
  set c' := e' y₀
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier :=
    IsManifold.chart_mem_maximalAtlas x₀
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C'.carrier :=
    IsManifold.chart_mem_maximalAtlas y₀
  obtain ⟨R, hR, hRT, -, hA⟩ := exists_coordinates hz hr hε hD
    (fun s hs => hx₀ ⟨s, hs⟩) he (mem_chart_source ℂ x₀)
  obtain ⟨R', hR', hRT', -, hA'⟩ := exists_coordinates hz' hr' hε' hD'
    (fun s hs => hFm hx₀ ⟨s, hs⟩) he' (mem_chart_source ℂ y₀)
  obtain ⟨φ, hφ, hφu⟩ := hA R ⟨hR, le_rfl⟩
  obtain ⟨φ', hφ', hφu'⟩ := hA' R' ⟨hR', le_rfl⟩
  have hT' : closedBall c' (R' / 2) ⊆ e'.target :=
    (closedBall_subset_closedBall (by linarith)).trans hRT'
  set V₀ := e'.symm '' closedBall c' (R' / 2)
  have hV₀c : IsClosed V₀ := ((isCompact_closedBall _ _).image_of_continuousOn
    (e'.continuousOn_symm.mono hT')).isClosed
  have hV₀ : V₀ ∈ 𝓝 y₀ := by
    filter_upwards [(e'.continuousAt (mem_chart_source ℂ y₀)).preimage_mem_nhds
      (closedBall_mem_nhds c' (half_pos hR')), e'.open_source.mem_nhds (mem_chart_source ℂ y₀)]
      with y hy hys
    exact ⟨e' y, hy, e'.left_inv hys⟩
  obtain ⟨N, hN, hNev⟩ := hF x₀ hx₀ V₀ hV₀
  obtain ⟨K, hK, hKc, hKs⟩ := exists_isCompact_nhds_off C hx₀
  obtain ⟨δ, -, hδev⟩ := hf K hKc hKs
  obtain ⟨s₀, hs₀, hs₀N⟩ : ∃ s > 0, ball c s ⊆ e.target ∩ e.symm ⁻¹' (N ∩ K) :=
    Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x₀)))
      ((e.tendsto_symm (mem_chart_source ℂ x₀)).eventually (inter_mem hN hK)))
  obtain ⟨s, hs, hss₀, hsR⟩ : ∃ s > 0, 2 * s ≤ s₀ ∧ s ≤ R / 2 :=
    ⟨min s₀ R / 2, half_pos (lt_min hs₀ hR), by linarith [min_le_left s₀ R],
      by linarith [min_le_right s₀ R]⟩
  set G : ℂ → ℂ := fun u => e' (F (e.symm u))
  set T : α → ℂ → ℂ := fun a u => φ' a ((φ a).symm u)
  have hoff : ∀ u ∈ ball c s, e.symm u ∈ (range (specialPoint C))ᶜ := fun u hu =>
    disjoint_left.1 hKs (hs₀N (ball_subset_ball (by linarith) hu)).2.2
  have hFV : ∀ u ∈ ball c s, F (e.symm u) ∈ V₀ := fun u hu =>
    hV₀c.mem_of_tendsto (hF.tendsto (hoff u hu)) (hNev.mono fun a ha =>
      ha (hs₀N (ball_subset_ball (by linarith) hu)).2.1)
  have hGc : ∀ u ∈ ball c s, G u ∈ closedBall c' (R' / 2) := fun u hu => by
    obtain ⟨v, hv, hve⟩ := hFV u hu
    show e' (F (e.symm u)) ∈ _
    rwa [← hve, e'.right_inv (hT' hv)]
  -- eventually the transition is given by the coordinates
  have hmain : ∀ η > 0, ∀ᶠ a in l, ∀ u ∈ ball c s, u ∈ (φ a).target ∧
      (φ a).symm u ∈ (φ' a).source ∧ ∃ w, dist w u ≤ η ∧ w ∈ ball c s₀ ∧
        e' (f a (e.symm w)) ∈ closedBall c' (R' / 2) ∧
        dist (T a u) (e' (f a (e.symm w))) ≤ η := by
    intro η hη
    filter_upwards [hφ, hφ', hNev, hδev, Metric.tendstoUniformlyOn_iff.1 hφu (min η s)
      (lt_min hη hs), Metric.tendstoUniformlyOn_iff.1 hφu' η hη]
      with a ha ha' haN haK hau hau'
    intro u hu
    have huT : u ∈ (φ a).target :=
      ha.2.2 (ball_subset_ball (by linarith) hu)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwu⟩ := ha.2.1.subset ((φ a).map_target huT)
    have hd : dist w u < min η s := by
      have := hau w hw
      rwa [id, hwu, (φ a).right_inv huT] at this
    have hws : w ∈ ball c s₀ := mem_ball.2 (by
      linarith [dist_triangle w u c, mem_ball.1 hu, min_le_right η s])
    obtain ⟨hwN, hwK⟩ := (hs₀N hws).2
    obtain ⟨v, hv, hvf⟩ := haN hwN
    have hv' : v ∈ ball c' R' := closedBall_subset_ball (by linarith) hv
    have hfv : e' (f a (e.symm w)) = v := by rw [← hvf, e'.right_inv (hT' hv)]
    have hsymm : (φ a).symm u = h' a (e'.symm v) := by
      rw [← hwu, hvf]
      exact (haK.2 hwK).symm
    have hsrc : (φ a).symm u ∈ (φ' a).source :=
      hsymm ▸ ha'.2.1.symm.subset ⟨_, ⟨v, hv', rfl⟩, rfl⟩
    refine ⟨huT, hsrc, w, hd.le.trans (min_le_left _ _), hws, hfv.symm ▸ hv, ?_⟩
    show dist (φ' a ((φ a).symm u)) _ ≤ η
    rw [hfv, hsymm, dist_comm]
    exact (hau' v hv').le
  have hdiff : ∀ᶠ a in l, DifferentiableOn ℂ (T a) (ball c s) := by
    filter_upwards [hφ, hφ', hmain 1 one_pos] with a ha ha' hm u hu
    have hφm : (φ a).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas ha.1).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas ha.1).mdifferentiableOn (by simp)⟩
    exact (mdifferentiableAt_iff_differentiableAt.1
      ((((contMDiffOn_of_mem_maximalAtlas ha'.1).mdifferentiableOn (by simp)).mdifferentiableAt
        ((φ' a).open_source.mem_nhds (hm u hu).2.1)).comp u
          (hφm.mdifferentiableAt_symm (hm u hu).1))).differentiableWithinAt
  have hlim : TendstoLocallyUniformlyOn T G l (ball c s) := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun η hη u₀ hu₀ => ?_
    have hx₁ := hoff u₀ hu₀
    obtain ⟨v₀, hv₀, hv₀F⟩ := hFV u₀ hu₀
    have hW : e'.source ∩ e' ⁻¹' ball (G u₀) (η / 4) ∈ 𝓝 (F (e.symm u₀)) :=
      inter_mem (e'.open_source.mem_nhds (hv₀F ▸ e'.map_target (hT' hv₀)))
        ((e'.continuousAt (hv₀F ▸ e'.map_target (hT' hv₀))).preimage_mem_nhds
          (ball_mem_nhds _ (by linarith)))
    obtain ⟨N₁, hN₁, hN₁ev⟩ := hF _ hx₁ _ hW
    have hu₀T : u₀ ∈ e.target :=
      (hs₀N (ball_subset_ball (by linarith) hu₀)).1
    have hGat : ContinuousAt G u₀ := (e'.continuousAt (hv₀F ▸ e'.map_target (hT' hv₀))).comp
      ((hF.continuousAt (finite_range _).isClosed.isOpen_compl hx₁).comp
        (e.continuousAt_symm hu₀T))
    obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((e.continuousAt_symm hu₀T).preimage_mem_nhds hN₁)
      (hGat.preimage_mem_nhds (ball_mem_nhds _ (show (0 : ℝ) < η / 4 by linarith))))
    refine ⟨ball u₀ (d / 2) ∩ ball c s, inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hd))) self_mem_nhdsWithin, ?_⟩
    filter_upwards [hmain (min (d / 4) (η / 4)) (lt_min (by linarith) (by linarith)), hN₁ev]
      with a ha haN u hu
    obtain ⟨-, -, w, hwu, -, -, hT⟩ := ha u hu.2
    have hw : w ∈ ball u₀ d := mem_ball.2 (by
      linarith [dist_triangle w u u₀, mem_ball.1 hu.1, min_le_left (d / 4) (η / 4)])
    have h1 : dist (e' (f a (e.symm w))) (G u₀) < η / 4 := (haN (hdN hw).1).2
    have h2 : dist (G u) (G u₀) < η / 4 := (hdN (ball_subset_ball (by linarith) hu.1)).2
    linarith [dist_triangle (G u) (G u₀) (T a u), min_le_right (d / 4) (η / 4),
      dist_triangle (T a u) (e' (f a (e.symm w))) (G u₀), dist_comm (G u₀) (T a u)]
  have hG : DifferentiableAt ℂ G c := (hlim.differentiableOn hdiff isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hs))
  have hem : e'.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he').mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he').mdifferentiableOn (by simp)⟩
  have hGy : G c = c' := by
    show e' (F (e.symm (e x₀))) = _
    rw [e.left_inv (mem_chart_source ℂ x₀)]
  have hGT : G (e x₀) ∈ e'.target := hGy.symm ▸ e'.map_source (mem_chart_source ℂ y₀)
  refine (((hem.mdifferentiableAt_symm hGT).comp x₀
    (hG.mdifferentiableAt.comp x₀
      (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).mdifferentiableAt
        (e.open_source.mem_nhds (mem_chart_source ℂ x₀)))))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ x₀),
    ((hF.continuousAt (finite_range _).isClosed.isOpen_compl hx₀).preimage_mem_nhds
      (e'.open_source.mem_nhds (mem_chart_source ℂ y₀)))] with x hx hxF
  show F x = e'.symm (e' (F (e.symm (e x))))
  rw [e.left_inv hx, e'.left_inv hxF]

end IsTransition

end StableMappingClass.Moduli
