/-
Colours that obey the rules of a broken surface diagram change by flips near every point.
-/
import Canon.Lemmas.SurfaceKnot.SheetCoordinates
import Canon.Lemmas.SurfaceKnot.GermColouring

/-!
# The rules of a diagram and germs of colours

A broken surface diagram is coloured by giving a colour to each piece and asking for a rule along
the double curves.  On the surface of a regular time this determines the colours near every point:
near a point they change by the flips of the sheets above it.  The square of coordinates given by
the sides of these sheets is cut by them into pieces that are connected and free of under points.

## Main definitions

* `SurfaceKnot.Family.ObeysRules`: the rules.

## Main results

* `SurfaceKnot.Family.ObeysRules.eventually_eq_sheetFlip`: the colours near an immersed point.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology Metric Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}
  {X : Type*} [Quandle X]

variable (e t) in
/-- Colours of the points of the surface that are constant on connected sets of points with
nothing above, that give a point with sheets above it the colour of a nearby point on the
negative sides of all of them, and that follow the rule of the double curves. -/
structure ObeysRules (c : M → X) : Prop where
  /-- Connected pieces with nothing above have one colour. -/
  sheet : ∀ S : Set M, IsPreconnected S → (∀ p ∈ S, e.sheetsAbove t (e.toFun t p) = []) →
    ∀ p ∈ S, ∀ q ∈ S, c p = c q
  /-- An under point has the colour of nearby points on the negative sides. -/
  negative : ∀ a, e.sheetsAbove t (e.toFun t a) ≠ [] → ∀ N ∈ 𝓝 a, ∃ p ∈ N,
    (∀ d ∈ e.sheetsAbove t (e.toFun t a), e.sideAt t d (e.shadow t p) < 0) ∧ c p = c a
  /-- The rule along a double curve. -/
  positive : ∀ a b, e.sheetsAbove t (e.toFun t a) = [b] → ∀ N ∈ 𝓝 a, ∃ p ∈ N,
    0 < e.sideAt t b (e.shadow t p) ∧ c p = c b ◃ c a

/-- The normals of two sheets over one point and their cross product are independent. -/
theorem IsRegularAt.det₃_double_ne_zero (h : e.IsRegularAt t) {a b : M} (hab : a ≠ b)
    (hs : e.shadow t b = e.shadow t a) :
    det₃ (e.normal t a) (e.normal t b) (cross₃ (e.normal t b) (e.normal t a)) ≠ 0 := by
  rw [det₃_cross₃, neg_ne_zero, inner_self_ne_zero (𝕜 := ℝ)]
  refine h.double ![b, a] ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hs]

/-- The normals of a point and of the two sheets above it are independent. -/
theorem IsRegularAt.det₃_pair_ne_zero (h : e.IsRegularAt t) {a b₁ b₂ : M}
    (hl : e.sheetsAbove t (e.toFun t a) = [b₁, b₂]) :
    det₃ (e.normal t a) (e.normal t b₁) (e.normal t b₂) ≠ 0 := by
  obtain ⟨h1, h1'⟩ := h.mem_sheetsAbove.1 (hl ▸ List.mem_cons_self :
    b₁ ∈ e.sheetsAbove t (e.toFun t a))
  obtain ⟨h2, -⟩ := h.mem_sheetsAbove.1 (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self :
    b₂ ∈ e.sheetsAbove t (e.toFun t a))
  have h12 : e.level t b₁ < e.level t b₂ := by
    have := h.pairwise_sheetsAbove (e.toFun t a)
    rw [hl] at this
    simpa using this
  have h1a : e.shadow t b₁ = e.shadow t a := h1
  have h2a : e.shadow t b₂ = e.shadow t a := h2
  refine h.triple ![a, b₁, b₂] ⟨?_, ?_⟩
  · refine Function.Injective.of_comp (f := e.level t) ?_
    refine StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i => ?_)
    fin_cases i
    · exact h1'
    · exact h12
  · intro i j; fin_cases i <;> fin_cases j <;> simp [h1a, h2a]

namespace ObeysRules

variable [CompactSpace M] [T2Space M] {c : M → X} (hc : e.ObeysRules t c) (h : e.IsRegularAt t)
include hc h

omit [T2Space M] in
/-- On both sides of a double curve there are nearby points with nothing above. -/
theorem exists_crossing {p b : M} (hp : e.IsImmersedAt t p)
    (hl : e.sheetsAbove t (e.toFun t p) = [b]) {N : Set M} (hN : N ∈ 𝓝 p) :
    (∃ q ∈ N, e.sheetsAbove t (e.toFun t q) = [] ∧
      e.positiveSide t b (e.shadow t q) = false ∧ c q = c p) ∧
    ∃ q ∈ N, e.sheetsAbove t (e.toFun t q) = [] ∧
      e.positiveSide t b (e.shadow t q) = true ∧ c q = c b ◃ c p := by
  have hev := inter_mem hN (eventually_sheetsAbove_shadow h hp)
  rw [hl] at hev
  constructor
  · obtain ⟨q, ⟨hq, hqL⟩, hside, hcol⟩ := hc.negative p (by simp [hl]) _ hev
    have hs := hside b (by simp [hl])
    refine ⟨q, hq, ?_, ?_, hcol⟩
    · simp only [mem_ofPred_eq] at hqL
      simpa [hs.ne] using hqL
    · simp [positiveSide, hs.not_gt]
  · obtain ⟨q, ⟨hq, hqL⟩, hs, hcol⟩ := hc.positive p b hl _ hev
    refine ⟨q, hq, ?_, ?_, hcol⟩
    · simp only [mem_ofPred_eq] at hqL
      simpa [hs.ne'] using hqL
    · simp [positiveSide, hs]

omit [T2Space M] in
/-- Near an immersed point with nothing above the colour is constant. -/
theorem eventually_eq_of_nil {a : M} (ha : e.IsImmersedAt t a)
    (hl : e.sheetsAbove t (e.toFun t a) = []) : ∀ᶠ p in 𝓝 a, c p = c a := by
  have hN := eventually_sheetsAbove_shadow h ha
  simp only [hl, List.filter_nil, List.map_nil] at hN
  set x₀ := A.chart a a
  have hx : x₀ ∈ (A.chart a).target := (A.chart a).map_source (A.mem_source a)
  have hsymm : Tendsto (A.chart a).symm (𝓝 x₀) (𝓝 a) :=
    (A.chart a).tendsto_symm (A.mem_source a)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((A.chart a).open_target.eventually_mem hx).and (hsymm.eventually hN))
  have hS : IsPreconnected ((A.chart a).symm '' ball x₀ r) :=
    (convex_ball x₀ r).isPreconnected.image _
      ((A.chart a).symm.continuousOn.mono fun x hx => (hball x hx).1)
  filter_upwards [(A.chart a).open_source.mem_nhds (A.mem_source a),
    ((A.chart a).continuousAt (A.mem_source a)).eventually (ball_mem_nhds x₀ hr)] with p hp hpb
  refine hc.sheet _ hS ?_ p ⟨_, hpb, (A.chart a).left_inv hp⟩ a
    ⟨x₀, mem_ball_self hr, (A.chart a).left_inv (A.mem_source a)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hball x hx).2

/-- The colours near a point with one sheet above. -/
theorem eventually_of_single {a b : M} (ha : e.IsImmersedAt t a)
    (hl : e.sheetsAbove t (e.toFun t a) = [b]) :
    ∀ᶠ p in 𝓝 a, c p = if 0 < e.sideAt t b (e.shadow t p) then c b ◃ c a else c a := by
  obtain ⟨hb1, hb2⟩ := h.mem_sheetsAbove.1 (show b ∈ e.sheetsAbove t (e.toFun t a) by simp [hl])
  have hb1' : e.shadow t b = e.shadow t a := hb1
  have hb : e.IsImmersedAt t b := h.isImmersedAt_of_mem (show b ∈ e.sheetsAbove t (e.toFun t a) by
    simp [hl])
  have hab : a ≠ b := fun h0 => lt_irrefl _ (h0 ▸ hb2 : e.level t b < e.level t b)
  obtain ⟨k, hk, hside⟩ := hasStrictFDerivAt_sideAt (e := e) (t := t) hb
  rw [hb1'] at hside
  set m := cross₃ (e.normal t b) (e.normal t a) with hm
  set f : E3 → ℝ × ℝ := fun x => (e.sideAt t b x, ⟪m, x - e.shadow t a⟫) with hf
  have hfd : HasStrictFDerivAt f ((k • innerSL ℝ (e.normal t b)).prod (innerSL ℝ m))
      (e.shadow t a) := by
    refine hside.prodMk ?_
    exact ((innerSL ℝ m).hasStrictFDerivAt.comp (e.shadow t a)
      ((hasStrictFDerivAt_id _).sub_const (e.shadow t a))).congr_fderiv (by ext; simp)
  have hf0 : f (e.shadow t a) = 0 := by
    simp [hf, ← hb1', sideAt_self hb]
  have hker : ∀ η, ⟪e.normal t a, η⟫ = 0 →
      ((k • innerSL ℝ (e.normal t b)).prod (innerSL ℝ m)) η = 0 → η = 0 := by
    intro η h0 hη
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, smul_apply, smul_eq_mul,
      innerSL_apply_apply, mul_eq_zero] at hη
    refine eq_zero_of_inner_eq_zero ?_ h0 (hη.1.resolve_left hk.ne') hη.2
    exact h.det₃_double_ne_zero hab hb1'
  have hN : ∀ᶠ p in 𝓝 a, (e.sheetsAbove t (e.toFun t p) =
      ([b].filter fun d => decide (e.sideAt t d (e.shadow t p) = 0)).map
        fun d => e.pointAt t d (e.shadow t p)) ∧ e.IsImmersedAt t p ∧
      (e.sideAt t b (e.shadow t p) = 0 →
        ∀ᶠ x in 𝓝 (e.shadow t p), (e.positiveSide t (e.pointAt t b (e.shadow t p)) x = true ↔
          0 < e.sideAt t b x)) :=
    (hl ▸ eventually_sheetsAbove_shadow h ha).and
      ((eventually_isImmersedAt ha).and (eventually_positiveSide_pointAt hb hb1'))
  obtain ⟨r, hr, ι, hι0, hιc, hι, hU⟩ := e.exists_sheetCoords ha hfd hker hN
  rw [hf0] at hι0 hιc hι hU
  set U := ι '' ball (0 : ℝ × ℝ) r with hUdef
  -- two points off the curve on one side have one colour
  have hpiece : ∀ p ∈ U, ∀ q ∈ U, e.sideAt t b (e.shadow t p) ≠ 0 →
      e.sideAt t b (e.shadow t q) ≠ 0 →
      (0 < e.sideAt t b (e.shadow t p) ↔ 0 < e.sideAt t b (e.shadow t q)) → c p = c q := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hp hq hpq
    have hsx : e.sideAt t b (e.shadow t (ι x)) = x.1 := congrArg Prod.fst (hι x hx).2
    have hsy : e.sideAt t b (e.shadow t (ι y)) = y.1 := congrArg Prod.fst (hι y hy).2
    rw [hsx] at hp hpq
    rw [hsy] at hq hpq
    have hsub : segment ℝ x y ⊆ ball 0 r := (convex_ball _ _).segment_subset hx hy
    refine hc.sheet _ ((convex_segment x y).isPreconnected.image ι (hιc.mono hsub)) ?_ _
      ⟨x, left_mem_segment ℝ x y, rfl⟩ _ ⟨y, right_mem_segment ℝ x y, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z.1 ≠ 0 := by
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases hp.lt_or_gt with hp' | hp'
      · have hy' : y.1 < 0 := (not_lt.1 fun h' => hp'.not_gt (hpq.2 h')).lt_of_ne hq
        exact ((convex_Iio (0 : ℝ)) hp' hy' hu hv huv).ne
      · exact ((convex_Ioi (0 : ℝ)) hp' (hpq.1 hp') hu hv huv).ne'
    have hsz : e.sideAt t b (e.shadow t (ι z)) = z.1 := congrArg Prod.fst (hι z (hsub hz)).2
    rw [(hι z (hsub hz)).1.1, List.filter_cons_of_neg (by simp [hsz, hz0])]
    rfl
  -- a point of the curve and its crossings
  have hcurve : ∀ p ∈ U, U ∈ 𝓝 p → e.sideAt t b (e.shadow t p) = 0 →
      (∃ q ∈ U, e.sideAt t b (e.shadow t q) < 0 ∧ c q = c p) ∧
      ∃ q ∈ U, 0 < e.sideAt t b (e.shadow t q) ∧
        c q = c (e.pointAt t b (e.shadow t p)) ◃ c p := by
    intro p hpU hUp hp0
    obtain ⟨x, hx, hxp⟩ := hpU
    have hmem : ι x ∈ _ := (hι x hx).1
    rw [hxp] at hmem
    obtain ⟨hlist, himm, hequiv⟩ := hmem
    have hsh : Tendsto (e.shadow t) (𝓝 p) (𝓝 (e.shadow t p)) :=
      (proj.continuous.comp (e.continuous_toFun t)).tendsto p
    have hNp := inter_mem hUp (hsh.eventually (hequiv hp0))
    rw [List.filter_cons_of_pos (by simp [hp0]), List.filter_nil] at hlist
    obtain ⟨⟨q, ⟨hqU, hq⟩, hqL, hqs, hqc⟩, q', ⟨hqU', hq'⟩, -, hqs', hqc'⟩ :=
      hc.exists_crossing h himm hlist hNp
    refine ⟨⟨q, hqU, ?_, hqc⟩, q', hqU', hq'.1 hqs', hqc'⟩
    refine (not_lt.1 fun h' => by simp [hq.2 h'] at hqs).lt_of_ne fun h0 => ?_
    obtain ⟨y, hy, rfl⟩ := hqU
    rw [(hι y hy).1.1, List.filter_cons_of_pos (by simp [h0])] at hqL
    simp at hqL
  have haU : a ∈ U := ⟨0, mem_ball_self hr, hι0⟩
  have hpt : e.pointAt t b (e.shadow t a) = b := by rw [← hb1']; exact pointAt_self b
  obtain ⟨⟨qn, hqnU, hqn, hcn⟩, qp, hqpU, hqp, hcp⟩ :=
    hcurve a haU hU (by rw [← hb1']; exact sideAt_self hb)
  rw [hpt] at hcp
  filter_upwards [hU, eventually_eventually_nhds.2 hU] with p hp hUp
  split_ifs with hs
  · rw [hpiece p hp qp hqpU hs.ne' hqp.ne' (iff_of_true hs hqp), hcp]
  rcases (not_lt.1 hs).lt_or_eq with hlt | h0
  · rw [hpiece p hp qn hqnU hlt.ne hqn.ne (iff_of_false hs hqn.not_gt), hcn]
  · obtain ⟨⟨q, hqU, hq, hqc⟩, -⟩ := hcurve p hp hUp h0
    rw [← hqc, hpiece q hqU qn hqnU hq.ne hqn.ne (iff_of_false hq.not_gt hqn.not_gt), hcn]

/-- The colours near a point with two sheets above. -/
theorem eventually_of_pair {a b₁ b₂ : M} (ha : e.IsImmersedAt t a)
    (hl : e.sheetsAbove t (e.toFun t a) = [b₁, b₂]) :
    ∀ᶠ p in 𝓝 a, c p = (if 0 < e.sideAt t b₂ (e.shadow t p) then Rack.act' (c b₂) else 1)
      ((if 0 < e.sideAt t b₁ (e.shadow t p) then Rack.act' (c b₁) else 1) (c a)) := by
  have hmem : ∀ d ∈ [b₁, b₂], e.shadow t d = e.shadow t a ∧ e.level t a < e.level t d :=
    fun d hd => h.mem_sheetsAbove.1 (hl ▸ hd)
  obtain ⟨hb1', -⟩ := hmem b₁ (by simp)
  obtain ⟨hb2', -⟩ := hmem b₂ (by simp)
  have hb1 : e.IsImmersedAt t b₁ := h.isImmersedAt_of_mem (hl ▸ List.mem_cons_self)
  have hb2 : e.IsImmersedAt t b₂ :=
    h.isImmersedAt_of_mem (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hlb1 : e.sheetsAbove t (e.toFun t b₁) = [b₂] :=
    h.sheetsAbove_of_eq_append (l₁ := []) hl
  have hlb2 : e.sheetsAbove t (e.toFun t b₂) = [] :=
    h.sheetsAbove_of_eq_append (l₁ := [b₁]) hl
  obtain ⟨k₁, hk₁, hside₁⟩ := hasStrictFDerivAt_sideAt (e := e) (t := t) hb1
  obtain ⟨k₂, hk₂, hside₂⟩ := hasStrictFDerivAt_sideAt (e := e) (t := t) hb2
  rw [hb1'] at hside₁
  rw [hb2'] at hside₂
  set f : E3 → ℝ × ℝ := fun x => (e.sideAt t b₁ x, e.sideAt t b₂ x) with hf
  have hfd := hside₁.prodMk hside₂
  have hf0 : f (e.shadow t a) = 0 := by
    refine Prod.ext ?_ ?_
    · show e.sideAt t b₁ (e.shadow t a) = 0
      rw [← hb1']; exact sideAt_self hb1
    · show e.sideAt t b₂ (e.shadow t a) = 0
      rw [← hb2']; exact sideAt_self hb2
  have hker : ∀ η, ⟪e.normal t a, η⟫ = 0 →
      ((k₁ • innerSL ℝ (e.normal t b₁)).prod (k₂ • innerSL ℝ (e.normal t b₂))) η = 0 → η = 0 := by
    intro η h0 hη
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, smul_apply, smul_eq_mul,
      innerSL_apply_apply, mul_eq_zero] at hη
    refine eq_zero_of_inner_eq_zero ?_ h0 (hη.1.resolve_left hk₁.ne') (hη.2.resolve_left hk₂.ne')
    exact h.det₃_pair_ne_zero hl
  have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t a)) :=
    (proj.continuous.comp (e.continuous_toFun t)).tendsto a
  have hcont : ∀ {d : M}, e.IsImmersedAt t d → e.shadow t d = e.shadow t a →
      ∀ᶠ p in 𝓝 a, ContinuousAt (fun q => e.sideAt t d (e.shadow t q)) p := fun {d} hd hd' =>
    (hsh.eventually (hd' ▸ continuousAt_sideAt hd)).mono fun p hp =>
      hp.comp (proj.continuous.comp (e.continuous_toFun t)).continuousAt
  -- the colours of the sheets above nearby points
  have hc1 : ∀ᶠ p in 𝓝 a, e.sideAt t b₁ (e.shadow t p) = 0 →
      ¬ 0 < e.sideAt t b₂ (e.shadow t p) → c (e.pointAt t b₁ (e.shadow t p)) = c b₁ := by
    have ht : Tendsto (fun p => e.pointAt t b₁ (e.shadow t p)) (𝓝 a) (𝓝 b₁) :=
      (tendsto_pointAt hb1).comp (hb1' ▸ hsh)
    filter_upwards [ht.eventually (eventually_of_single hc h hb1 hlb1),
      (hb1' ▸ hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t b₁))).eventually
        (eventually_pointAt hb1)] with p hp hp' h0 hneg
    rw [hp, (hp' h0).1, if_neg hneg]
  have hc2 : ∀ᶠ p in 𝓝 a, c (e.pointAt t b₂ (e.shadow t p)) = c b₂ :=
    ((tendsto_pointAt hb2).comp (hb2' ▸ hsh)).eventually (eventually_eq_of_nil hc h hb2 hlb2)
  have hN : ∀ᶠ p in 𝓝 a, (e.sheetsAbove t (e.toFun t p) =
      ([b₁, b₂].filter fun d => decide (e.sideAt t d (e.shadow t p) = 0)).map
        fun d => e.pointAt t d (e.shadow t p)) ∧ e.IsImmersedAt t p ∧
      (e.sideAt t b₁ (e.shadow t p) = 0 →
        ∀ᶠ x in 𝓝 (e.shadow t p), (e.positiveSide t (e.pointAt t b₁ (e.shadow t p)) x = true ↔
          0 < e.sideAt t b₁ x)) ∧
      (e.sideAt t b₂ (e.shadow t p) = 0 →
        ∀ᶠ x in 𝓝 (e.shadow t p), (e.positiveSide t (e.pointAt t b₂ (e.shadow t p)) x = true ↔
          0 < e.sideAt t b₂ x)) ∧
      (e.sideAt t b₁ (e.shadow t p) = 0 →
        ¬ 0 < e.sideAt t b₂ (e.shadow t p) → c (e.pointAt t b₁ (e.shadow t p)) = c b₁) ∧
      c (e.pointAt t b₂ (e.shadow t p)) = c b₂ ∧
      ContinuousAt (fun q => e.sideAt t b₁ (e.shadow t q)) p ∧
      ContinuousAt (fun q => e.sideAt t b₂ (e.shadow t q)) p :=
    (hl ▸ eventually_sheetsAbove_shadow h ha).and ((eventually_isImmersedAt ha).and
      ((eventually_positiveSide_pointAt hb1 hb1').and
        ((eventually_positiveSide_pointAt hb2 hb2').and
          (hc1.and (hc2.and ((hcont hb1 hb1').and (hcont hb2 hb2')))))))
  obtain ⟨r, hr, ι, hι0, hιc, hι, hU⟩ := e.exists_sheetCoords ha hfd hker hN
  simp only [show (e.sideAt t b₁ (e.shadow t a), e.sideAt t b₂ (e.shadow t a)) = (0 : ℝ × ℝ) from
    hf0] at hι0 hιc hι hU
  obtain ⟨U, hUsub, hUo', hUo⟩ := mem_nhds_iff.1 hU
  let σ₁ := fun q : M => e.sideAt t b₁ (e.shadow t q)
  let σ₂ := fun q : M => e.sideAt t b₂ (e.shadow t q)
  -- two points off both curves in one quarter have one colour
  have hpiece : ∀ p ∈ ι '' ball 0 r, ∀ q ∈ ι '' ball 0 r, σ₁ p ≠ 0 → σ₂ p ≠ 0 → σ₁ q ≠ 0 →
      σ₂ q ≠ 0 → (0 < σ₁ p ↔ 0 < σ₁ q) → (0 < σ₂ p ↔ 0 < σ₂ q) → c p = c q := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hp₁ hp₂ hq₁ hq₂ h₁ h₂
    have hs : ∀ z ∈ ball (0 : ℝ × ℝ) r, σ₁ (ι z) = z.1 ∧ σ₂ (ι z) = z.2 := fun z hz =>
      Prod.ext_iff.1 (hι z hz).2
    rw [(hs x hx).1] at hp₁ h₁
    rw [(hs x hx).2] at hp₂ h₂
    rw [(hs y hy).1] at hq₁ h₁
    rw [(hs y hy).2] at hq₂ h₂
    have hsub : segment ℝ x y ⊆ ball 0 r := (convex_ball _ _).segment_subset hx hy
    refine hc.sheet _ ((convex_segment x y).isPreconnected.image ι (hιc.mono hsub)) ?_ _
      ⟨x, left_mem_segment ℝ x y, rfl⟩ _ ⟨y, right_mem_segment ℝ x y, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have key : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → (0 < u ↔ 0 < v) → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
        α + β = 1 → α * u + β * v ≠ 0 := by
      intro u v hu hv huv α β hα hβ hαβ
      rcases hu.lt_or_gt with hu' | hu'
      · have hv' : v < 0 := (not_lt.1 fun h' => hu'.not_gt (huv.2 h')).lt_of_ne hv
        exact ((convex_Iio (0 : ℝ)) hu' hv' hα hβ hαβ).ne
      · exact ((convex_Ioi (0 : ℝ)) hu' (huv.1 hu') hα hβ hαβ).ne'
    have hz0 : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
      exact ⟨key _ _ hp₁ hq₁ h₁ α β hα hβ hαβ, key _ _ hp₂ hq₂ h₂ α β hα hβ hαβ⟩
    rw [(hι z (hsub hz)).1.1, List.filter_cons_of_neg (by
        simpa [(hs z (hsub hz)).1, σ₁] using (hs z (hsub hz)).1.trans_ne hz0.1),
      List.filter_cons_of_neg (by
        simpa [(hs z (hsub hz)).2, σ₂] using (hs z (hsub hz)).2.trans_ne hz0.2)]
    rfl
  have hmemN := fun p (hp : p ∈ ι '' ball (0 : ℝ × ℝ) r) =>
    hp.choose_spec.2 ▸ (hι _ hp.choose_spec.1).1
  have hoff : ∀ q ∈ ι '' ball (0 : ℝ × ℝ) r, e.sheetsAbove t (e.toFun t q) = [] →
      σ₁ q ≠ 0 ∧ σ₂ q ≠ 0 := by
    intro q hq hqL
    rw [(hmemN q hq).1, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hqL
    simpa [σ₁, σ₂] using hqL
  have hsame : ∀ {g : M → ℝ} {p : M}, ContinuousAt g p → g p ≠ 0 →
      ∀ᶠ q in 𝓝 p, g q ≠ 0 ∧ (0 < g q ↔ 0 < g p) := by
    intro g p hg hne
    rcases hne.lt_or_gt with hlt | hgt
    · exact (hg.eventually_lt continuousAt_const hlt).mono fun q hq =>
        ⟨hq.ne, iff_of_false hq.not_gt hlt.not_gt⟩
    · exact (continuousAt_const.eventually_lt hg hgt).mono fun q hq =>
        ⟨hq.ne', iff_of_true hq hgt⟩
  -- crossing one of the curves
  have hcross : ∀ p ∈ U, ∀ {b : M} {σ τ : M → ℝ}, σ p = 0 → τ p ≠ 0 → ContinuousAt τ p →
      e.sheetsAbove t (e.toFun t p) = [b] →
      (∀ᶠ q in 𝓝 p, e.positiveSide t b (e.shadow t q) = true ↔ 0 < σ q) →
      (∀ q ∈ U, e.sheetsAbove t (e.toFun t q) = [] → σ q ≠ 0) →
      (∃ q ∈ U, σ q < 0 ∧ τ q ≠ 0 ∧ (0 < τ q ↔ 0 < τ p) ∧ c q = c p) ∧
      ∃ q ∈ U, 0 < σ q ∧ τ q ≠ 0 ∧ (0 < τ q ↔ 0 < τ p) ∧ c q = c b ◃ c p := by
    intro p hp b σ τ _ hτ hτc hlist hequiv hne
    have himm : e.IsImmersedAt t p := (hmemN p (hUsub hp)).2.1
    obtain ⟨⟨q, ⟨⟨hqU, hqe⟩, hqt⟩, hqL, hqs, hqc⟩,
      q', ⟨⟨hqU', hqe'⟩, hqt'⟩, -, hqs', hqc'⟩ :=
      hc.exists_crossing h himm hlist
        (inter_mem (inter_mem (hUo'.mem_nhds hp) hequiv) (hsame hτc hτ))
    refine ⟨⟨q, hqU, ?_, hqt.1, hqt.2, hqc⟩, q', hqU', hqe'.1 hqs', hqt'.1, hqt'.2, hqc'⟩
    exact (not_lt.1 fun h' => by simp [hqe.2 h'] at hqs).lt_of_ne (hne q hqU hqL)
  have hne₁ : ∀ q ∈ U, e.sheetsAbove t (e.toFun t q) = [] → σ₁ q ≠ 0 :=
    fun q hq hqL => (hoff q (hUsub hq) hqL).1
  have hne₂ : ∀ q ∈ U, e.sheetsAbove t (e.toFun t q) = [] → σ₂ q ≠ 0 :=
    fun q hq hqL => (hoff q (hUsub hq) hqL).2
  have hshc : Continuous (e.shadow t) := proj.continuous.comp (e.continuous_toFun t)
  have hline₁ : ∀ p ∈ U, σ₁ p = 0 → σ₂ p ≠ 0 →
      (∃ q ∈ U, σ₁ q < 0 ∧ σ₂ q ≠ 0 ∧ (0 < σ₂ q ↔ 0 < σ₂ p) ∧ c q = c p) ∧
      ∃ q ∈ U, 0 < σ₁ q ∧ σ₂ q ≠ 0 ∧ (0 < σ₂ q ↔ 0 < σ₂ p) ∧
        c q = c (e.pointAt t b₁ (e.shadow t p)) ◃ c p := by
    intro p hp h₁ h₂
    obtain ⟨hlist, -, he, -, -, -, -, hc2'⟩ := hmemN p (hUsub hp)
    refine hcross p hp (σ := σ₁) (τ := σ₂) h₁ h₂ hc2' ?_
      ((hshc.tendsto p).eventually (he h₁)) hne₁
    rw [hlist, List.filter_cons_of_pos (by simpa [σ₁] using h₁),
      List.filter_cons_of_neg (by simpa [σ₂] using h₂)]
    rfl
  have hline₂ : ∀ p ∈ U, σ₂ p = 0 → σ₁ p ≠ 0 →
      (∃ q ∈ U, σ₂ q < 0 ∧ σ₁ q ≠ 0 ∧ (0 < σ₁ q ↔ 0 < σ₁ p) ∧ c q = c p) ∧
      ∃ q ∈ U, 0 < σ₂ q ∧ σ₁ q ≠ 0 ∧ (0 < σ₁ q ↔ 0 < σ₁ p) ∧ c q = c b₂ ◃ c p := by
    intro p hp h₂ h₁
    obtain ⟨hlist, -, -, he, -, hc2, hc1', -⟩ := hmemN p (hUsub hp)
    rw [← hc2]
    refine hcross p hp (σ := σ₂) (τ := σ₁) h₂ h₁ hc1' ?_
      ((hshc.tendsto p).eventually (he h₂)) hne₂
    rw [hlist, List.filter_cons_of_neg (by simpa [σ₁] using h₁),
      List.filter_cons_of_pos (by simpa [σ₂] using h₂)]
    rfl
  -- points of the curves
  obtain ⟨ρ, hρ, hρr, hρU⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ ∀ x ∈ ball (0 : ℝ × ℝ) ρ, ι x ∈ U := by
    have hc0 : ContinuousAt ι 0 := hιc.continuousAt (ball_mem_nhds 0 hr)
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (hc0.eventually (hUo'.mem_nhds (hι0.symm ▸ hUo)))
    exact ⟨min ρ r, lt_min hρ hr, min_le_right _ _,
      fun x hx => hb x (ball_subset_ball (min_le_left _ _) hx)⟩
  have hpt : ∀ x : ℝ × ℝ, |x.1| < ρ → |x.2| < ρ →
      ι x ∈ U ∧ σ₁ (ι x) = x.1 ∧ σ₂ (ι x) = x.2 := fun x h1 h2 => by
    have hx : x ∈ ball (0 : ℝ × ℝ) ρ := by
      rw [mem_ball_zero_iff, Prod.norm_def]; exact max_lt h1 h2
    exact ⟨hρU x hx, Prod.ext_iff.1 (hι x (ball_subset_ball hρr hx)).2⟩
  obtain ⟨qn, hqn, hqns, hqnc⟩ :=
    hc.negative a (by simp [hl]) _ (inter_mem (hUo'.mem_nhds hUo) (hl ▸ eventually_sheetsAbove_shadow h ha :
      ∀ᶠ p in 𝓝 a, e.sheetsAbove t (e.toFun t p) =
        ([b₁, b₂].filter fun d => decide (e.sideAt t d (e.shadow t p) = 0)).map
          fun d => e.pointAt t d (e.shadow t p)))
  have hn₁ : σ₁ qn < 0 := hqns b₁ (by simp [hl])
  have hn₂ : σ₂ qn < 0 := hqns b₂ (by simp [hl])
  have hρ2 : |ρ / 2| < ρ := by rw [abs_of_pos (half_pos hρ)]; linarith
  have hρ2' : |-(ρ / 2)| < ρ := by rwa [abs_neg]
  have h0ρ : |(0 : ℝ)| < ρ := by rwa [abs_zero]
  -- the four quarters
  obtain ⟨hl1U, hl1₁, hl1₂⟩ := hpt (0, -(ρ / 2)) h0ρ hρ2'
  obtain ⟨hl2U, hl2₁, hl2₂⟩ := hpt (-(ρ / 2), 0) hρ2' h0ρ
  obtain ⟨hl3U, hl3₁, hl3₂⟩ := hpt (ρ / 2, 0) hρ2 h0ρ
  set y₁ := c b₁
  set y₂ := c b₂
  set x := c a
  obtain ⟨⟨m, hmU, hm₁, hm₂, hm, hmc⟩, m', hmU', hm₁', hm₂', hm', hmc'⟩ :=
    hline₁ _ hl1U hl1₁ (by rw [hl1₂]; linarith)
  have e1 : c (ι (0, -(ρ / 2))) = x := by
    rw [← hmc, hpiece m (hUsub hmU) qn (hUsub hqn.1) hm₁.ne hm₂ hn₁.ne hn₂.ne
      (iff_of_false hm₁.not_gt hn₁.not_gt) (by rw [hm, hl1₂]
                                               exact iff_of_false (by linarith) hn₂.not_gt),
      hqnc]
  have hy1 : c (e.pointAt t b₁ (e.shadow t (ι (0, -(ρ / 2))))) = y₁ :=
    (hmemN _ (hUsub hl1U)).2.2.2.2.1 hl1₁ (by rw [show e.sideAt t b₂ _ = _ from hl1₂]; linarith)
  rw [hy1, e1] at hmc'
  obtain ⟨⟨n, hnU, hn₂', hn₁', hn, hnc⟩, n', hnU', hnp₂, hnp₁, hn', hnc'⟩ :=
    hline₂ _ hl2U hl2₂ (by rw [hl2₁]; linarith)
  have e2 : c (ι (-(ρ / 2), 0)) = x := by
    rw [← hnc, hpiece n (hUsub hnU) qn (hUsub hqn.1) hn₁' hn₂'.ne hn₁.ne hn₂.ne
      (by rw [hn, hl2₁]; exact iff_of_false (by linarith) hn₁.not_gt)
      (iff_of_false hn₂'.not_gt hn₂.not_gt), hqnc]
  rw [e2] at hnc'
  obtain ⟨⟨o, hoU, ho₂, ho₁, ho, hoc⟩, o', hoU', ho₂', ho₁', ho', hoc'⟩ :=
    hline₂ _ hl3U hl3₂ (by rw [hl3₁]; linarith)
  have e3 : c (ι (ρ / 2, 0)) = y₁ ◃ x := by
    rw [← hoc, hpiece o (hUsub hoU) m' (hUsub hmU') ho₁ ho₂.ne hm₁'.ne' hm₂'
      (by rw [ho, hl3₁]; exact iff_of_true (by linarith) hm₁')
      (by rw [hm', hl1₂]; exact iff_of_false ho₂.not_gt (by linarith)), hmc']
  rw [e3] at hoc'
  have hquad : ∀ p ∈ U, σ₁ p ≠ 0 → σ₂ p ≠ 0 → c p = (if 0 < σ₂ p then Rack.act' y₂ else 1)
      ((if 0 < σ₁ p then Rack.act' y₁ else 1) x) := by
    intro p hp h₁ h₂
    have hn'' := (congrArg (0 < ·) hl2₁ : (0 < σ₁ (ι (-(ρ / 2), 0))) = (0 < -(ρ / 2)))
    by_cases hs₁ : 0 < σ₁ p <;> by_cases hs₂ : 0 < σ₂ p
    · rw [if_pos hs₁, if_pos hs₂, hpiece p (hUsub hp) o' (hUsub hoU') h₁ h₂ ho₁' ho₂'.ne'
        (by rw [ho', hl3₁]; exact iff_of_true hs₁ (by linarith)) (iff_of_true hs₂ ho₂'), hoc']
      rfl
    · rw [if_pos hs₁, if_neg hs₂, hpiece p (hUsub hp) m' (hUsub hmU') h₁ h₂ hm₁'.ne' hm₂'
        (iff_of_true hs₁ hm₁') (by rw [hm', hl1₂]; exact iff_of_false hs₂ (by linarith)), hmc']
      rfl
    · rw [if_neg hs₁, if_pos hs₂, hpiece p (hUsub hp) n' (hUsub hnU') h₁ h₂ hnp₁ hnp₂.ne'
        (by rw [hn', hn'']; exact iff_of_false hs₁ (by linarith)) (iff_of_true hs₂ hnp₂), hnc']
      rfl
    · rw [if_neg hs₁, if_neg hs₂, hpiece p (hUsub hp) qn (hUsub hqn.1) h₁ h₂ hn₁.ne hn₂.ne
        (iff_of_false hs₁ hn₁.not_gt) (iff_of_false hs₂ hn₂.not_gt), hqnc]
      rfl
  filter_upwards [hUo'.mem_nhds hUo] with p hp
  show c p = (if 0 < σ₂ p then Rack.act' y₂ else 1) ((if 0 < σ₁ p then Rack.act' y₁ else 1) x)
  by_cases h₁ : σ₁ p = 0 <;> by_cases h₂ : σ₂ p = 0
  · obtain ⟨x', hx', rfl⟩ := hUsub hp
    have : x' = 0 := by
      rw [← (hι x' hx').2]; exact Prod.ext h₁ h₂
    subst this
    rw [if_neg (by rw [h₂]; exact lt_irrefl _), if_neg (by rw [h₁]; exact lt_irrefl _), hι0]
    rfl
  · obtain ⟨⟨q, hq, hq₁, hq₂, hqi, hqc⟩, -⟩ := hline₁ p hp h₁ h₂
    rw [← hqc, hquad q hq hq₁.ne hq₂, if_neg hq₁.not_gt,
      if_neg (show ¬ 0 < σ₁ p by rw [h₁]; exact lt_irrefl _), if_congr hqi rfl rfl]
  · obtain ⟨⟨q, hq, hq₂, hq₁, hqi, hqc⟩, -⟩ := hline₂ p hp h₂ h₁
    rw [← hqc, hquad q hq hq₁ hq₂.ne, if_neg hq₂.not_gt,
      if_neg (show ¬ 0 < σ₂ p by rw [h₂]; exact lt_irrefl _), if_congr hqi rfl rfl]
  · exact hquad p hp h₁ h₂

/-- **The colours near an immersed point** change by the flips of the sheets above it. -/
theorem eventually_eq_sheetFlip {a : M} (ha : e.IsImmersedAt t a) :
    ∀ᶠ p in 𝓝 a, c p = e.sheetFlip t c (e.toFun t a) (e.shadow t p) (c a) := by
  rcases hl : e.sheetsAbove t (e.toFun t a) with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, l⟩⟩⟩
  · refine (eventually_eq_of_nil hc h ha hl).mono fun p hp => ?_
    rw [hp, sheetFlip, hl]
    rfl
  · refine (eventually_of_single hc h ha hl).mono fun p hp => ?_
    rw [hp, sheetFlip, hl]
    by_cases hs : 0 < e.sideAt t b₁ (e.shadow t p) <;>
      simp [Quandle.flipProduct, positiveSide, hs]
  · refine (eventually_of_pair hc h ha hl).mono fun p hp => ?_
    rw [hp, sheetFlip, hl]
    by_cases h₁ : 0 < e.sideAt t b₁ (e.shadow t p) <;>
      by_cases h₂ : 0 < e.sideAt t b₂ (e.shadow t p) <;>
        simp [Quandle.flipProduct, positiveSide, h₁, h₂]
  · exfalso
    have hmem : ∀ d ∈ [b₁, b₂, b₃], e.shadow t d = e.shadow t a ∧
        e.level t a < e.level t d := fun d hd => h.mem_sheetsAbove.1 (hl ▸ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; tauto))
    have hp := h.pairwise_sheetsAbove (e.toFun t a)
    rw [hl] at hp
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨⟨h12, -⟩, ⟨h23, -⟩, -⟩ := hp
    refine h.no_quadruple ![a, b₁, b₂, b₃] ⟨Function.Injective.of_comp (f := e.level t)
      (StrictMono.injective (Fin.strictMono_iff_lt_succ.2 fun i => ?_)), fun i j => ?_⟩
    · fin_cases i
      exacts [(hmem b₁ (by simp)).2, h12, h23]
    · have : ∀ i, e.shadow t (![a, b₁, b₂, b₃] i) = e.shadow t a := fun i => by
        fin_cases i
        exacts [rfl, (hmem b₁ (by simp)).1, (hmem b₂ (by simp)).1, (hmem b₃ (by simp)).1]
      rw [this i, this j]

end ObeysRules

end Family

end SurfaceKnot
