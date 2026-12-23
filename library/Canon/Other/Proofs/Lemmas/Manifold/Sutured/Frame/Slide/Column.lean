import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Local
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ColumnBottom
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PureGap

/-!
# A column of negative lines gives a lower frame

After slides let all lines of one gap of one core be negative and different, let their pockets
come to the discs only at these lines, and let each patch at the upper level meet the discs only
in the arcs at this level. Then the arcs of these lines screen off what is below the upper level,
the pieces are rerouted as a cascade, and the mouth is pushed back to just beyond the end of the
arc at this level. An arc at it leaves the boxes, and the suture below it no longer counts, so the
frame is lower.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_mem_levelArc_notMem_boxes`
* `Canon.Sutured.Frame.Slides.IsSlid.exists_leadingLT_of_column`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The body is made of whole components of the discs off the screen. -/
theorem Frame.component_subset_body {T : Set N} {x : N} (hx : x ∈ F.body T) :
    connectedComponentIn (discSet P F.core F.disc \ T) x ⊆ F.body T := fun y hy => by
  obtain ⟨-, i, hi⟩ := hx
  exact ⟨connectedComponentIn_subset _ _ hy, i, connectedComponentIn_eq hy ▸ hi⟩

namespace Frame.Slides.IsSlid

/-- An arc at a level that passes one ray there leaves the boxes. -/
theorem exists_mem_levelArc_notMem_boxes (h : S.IsSlid F₂ G σ ψ φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hret : S.NoReturn) {b : S.Index} {m l : ℝ} (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b)
    (huniq : ∀ m' ∈ S.slopes b, S.point b m' (5 / 2, l) ∈ S.levelArc F₂ φ b m l → m' = m) :
    ((S.levelArc F₂ φ b m l ∩ P.edge) \ S.boxes).Nonempty := by
  by_contra hno
  obtain ⟨hp, hp1⟩ := connectedComponentIn_subset _ _ (h.point_mem_levelArc (hplanar b) hm hl)
  obtain ⟨α, hα⟩ := h.isTransversal.exists_arc_param h.isSheet hp hp1
  -- both ends would be in the inner strip of the ray
  have hmem : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 →
      (α t : N) ∈ S.levelArc F₂ φ b m l ∩ S.innerStrip b m ∩ P.edge := by
    intro t ht
    have hedge : (α t : N) ∈ P.edge := (hα t).2 ht
    obtain ⟨hd, h1⟩ := connectedComponentIn_subset _ _ (α t).2
    obtain ⟨b', hb'⟩ := mem_iUnion.1 (show (α t : N) ∈ S.boxes from
      by_contra fun hb => hno ⟨_, ⟨(α t).2, hedge⟩, hb⟩)
    obtain ⟨p, hp, hpe⟩ := hb'
    have he := S.isSlideChart b'
    have hp0 : p.2 = 0 :=
      (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 (hpe.symm ▸ hedge)
    obtain ⟨m', hm', hst, heq⟩ := h.exists_eq_point hp hp0.ge (hpe.symm ▸ hd)
    have hpt : S.point b' m' (p.1.im, p.2) = (α t : N) := by rw [point, heq, hpe]
    have ht52 : p.1.im ≤ 5 / 2 := by
      by_contra! hlt
      have h0 := (S.mem_levels_of_two_le hm' hst (by linarith)).1 (hpt ▸ h1)
      exact (S.level_mem_Ioc h0).1.ne' hp0
    have hW : (α t : N) ∈ S.innerStrip b' m' := ⟨_, ⟨hst, ht52⟩, hpt⟩
    obtain ⟨rfl, hA, -⟩ := h.exists_param_innerStrip hplanar hret hm hl hm' ⟨(α t).2, hW⟩
    rw [huniq m' hm' hA] at hW
    exact ⟨⟨(α t).2, hW⟩, hedge⟩
  have heq := h.levelArc_inter_innerStrip_subsingleton hplanar hret hm hl hm
    (hmem ⟨0, left_mem_Icc.2 zero_le_one⟩ (.inl rfl))
    (hmem ⟨1, right_mem_Icc.2 zero_le_one⟩ (.inr rfl))
  have := congrArg Subtype.val (α.injective (Subtype.ext heq))
  simp at this

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A point of a segment that is out of a screen from there up is in the body. -/
theorem point_mem_body (h : S.IsSlid F₂ G σ ψ φ) {b : S.Index} {m : ℝ} (hm : m ∈ S.slopes b)
    {T : Set N} (hT : T ⊆ φ ⁻¹' {1}) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ y ∈ Icc x 1, S.point b m (5 / 2, y) ∉ T) :
    S.point b m (5 / 2, x) ∈ F₂.body T := by
  have hI : Icc x 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hx.1
  obtain ⟨W, hW, hWs, -, hWa, w, hwW, j, -, hj⟩ := h.exists_preconnected_beyond hm
  have h1 : S.point b m (5 / 2, 1) ∈ W := hWa (mem_image_of_mem _
    ⟨S.mem_slidStrip ⟨zero_le_one, le_rfl⟩, by
      rw [(S.re_slidRay_of_two_le hm (by norm_num) 1).2]
      linarith [(S.top_mem_Ioo b).2]⟩)
  have hpre := IsPreconnected.union (S.point b m (5 / 2, 1))
    (mem_image_of_mem (fun y => S.point b m (5 / 2, y)) (right_mem_Icc.2 hx.2)) h1
    (S.isPreconnected_segment hm isPreconnected_Icc hI) hW
  have hsub : (fun y => S.point b m (5 / 2, y)) '' Icc x 1 ∪ W ⊆
      discSet P F₂.core F₂.disc \ T := by
    refine union_subset ?_ fun v hv => ⟨F₂.subset_discSet (h.disc_mem_discs hm) (hWs hv).1,
      fun hvT => (hWs hv).2 (hT hvT)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨h.point_mem hm (S.mem_slidStrip (hI hy)), hout y hy⟩
  have hxm := mem_union_left W (mem_image_of_mem (fun y => S.point b m (5 / 2, y))
    (left_mem_Icc.2 hx.2))
  exact ⟨hsub hxm, j, w, hpre.subset_connectedComponentIn hxm hsub (.inr hwW), hj⟩

/-- The arc at a level is in the closure of the body off a screen that stays at and below it. -/
theorem levelArc_subset_closure_body (h : S.IsSlid F₂ G σ ψ φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    {b : S.Index} {m l : ℝ} (hm : m ∈ S.slopes b) (hl : l ∈ S.levels b) {T : Set N}
    (hT : T ⊆ φ ⁻¹' {1}) (hout : ∀ y ∈ Ioc l 1, S.point b m (5 / 2, y) ∉ T) :
    S.levelArc F₂ φ b m l ⊆ closure (F₂.body T) := by
  intro v hv
  have hlI : l ∈ Icc (0 : ℝ) 1 := (S.level_mem_slidStrip (m := (0 : ℝ)) hl).2
  have hp := h.point_mem_levelArc (hplanar b) hm hl
  have hp1 : φ (S.point b m (5 / 2, l)) = 1 := (connectedComponentIn_subset _ _ hp).2
  have hD := h.disc_mem_discs hm
  set D := connectedComponentIn (discSet P F₂.core F₂.disc) (S.point b m (5 / 2, S.top b))
  have hpD : S.point b m (5 / 2, l) ∈ D := h.levelArc_subset hm hl hp
  have hl1 : l < 1 := (S.level_mem_Ioc hl).2.trans_lt (by linarith [(S.top_mem_Ioo b).2])
  obtain ⟨c, hc⟩ := (S.isSlideChart b).climbs
  have hcl := (h.eventually_climb hc hm hlI hp1).filter_mono (nhdsGT_le_nhdsNE l)
  obtain ⟨x₁, hx₁, hsign⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hcl.and (Ioc_mem_nhdsGT hl1))
  replace hsign : ∀ y ∈ Ioc l x₁, y ∈ Ioc l 1 ∧
      0 < c l * (φ (S.point b m (5 / 2, y))).im := fun y hy => by
    obtain ⟨h1, h2⟩ := hsign hy
    exact ⟨h2, by nlinarith [h1 ⟨hlI.1.trans h2.1.le, h2.2⟩, sub_pos.2 h2.1]⟩
  set u := S.point b m (5 / 2, x₁)
  have hseg : ∀ y ∈ Ioc l x₁,
      S.point b m (5 / 2, y) ∈ connectedComponentIn (D \ φ ⁻¹' {1}) u := fun y hy => by
    refine (S.isPreconnected_segment hm isPreconnected_Ioc fun w hw =>
      ⟨hlI.1.trans hw.1.le, (hsign w hw).1.2⟩).subset_connectedComponentIn
      (F := D \ φ ⁻¹' {1}) (mem_image_of_mem _ (right_mem_Ioc.2 hx₁)) ?_ (mem_image_of_mem _ hy)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨h.point_mem_disc hm (S.mem_slidStrip ⟨hlI.1.trans hw.1.le, (hsign w hw).1.2⟩),
      fun h1 => ?_⟩
    have := (hsign w hw).2
    simp [show φ (S.point b m (5 / 2, w)) = 1 from h1] at this
  have hub : u ∈ F₂.body T := by
    have hx := (hsign x₁ (right_mem_Ioc.2 hx₁)).1
    exact h.point_mem_body hm hT ⟨hlI.1.trans hx.1.le, hx.2⟩
      fun y hy => hout y ⟨hx.1.trans_le hy.1, hy.2⟩
  have hcom : connectedComponentIn (D \ φ ⁻¹' {1}) u ⊆ F₂.body T := fun w hw =>
    Frame.component_subset_body hub (connectedComponentIn_mono _
      (show D \ φ ⁻¹' {1} ⊆ discSet P F₂.core F₂.disc \ T from
        fun q hq => ⟨F₂.subset_discSet hD hq.1, fun hqT => hq.2 (hT hqT)⟩) hw)
  have hc0 : c l ≠ 0 := fun h0 => by
    have := (hsign x₁ (right_mem_Ioc.2 hx₁)).2
    simp [h0] at this
  have htend : Tendsto (fun y => S.point b m (5 / 2, y)) (𝓝[>] l)
      (𝓝 (S.point b m (5 / 2, l))) :=
    (((S.continuousOn_point hm).comp (by fun_prop) fun y hy => S.mem_slidStrip hy) l
      hlI).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hl1)
        fun y hy => ⟨hlI.1.trans hy.1.le, hy.2⟩))
  obtain ⟨hev, hfr⟩ := h.isTransversal.eventually_mem_side h.isSheet hD ⟨hpD, hp1⟩ hc0
    (htend.frequently (((eventually_of_mem (Ioc_mem_nhdsGT hx₁) fun y hy =>
      (⟨hseg y hy, (hsign y hy).2⟩ : S.point b m (5 / 2, y) ∈ _ ∧ _))).frequently))
    ((F₂.component_discSet_inter hD hpD hp1).le hv)
  exact mem_closure_iff_frequently.2 ((hfr.and_eventually hev).mono fun w hw =>
    hcom (hw.2 hw.1.1 hw.1.2))

/-- If a pocket reaches an arc at a level and, of the points of the rays at it, its piece reaches
only that of `m`, it holds the sheet from the arc to this point. -/
theorem point_mem_component_closure (h : S.IsSlid F₂ G σ ψ φ) (hφ : P.IsSheet φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    {b : S.Index} {m m₁ l : ℝ} (hm : m ∈ S.slopes b) (hm₁ : m₁ ∈ S.slopes b)
    (hl : l ∈ S.levels b) (hne : m₁ ≠ m) {z : N} {s τ : ℝ} {R : Set N}
    (hR : F₂.IsPocket φ z s τ R)
    (hoff : Disjoint (S.levelArc F₂ φ b m₁ l) (closure (F₂.openPiece φ z)))
    (honly : ∀ n ∈ S.slopes b, S.point b n (5 / 2, l) ∈ closure (F₂.openPiece φ z) → n = m)
    {q : N} (hq : q ∈ S.levelArc F₂ φ b m₁ l) (hqR : q ∈ closure R) :
    S.point b m (5 / 2, l) ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) q := by
  have hlI : l ∈ Icc (0 : ℝ) 1 := (S.level_mem_slidStrip (m := (0 : ℝ)) hl).2
  set K := F₂.openPiece φ z
  have hKS : closure K ⊆ discSet P F₂.core F₂.disc :=
    closure_minimal (fun y hy => (F₂.openPiece_subset φ _ hy).1) F₂.isCompact_discSet.isClosed
  have hstep : ∀ {U : Set N}, IsPreconnected U → U ⊆ P.sheet φ →
      Disjoint U (closure K) → (U ∩ closure R).Nonempty → U ⊆ closure R := by
    intro U hU hUs hUK ⟨w, hwU, hwR⟩ v hv
    refine (hU.mem_iff_of_eventually (fun a ha => ?_) hwU hv).1 hwR
    by_cases haR : a ∈ closure R
    · filter_upwards [nhdsWithin_le_nhds (hR.eventually_mem_closure_sheet hφ
        h.isTransversal haR (hUs ha).2 (disjoint_left.1 hUK ha)), self_mem_nhdsWithin]
        with c hc hcU
      exact iff_of_true (hc.2 ⟨(hUs hcU).1, by simp [show φ c = 1 from (hUs hcU).2]⟩) haR
    · filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds haR)] with c hc
      exact iff_of_false hc haR
  have hA₁ : S.levelArc F₂ φ b m₁ l ⊆ closure R := hstep isPreconnected_connectedComponentIn
    (fun v hv => ⟨(connectedComponentIn_subset _ _ hv).1.1.1,
      (connectedComponentIn_subset _ _ hv).2⟩) hoff ⟨q, hq, hqR⟩
  have hch := S.isSlideChart b
  set γ : ℝ → ℂ × ℝ := fun u => (⟨-((1 - u) * m₁ + u * m) * (5 / 2), 5 / 2⟩, l)
  have hγ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ slideBox (S.len b) ∧ (γ u).1.re ≤ 1 ∧
      -S.len b ≤ (γ u).1.re := fun u hu => by
    obtain ⟨h1, h1'⟩ := hch.slopes m₁ hm₁
    obtain ⟨h2, h2'⟩ := hch.slopes m hm
    have hlo : -S.len b ≤ (γ u).1.re := by
      show -S.len b ≤ -((1 - u) * m₁ + u * m) * (5 / 2)
      nlinarith [hu.1, hu.2]
    have hle : (γ u).1.re ≤ 0 := by
      show -((1 - u) * m₁ + u * m) * (5 / 2) ≤ 0
      nlinarith [hu.1, hu.2, mul_nonneg (sub_nonneg.2 hu.2) h1.le, mul_nonneg hu.1 h2.le]
    exact ⟨⟨abs_le.2 ⟨hlo, by linarith [hch.one_le]⟩, by norm_num [γ],
      abs_le.2 ⟨by linarith [hlI.1], hlI.2⟩⟩, by linarith, hlo⟩
  set Γ := (fun u => S.chart b (γ u)) '' Ico 0 1
  have hγc : ContinuousOn (fun u => S.chart b (γ u)) (Icc 0 1) :=
    (S.chart b).continuousOn.comp ((Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) continuous_const)).prodMk continuous_const).continuousOn
        fun u hu => hch.box_subset (hγ u hu).1
  have hΓs : ∀ u ∈ Icc (0 : ℝ) 1, S.chart b (γ u) ∈ P.sheet φ := fun u hu =>
    ⟨(hch.nonneg_iff (hγ u hu).1).2 hlI.1, (hch.sheet_iff _ (hγ u hu).1 hlI.1).2
      ((hch.levels l hlI _ ⟨(hγ u hu).2.2, (hγ u hu).2.1⟩).2 hl)⟩
  have hends : S.chart b (γ 0) = S.point b m₁ (5 / 2, l) ∧
      S.chart b (γ 1) = S.point b m (5 / 2, l) := by
    constructor <;>
      · rw [point, slidRay_of_two_le (by norm_num)]
        simp [γ]
  have hΓK : Disjoint Γ (closure K) := disjoint_left.2 fun w hw hwK => by
    obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨n, hn, -, heq⟩ :=
      h.exists_eq_point (hγ u (Ico_subset_Icc_self hu)).1 hlI.1 (hKS hwK)
    obtain rfl : n = m := honly n hn
      ((show S.point b n (5 / 2, l) = S.chart b (γ u) from congrArg _ heq) ▸ hwK)
    rw [slidRay_of_two_le (show (2 : ℝ) ≤ (γ u).1.im by norm_num [γ])] at heq
    have h' := congrArg (fun q : ℂ × ℝ => q.1.re) heq
    simp only [γ] at h'
    have : (1 - u) * (m₁ - n) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith [hu.2]
    · exact hne (by linarith)
  have hp₁ := h.point_mem_levelArc (hplanar b) hm₁ hl
  have hΓR : Γ ⊆ closure R := hstep
    (isPreconnected_Ico.image _ (hγc.mono Ico_subset_Icc_self))
    (image_subset_iff.2 fun u hu => hΓs u (Ico_subset_Icc_self hu)) hΓK
    ⟨_, mem_image_of_mem _ (left_mem_Ico.2 one_pos), hends.1 ▸ hA₁ hp₁⟩
  have hfull : (fun u => S.chart b (γ u)) '' Icc 0 1 ⊆ closure R ∩ φ ⁻¹' {1} := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, (hΓs u hu).2⟩
    refine closure_minimal hΓR isClosed_closure ?_
    exact (((hγc u hu).mono Ico_subset_Icc_self).mem_closure_image
      (by rwa [closure_Ico zero_ne_one]))
  have h0 := mem_image_of_mem (fun u => S.chart b (γ u)) (left_mem_Icc.2 (zero_le_one' ℝ))
  exact (IsPreconnected.union (S.point b m₁ (5 / 2, l)) hp₁ (hends.1 ▸ h0)
    isPreconnected_connectedComponentIn (isPreconnected_Icc.image _ hγc)
    ).subset_connectedComponentIn (.inl hq) (union_subset
      (show S.levelArc F₂ φ b m₁ l ⊆ closure R ∩ φ ⁻¹' {1} from fun v hv =>
        ⟨hA₁ hv, (connectedComponentIn_subset _ _ hv).2⟩) hfull)
    (.inr ⟨1, right_mem_Icc.2 zero_le_one, hends.2⟩)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A place of the mouths just beyond `y₀` on the box `b`. -/
private theorem exists_place (S : F.Slides φ) (b : S.Index) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc 1 (S.reach b)) :
    ∃ e : S.Index → ℝ, (∀ b', e b' ∈ Icc 1 (S.shift b' 0 - 1 / 4) ∧ e b' ∉ S.cuts b') ∧
      y₀ < e b ∧ (∀ c ∈ S.cuts b, c ≤ e b → c ≤ y₀) ∧ ∀ b' ≠ b, e b' = 1 := by
  classical
  have hright : ∀ b', S.reach b' < S.shift b' 0 - 1 / 2 := fun b' =>
    (S.isSlideChart b').right_lt (by norm_num)
  have hlim : y₀ < S.shift b 0 - 1 / 4 := by linarith [hy₀.2, hright b]
  have hev : ∀ᶠ e in 𝓝[>] y₀, e ≤ S.shift b 0 - 1 / 4 ∧
      ∀ c ∈ S.cuts b, c ≤ e → c ≤ y₀ := by
    refine Filter.Eventually.and (mem_of_superset (Ioc_mem_nhdsGT hlim) fun e he => he.2)
      ((eventually_all_finset _).2 fun c _ => ?_)
    by_cases hc : c ≤ y₀
    · exact .of_forall fun e _ => hc
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (not_le.1 hc))] with e he hce
      exact absurd hce he.not_ge
  obtain ⟨e₀, ⟨he₀L, he₀C⟩, he₀⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨update (fun _ => 1) b e₀, fun b' => ?_, by rwa [update_self],
    by rwa [update_self], fun b' hb => update_of_ne hb ..⟩
  have hcut : ∀ c ∈ S.cuts b', 1 < c := fun c hc =>
    ((S.isSlideChart b').sutures_between c hc).1
  by_cases hb : b' = b
  · subst hb
    rw [update_self]
    exact ⟨⟨hy₀.1.trans he₀.le, he₀L⟩, fun hc => (he₀C e₀ hc le_rfl).not_gt he₀⟩
  · rw [update_of_ne hb]
    exact ⟨⟨le_rfl, by linarith [hright b', (S.isSlideChart b').top_edge.1]⟩,
      fun hc => lt_irrefl _ (hcut 1 hc)⟩

variable [SigmaCompactSpace N]

/-- **A column of negative lines gives a lower frame.** -/
theorem exists_leadingLT_of_column [SimplyConnectedSpace N] (h : S.IsSlid F₂ G σ ψ φ)
    (hφ : P.IsSheet φ) (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hlab : Finset.univ.val.map F₂.label = Finset.univ.val.map F.label)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hret : S.NoReturn) (hslopes : ∀ b, (S.slopes b).Nonempty)
    {b : S.Index} {x₀ hi : ℝ}
    (hgap : 0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ ∀ x ∈ S.levels b, x ∉ Ico x₀ hi)
    {s τ : ℝ → ℝ} {R : ℝ → Set N}
    (hR : ∀ m ∈ S.slopes b, F₂.IsPocket φ (S.point b m (5 / 2, x₀)) (s m) (τ m) (R m))
    (hone : ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b, m' ≠ m →
      S.point b m' (5 / 2, x₀) ∉ F₂.openPiece φ (S.point b m (5 / 2, x₀)))
    (hcl : ∀ m ∈ S.slopes b, closure (R m) ∩ discSet P F₂.core F₂.disc ⊆
      ⋃ m' ∈ S.slopes b, closure (F₂.openPiece φ (S.point b m' (5 / 2, x₀))))
    (hpatch : ∀ m ∈ S.slopes b,
      ∀ z ∈ connectedComponentIn (closure (R m) ∩ φ ⁻¹' {1}) (S.point b m (5 / 2, hi)) ∩
          discSet P F₂.core F₂.disc,
        ∃ m' ∈ S.slopes b, z ∈ S.levelArc F₂ φ b m' hi)
    (hbelow : ∀ m ∈ S.slopes b, ((S.levelArc F₂ φ b m hi ∩ P.edge) \ S.boxes).Nonempty →
      ((S.belowSide F₂ φ b m hi ∩ P.sutures) \ S.boxes).Nonempty) :
    ∃ F' : Frame O P, Frame.LeadingLT O F'.leading F.leading := by
  obtain ⟨hx₀, hx₀hi, hhi, hlev⟩ := hgap
  have hhiI : hi ∈ Icc (0 : ℝ) 1 := (S.level_mem_slidStrip (m := (0 : ℝ)) hhi).2
  set z : ℝ → N := fun m => S.point b m (5 / 2, x₀)
  set K : ℝ → Set N := fun m => F₂.openPiece φ (z m)
  set A : ℝ → Set N := fun m => S.levelArc F₂ φ b m hi
  set Y : ℝ → Set N := fun m => S.belowSide F₂ φ b m hi
  have hclS : ∀ m, closure (K m) ⊆ discSet P F₂.core F₂.disc := fun m =>
    closure_minimal (fun y hy => (F₂.openPiece_subset φ _ hy).1) F₂.isCompact_discSet.isClosed
  -- the lines lie below the arcs at the level and reach them
  have hKY : ∀ m ∈ S.slopes b, closure (K m) ⊆ Y m ∪ A m := fun m hm =>
    (closure_mono (h.openPiece_subset_belowSide hplanar hret hm hhi hx₀ hx₀hi)).trans
      h.closure_belowSide_subset
  have hAK : ∀ m ∈ S.slopes b, A m ⊆ closure (K m) := fun m hm =>
    h.levelArc_subset_closure hplanar hm hhi hx₀ hx₀hi hlev
  have huniq : ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b, S.point b m' (5 / 2, hi) ∈ A m → m' = m :=
    fun m hm m' hm' hmem => by_contra fun hne' => hone m hm m' hm' hne'
      (h.point_mem_openPiece_of_mem_levelArc hplanar hm hm' hhi hx₀ hx₀hi hlev hmem)
  have hdisj : ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b, m ≠ m' →
      Disjoint (closure (K m)) (closure (K m')) := fun m hm m' hm' hne' =>
    (h.disjoint_closure_belowSide hplanar hret hm hhi hm'
      fun hmem => hne' (huniq m hm m' hm' hmem).symm).mono
      (closure_mono (h.openPiece_subset_belowSide hplanar hret hm hhi hx₀ hx₀hi))
      (closure_mono (h.openPiece_subset_belowSide hplanar hret hm' hhi hx₀ hx₀hi))
  -- the screen and the body
  set T : Set N := ⋃ m ∈ S.slopes b, closure (K m) ∩ φ ⁻¹' {1}
  have hTs : T ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} :=
    iUnion₂_subset fun m _ => inter_subset_inter_left _ (hclS m)
  have hAT : ∀ m ∈ S.slopes b, A m ⊆ T := fun m hm v hv =>
    mem_biUnion hm ⟨hAK m hm hv, (connectedComponentIn_subset _ _ hv).2⟩
  have hYQ : ∀ m ∈ S.slopes b, Disjoint (F₂.body T) (Y m) := fun m hm => by
    refine disjoint_left.2 fun v hv hvY => ?_
    obtain ⟨-, i, w, hw, hi'⟩ := hv
    refine h.core_notMem_belowSide hplanar hret hm hhi hi' ?_
    show w ∈ S.belowSide F₂ φ b m hi
    rw [belowSide, connectedComponentIn_eq hvY]
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right (hAT m hm)) hw
  have hQY : ∀ m ∈ S.slopes b, Disjoint (closure (F₂.body T)) (Y m) := fun m hm => by
    refine disjoint_left.2 fun v hv hvY => ?_
    obtain ⟨w, hw, hwQ⟩ := mem_closure_iff_nhds.1 hv _
      (Frame.eventually_mem_component_discSet h.isClosed_levelArc (S.point b m (5 / 2, 0))
        (connectedComponentIn_subset _ _ hvY))
    exact disjoint_left.1 (hYQ m hm) hwQ ((hw hwQ.1.1).2 hvY)
  have hAQ : ∀ m ∈ S.slopes b, A m ⊆ closure (F₂.body T) := fun m hm => by
    refine h.levelArc_subset_closure_body hplanar hm hhi (fun v hv => (hTs hv).2) fun y hy hyT => ?_
    obtain ⟨m', hm', hy', -⟩ := mem_iUnion₂.1 hyT
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hhiI.1.trans hy.1.le, hy.2⟩
    rcases hKY m' hm' hy' with hy'' | hy''
    · exact (h.eq_of_point_mem_belowSide hplanar hret hm' hhi hm hyI hy'').2.1.not_gt hy.1
    · exact hy.1.ne' (h.eq_of_point_mem_levelArc hplanar hret hm' hhi hm hyI hy'').2
  -- where the mouth goes
  obtain ⟨y₀, hy₀, hsides⟩ := h.exists_bottomSides hplanar hret hhi
  obtain ⟨e, he, hy₀e, he₀C, hene⟩ := exists_place S b hy₀
  -- on the bottom from there on no line ends
  have hbottom : ∀ b', ∀ p ∈ slideBox (S.len b'), p.2 = 0 → e b' ≤ p.1.re →
      S.chart b' p ∈ discSet P F₂.core F₂.disc → ∀ m ∈ S.slopes b,
      S.chart b' p ∉ closure (K m) := by
    intro b' p hp hp0 hre hd m hm hmem
    obtain ⟨m', hm', hst, heq⟩ := h.exists_eq_point hp hp0.ge hd
    rw [hp0] at hst heq
    have ht : p.1.im ≤ 5 / 2 := by
      by_contra! hlt
      have := (S.re_slidRay_of_two_le hm' (t := p.1.im) (by linarith) 0).1
      rw [heq] at this
      linarith [(he b').1.1]
    refine (hsides m hm).2.2 b' m' hm' p.1.im ht hst (fun hb => ?_) ?_
    · subst hb
      rw [heq]
      exact hy₀e.trans_le hre
    · rw [show S.point b' m' (p.1.im, 0) = S.chart b' p from congrArg _ heq]
      exact hKY m hm hmem
  have hkept : ∀ m ∈ S.slopes b, Disjoint (closure (R m)) (S.column e ∩ P.edge) := fun m hm => by
    refine h.disjoint_closure_column hφ hslopes (fun b' => (he b').1) (hR m hm) ?_
    refine disjoint_left.2 fun w hw hwc => ?_
    obtain ⟨b', p, ⟨hp, hre, -⟩, rfl⟩ := mem_iUnion.1 hwc.1
    obtain ⟨m', hm', hw'⟩ := mem_iUnion₂.1 (hcl m hm hw)
    have he' := S.isSlideChart b'
    exact hbottom b' p hp ((he'.isLevelChart.eq_zero_iff _ (he'.box_subset hp)).1 hwc.2) hre hw.2
      m' hm' hw'
  -- the arc at the level is an end of the body only in the patches of the column
  have hsep : ∀ m ∈ S.slopes b, ∀ x ∈ closure (R m) ∩ φ ⁻¹' {1},
      (connectedComponentIn (closure (R m) ∩ φ ⁻¹' {1}) x ∩ closure (F₂.body T)).Nonempty →
      connectedComponentIn (closure (R m) ∩ φ ⁻¹' {1}) x ∩ discSet P F₂.core F₂.disc ⊆
        closure (F₂.body T) := by
    intro m hm x _ ⟨q, hqC, hqQ⟩
    obtain ⟨hqR, -⟩ := connectedComponentIn_subset _ _ hqC
    have hqd : q ∈ discSet P F₂.core F₂.disc :=
      closure_minimal (fun v hv => hv.1.1) F₂.isCompact_discSet.isClosed hqQ
    obtain ⟨m₁, hm₁, hq⟩ := mem_iUnion₂.1 (hcl m hm ⟨hqR, hqd⟩)
    have hqA : q ∈ A m₁ := (hKY m₁ hm₁ hq).resolve_left (disjoint_left.1 (hQY m₁ hm₁) hqQ)
    suffices heq : connectedComponentIn (closure (R m) ∩ φ ⁻¹' {1}) x =
        connectedComponentIn (closure (R m) ∩ φ ⁻¹' {1}) (S.point b m (5 / 2, hi)) by
      rintro v hv
      obtain ⟨m', hm', hv'⟩ := hpatch m hm v (heq ▸ hv)
      exact hAQ m' hm' hv'
    rw [connectedComponentIn_eq hqC]
    refine connectedComponentIn_eq ?_
    have hp : S.point b m (5 / 2, hi) ∈ A m := h.point_mem_levelArc (hplanar b) hm hhi
    by_cases hm₁m : m₁ = m
    · subst hm₁m
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hqA
        (show A m₁ ⊆ closure (R m₁) ∩ φ ⁻¹' {1} from fun v hv =>
          ⟨(hR m₁ hm₁).closure_piece_subset hφ (hAK m₁ hm₁ hv),
            (connectedComponentIn_subset _ _ hv).2⟩) hp
    refine h.point_mem_component_closure hφ hplanar hm hm₁ hhi hm₁m (hR m hm)
      ((hdisj m₁ hm₁ m hm hm₁m).mono_left (hAK m₁ hm₁)) (fun n hn hn' => ?_) hqA hqR
    rcases hKY m hm hn' with hw | hw
    · exact ((h.eq_of_point_mem_belowSide hplanar hret hm hhi hn hhiI hw).2.1.false).elim
    · exact huniq m hm n hn hw
  -- the cascade
  have hcas : F₂.IsCascade φ (S.slopes b) z s τ R (S.column e ∩ P.edge) ∅ T (F₂.body T) := by
    refine ⟨hR, hdisj, hcl, fun m hm => disjoint_union_left.2
      ⟨(hkept m hm).mono_left ((hR m hm).closure_piece_subset hφ),
        (hkept m hm).mono_left inter_subset_left⟩,
      fun y hy => h.exists_core_of_mem_column (fun b' => (he b').1.1) hy, hTs,
      (S.slopes b).finite_toSet.isClosed_biUnion fun m _ =>
        isClosed_closure.inter (isClosed_singleton.preimage hφ.contMDiff.continuous),
      fun x hx => ?_, empty_subset _, fun m hm => subset_biUnion_of_mem (u := fun m =>
        closure (K m) ∩ φ ⁻¹' {1}) hm, ?_, subset_rfl, fun x hx => hx.1,
      fun x hx => Frame.component_subset_body hx, fun m hm hQ => ?_, hsep⟩
    · obtain ⟨m, hm, hxK, hx1⟩ := mem_iUnion₂.1 hx
      filter_upwards [h.isTransversal.eventually_mem_arc hφ (hclS m hxK) hx1] with y hy hyd hy1
      exact mem_biUnion hm ⟨h.isTransversal.component_subset_closure_openPiece hφ hxK hx1
        (hy hyd hy1), hy1⟩
    · exact (iUnion₂_mono fun m _ => inter_subset_left).trans subset_union_right
    · exact disjoint_left.1 (hYQ m hm) hQ
        (h.point_mem_belowSide hplanar hret hm hhi ⟨hx₀.le, hx₀hi⟩)
  refine h.exists_leadingLT_of_cascade hN hm hP hne hE hchild hinc hcas he hlab ?_ ?_ ?_
  · -- crossings in the boxes left of the place are below the arcs
    rintro w ⟨⟨hwQ, hws⟩, hwB⟩
    obtain ⟨b', p, hp, rfl⟩ := mem_iUnion.1 hwB
    have he' := S.isSlideChart b'
    have hp0 : p.2 = 0 := (he'.isLevelChart.eq_zero_iff _ (he'.box_subset hp)).1 hws.1
    obtain ⟨m', hm', hst, heq⟩ := h.exists_eq_point hp hp0.ge hwQ.1.1
    rw [hp0] at hst heq
    have hcut := (he'.suture_iff p hp hp0).1 hws.2
    have hhigh : p.1.re ≤ S.shift b' 0 + 1 / 2 := by
      have := (he'.slidRay_mem hm' hst).2.2.2
      rw [heq] at this
      linarith
    refine mem_iUnion.2 ⟨b', mem_image_of_mem _ ⟨hp, not_lt.1 fun hlt => ?_, hhigh⟩⟩
    obtain rfl : b' = b := by
      by_contra hb
      rw [hene b' hb] at hlt
      linarith [(he'.sutures_between _ hcut).1]
    have hle : p.1.re ≤ y₀ := he₀C _ hcut hlt.le
    have ht : p.1.im ≤ 5 / 2 := by
      by_contra! hlt'
      have := (S.re_slidRay_of_two_le hm' (t := p.1.im) (by linarith) 0).1
      rw [heq] at this
      linarith [(he'.sutures_between _ hcut).1]
    have hpt : S.point b' m' (p.1.im, 0) = S.chart b' p := congrArg _ heq
    rcases hle.lt_or_eq with hlt' | heq'
    · exact disjoint_left.1 (hYQ m' hm') hwQ
        (hpt ▸ (hsides m' hm').1 p.1.im ht hst (by rwa [heq]))
    · exact hwQ.1.2 (hAT m' hm' (hpt ▸ (hsides m' hm').2.1 p.1.im hst (by rwa [heq])))
  · rintro w ⟨⟨hwd, i, y, hy, hi'⟩, -⟩
    exact mem_sUnion.2 ⟨_, ⟨mem_image_of_mem _ hwd.1, i, y,
      connectedComponentIn_mono _ sdiff_subset hy, hi'⟩, mem_connectedComponentIn hwd.1⟩
  · obtain ⟨m₀, hm₀⟩ := hslopes b
    obtain ⟨q, ⟨hqY, hqs⟩, hqB⟩ := hbelow m₀ hm₀
      (h.exists_mem_levelArc_notMem_boxes hplanar hret hm₀ hhi (huniq m₀ hm₀))
    obtain ⟨W, -, hWs, -, -, w, hwW, j, -, hj⟩ := h.exists_preconnected_beyond hm₀
    exact ⟨q, ⟨⟨mem_sUnion.2 ⟨_, ⟨h.disc_mem_discs hm₀, j, w, (hWs hwW).1, hj⟩,
      h.belowSide_subset hm₀ hqY⟩, hqs⟩, hqB⟩, fun hqQ => disjoint_left.1 (hYQ m₀ hm₀) hqQ hqY⟩

end Frame.Slides.IsSlid

end Canon.Sutured

end
