import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Shadow
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Composite

/-!
# String links form a monoid under composition

Turning the cylinder upside down exchanges the factors of a composition, so the trivial string
link is also a right unit. Composition is associative: an increasing change of height carries the
bracketing `((a b) c)` into the bracketing `(a (b c))`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open Real (smoothTransition)

namespace Canon.SurfaceStringLink

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ}
  {x : Fin n → S}

/-! ### Turning upside down -/

/-- A string link turned upside down, each arc run backwards. -/
def flipped (hx : ∀ i, I.IsInteriorPoint (x i)) (γ : SurfaceStringLink I x) :
    SurfaceStringLink I x :=
  ⟨⟨fun i => i.elim0, fun i t => flipPoint (γ.arcs i (1 - t)),
      ((isLinkFamily_const γ).flip hx).link 0⟩,
    fun i => ((isLinkFamily_const γ).flip hx).start i 0,
    fun i => ((isLinkFamily_const γ).flip hx).finish i 0⟩

lemma flipped_arc (hx : ∀ i, I.IsInteriorPoint (x i)) (γ : SurfaceStringLink I x) (i : Fin n)
    (t : ℝ) : (γ.flipped hx).toProperLink.arc i t = flipPoint (γ.arcs i (1 - t)) := rfl

lemma image_flipped (hx : ∀ i, I.IsInteriorPoint (x i)) (γ : SurfaceStringLink I x) (i : Fin n) :
    (γ.flipped hx).toProperLink.arc i '' Icc 0 1 =
      flipPoint '' (γ.toProperLink.arc i '' Icc 0 1) := by
  conv_rhs => rw [show Icc (0 : ℝ) 1 = (fun t => 1 - t) '' Icc 0 1 by simp]
  rw [image_image, image_image]
  rfl

/-- Isotopic string links stay isotopic upside down. -/
theorem IsIsotopic.flipped (hx : ∀ i, I.IsInteriorPoint (x i)) {γ γ' : SurfaceStringLink I x}
    (h : γ.IsIsotopic γ') : (γ.flipped hx).IsIsotopic (γ'.flipped hx) := by
  obtain ⟨Ψ, hΨ, e⟩ := joined_of_isIsotopic h
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact isIsotopic_of_joined ⟨_, hΨ.flip hx, fun i t ht =>
    ⟨congrArg flipPoint (e i _ (hm t ht)).1, congrArg flipPoint (e i _ (hm t ht)).2⟩⟩

/-- A link that is straight near its ends is so upside down. -/
theorem IsStraightNearEnds.flipped (hx : ∀ i, I.IsInteriorPoint (x i))
    {γ : SurfaceStringLink I x} (h : γ.IsStraightNearEnds) :
    (γ.flipped hx).IsStraightNearEnds := by
  have hrev : ∀ a : ℝ, Tendsto (fun t : ℝ => 1 - t) (𝓝[Icc 0 1] a) (𝓝[Icc 0 1] (1 - a)) :=
    fun a => (by fun_prop : Continuous fun t : ℝ => 1 - t).continuousWithinAt.tendsto_nhdsWithin
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have back : ∀ {i} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      γ.toProperLink.arc i (1 - t) = (x i, projIcc 0 1 zero_le_one (1 - t)) →
      (γ.flipped hx).toProperLink.arc i t = (x i, projIcc 0 1 zero_le_one t) := by
    intro i t ht e
    show flipPoint (γ.toProperLink.arc i (1 - t)) = _
    rw [e]
    show flipPoint (cylinderPoint (x i) (1 - t)) = _
    rw [flipPoint_cylinderPoint _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
    rfl
  intro i
  constructor
  · filter_upwards [self_mem_nhdsWithin,
      (by simpa using hrev 0 : Tendsto _ _ (𝓝[Icc (0 : ℝ) 1] 1)).eventually (h i).2] with t ht e
      using back ht e
  · filter_upwards [self_mem_nhdsWithin,
      (by simpa using hrev 1 : Tendsto _ _ (𝓝[Icc (0 : ℝ) 1] 0)).eventually (h i).1] with t ht e
      using back ht e

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] in
lemma flipPoint_lowerHalf (q : S × unitInterval) :
    flipPoint (lowerHalf q) = upperHalf (flipPoint q) := by
  rw [flipPoint, lowerHalf_height, upperHalf_eq, flipPoint, cylinderPoint_height _
    ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩]
  exact congrArg (cylinderPoint _) (by ring)

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] in
lemma flipPoint_upperHalf (q : S × unitInterval) :
    flipPoint (upperHalf q) = lowerHalf (flipPoint q) := by
  rw [flipPoint, upperHalf_height, lowerHalf_eq, flipPoint, cylinderPoint_height _
    ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩]
  exact congrArg (cylinderPoint _) (by ring)

/-- Turning upside down exchanges the factors of a composition. -/
theorem IsComposite.flipped (hx : ∀ i, I.IsInteriorPoint (x i))
    {γ γ' γ'' : SurfaceStringLink I x} (h : IsComposite γ γ' γ'') :
    IsComposite (γ'.flipped hx) (γ.flipped hx) (γ''.flipped hx) := by
  obtain ⟨g, g', g'', hg, hg', hg'', sg, sg', e⟩ := h
  refine ⟨g'.flipped hx, g.flipped hx, g''.flipped hx, hg'.flipped hx, hg.flipped hx,
    hg''.flipped hx, sg'.flipped hx, sg.flipped hx, fun i => ?_⟩
  simp only [image_flipped, e i, image_union, image_image, flipPoint_lowerHalf,
    flipPoint_upperHalf]
  exact union_comm _ _

/-- The trivial string link is a right unit of composition. -/
theorem IsTrivial.isComposite_right (hx : ∀ i, I.IsInteriorPoint (x i))
    (hxi : Function.Injective x) {e : SurfaceStringLink I x} (he : e.IsTrivial)
    (γ : SurfaceStringLink I x) : IsComposite γ e γ := by
  have he' : (e.flipped hx).IsTrivial := fun i t ht => by
    rw [flipped_arc, show e.arcs i (1 - t) = cylinderPoint (x i) (1 - t) from
      he i ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      flipPoint_cylinderPoint _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]
    rfl
  have hγ : γ.IsIsotopic ((γ.flipped hx).flipped hx) :=
    isIsotopic_of_joined ⟨_, isLinkFamily_const γ, fun i t _ => ⟨rfl, by
      show γ.arcs i t = flipPoint ((γ.flipped hx).toProperLink.arc i (1 - t))
      rw [flipped_arc, flipPoint_flipPoint, sub_sub_cancel]⟩⟩
  obtain ⟨g, g', g'', hg, hg', hg'', hs⟩ := (he.isComposite_left hx hxi (γ.flipped hx)).flipped hx
  exact ⟨g, g', g'', hγ.trans _ _ _ hg, (he.isIsotopic he').trans _ _ _ hg',
    hγ.trans _ _ _ hg'', hs⟩

/-! ### Associativity -/

/-- A link straight from `1 - η` on does not come near the top before, within some amount. -/
theorem exists_top_gap (hx : ∀ i, I.IsInteriorPoint (x i)) (g : SurfaceStringLink I x) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ d > (0 : ℝ), d ≤ η ∧ ∀ i, ∀ t ∈ Icc 0 (1 - η), ((g.arcs i t).2 : ℝ) ≤ 1 - d := by
  obtain ⟨d, hd, hdη, h⟩ := exists_bottom_gap hx (g.flipped hx) hη hη1
  refine ⟨d, hd, hdη, fun i t ht => ?_⟩
  have := h i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [show (g.flipped hx).arcs i (1 - t) = flipPoint (g.arcs i (1 - (1 - t))) from rfl,
    sub_sub_cancel, flipPoint, cylinderPoint_height _ ⟨by linarith [(g.arcs i t).2.2.2],
      by linarith [(g.arcs i t).2.2.1]⟩] at this
  linarith

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] in
/-- Two increasing changes of height that agree outside a straight piece at the top move an arc
to the same set. -/
theorem image_heightChange_eq {γ : ℝ → S × unitInterval} {p : S} {η r : ℝ} {f f' : ℝ → ℝ}
    (hr : 0 < r) (hrη : r ≤ η) (hη : η ≤ 1)
    (hstr : ∀ t ∈ Icc (1 - η) 1, γ t = cylinderPoint p t)
    (hgap : ∀ t ∈ Icc 0 (1 - η), ((γ t).2 : ℝ) ≤ 1 - r)
    (heq : ∀ a ∈ Icc 0 (1 - r), f a = f' a) (h1 : f 1 = f' 1)
    (hf : ContinuousOn f (Icc 0 1)) (hfm : MonotoneOn f (Icc 0 1))
    (hf' : ContinuousOn f' (Icc 0 1)) (hf'm : MonotoneOn f' (Icc 0 1)) :
    (fun q : S × unitInterval => cylinderPoint q.1 (f q.2)) '' (γ '' Icc 0 1) =
      (fun q : S × unitInterval => cylinderPoint q.1 (f' q.2)) '' (γ '' Icc 0 1) := by
  have hsub : Icc (1 - r) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hI : f '' Icc (1 - r) 1 = f' '' Icc (1 - r) 1 := by
    rw [(hf.mono hsub).image_Icc_of_monotoneOn (by linarith) (hfm.mono hsub),
      (hf'.mono hsub).image_Icc_of_monotoneOn (by linarith) (hf'm.mono hsub), h1,
      heq _ ⟨by linarith, le_rfl⟩]
  have aux : ∀ u v : ℝ → ℝ, (∀ a ∈ Icc 0 (1 - r), u a = v a) →
      u '' Icc (1 - r) 1 = v '' Icc (1 - r) 1 →
      (fun q : S × unitInterval => cylinderPoint q.1 (u q.2)) '' (γ '' Icc 0 1) ⊆
        (fun q : S × unitInterval => cylinderPoint q.1 (v q.2)) '' (γ '' Icc 0 1) := by
    rintro u v huv hI _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    by_cases hh : ((γ t).2 : ℝ) ≤ 1 - r
    · exact ⟨_, mem_image_of_mem γ ht, congrArg (cylinderPoint _) (huv _ ⟨(γ t).2.2.1, hh⟩).symm⟩
    · have hts : t ∈ Icc (1 - η) 1 := ⟨le_of_lt (lt_of_not_ge fun h => hh (hgap t ⟨ht.1, h⟩)),
        ht.2⟩
      rw [hstr t hts, cylinderPoint_height _ ht] at hh
      obtain ⟨s, hs, hsv⟩ := hI.le (mem_image_of_mem u ⟨(not_le.1 hh).le, ht.2⟩)
      refine ⟨_, mem_image_of_mem γ (hsub hs), ?_⟩
      simp only [hstr s ⟨by linarith [hs.1], hs.2⟩, hstr t hts, cylinderPoint_fst,
        cylinderPoint_height _ ht, cylinderPoint_height _ (hsub hs), hsv]
  exact (aux f f' heq hI).antisymm (aux f' f (fun a ha => (heq a ha).symm) hI.symm)

/-- The step at `e` of width `d`, from `0` up to `e - d` to `1` from `e` on. -/
def step (d e a : ℝ) : ℝ := smoothTransition ((a - e) / d + 1)

/-- The change of height from the identity to the map that takes `[0, 1/4]`, `[1/4, 1/2]` and
`[1/2, 1]` to `[0, 1/2]`, `[1/2, 3/4]` and `[3/4, 1]`, rounded just below the two corners. -/
def rebracket (d c a : ℝ) : ℝ :=
  a + c * (a - (a - 1 / 4) * step d (1 / 4) a - (a - 1 / 2) * step d (1 / 2) a / 2)

lemma contDiff_step (d e : ℝ) : ContDiff ℝ ∞ (step d e) :=
  smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).div_const d).add contDiff_const)

lemma step_eq_zero {d e a : ℝ} (hd : 0 < d) (h : a ≤ e - d) : step d e a = 0 :=
  smoothTransition.zero_of_nonpos (by
    rw [show (a - e) / d + 1 = (a - e + d) / d by field_simp]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

lemma step_eq_one {d e a : ℝ} (hd : 0 < d) (h : e ≤ a) : step d e a = 1 :=
  smoothTransition.one_of_one_le (by
    have : 0 ≤ (a - e) / d := div_nonneg (by linarith) hd.le
    linarith)

lemma mul_deriv_step_nonpos {d e : ℝ} (hd : 0 < d) (a : ℝ) : (a - e) * deriv (step d e) a ≤ 0 := by
  rcases le_or_gt a e with h | h
  · refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (Monotone.deriv_nonneg fun u v huv => ?_)
    exact smoothTransition.monotone (by gcongr)
  · have : step d e =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds h] with b hb using step_eq_one hd hb.le
    simp [this.deriv_eq]

lemma deriv_rebracket_pos {d c : ℝ} (hd : 0 < d) (hc : c ∈ Icc (0 : ℝ) 1) (a : ℝ) :
    0 < deriv (rebracket d c) a := by
  have hd' : ∀ e, HasDerivAt (step d e) (deriv (step d e) a) a := fun e =>
    ((contDiff_step d e).differentiable (by simp) a).hasDerivAt
  have h : HasDerivAt (rebracket d c)
      (1 + c * (1 - (1 * step d (1 / 4) a + (a - 1 / 4) * deriv (step d (1 / 4)) a) -
        (1 * step d (1 / 2) a + (a - 1 / 2) * deriv (step d (1 / 2)) a) / 2)) a :=
    (hasDerivAt_id a).add ((((hasDerivAt_id a).sub
      (((hasDerivAt_id a).sub_const _).mul (hd' _))).sub
        ((((hasDerivAt_id a).sub_const _).mul (hd' _)).div_const 2)).const_mul c)
  rw [h.deriv]
  have h1 := mul_deriv_step_nonpos (e := 1 / 4) hd a
  have h2 := mul_deriv_step_nonpos (e := 1 / 2) hd a
  have h3 : step d (1 / 4) a ≤ 1 := smoothTransition.le_one _
  have h4 : step d (1 / 2) a ≤ 1 := smoothTransition.le_one _
  nlinarith [hc.1, hc.2]

/-- Composition is associative up to isotopy. -/
theorem IsComposite.assoc (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Function.Injective x)
    {γ₁ γ₂ γ₃ γ₁₂ γ₂₃ P Q : SurfaceStringLink I x} (h₁₂ : IsComposite γ₁ γ₂ γ₁₂)
    (hP : IsComposite γ₁₂ γ₃ P) (h₂₃ : IsComposite γ₂ γ₃ γ₂₃) (hQ : IsComposite γ₁ γ₂₃ Q) :
    P.IsIsotopic Q := by
  obtain ⟨g, hg, sg⟩ := exists_isStraightNearEnds hx hxi γ₁
  obtain ⟨g', hg', sg'⟩ := exists_isStraightNearEnds hx hxi γ₂
  obtain ⟨g'', hg'', sg''⟩ := exists_isStraightNearEnds hx hxi γ₃
  obtain ⟨T, eT, iT⟩ := exists_stack hx g g' sg sg'
  obtain ⟨T', eT', iT'⟩ := exists_stack hx g' g'' sg' sg''
  have sT : ∀ {u v U : SurfaceStringLink I x}, u.IsStraightNearEnds → v.IsStraightNearEnds →
      (∀ i, EqOn (U.arcs i) (stackArc u.arcs v.arcs i) (Icc 0 1)) → U.IsStraightNearEnds := by
    intro u v U su sv eU i
    obtain ⟨η, hη, -, hb, -⟩ := exists_straight_of_isStraightNearEnds (γ := u.arcs) su
    obtain ⟨η', hη', -, -, ht'⟩ := exists_straight_of_isStraightNearEnds (γ := v.arcs) sv
    constructor
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
        (show (0 : ℝ) < min (η / 2) (1 / 2) from lt_min (by linarith) (by norm_num)))] with t ht hlt
      have h1 := hlt.trans_le (min_le_left _ _)
      have h2 := hlt.trans_le (min_le_right _ _)
      show U.arcs i t = cylinderPoint (x i) t
      rw [eU i ht, stackArc, if_pos h2.le, hb i _ ⟨by linarith [ht.1], by linarith⟩, lowerHalf_eq,
        cylinderPoint_fst, cylinderPoint_height _ ⟨by linarith [ht.1], by linarith⟩,
        mul_div_cancel_left₀ _ two_ne_zero]
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds
        (show max (1 - η' / 2) (1 / 2) < (1 : ℝ) from max_lt (by linarith) (by norm_num)))]
        with t ht hlt
      have h1 := (le_max_left _ _).trans_lt hlt
      have h2 := (le_max_right _ _).trans_lt hlt
      show U.arcs i t = cylinderPoint (x i) t
      rw [eU i ht, stackArc, if_neg (not_le.2 h2),
        ht' i _ ⟨by linarith, by linarith [ht.2]⟩, upperHalf_eq, cylinderPoint_fst,
        cylinderPoint_height _ ⟨by linarith, by linarith [ht.2]⟩]
      exact congrArg (cylinderPoint _) (by ring)
  obtain ⟨A, -, iA⟩ := exists_stack hx T g'' (sT sg sg' eT) sg''
  obtain ⟨B, -, iB⟩ := exists_stack hx g T' sg (sT sg' sg'' eT')
  have hT : γ₁₂.IsIsotopic T :=
    h₁₂.isIsotopic hx hxi ⟨g, g', T, .refl _, .refl _, .refl _, sg, sg', iT⟩ hg hg'
  have hT' : γ₂₃.IsIsotopic T' :=
    h₂₃.isIsotopic hx hxi ⟨g', g'', T', .refl _, .refl _, .refl _, sg', sg'', iT'⟩ hg' hg''
  have hPA : P.IsIsotopic A := hP.isIsotopic hx hxi
    ⟨T, g'', A, .refl _, .refl _, .refl _, sT sg sg' eT, sg'', iA⟩ hT hg''
  have hQB : Q.IsIsotopic B := hQ.isIsotopic hx hxi
    ⟨g, T', B, .refl _, .refl _, .refl _, sg, sT sg' sg'' eT', iB⟩ hg hT'
  obtain ⟨η, hη, hη2, -, ht⟩ := exists_straight_of_isStraightNearEnds (γ := g.arcs) sg
  obtain ⟨η', hη', hη'2, -, ht'⟩ := exists_straight_of_isStraightNearEnds (γ := g'.arcs) sg'
  obtain ⟨r, hr, hrη, hgap⟩ := exists_top_gap hx g hη (by linarith)
  obtain ⟨r', hr', hrη', hgap'⟩ := exists_top_gap hx g' hη' (by linarith)
  set m := min r r'
  have hm : 0 < m := lt_min hr hr'
  have hmr : m ≤ r := min_le_left r r'
  have hmr' : m ≤ r' := min_le_right r r'
  set d := m / 4
  have hd : 0 < d := by positivity
  have hdm : 4 * d = m := by ring
  have hd8 : d ≤ 1 / 8 := by linarith
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => rebracket d q.1 q.2 :=
    contDiff_snd.add (contDiff_fst.mul ((contDiff_snd.sub ((contDiff_snd.sub contDiff_const).mul
      ((contDiff_step d _).comp contDiff_snd))).sub (((contDiff_snd.sub contDiff_const).mul
        ((contDiff_step d _).comp contDiff_snd)).div_const 2)))
  obtain ⟨G, hAG, hG⟩ := exists_heightChange hx A hφ (fun a => by simp [rebracket])
    (fun c => by
      simp only [rebracket, step_eq_zero hd (show (0 : ℝ) ≤ 1 / 4 - d by linarith),
        step_eq_zero hd (show (0 : ℝ) ≤ 1 / 2 - d by linarith)]
      ring)
    (fun c => by
      simp only [rebracket, step_eq_one hd (show (1 / 4 : ℝ) ≤ 1 by norm_num),
        step_eq_one hd (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
      ring)
    fun c hc a _ => deriv_rebracket_pos hd hc a
  set φ := rebracket d 1
  have hφlo : ∀ a, a ≤ 1 / 4 - d → φ a = 2 * a := fun a ha => by
    simp only [φ, rebracket, step_eq_zero hd ha, step_eq_zero hd (show a ≤ 1 / 2 - d by linarith)]
    ring
  have hφmid : ∀ a, 1 / 4 ≤ a → a ≤ 1 / 2 - d → φ a = a + 1 / 4 := fun a ha ha' => by
    simp only [φ, rebracket, step_eq_one hd ha, step_eq_zero hd ha']
    ring
  have hφhi : ∀ a, 1 / 2 ≤ a → φ a = (1 + a) / 2 := fun a ha => by
    simp only [φ, rebracket, step_eq_one hd ha, step_eq_one hd (show 1 / 4 ≤ a by linarith)]
    ring
  have hcont : Continuous φ := (hφ.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hmono : Monotone φ :=
    (strictMono_of_deriv_pos fun a => deriv_rebracket_pos hd ⟨zero_le_one, le_rfl⟩ a).monotone
  have hlh : ∀ q : S × unitInterval, lowerHalf q = cylinderPoint q.1 (id (q.2 : ℝ) / 2) :=
    fun _ => rfl
  have hGB : G.IsIsotopic B := by
    refine ProperLink.isIsotopic_of_range_eq (fun i => i.elim0) fun i =>
      ⟨?_, (G.arc_zero i).trans (B.arc_zero i).symm, (G.arc_one i).trans (B.arc_one i).symm⟩
    have hF : G.toProperLink.arc i '' Icc 0 1 = (fun q : S × unitInterval =>
        cylinderPoint q.1 (φ q.2)) '' (A.toProperLink.arc i '' Icc 0 1) := by
      rw [image_image]; exact image_congr fun t _ => hG i t
    have key : ∀ q : S × unitInterval,
        cylinderPoint (lowerHalf (lowerHalf q)).1 (φ (lowerHalf (lowerHalf q)).2) =
            cylinderPoint q.1 (φ ((q.2 : ℝ) / 4)) ∧
          cylinderPoint (lowerHalf (upperHalf q)).1 (φ (lowerHalf (upperHalf q)).2) =
            cylinderPoint q.1 (φ ((1 + (q.2 : ℝ)) / 4)) ∧
          cylinderPoint (upperHalf q).1 (φ (upperHalf q).2) = upperHalf (upperHalf q) ∧
          upperHalf (lowerHalf q) = cylinderPoint q.1 ((2 + (q.2 : ℝ)) / 4) := fun q => by
      simp only [lowerHalf_height, upperHalf_height]
      refine ⟨congrArg (fun a => cylinderPoint q.1 (φ a)) (by ring),
        congrArg (fun a => cylinderPoint q.1 (φ a)) (by ring), ?_, ?_⟩
      · rw [hφhi _ (by linarith [q.2.2.1]), upperHalf_eq (upperHalf q), upperHalf_height]
      · rw [upperHalf_eq, lowerHalf_height]
        exact congrArg (cylinderPoint _) (by ring)
    rw [hF, iA i, iB i, iT i, iT' i]
    simp only [image_union, image_image, key, union_assoc]
    refine congrArg₂ (· ∪ ·) ?_ (congrArg₂ (· ∪ ·) ?_ rfl)
    · simp only [hlh, id]
      simpa only [image_image, arcs] using image_heightChange_eq (γ := g.arcs i) (p := x i)
        (r := m) (f := fun a => φ (a / 4)) (f' := fun a => a / 2) hm (hmr.trans hrη) (by linarith)
        (fun t htI => ht i t htI)
        (fun t htI => (hgap i t htI).trans (by linarith))
        (fun a ha => by rw [hφlo _ (by linarith [ha.2])]; ring)
        (by rw [hφmid _ le_rfl (by linarith)]; norm_num)
        (by fun_prop) (fun a _ b _ hab => hmono (by linarith))
        (by fun_prop) (fun a _ b _ hab => by linarith)
    · simpa only [image_image, arcs] using image_heightChange_eq (γ := g'.arcs i) (p := x i)
        (r := m) (f := fun a => φ ((1 + a) / 4)) (f' := fun a => (2 + a) / 4) hm
        (hmr'.trans hrη') (by linarith) (fun t htI => ht' i t htI)
        (fun t htI => (hgap' i t htI).trans (by linarith))
        (fun a ha => by rw [hφmid _ (by linarith [ha.1]) (by linarith [ha.2])]; ring)
        (by rw [hφhi _ (by norm_num)]; norm_num)
        (by fun_prop) (fun a _ b _ hab => hmono (by linarith))
        (by fun_prop) (fun a _ b _ hab => by linarith)
  exact hPA.trans _ _ _ (hAG.trans _ _ _ (hGB.trans _ _ _ (hQB.symm _ _)))

end Canon.SurfaceStringLink
