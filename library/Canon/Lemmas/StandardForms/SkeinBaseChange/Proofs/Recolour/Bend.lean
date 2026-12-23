/-
Straight ends bent to the legs of standard coupons in boxes at the coupons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Legs
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Profiles
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Straighten

/-!
# Standard boxes at the coupons

Data with straight ends are moved inside the planes of their coupons until the ends are the legs
of standard coupons in boxes at the coupons, continued vertically far below and above the boxes,
and nothing else of the data comes near the boxes.

## Main definitions

* `StandardForms.SkeinBaseChange.column`: the column of the leg of an end of a ribbon.
* `StandardForms.SkeinBaseChange.StandardBoxes`: boxes at the coupons in which data are standard.

## Main results

* `StandardForms.SkeinBaseChange.exists_bent`: the bending.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein RibbonGraphB.Pushdown
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The column over which a leg stands in the standard expression of its coupon. -/
def column {Γ : RibbonGraphB} (ℓ : Γ.Leg) : ℝ :=
  legColumn (Γ.legs ℓ.coupon ℓ.top).length ℓ.idx

/-- Boxes at the coupons in which the data `S` are standard: the box of a coupon has injective
map, contains the square as the standard square, and the ribbons enter it along the standard
legs, continued vertically to the heights `-1` and `2`; no other point of a ribbon lies in it
between these heights. -/
structure StandardBoxes (S : Shape C) (N : Set (ℝ × ℝ × ℝ)) where
  /-- The leg of an end of a ribbon. -/
  leg : Fin S.graph.ribbons × Bool → S.graph.Leg
  /-- The boxes. -/
  box : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The height of a ribbon in the box at one of its ends. -/
  height : Fin S.graph.ribbons × Bool → ℝ → ℝ
  /-- The parameter at which a ribbon leaves the controlled heights of a box. -/
  last : Fin S.graph.ribbons × Bool → ℝ
  legEnd_leg : ∀ b, S.graph.legEnd (leg b) = b
  isBoxes : IsBoxes box
  injective : ∀ c, Function.Injective (box c)
  disjoint_range : Pairwise fun c c' => Disjoint (range (box c)) (range (box c'))
  range_subset : ∀ c, range (box c) ⊆ N
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, S.plaque c q = box c (standardSquare q)
  last_mem : ∀ b, last b ∈ Icc (0 : ℝ) 1
  abs_last_lt : ∀ b, |last b - level b.2| < 1 / 3
  height_contDiff : ∀ b, ContDiff ℝ ∞ (height b)
  height_end : ∀ b, height b (level b.2) = legStart (leg b).top
  height_last : ∀ b, height b (last b) = 1 / 2 + 3 / 2 * outward (leg b).top
  deriv_pos : ∀ b, ∀ s ∈ uIcc (level b.2) (last b),
    0 < -outward b.2 * outward (leg b).top * deriv (height b) s
  strand_eq : ∀ b, ∀ s ∈ uIcc (level b.2) (last b), S.strand b.1 s = box (leg b).coupon
    (1 / 2, standardLeg (leg b).top (column (leg b)) (height b s), height b s)
  framing_eq : ∀ b, ∀ s ∈ uIcc (level b.2) (last b), S.framing b.1 s =
    fderiv ℝ (box (leg b).coupon)
      (1 / 2, standardLeg (leg b).top (column (leg b)) (height b s), height b s) (1, 0, 0)
  only_leg : ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ collaredCube 1, S.strand r s = box c p →
    ∃ e, (leg (r, e)).coupon = c ∧ s ∈ uIcc (level e) (last (r, e))

variable {S : Shape C} {Φ : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {W N : Set (ℝ × ℝ × ℝ)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {ψ : ℝ × ℝ × ℝ → X}

/-- The points of the standard square. -/
theorem standardSquare_eq (q : ℝ × ℝ) :
    standardSquare q = (1 / 2, 1 / 4 + q.1 / 2, 1 / 3 + q.2 / 12) := by
  simp only [standardSquare, RibbonGraphB.squeeze, RibbonDiagramB.square, level, if_true,
    Bool.false_eq_true, if_false]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show (0 + (1 + (1 / 3 + q.2 / 3)) / 2) / 2 = _
  ring

/-- A weight on the side `top` of the unit interval: one between `lo` and `hi`, zero beyond the
larger bounds. -/
private theorem exists_sideWeight {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ Icc a b, χ z = 1) ∧
      ∀ z, z ≤ a' ∨ b' ≤ z → χ z = 0 := by
  refine ⟨fun z => smoothStep a' a z * (1 - smoothStep b b' z),
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _)),
    fun z => ⟨mul_nonneg (smoothStep_nonneg _ _ _) (by linarith [smoothStep_le_one b b' z]),
      mul_le_one₀ (smoothStep_le_one _ _ _) (by linarith [smoothStep_le_one b b' z])
        (by linarith [smoothStep_nonneg b b' z])⟩,
    fun z hz => by simp [smoothStep_of_ge ha hz.1, smoothStep_of_le hb hz.2],
    fun z hz => ?_⟩
  rcases hz with hz | hz
  · simp [smoothStep_of_le ha hz]
  · simp [smoothStep_of_ge hb hz]

/-- **Bending to standard legs.** Loose data with straight ends are isotopic to data with the
same coupons that are standard in boxes at the coupons. -/
theorem exists_bent (hS : S.IsLoose) (hψ : IsSpaceChart o ψ N) (hSN : shapePoints S ⊆ N)
    (hΦ : IsFrontCharts S.plaque Φ W N) {leg : Fin S.graph.ribbons × Bool → S.graph.Leg}
    {x : S.graph.Leg → ℝ} {ρ : ℝ} {Z : Fin S.graph.ribbons × Bool → ℝ → ℝ}
    (hleg : ∀ b, S.graph.legEnd (leg b) = b) (hxI : ∀ ℓ, x ℓ ∈ Ioo (0 : ℝ) 1)
    (hxm : ∀ c top, StrictMono fun i => x ⟨c, top, i⟩)
    (hstr : IsStraightEnds S Φ W leg x ρ Z) :
    ∃ g ν : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ,
      Shape.IsLoose (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ∧
      shapePoints (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) ⊆ N ∧
      Nonempty (StandardBoxes (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C) N) ∧
      ∀ T T' : InManifold C o, T.figure = Figure.image I ψ (shapeFigure S) →
        T'.figure = Figure.image I ψ
          (shapeFigure (⟨S.graph, S.colouring, g, ν, S.plaque⟩ : Shape C)) →
        IsLooseIsotopic univ T T' := by
  have hρ := hstr.pos
  have hρ3 := hstr.lt
  have hinball : ∀ {b : Fin S.graph.ribbons × Bool} {s : ℝ}, |s - level b.2| < ρ →
      s ∈ Metric.ball (level b.2) ρ := fun {b s} h => by rwa [Metric.mem_ball, Real.dist_eq]
  have hheight := fun b => height_of_window hρ (top := (leg b).top)
    ((hstr.contDiffOn b).differentiableOn (by simp)) (hstr.deriv_pos b)
  -- an open neighbourhood of the squares in the charts that avoids the middle of the ribbons
  set U : Set (ℝ × ℝ × ℝ) := W ∩ ⋂ c, (Φ c) ⁻¹' (middlePoints S ρ)ᶜ with hU
  have hUo : IsOpen U := hΦ.isOpen.inter (isOpen_iInter_of_finite fun c =>
    (isCompact_middlePoints hS ρ).isClosed.isOpen_compl.preimage (hΦ.contDiff c).continuous)
  have hKU : (fun q : ℝ × ℝ => ((0 : ℝ), q)) '' unitSquare ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hΦ.mem q hq, mem_iInter.2 fun c => ?_⟩
    show Φ c (0, q) ∉ _
    rw [hΦ.eq_plaque]
    exact plaque_notMem_middlePoints hS hρ c hq
  have hKc : IsCompact ((fun q : ℝ × ℝ => ((0 : ℝ), q)) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨δ₀, hδ₀, hthick⟩ := hKc.exists_thickening_subset_open hUo hKU
  obtain ⟨δ, hδ, hδ2, hδU, hδZ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ < δ₀ ∧
      ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ, ρ / 2 ≤ |s - level b.2| →
        δ ≤ |Z b s - level (leg b).top| := by
    have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≤ 1 / 2 ∧ δ < δ₀ ∧
        ∀ b : Fin S.graph.ribbons × Bool, ∀ σ : Bool,
          δ ≤ |Z b (level b.2 + outward σ * (ρ / 2)) - level (leg b).top| := by
      refine (eventually_le_nhds (by norm_num)).and ((eventually_lt_nhds hδ₀).and
        (eventually_all.2 fun b => eventually_all.2 fun σ => eventually_le_nhds ?_))
      refine abs_pos.2 (sub_ne_zero.2 fun he => ?_)
      rw [← hstr.height_end] at he
      have h2 : level b.2 + outward σ * (ρ / 2) ∈ Metric.ball (level b.2) ρ := by
        rw [Metric.mem_ball, Real.dist_eq]
        cases σ <;> simp [outward, abs_of_pos (half_pos hρ)] <;> linarith
      have := (hheight b).1 h2 (Metric.mem_ball_self hρ) he
      cases σ <;> simp [outward] at this <;> linarith
    obtain ⟨δ, hpos, h1, h2, h3⟩ := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) |>.and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨δ, hpos, h1, h2, fun b s hs hfar => ?_⟩
    set c := -outward b.2 * outward (leg b).top with hc
    have hmono : StrictMonoOn (fun s => c * Z b s) (Metric.ball (level b.2) ρ) := by
      refine strictMonoOn_of_deriv_pos (convex_ball _ _)
        (continuousOn_const.mul (hstr.contDiffOn b).continuousOn) fun u hu => ?_
      have hu' := interior_subset hu
      rw [deriv_const_mul _ ((((hstr.contDiffOn b).differentiableOn (by simp)) u hu').differentiableAt
        (Metric.isOpen_ball.mem_nhds hu'))]
      exact hstr.deriv_pos b u hu'
    have hc1 : |c| = 1 := by rw [hc]; cases b.2 <;> cases (leg b).top <;> simp [outward]
    have habs : ∀ z, |c * Z b z - c * level (leg b).top| = |Z b z - level (leg b).top| := fun z => by
      rw [← mul_sub, abs_mul, hc1, one_mul]
    rw [← habs]
    have hl : level b.2 ∈ Metric.ball (level b.2) ρ := Metric.mem_ball_self hρ
    rcases le_abs.1 hfar with h | h
    · have hm : level b.2 + ρ / 2 ∈ Metric.ball (level b.2) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hρ)]
        linarith
      have e1 := hmono.monotoneOn hm hs (by linarith)
      have e2 := hmono hl hm (by linarith)
      have e3 := h3 b true
      simp only [outward, if_true, one_mul] at e3
      rw [← habs] at e3
      simp only [hstr.height_end] at e2
      rw [abs_of_pos (sub_pos.2 e2)] at e3
      rw [abs_of_pos (by linarith)]
      linarith
    · have hm : level b.2 - ρ / 2 ∈ Metric.ball (level b.2) ρ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hρ)]
        linarith
      have e1 := hmono.monotoneOn hs hm (by linarith)
      have e2 := hmono hm hl (by linarith)
      have e3 := h3 b false
      simp only [outward, Bool.false_eq_true, if_false, neg_mul, one_mul, ← sub_eq_add_neg] at e3
      rw [← habs] at e3
      simp only [hstr.height_end] at e2
      rw [abs_of_neg (sub_neg.2 e2)] at e3
      rw [abs_of_neg (by linarith)]
      linarith
  -- the three profiles of a box
  obtain ⟨α, hα, hα', hαe, hαr⟩ := exists_boundedProfile (m := 2) (k := -1 / 2) (a := 1 / 4)
    (b := 3 / 4) two_pos (by norm_num) hδ
  obtain ⟨β, hβ, hβ', hβe, hβr⟩ := exists_boundedProfile (m := 12) (k := -4) (a := 1 / 3)
    (b := 5 / 12) (by norm_num) (by norm_num) hδ
  obtain ⟨γ, hγ, hγ', hγe, hγr⟩ := exists_boundedProfile (m := 1) (k := -1 / 2) (a := 1 / 2)
    (b := 1 / 2) one_pos le_rfl hδ
  norm_num at hαr hβr hγr
  have hαm : StrictMono α := strictMono_of_deriv_pos hα'
  have hβm : StrictMono β := strictMono_of_deriv_pos hβ'
  have hγm : StrictMono γ := strictMono_of_deriv_pos hγ'
  have hγ0 : γ (1 / 2) = 0 := by rw [hγe _ ⟨le_rfl, le_rfl⟩]; norm_num
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (γ p.1, α p.2.1, β p.2.2) with hA
  have hAinj : Function.Injective A := fun p p' h => by
    simp only [hA, Prod.mk.injEq] at h
    exact Prod.ext (hγm.injective h.1) (Prod.ext (hαm.injective h.2.1) (hβm.injective h.2.2))
  have hslab : ∀ v : ℝ × ℝ × ℝ, |v.1| < δ₀ → v.2.1 ∈ Ioo (-δ) (1 + δ) →
      v.2.2 ∈ Ioo (-δ) (1 + δ) → v ∈ U := by
    intro v h1 h2 h3
    refine hthick (Metric.mem_thickening_iff.2 ⟨((0 : ℝ), max 0 (min 1 v.2.1),
      max 0 (min 1 v.2.2)), ⟨(max 0 (min 1 v.2.1), max 0 (min 1 v.2.2)),
        ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, rfl⟩, ?_⟩)
    have hcl : ∀ y ∈ Ioo (-δ) (1 + δ), |y - max 0 (min 1 y)| < δ₀ := by
      intro y hy
      refine lt_of_lt_of_le ?_ hδU.le
      rw [abs_lt]
      rcases le_total y 0 with h | h
      · rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
        constructor <;> linarith [hy.1, hy.2]
      · rcases le_total y 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h]
          constructor <;> linarith [hy.1, hy.2]
        · rw [min_eq_left h', max_eq_right zero_le_one]
          constructor <;> linarith [hy.1, hy.2]
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, sub_zero]
    exact ⟨h1, hcl _ h2, hcl _ h3⟩
  have hAU : ∀ p, A p ∈ U := fun p => hslab _
    (lt_trans (abs_lt.2 ⟨by linarith [(hγr p.1).1], (hγr p.1).2⟩) hδU) (hαr _) (hβr _)
  have hAd : ∀ p, HasFDerivAt A (((deriv γ p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((deriv α p.2.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((deriv β p.2.2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := fun p =>
    (((hγ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).prodMk
      ((((hα.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).prodMk
      (((hβ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt))
  have hAs : ContDiff ℝ ∞ A :=
    (hγ.comp contDiff_fst).prodMk ((hα.comp contDiff_snd.fst).prodMk (hβ.comp contDiff_snd.snd))
  set box : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c p => Φ c (A p) with hbox
  have hboxd : ∀ c p v, fderiv ℝ (box c) p v =
      fderiv ℝ (Φ c) (A p) (fderiv ℝ A p v) := fun c p v => by
    rw [hbox, fderiv_fun_comp p (hΦ.differentiable c _) (hAd p).differentiableAt]
    rfl
  have hboxinj : ∀ c c' p p', box c p = box c' p' → c = c' ∧ p = p' := fun c c' p p' h => by
    obtain ⟨rfl, h'⟩ := hΦ.inj c c' _ (hAU p).1 _ (hAU p').1 h
    exact ⟨rfl, hAinj h'⟩
  -- the inverse of the height profile and the bend of a leg
  obtain ⟨hβo, hβi⟩ := contDiffOn_invFun_of_deriv_pos hβ hβ'
  have hinv : ∀ t, invFun β (β t) = t := leftInverse_invFun hβm.injective
  have hβ13 : β (1 / 3) = 0 := by rw [hβe _ ⟨le_rfl, by norm_num⟩]; norm_num
  have hβ512 : β (5 / 12) = 1 := by rw [hβe _ ⟨by norm_num, le_rfl⟩]; norm_num
  have hβ2 : 1 < β 2 := hβ512 ▸ hβm (by norm_num)
  have hβn : β (-1) < 0 := hβ13 ▸ hβm (by norm_num)
  obtain ⟨χ, hχs, hχI, hχ1, hχ0, hχrange⟩ : ∃ χ : Bool → ℝ → ℝ, (∀ top, ContDiff ℝ ∞ (χ top)) ∧
      (∀ top z, χ top z ∈ Icc (0 : ℝ) 1) ∧
      (∀ top z, 0 ≤ outward top * (z - level top) → outward top * (z - level top) ≤
        outward top * (β (1 / 2 + 3 / 2 * outward top) - level top) → χ top z = 1) ∧
      (∀ top z, δ ≤ |z - level top| → χ top z = 0) ∧
      ∀ top z, z ∉ range β → ∀ᶠ z' in 𝓝 z, χ top z' = 0 := by
    obtain ⟨u, hu, huI, hu1, hu0⟩ := exists_sideWeight (a' := 1 - δ) (a := 1 - δ / 2) (b := β 2)
      (b' := β 3) (by linarith) (hβm (by norm_num))
    obtain ⟨l, hl, hlI, hl1, hl0⟩ := exists_sideWeight (a' := β (-2)) (a := β (-1)) (b := δ / 2)
      (b' := δ) (hβm (by norm_num)) (by linarith)
    have hout : ∀ z, z ∉ range β → z < β (-2) ∨ β 3 < z := fun z hz => by
      by_contra h
      simp only [not_or, not_lt] at h
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 3)
        hβ.continuous.continuousOn h
      exact hz ⟨t, ht⟩
    refine ⟨fun top => if top then u else l, fun top => by cases top <;> assumption,
      fun top z => by cases top <;> simp [huI, hlI], fun top z h1 h2 => ?_, fun top z h => ?_,
      fun top z hz => ?_⟩
    · cases top
      · simp [outward, level] at h1 h2
        norm_num at h2
        exact hl1 z ⟨h2, by linarith⟩
      · simp [outward, level] at h1 h2
        norm_num at h2
        exact hu1 z ⟨by linarith, h2⟩
    · cases top
      · simp [level] at h
        rcases le_abs.1 h with h | h
        · exact hl0 z (.inr h)
        · exact hl0 z (.inl (le_trans (by linarith) (by linarith [(hβr (-2)).1])))
      · simp [level] at h
        rcases le_abs.1 h with h | h
        · exact hu0 z (.inr (le_trans (by linarith [(hβr 3).2]) (by linarith)))
        · exact hu0 z (.inl (by linarith))
    · rcases hout z hz with h | h
      · filter_upwards [Iio_mem_nhds h] with z' hz'
        cases top
        · exact hl0 z' (.inl (le_of_lt hz'))
        · exact hu0 z' (.inl (by
            have h1 : z' < β (-2) := hz'
            have h2 : β (-2) < β (-1) := hβm (by norm_num)
            linarith))
      · filter_upwards [Ioi_mem_nhds h] with z' hz'
        cases top
        · exact hl0 z' (.inr (by
            have h1 : β 3 < z' := hz'
            have h2 : β 2 < β 3 := hβm (by norm_num)
            linarith))
        · exact hu0 z' (.inr (le_of_lt hz'))
  have hβlev : ∀ top, β (legStart top) = level top := fun top => by
    cases top
    · exact hβ13
    · exact hβ512
  set G : S.graph.Leg → ℝ → ℝ := fun ℓ z => α (standardLeg ℓ.top (column ℓ) (invFun β z)) with hG
  set B : S.graph.Leg → ℝ → ℝ := fun ℓ z => χ ℓ.top z * (G ℓ z - x ℓ) with hB
  have hBs : ∀ ℓ, ContDiff ℝ ∞ (B ℓ) := fun ℓ => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ range β
    · exact (hχs _).contDiffAt.mul (((hα.comp (contDiff_standardLeg _ _)).contDiffAt.comp z
        (hβi.contDiffAt (hβo.mem_nhds hz))).sub contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχrange ℓ.top z hz] with z' hz'
      simp [hB, hz']
  have hcolumn : ∀ ℓ : S.graph.Leg, column ℓ ∈ Ioo (0 : ℝ) 1 := fun ℓ => legColumn_mem _ _
  have hG_mem : ∀ ℓ z, G ℓ z ∈ Ioo (-δ) (1 + δ) := fun ℓ z => hαr _
  have hG_end : ∀ ℓ : S.graph.Leg, G ℓ (level ℓ.top) = column ℓ := fun ℓ => by
    have hz : invFun β (level ℓ.top) = legStart ℓ.top := by
      rw [← hβlev, hinv]
    simp only [hG]
    rw [hz, standardLeg_legStart, hαe _ ⟨by linarith [(hcolumn ℓ).1], by linarith [(hcolumn ℓ).2]⟩]
    ring
  have hχend : ∀ top, χ top (level top) = 1 := fun top => hχ1 top _ (by simp) (by
    cases top
    · simp [outward, level]; norm_num; linarith
    · simp [outward, level]; norm_num; linarith)
  have hcmb : ∀ (ℓ : S.graph.Leg) (t z : ℝ), x ℓ + t * B ℓ z =
      (1 - t * χ ℓ.top z) * x ℓ + t * χ ℓ.top z * G ℓ z := fun ℓ t z => by
    simp only [hB]; ring
  set P : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ := fun b p =>
    ((0 : ℝ), x (leg b) + p.1 * B (leg b) (Z b p.2), Z b p.2) with hP
  set F : Fin S.graph.ribbons × Bool → ℝ × ℝ → ℝ × ℝ × ℝ := fun b p =>
    (1 + p.1 * χ (leg b).top (Z b p.2) * (deriv γ (1 / 2) - 1), 0, 0) with hF
  have hFpos : ∀ b t s, t ∈ Icc (0 : ℝ) 1 → 0 < (F b (t, s)).1 := fun b t s ht => by
    have h0 := hχI (leg b).top (Z b s)
    have hw : t * χ (leg b).top (Z b s) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 h0.1, mul_le_one₀ ht.2 h0.1 h0.2⟩
    have hg := hγ' (1 / 2)
    simp only [hF]
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · rw [h1]; linarith
    · nlinarith [mul_nonneg hw.1 hg.le]
  have hZd : ∀ b, ∀ s ∈ Metric.ball (level b.2) ρ, HasDerivAt (Z b) (deriv (Z b) s) s :=
    fun b s hs => ((((hstr.contDiffOn b).differentiableOn (by simp)) s hs).differentiableAt
      (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
  have hPd : ∀ b t, ∀ s ∈ Metric.ball (level b.2) ρ, ∃ d : ℝ,
      deriv (fun u => P b (t, u)) s = ((0 : ℝ), d, deriv (Z b) s) := fun b t s hs => by
    have h1 := ((((hBs (leg b)).differentiable (by simp) _).hasDerivAt.comp s
      (hZd b s hs)).const_mul t).const_add (x (leg b))
    exact ⟨_, ((hasDerivAt_const s (0 : ℝ)).prodMk (h1.prodMk (hZd b s hs))).deriv⟩
  have hPW : ∀ b t s, t ∈ Icc (0 : ℝ) 1 → |s - level b.2| < ρ →
      P b (t, s) ∈ U ∨ χ (leg b).top (Z b s) = 0 := fun b t s ht hs => by
    by_cases h0 : χ (leg b).top (Z b s) = 0
    · exact .inr h0
    refine .inl (hslab _ (by simp [hP, hδ₀]) ?_ ?_)
    · simp only [hP, hcmb]
      have h0 := hχI (leg b).top (Z b s)
      refine convex_Ioo (-δ) (1 + δ) ⟨by linarith [(hxI (leg b)).1], by linarith [(hxI (leg b)).2]⟩
        (hG_mem _ _) ?_ (mul_nonneg ht.1 h0.1) (by ring)
      linarith [mul_le_one₀ ht.2 h0.1 h0.2]
    · have hlt : |Z b s - level (leg b).top| < δ := not_le.1 fun h => h0 (hχ0 _ _ h)
      rw [abs_lt] at hlt
      show Z b s ∈ _
      cases hb : (leg b).top <;> simp [hb, level] at hlt <;> constructor <;> linarith
  have hχstill : ∀ b s, |s - level b.2| < ρ → ρ / 2 ≤ |s - level b.2| →
      χ (leg b).top (Z b s) = 0 := fun b s hs h => hχ0 _ _ (hδZ b s (hinball hs) h)
  let M : WindowMove S Φ W leg :=
    { radius := ρ
      inner := ρ / 2
      point := P
      frame := F
      pos := fun ℓ t => (1 - t) * x ℓ + t * column ℓ
      radius_pos := hρ
      radius_lt := hρ3
      inner_lt := half_lt_self hρ
      legEnd_leg := hleg
      contDiffOn_point := fun b => by
        have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Z b p.2)
            (univ ×ˢ Metric.ball (level b.2) ρ) :=
          (hstr.contDiffOn b).comp contDiff_snd.contDiffOn fun p hp => hp.2
        exact contDiffOn_const.prodMk ((contDiffOn_const.add
          (contDiff_fst.contDiffOn.mul ((hBs _).comp_contDiffOn hz))).prodMk hz)
      contDiffOn_frame := fun b => by
        have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Z b p.2)
            (univ ×ˢ Metric.ball (level b.2) ρ) :=
          (hstr.contDiffOn b).comp contDiff_snd.contDiffOn fun p hp => hp.2
        exact (contDiffOn_const.add ((contDiff_fst.contDiffOn.mul
          ((hχs _).comp_contDiffOn hz)).mul contDiffOn_const)).prodMk contDiffOn_const
      still := fun b t s hs h => by
        have h0 : t * χ (leg b).top (Z b s) = 0 := by
          rcases h with rfl | h
          · exact zero_mul _
          · rw [hχstill b s hs h, mul_zero]
        have hp : P b (t, s) = (0, x (leg b), Z b s) := by
          simp only [hP, hcmb, h0]; simp
        have hf : F b (t, s) = (1, 0, 0) := by simp [hF, h0]
        rw [hp, hf]
        exact ⟨(hstr.strand_eq b s (hinball hs)).symm, (hstr.framing_eq b s (hinball hs)).symm⟩
      mem := fun b t ht s _ hs => by
        rcases hPW b t s ht hs with h | h
        · exact h.1
        · simpa [hP, hB, h] using hstr.mem b s (hinball hs)
      independent := fun b t ht s _ hs => by
        obtain ⟨d, hd⟩ := hPd b t s (hinball hs)
        rw [hd]
        refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
        have hz := hstr.deriv_pos b s (hinball hs)
        have e1 := congrArg Prod.fst hpq
        have e3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hpq
        have hF3 : (F b (t, s)).2.2 = 0 := rfl
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add, Prod.fst_zero,
          mul_eq_zero] at e1
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hF3, mul_zero, add_zero,
          Prod.snd_zero, mul_eq_zero] at e3
        refine ⟨e3.resolve_right fun h => by rw [h, mul_zero] at hz; exact lt_irrefl _ hz, ?_⟩
        exact e1.resolve_right (hFpos b t s ht).ne'
      separate := fun b b' t ht hcc s _ hs s' _ hs' he => by
        simp only [hP, Prod.mk.injEq, true_and] at he
        obtain ⟨hy, hz⟩ := he
        have htop : (leg b).top = (leg b').top := by
          have h1 := hstr.height_near b s (hinball hs)
          have h2 := hstr.height_near b' s' (hinball hs')
          rw [← hz] at h2
          rw [abs_lt] at h1 h2
          by_contra hne
          cases hb : (leg b).top <;> cases hb' : (leg b').top <;>
            simp [hb, hb', level] at h1 h2 hne <;> linarith
        rw [← hz, hcmb, hcmb, ← htop] at hy
        have hbb : b = b' := by
          rw [← hleg b, ← hleg b']
          revert hy
          revert htop
          revert hcc
          generalize leg b = ℓ, leg b' = ℓ'
          obtain ⟨c, top, i⟩ := ℓ
          obtain ⟨c', top', i'⟩ := ℓ'
          intro hcc htop hy
          change c = c' at hcc
          change top = top' at htop
          subst hcc htop
          have h0 := hχI top (Z b s)
          have key : ∀ {j j' : Fin (S.graph.legs c top).length}, j < j' →
              (1 - t * χ top (Z b s)) * x ⟨c, top, j⟩ + t * χ top (Z b s) * G ⟨c, top, j⟩ (Z b s) <
              (1 - t * χ top (Z b s)) * x ⟨c, top, j'⟩ +
                t * χ top (Z b s) * G ⟨c, top, j'⟩ (Z b s) := by
            intro j j' hj
            have h1 : x ⟨c, top, j⟩ < x ⟨c, top, j'⟩ := hxm c top hj
            have h2 : G ⟨c, top, j⟩ (Z b s) < G ⟨c, top, j'⟩ (Z b s) :=
              hαm (standardLeg_lt _ _ (legColumn_lt hj j'.2))
            have hw0 : 0 ≤ t * χ top (Z b s) := mul_nonneg ht.1 h0.1
            rcases eq_or_lt_of_le (mul_le_one₀ ht.2 h0.1 h0.2) with hw | hw
            · rw [hw]; linarith
            · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hw),
                mul_le_mul_of_nonneg_left h2.le hw0]
          rcases lt_trichotomy i i' with h | rfl | h
          · exact absurd hy (key h).ne
          · rfl
          · exact absurd hy (key h).ne'
        subst hbb
        exact ⟨rfl, (hheight b).1 (hinball hs) (hinball hs') hz⟩
      plane := fun b t _ s hsI hs _ hsq => by
        by_contra hne
        have h := (hheight b).2.1 s (hinball hs) hsI hne
        rw [hstr.height_end] at h
        have h3 : Z b s ∈ Icc (0 : ℝ) 1 := hsq.2
        cases hb : (leg b).top <;> simp [hb, level, outward] at h <;> linarith [h3.1, h3.2]
      at_end := fun b t _ => by
        simp only [hP, hcmb, hstr.height_end, hχend, hG_end, mul_one]
      velocity := fun b t _ => by
        obtain ⟨d, hd⟩ := hPd b t _ (Metric.mem_ball_self hρ)
        refine ⟨d, _, hstr.deriv_pos b _ (Metric.mem_ball_self hρ), hd.trans ?_⟩
        refine Prod.ext rfl (Prod.ext rfl ?_)
        cases b.2 <;> cases (leg b).top <;> simp [outward]
      front := fun b t ht => hFpos b t _ ht
      pos_mem := fun ℓ t ht => convex_Ioo (0 : ℝ) 1 (hxI ℓ) (hcolumn ℓ) (by linarith [ht.2]) ht.1
        (by ring)
      pos_strictMono := fun c top t ht i j hij => by
        have h1 : x ⟨c, top, i⟩ < x ⟨c, top, j⟩ := hxm c top hij
        have h2 : column (Γ := S.graph) ⟨c, top, i⟩ < column (Γ := S.graph) ⟨c, top, j⟩ :=
          legColumn_lt hij j.2
        rcases eq_or_lt_of_le ht.2 with rfl | hw
        · simpa using h2
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hw),
            mul_le_mul_of_nonneg_left h2.le ht.1]
      avoid := fun b t ht s hsI hs r' s' hs' h0 h1 he => by
        rcases hPW b t s ht hs with h | h
        · exact mem_iInter.1 h.2 (leg b).coupon (mem_iUnion.2 ⟨r', s', ⟨hs', h0, h1⟩, he.symm⟩)
        · have hp : P b (t, s) = (0, x (leg b), Z b s) := by simp [hP, hB, h]
          rw [hp, ← hstr.strand_eq b s (hinball hs)] at he
          obtain ⟨rfl, hss⟩ := hS.strand_injective _ _ s hsI s' hs' he
          rcases hss with rfl | ⟨hann, -⟩
          · cases hb : b.2 <;> simp [hb, level] at hs <;> linarith
          · have := S.graph.annular_legEnd (leg b)
            rw [hleg, hann] at this
            exact Bool.noConfusion this }
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨_, _, M.isLoose_shapeAt hS hΦ one, M.shapePoints_shapeAt_subset hΦ hSN one, ⟨?_⟩,
    fun T T' h0 h1 => M.isLooseIsotopic hS hψ hΦ hSN h0 h1⟩
  -- the parameters at which the ribbons leave the boxes
  have hlast : ∀ b : Fin S.graph.ribbons × Bool, ∃ u, u ∈ Metric.ball (level b.2) ρ ∧
      u ∈ Icc (0 : ℝ) 1 ∧ Z b u = β (1 / 2 + 3 / 2 * outward (leg b).top) := by
    intro b
    set m := level b.2 - outward b.2 * (ρ / 2) with hm
    have hmI : m ∈ Icc (0 : ℝ) 1 := by
      cases hb : b.2 <;> simp [hm, hb, level, outward] <;> constructor <;> linarith
    have hmd : |m - level b.2| = ρ / 2 := by
      simp only [hm, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (half_pos hρ)]
      cases b.2 <;> simp [outward]
    have hmb : m ∈ Metric.ball (level b.2) ρ := hinball (by rw [hmd]; linarith)
    have hmne : m ≠ level b.2 := fun h => by rw [h, sub_self, abs_zero] at hmd; linarith
    have hsgn := (hheight b).2.1 m hmb hmI hmne
    have hfar := hδZ b m hmb hmd.ge
    rw [hstr.height_end] at hsgn
    have hsub : uIcc (level b.2) m ⊆ Metric.ball (level b.2) ρ := by
      rw [Real.ball_eq_Ioo]
      exact (ordConnected_Ioo.uIcc_subset (by rw [← Real.ball_eq_Ioo]; exact Metric.mem_ball_self hρ)
        (by rw [← Real.ball_eq_Ioo]; exact hmb))
    have hmem : β (1 / 2 + 3 / 2 * outward (leg b).top) ∈
        uIcc (Z b (level b.2)) (Z b m) := by
      rw [hstr.height_end, mem_uIcc]
      cases hb : (leg b).top <;> simp [hb, level, outward] at hsgn hfar ⊢
      · norm_num
        rw [abs_of_neg hsgn] at hfar
        exact .inr ⟨by linarith [(hβr (-1)).1], hβn.le⟩
      · norm_num
        rw [abs_of_pos (by linarith)] at hfar
        exact .inl ⟨hβ2.le, by linarith [(hβr 2).2]⟩
    obtain ⟨u, hu, huz⟩ := intermediate_value_uIcc ((hstr.contDiffOn b).continuousOn.mono hsub) hmem
    exact ⟨u, hsub hu, uIcc_subset_Icc (level_mem_Icc _) hmI hu, huz⟩
  choose last hlastb hlastI hlastZ using hlast
  have hseg : ∀ b, uIcc (level b.2) (last b) ⊆ Metric.ball (level b.2) ρ ∩ Icc (0 : ℝ) 1 := by
    intro b s hs
    refine ⟨?_, uIcc_subset_Icc (level_mem_Icc _) (hlastI b) hs⟩
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo.uIcc_subset (by rw [← Real.ball_eq_Ioo]; exact Metric.mem_ball_self hρ)
      (by rw [← Real.ball_eq_Ioo]; exact hlastb b) hs
  -- on these stretches the height lies in the range of the profile
  have hsegχ : ∀ b, ∀ s ∈ uIcc (level b.2) (last b),
      Z b s ∈ range β ∧ χ (leg b).top (Z b s) = 1 := by
    intro b s hs
    obtain ⟨hsb, hsI⟩ := hseg b hs
    have h1 : 0 ≤ outward (leg b).top * (Z b s - level (leg b).top) := by
      rcases eq_or_ne s (level b.2) with rfl | hne
      · simp [hstr.height_end]
      · have := ((hheight b).2.1 s hsb hsI hne).le
        rwa [hstr.height_end] at this
    have h2 := ((hheight b).2.2 s hsb hsI _ (hlastb b) (hlastI b)).1 hs
    rw [hlastZ, hstr.height_end] at h2
    refine ⟨?_, hχ1 _ _ h1 h2⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
      hβ.continuous.continuousOn (show Z b s ∈ Icc (β (-1)) (β 2) by
        cases hb : (leg b).top <;> simp [hb, level, outward] at h1 h2 <;> norm_num at h2 <;>
          constructor <;> linarith)
    exact ⟨t, ht⟩
  -- a global height
  have hheightex : ∀ b, ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ ∀ s ∈ uIcc (level b.2) (last b),
      η =ᶠ[𝓝 s] fun u => invFun β (Z b u) := by
    intro b
    set O := Metric.ball (level b.2) ρ ∩ Z b ⁻¹' range β with hO
    have hOo : IsOpen O :=
      (hstr.contDiffOn b).continuousOn.isOpen_inter_preimage Metric.isOpen_ball hβo
    obtain ⟨f, hf, hf1, hf0⟩ := RibbonGraphB.exists_contDiff_cutoff (isCompact_uIcc (a := level b.2)
      (b := last b)) hOo.isClosed_compl (Set.disjoint_left.2 fun s hs hn =>
        hn ⟨(hseg b hs).1, (hsegχ b s hs).1⟩)
    refine ⟨fun u => f u * invFun β (Z b u), ?_, fun s hs => ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro u
      by_cases hu : u ∈ O
      · exact hf.contDiffAt.mul ((hβi.contDiffAt (hβo.mem_nhds hu.2)).comp u
          ((hstr.contDiffOn b).contDiffAt (Metric.isOpen_ball.mem_nhds hu.1)))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hf0 u hu] with v hv
        simp [hv]
    · filter_upwards [hf1 s hs] with v hv
      simp [hv]
  choose η hηs hηeq using hheightex
  have hβη : ∀ b, ∀ s ∈ uIcc (level b.2) (last b), β (η b s) = Z b s := fun b s hs => by
    rw [(hηeq b s hs).self_of_nhds]
    exact invFun_eq (hsegχ b s hs).1
  have hone : ∀ b, ∀ s ∈ uIcc (level b.2) (last b),
      P b (1, s) = A (1 / 2, standardLeg (leg b).top (column (leg b)) (η b s), η b s) ∧
      F b (1, s) = fderiv ℝ A (1 / 2, standardLeg (leg b).top (column (leg b)) (η b s), η b s)
        (1, 0, 0) := fun b s hs => by
    refine ⟨?_, ?_⟩
    · simp only [hP, hA, hcmb, (hsegχ b s hs).2, hγ0, hβη b s hs, hG]
      rw [show invFun β (Z b s) = η b s from (hηeq b s hs).self_of_nhds.symm]
      simp
    · rw [(hAd _).fderiv]
      simp [hF, (hsegχ b s hs).2]
  refine
    { leg := leg
      box := box
      height := η
      last := last
      legEnd_leg := hleg
      isBoxes :=
        { contDiff := fun c => (hΦ.contDiff c).comp hAs
          det_pos := fun c p => ?_
          injOn := fun c p _ p' _ h => (hboxinj c c p p' h).2
          disjoint := fun c c' hne => Set.disjoint_left.2 ?_ }
      injective := fun c p p' h => (hboxinj c c p p' h).2
      disjoint_range := fun c c' hne => Set.disjoint_left.2 ?_
      range_subset := fun c => ?_
      plaque_eq := fun c q hq => ?_
      last_mem := hlastI
      abs_last_lt := fun b => by
        have := hlastb b
        rw [Metric.mem_ball, Real.dist_eq] at this
        linarith
      height_contDiff := hηs
      height_end := fun b => hβm.injective ?_
      height_last := fun b => hβm.injective ?_
      deriv_pos := fun b s hs => ?_
      strand_eq := fun b s hs => ?_
      framing_eq := fun b s hs => ?_
      only_leg := ?_ }
  · rw [hboxd, hboxd, hboxd, det3_map, (hAd p).fderiv]
    refine mul_pos (hΦ.det_pos c _ (hAU p).1) ?_
    simpa [det3] using mul_pos (hγ' p.1) (mul_pos (hα' p.2.1) (hβ' p.2.2))
  · rintro _ ⟨p, -, rfl⟩ ⟨p', -, h⟩
    exact hne (hboxinj c' c p' p h).1.symm
  · rintro _ ⟨p, rfl⟩ ⟨p', h⟩
    exact hne (hboxinj c' c p' p h).1.symm
  · rintro _ ⟨p, rfl⟩
    exact hΦ.mapsTo c (hAU p).1
  · show S.plaque c q = Φ c (A (standardSquare q))
    have e : A (standardSquare q) = (0, q) := by
      rw [standardSquare_eq]
      simp only [hA, hγ0]
      rw [hαe _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
        hβe _ ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩]
      exact Prod.ext rfl (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
    rw [e, hΦ.eq_plaque]
  · rw [hβη b _ left_mem_uIcc, hstr.height_end]
    exact (hβlev _).symm
  · rw [hβη b _ right_mem_uIcc, hlastZ]
  · have hd : deriv (Z b) s = deriv β (η b s) * deriv (η b) s := by
      have hev : Z b =ᶠ[𝓝 s] fun u => β (η b u) := by
        have hn : Metric.ball (level b.2) ρ ∩ Z b ⁻¹' range β ∈ 𝓝 s :=
          ((hstr.contDiffOn b).continuousOn.isOpen_inter_preimage Metric.isOpen_ball
            hβo).mem_nhds ⟨(hseg b hs).1, (hsegχ b s hs).1⟩
        filter_upwards [hn, hηeq b s hs] with u hu hu'
        rw [hu', invFun_eq hu.2]
      rw [hev.deriv_eq]
      exact ((hβ.differentiable (by simp) _).hasDerivAt.comp s
        ((hηs b).differentiable (by simp) s).hasDerivAt).deriv
    have h := hstr.deriv_pos b s (hseg b hs).1
    rw [hd, mul_left_comm] at h
    exact (mul_pos_iff_of_pos_left (hβ' _)).1 h
  · show M.strand b.1 (1, s) = _
    have hs' := (hseg b hs).1
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    rw [M.strand_of_mem (p := (1, s)) hs']
    exact congrArg (Φ _) (hone b s hs).1
  · show M.framing b.1 (1, s) = _
    have hs' := (hseg b hs).1
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    rw [M.framing_of_mem (p := (1, s)) hs', hboxd]
    show fderiv ℝ (Φ _) (P b (1, s)) (F b (1, s)) = _
    rw [(hone b s hs).1, (hone b s hs).2]
  · intro c r s hsI p hp heq
    change M.strand r (1, s) = box c p at heq
    rcases M.strand_cases r 1 s with ⟨e, he, h⟩ | ⟨⟨h0, h1⟩, h⟩ <;> rw [h] at heq
    · obtain ⟨hc, hv⟩ := hΦ.inj _ c _ (M.mem (r, e) 1 one s hsI he) _ (hAU p).1 heq
      refine ⟨e, hc, ((hheight (r, e)).2.2 s (hinball he) hsI _ (hlastb (r, e))
        (hlastI (r, e))).2 ?_⟩
      rw [hlastZ, hstr.height_end]
      have hz : Z (r, e) s = β p.2.2 := congrArg (fun v => v.2.2) hv
      rw [hz]
      have h31 := hβm.monotone hp.2.2.1
      have h32 := hβm.monotone hp.2.2.2
      norm_num at h31 h32
      cases (leg (r, e)).top <;> simp [level, outward] <;> norm_num <;> linarith
    · exact absurd (show box c p ∈ middlePoints S ρ from
        mem_iUnion.2 ⟨r, s, ⟨hsI, h0, h1⟩, heq⟩) (mem_iInter.1 (hAU p).2 c)

end StandardForms.SkeinBaseChange

end
