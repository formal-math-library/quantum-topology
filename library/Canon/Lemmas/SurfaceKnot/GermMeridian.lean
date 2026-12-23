/-
Going round a meridian with a cocycle of a colouring of a projection.
-/
import Canon.Lemmas.SurfaceKnot.GermTransport
import Canon.Lemmas.SurfaceKnot.DiscFamily
import Canon.Lemmas.SurfaceKnot.Transport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Meridians of a colouring of a projection

Carried once round a small positive meridian, a value is acted on by the colour that the seed has
at the base of the meridian.  Where the projection is an immersion this is read off from the disc
of the normal and the vertical; it is kept along families of discs, so it holds for every positive
frame at every point.

## Main definitions

* `SurfaceKnot.Family.DiscRule`: the rule at one disc.

## Main results

* `SurfaceKnot.Family.IsGermCocycle.eventually_discRule`: the rule at small discs.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology Quandles unitInterval
open IsLocalCocycle (Follows)

namespace SurfaceKnot

/-- The only parameter of a circle at the bottom of the vertical axis. -/
theorem eq_three_quarters {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : Real.cos (2 * Real.pi * s) = 0)
    (hsin : Real.sin (2 * Real.pi * s) < 0) : s = 3 / 4 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  have h1 : s = (2 * (k : ℝ) + 1) / 4 := by
    have hπ := Real.pi_ne_zero
    field_simp at hk ⊢
    linarith
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra hlt
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith [hs.1]
  have hk1 : k ≤ 1 := by
    by_contra hlt
    have : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    linarith [hs.2]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [show 2 * Real.pi * s = Real.pi / 2 by rw [h1]; push_cast; ring, Real.sin_pi_div_two] at hsin
    linarith
  · rw [h1]; push_cast; ring

/-- A carried value is acted on by a carried value. -/
theorem _root_.IsLocalCocycle.Follows.act {E T X : Type*} [TopologicalSpace T] [Quandle X]
    {φ : E → E → Quandle.automorphisms X} {γ : T → E} {ν ν' : T → X} (h : Follows φ γ ν)
    (h' : Follows φ γ ν') : Follows φ γ fun s => ν s ◃ ν' s :=
  fun s => by
    filter_upwards [h s, h' s] with s' hs hs'
    rw [Quandle.automorphisms.smul_act, ← hs, ← hs']

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}
  {X : Type*} [Quandle X] {c : M → X}

variable (e t) in
/-- Once round the circle of a disc a value is acted on by the seed at its base. -/
def DiscRule (φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X)
    (V : ↥(e.surface t)ᶜ → X) (o u v : E4) (ε : ℝ) : Prop :=
  ∀ γ : I → ↥(e.surface t)ᶜ, (∀ s, (γ s).1 = circleLoop o u v ε s) →
    ∀ ν : I → X, Follows φ γ ν → ν 1 = V (γ 0) ◃ ν 0

theorem IsDisc.circle_mem {U : Set E4} {o u v : E4} {ε : ℝ} (h : e.IsDisc t U o u v ε) (s : I) :
    circleLoop o u v ε s ∈ U ∧ circleLoop o u v ε s ∉ e.surface t := by
  rw [circleLoop_apply, smul_add, smul_smul, smul_smul]
  have h2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ))
  obtain ⟨h3, h4⟩ := h.2 (ε * Real.cos (2 * Real.pi * s)) (ε * Real.sin (2 * Real.pi * s))
    (by nlinarith)
  exact ⟨h3, h4 (by nlinarith [mul_pos h.1 h.1])⟩

variable [CompactSpace M] [T2Space M]
  {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
  {U : Set E4} {V : ↥(e.surface t)ᶜ → X}

omit [CompactSpace M] [T2Space M] in
/-- The rule is kept along a family of discs. -/
theorem DiscRule.of_family (hφ : IsLocalCocycle φ) (hV : e.IsSeed t c φ U V) {o u v : I → E4}
    {ε : I → ℝ} (ho : Continuous o) (hu : Continuous u) (hv : Continuous v) (hε : Continuous ε)
    (hd : ∀ r, e.IsDisc t U (o r) (u r) (v r) (ε r))
    (h : e.DiscRule t φ V (o 0) (u 0) (v 0) (ε 0)) :
    e.DiscRule t φ V (o 1) (u 1) (v 1) (ε 1) := by
  intro γ hγ ν hν
  have hloc : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let F : I × I → ↥(e.surface t)ᶜ := fun z =>
    ⟨circleLoop (o z.1) (u z.1) (v z.1) (ε z.1) z.2, ((hd z.1).circle_mem z.2).2⟩
  have hF : Continuous F := (continuous_circleLoop ho hu hv hε).subtype_mk _
  have hend : ∀ r : I, F (r, 1) = F (r, 0) := fun r => Subtype.ext (by simp [F])
  have hrow0 : Continuous fun r : I => F (r, 0) := hF.comp (continuous_id.prodMk continuous_const)
  -- the starts, carried back from the last circle
  obtain ⟨x', hx', hx'0⟩ := hφ.exists_follows (hrow0.comp unitInterval.continuous_symm) (ν 0)
  have hx : Follows φ (fun r => F (r, 0)) (x' ∘ unitInterval.symm) := by
    simpa [Function.comp_def] using hx'.comp unitInterval.continuous_symm
  have hline : ∀ r, ∃ μ : I → X, Follows φ (fun s => F (r, s)) μ ∧ μ 0 = x' (unitInterval.symm r) :=
    fun r => hφ.exists_follows (hF.comp (continuous_const.prodMk continuous_id)) _
  choose μ hμ hμ0 using hline
  have hall : Follows φ F fun z => μ z.1 z.2 :=
    hφ.follows_prod_of_row hF hμ (s₀ := 0) (by simpa [hμ0, Function.comp_def] using hx)
  have hE : Follows φ (fun r => F (r, 0)) fun r => μ r 1 := by
    have := hall.comp (f := fun r : I => (r, (1 : I))) (by fun_prop)
    simpa [Function.comp_def, hend] using this
  have hVx : Follows φ (fun r => F (r, 0)) fun r => V (F (r, 0)) ◃ x' (unitInterval.symm r) :=
    IsLocalCocycle.Follows.act (hV.follows_comp hrow0 fun r => ((hd r).circle_mem 0).1) hx
  have heq := congrFun (hE.eq hVx (s₀ := 0) (by
    rw [h (fun s => F (0, s)) (fun s => rfl) (μ 0) (hμ 0), hμ0])) 1
  have hγF : γ = fun s => F (1, s) := funext fun s => Subtype.ext (hγ s)
  subst hγF
  have hsame : μ 1 = ν := (hμ 1).eq hν (s₀ := 0) (by rw [hμ0]; simp [hx'0])
  rw [hsame] at heq
  rw [heq, show x' (unitInterval.symm 1) = ν 0 by simp [hx'0]]

/-- The flips near a point of a sheet with the sheet itself. -/
theorem IsGermColouring.eventually_sheetFlip_sheet (hc : e.IsGermColouring t c)
    (h : e.IsRegularAt t) {a : M} (ha : e.IsImmersedAt t a) :
    ∀ᶠ w in 𝓝 (e.toFun t a), ∀ᶠ x in 𝓝 (proj w),
      e.sheetFlip t c w x * e.sheetFlip t c (e.toFun t a) (proj w) =
        e.sheetFlip t c (e.toFun t a) x *
          if e.passesAbove t w a && e.positiveSide t a x then Rack.act' (c a) else 1 := by
  classical
  set L := e.sheetsAbove t (e.toFun t a)
  have himm : ∀ d ∈ L, e.IsImmersedAt t d := fun d hd => h.isImmersedAt_of_mem hd
  have hl := eventually_sheetsAbove_eq h (z := e.toFun t a) (l := a :: L)
    (List.pairwise_cons.2 ⟨fun d hd => (h.mem_sheetsAbove.1 hd).2, h.pairwise_sheetsAbove _⟩)
    (fun d => by
      rw [List.mem_cons, h.mem_sheetsAbove]
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · rcases hd with rfl | hd
        exacts [⟨rfl, le_rfl⟩, ⟨hd.1, hd.2.le⟩]
      · rcases hd.2.eq_or_lt with heq | hlt
        exacts [Or.inl (e.eq_of_shadow_level hd.1 heq.symm), Or.inr ⟨hd.1, hlt⟩])
    (List.forall_mem_cons.2 ⟨ha, himm⟩)
  have hproj : Tendsto proj (𝓝 (e.toFun t a)) (𝓝 (e.shadow t a)) := proj.continuous.tendsto _
  have hcol := ((tendsto_pointAt ha).comp hproj).eventually
    ((hc a).and (SheetData.eventually_positiveSide_iff ha (e.sheetData t ha)))
  have hhigh : ∀ᶠ w in 𝓝 (e.toFun t a), ∀ d ∈ {d | d ∈ L},
      lastCoord w < e.levelAt t d (proj w) := by
    refine L.finite_toSet.eventually_all.2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    have h3 := (continuousAt_levelAt (himm d hd)).self_of_nhds.tendsto.comp
      (h1.symm ▸ hproj : Tendsto proj (𝓝 (e.toFun t a)) (𝓝 (e.shadow t d)))
    rw [levelAt_self] at h3
    exact (lastCoord.continuous.tendsto _).eventually_lt h3 h2
  filter_upwards [hc.eventually_sheetFlip_eq h himm, hl, hhigh, hcol,
    hproj.eventually (eventually_pointAt ha)] with w hw hwl hwh hwc hwp
  have hfilter : L.filter (e.passesAbove t w) =
      L.filter fun d => decide (e.sideAt t d (proj w) = 0) :=
    List.filter_congr fun d hd => by simp only [passesAbove, hwh d hd, and_true]
  cases hpass : e.passesAbove t w a with
  | false =>
    refine hw.mono fun x hx => ?_
    rw [hx, Bool.false_and, if_neg Bool.false_ne_true, mul_one]
    refine congrArg (· * _) ?_
    rw [sheetFlip, hwl, List.filter_cons_of_neg (by simp [hpass]), hfilter]
  | true =>
    have hzero : e.sideAt t a (proj w) = 0 := by
      simp only [passesAbove, decide_eq_true_eq] at hpass
      exact hpass.1
    simp only [Function.comp_apply] at hwc
    rw [(hwp hzero).1] at hwc
    filter_upwards [hw, hwc.2] with x hx hx'
    have hbit : e.positiveSide t (e.pointAt t a (proj w)) x = e.positiveSide t a x := by
      rw [Bool.eq_iff_iff, hx', ← positiveSide_eq_true_iff ha]
    rw [hx, Bool.true_and, sheetFlip, hwl, List.filter_cons_of_pos hpass, hfilter, List.map_cons,
      Quandle.flipProduct, hbit, hwc.1]
    cases e.positiveSide t a x
    · simp [sheetFlip, L]
    · rw [if_pos rfl, if_pos rfl]
      have hconj : Rack.act' (e.sheetFlip t c (e.toFun t a) (proj w) (c a)) =
          e.sheetFlip t c (e.toFun t a) (proj w) * Rack.act' (c a) *
            (e.sheetFlip t c (e.toFun t a) (proj w))⁻¹ := Quandle.act'_flipProduct _ _ _ _
      rw [hconj]
      simp only [L, mul_assoc, inv_mul_cancel, mul_one]

variable (hφ : e.IsGermCocycle t c φ) (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
  (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)

include hφ hc h hfin in
/-- The rule at the disc of the normal and the vertical. -/
theorem eventually_discRule_normal (hV : e.IsSeed t c φ U V) {a : M} (haU : e.toFun t a ∈ U)
    (ha : e.IsImmersedAt t a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      e.DiscRule t φ V (e.toFun t a) (lift (e.normal t a) 0) up ε := by
  classical
  set x₀ := e.shadow t a
  set n := e.normal t a
  have hn : 0 < ⟪n, n⟫ := real_inner_self_pos.2 ((e.isImmersedAt_iff t a).1 ha)
  set S := e.sheetData t ha
  have hK : IsClosed {y : E4 | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y = e.shadow t b ∧
      lastCoord y ≤ e.level t b} := by
    have : {y : E4 | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y = e.shadow t b ∧
        lastCoord y ≤ e.level t b} = ⋃ b ∈ {b | ¬ e.IsImmersedAt t b},
          {y | proj y = e.shadow t b ∧ lastCoord y ≤ e.level t b} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [this]
    exact hfin.isClosed_biUnion fun b _ =>
      (isClosed_eq proj.continuous continuous_const).inter
        (isClosed_le lastCoord.continuous continuous_const)
  obtain ⟨N, hN, hNsub⟩ := mem_comap.1 (hV.eventually_eq a haU)
  have hgood : ∀ᶠ y in 𝓝 (e.toFun t a), y ∈ N ∧
      (∀ b, ¬ e.IsImmersedAt t b → proj y = e.shadow t b → ¬ lastCoord y < e.level t b) ∧
      ∀ᶠ x in 𝓝 (proj y), e.sheetFlip t c y x * e.sheetFlip t c (e.toFun t a) (proj y) =
        e.sheetFlip t c (e.toFun t a) x *
          if e.passesAbove t y a && e.positiveSide t a x then Rack.act' (c a) else 1 := by
    filter_upwards [hN, hc.eventually_sheetFlip_sheet h ha,
      hK.isOpen_compl.mem_nhds fun ⟨b, hb, hp, _⟩ => hb (h.branch_alone b a hb hp ▸ ha)]
      with y h1 h2 h3
    exact ⟨h1, fun b hb hp hlt => h3 ⟨b, hb, hp, hlt.le⟩, h2⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hgood
  -- the side along the normal
  have hsign : ∀ᶠ θ in 𝓝 (0 : ℝ), (0 < θ → 0 < S.side (t, x₀ + θ • n)) ∧
      (θ < 0 → S.side (t, x₀ + θ • n) < 0) := by
    have hmono := S.eventually_side_lt hn
    have h1 : Tendsto (fun θ : ℝ => (x₀, θ)) (𝓝 0) (𝓝 (x₀, 0)) := by
      simpa using (continuous_const.prodMk continuous_id).tendsto (0 : ℝ)
    have h2 : Tendsto (fun θ : ℝ => (x₀ + θ • n, -θ)) (𝓝 0) (𝓝 (x₀, 0)) := by
      have hcont : Continuous fun θ : ℝ => (x₀ + θ • n, -θ) := by fun_prop
      simpa using hcont.tendsto 0
    filter_upwards [h1.eventually hmono, h2.eventually hmono] with θ h1' h2'
    refine ⟨fun hθ => ?_, fun hθ => ?_⟩
    · have := h1' hθ
      rwa [S.side_self] at this
    · have h3 := h2' (neg_pos.2 hθ)
      rw [show x₀ + θ • n + (-θ) • n = x₀ by rw [neg_smul]; abel] at h3
      rwa [show S.side (t, x₀) = 0 from S.side_self] at h3
  obtain ⟨η, hη, hηsign⟩ := Metric.eventually_nhds_iff.1 hsign
  have hrad : (0 : ℝ) < ‖lift n 0‖ + ‖up‖ + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη (div_pos hr hrad))] with ε hε
  intro γ hγ ν hν
  have hεpos : 0 < ε := hε.1
  have hεr : ε * (‖lift n 0‖ + ‖up‖) < r := by
    have h1 := (lt_div_iff₀ hrad).1 (hε.2.trans_le (min_le_right _ _))
    nlinarith
  set θ : I → ℝ := fun s => ε * Real.cos (2 * Real.pi * s)
  have hp : ∀ s, proj (γ s).1 = x₀ + θ s • n := fun s => by
    rw [hγ, circleLoop_apply]
    ext i
    fin_cases i <;> simp [θ, x₀, shadow, lift, up] <;> ring
  have hh : ∀ s : I, lastCoord (γ s).1 = e.level t a + ε * Real.sin (2 * Real.pi * s) := fun s => by
    rw [hγ, circleLoop_apply]
    simp [lift, up, level]
  have hmem : ∀ s, (γ s).1 ∈ Metric.ball (e.toFun t a) r := fun s => by
    rw [Metric.mem_ball, hγ, circleLoop_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hεpos.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hεpos.le) hεr
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
  have hθ : ∀ s, (0 < θ s → e.positiveSide t a (x₀ + θ s • n) = true) ∧
      (θ s ≤ 0 → e.positiveSide t a (x₀ + θ s • n) = false) ∧
      (e.sideAt t a (x₀ + θ s • n) = 0 → θ s = 0) := by
    intro s
    have h1 := hηsign (show dist (θ s) 0 < η by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hεpos]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hεpos.le (Real.abs_cos_le_one _))
        (hε.2.trans_le (min_le_left _ _)))
    refine ⟨fun hs => (positiveSide_eq_true_iff ha).2 (h1.1 hs), fun hs => ?_, fun hs => ?_⟩
    · rcases hs.lt_or_eq with hlt | heq
      · simp [positiveSide, sideAt_eq ha, S, (h1.2 hlt).le.not_gt]
      · rw [heq, zero_smul, add_zero]
        exact positiveSide_self a
    · rw [sideAt_eq ha] at hs
      rcases lt_trichotomy (θ s) 0 with hlt | heq | hgt
      · exact absurd hs (h1.2 hlt).ne
      · exact heq
      · exact absurd hs (h1.1 hgt).ne'
  have hpass : ∀ s : I, e.passesAbove t (γ s).1 a = true → (s : ℝ) = 3 / 4 := fun s hs => by
    simp only [passesAbove, decide_eq_true_eq, hp, hh] at hs
    have hθ0 := (hθ s).2.2 hs.1
    have hcos : Real.cos (2 * Real.pi * s) = 0 := (mul_eq_zero.1 hθ0).resolve_left hεpos.ne'
    refine eq_three_quarters s.2 hcos ?_
    have h2 := hs.2
    rw [hθ0, zero_smul, add_zero, levelAt_self] at h2
    by_contra hle
    nlinarith [mul_nonneg hεpos.le (not_lt.1 hle)]
  have hpass' : ∀ s : I, (s : ℝ) = 3 / 4 → e.passesAbove t (γ s).1 a = true := fun s hs => by
    have hang : 2 * Real.pi * (s : ℝ) = Real.pi / 2 + Real.pi := by rw [hs]; ring
    have hθ0 : θ s = 0 := by
      simp only [θ, hang, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
    simp only [passesAbove, decide_eq_true_eq, hp, hh, hθ0, zero_smul, add_zero]
    refine ⟨sideAt_self ha, ?_⟩
    rw [levelAt_self, hang, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith
  set h₀ := fun s : I => e.sheetFlip t c (e.toFun t a) (proj (γ s).1)
  set y₀ := (h₀ 0).symm (ν 0)
  let B : I → X := fun s => if (3 / 4 : ℝ) < s then c a ◃ y₀ else y₀
  have hg : Follows φ γ fun s => h₀ s (B s) := by
    intro s
    obtain ⟨-, hoff, hflip⟩ := hball (hmem s)
    have hcur : Continuous fun s' : I => proj (γ s').1 := by
      rw [funext hp]
      show Continuous fun s' : I => x₀ + (ε * Real.cos (2 * Real.pi * s')) • n
      fun_prop
    have hnb : ∀ᶠ s' in 𝓝 s, (if e.passesAbove t (γ s).1 a &&
        e.positiveSide t a (proj (γ s').1) then Rack.act' (c a) else 1) (B s) = B s' := by
      cases hps : e.passesAbove t (γ s).1 a with
      | false =>
        have hne : (s : ℝ) ≠ 3 / 4 := fun h0 => by rw [hpass' s h0] at hps; exact Bool.noConfusion hps
        rcases hne.lt_or_gt with hlt | hgt
        · filter_upwards [(continuous_subtype_val.tendsto s).eventually (eventually_lt_nhds hlt)]
            with s' hs'
          simp [B, hlt.not_gt, hs'.not_gt]
        · filter_upwards [(continuous_subtype_val.tendsto s).eventually (eventually_gt_nhds hgt)]
            with s' hs'
          simp [B, hgt, hs']
      | true =>
        have hs34 := hpass s hps
        filter_upwards [(continuous_subtype_val.tendsto s).eventually
          (eventually_gt_nhds (show (1 / 4 : ℝ) < s by rw [hs34]; norm_num))] with s' hs'
        have hπ := Real.pi_pos
        rcases le_or_gt (s' : ℝ) (3 / 4) with hle | hlt
        · have hcos : Real.cos (2 * Real.pi * s') ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
          rw [hp, (hθ s').2.1 (mul_nonpos_of_nonneg_of_nonpos hεpos.le hcos)]
          simp [B, hs34, hle.not_gt]
        · have hcos : 0 < Real.cos (2 * Real.pi * s') := by
            rw [← Real.cos_sub_two_pi]
            exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [s'.2.2]⟩
          rw [hp, (hθ s').1 (mul_pos hεpos hcos)]
          simp [B, hs34, hlt]
    filter_upwards [(hcur.tendsto s).eventually hflip, hnb] with s' hs' hB
    have hoff' : γ s' ∉ e.belowBranch t := fun ⟨b, hb, hbp, hlt⟩ =>
      (hball (hmem s')).2.1 b hb hbp hlt
    rw [hφ.apply_eq _ (fun ⟨b, hb, hbp, hlt⟩ => hoff b hb hbp hlt) _ hoff', eq_comm,
      Equiv.symm_apply_eq]
    show h₀ s' (B s') = (e.sheetFlip t c (γ s).1 (proj (γ s').1) * h₀ s) (B s)
    rw [hs', Equiv.Perm.mul_apply, hB]
  have hB0 : B 0 = y₀ := if_neg (by norm_num)
  have hB1 : B 1 = c a ◃ y₀ := if_pos (by norm_num)
  have h1 := congrFun (hν.eq hg (s₀ := 0) (by
    rw [hB0]; exact ((h₀ 0).apply_symm_apply _).symm)) 1
  have h01 : proj (γ 1).1 = proj (γ 0).1 := by rw [hγ, hγ]; simp
  rw [h1, hB1, show h₀ 1 = h₀ 0 from congrArg (e.sheetFlip t c (e.toFun t a)) h01]
  have haut : ∀ x y, h₀ 0 (x ◃ y) = h₀ 0 x ◃ h₀ 0 y :=
    Quandle.flipProduct_mem_automorphisms _ _ _
  rw [haut, show h₀ 0 y₀ = ν 0 from (h₀ 0).apply_symm_apply _]
  congr 1
  refine ((hNsub (show (γ 0).1 ∈ N from (hball (hmem 0)).1))
    fun ⟨b, hb, hbp, hlt⟩ => (hball (hmem 0)).2.1 b hb hbp hlt).symm

omit [CompactSpace M] [T2Space M] in
/-- Every neighbourhood of a point contains immersed points. -/
theorem exists_isImmersedAt_mem (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) {b : M} {W : Set M}
    (hW : W ∈ 𝓝 b) : ∃ a ∈ W, e.IsImmersedAt t a := by
  by_contra! hno
  set χ := A.chart b
  have hx : χ b ∈ χ.target := χ.map_source (A.mem_source b)
  have hmem : χ.target ∩ χ.symm ⁻¹' W ∈ 𝓝 (χ b) := by
    refine Filter.inter_mem (χ.open_target.mem_nhds hx) ((χ.continuousAt_symm hx) ?_)
    rwa [χ.left_inv (A.mem_source b)]
  exact (infinite_of_mem_nhds (χ b) hmem) (((hfin.subset hno).image χ).subset fun x hx' =>
    ⟨χ.symm x, hx'.2, χ.right_inv hx'.1⟩)

include hφ in
/-- The validity of the rule at small discs does not change near a frame. -/
theorem eventually_eventually_discRule_iff (hV : e.IsSeed t c φ U V) {a₀ : M} {u₀ v₀ : E4}
    (hdet : e.frameDet t a₀ u₀ v₀ ≠ 0) (ha₀ : e.toFun t a₀ ∈ U) :
    ∀ᶠ z : M × E4 × E4 in 𝓝 (a₀, u₀, v₀),
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), e.DiscRule t φ V (e.toFun t z.1) z.2.1 z.2.2 ε) ↔
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), e.DiscRule t φ V (e.toFun t a₀) u₀ v₀ ε) := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    Filter.eventually_prod_iff.1 (eventually_isDisc hdet hV.isOpen ha₀)
  obtain ⟨ε₁, hε₁, hεQ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hQ
  set χ := A.chart a₀
  have hx : χ a₀ ∈ χ.target := χ.map_source (A.mem_source a₀)
  have hc : ContinuousAt (fun w : E2 × E4 × E4 => (χ.symm w.1, w.2)) (χ a₀, u₀, v₀) :=
    (ContinuousAt.comp' (g := χ.symm) (f := fun w : E2 × E4 × E4 => w.1) (χ.continuousAt_symm hx) continuousAt_fst).prodMk continuousAt_snd
  have h0 : (χ.symm (χ a₀), (u₀, v₀)) = (a₀, u₀, v₀) := by rw [χ.left_inv (A.mem_source a₀)]
  have hW := hc.eventually (p := P) (by simpa only [h0] using hP)
  have hT : ∀ᶠ w : E2 × E4 × E4 in 𝓝 (χ a₀, u₀, v₀), w.1 ∈ χ.target :=
    continuousAt_fst.eventually (χ.open_target.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.and hT)
  have hd : ContinuousAt (fun z : M × E4 × E4 => (χ z.1, z.2)) (a₀, u₀, v₀) :=
    (ContinuousAt.comp' (g := χ) (f := fun z : M × E4 × E4 => z.1) (χ.continuousAt (A.mem_source a₀)) continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [hd.eventually (Metric.ball_mem_nhds _ hr),
    continuousAt_fst.eventually (χ.open_source.mem_nhds (A.mem_source a₀))] with z hz hzs
  -- straight paths in the chart
  have key : ∀ w w' : E2 × E4 × E4, w ∈ Metric.ball (χ a₀, u₀, v₀) r →
      w' ∈ Metric.ball (χ a₀, u₀, v₀) r → ∀ δ ε, δ ∈ Ioc 0 ε₁ → ε ∈ Ioc 0 ε₁ →
        e.DiscRule t φ V (e.toFun t (χ.symm w.1)) w.2.1 w.2.2 δ →
          e.DiscRule t φ V (e.toFun t (χ.symm w'.1)) w'.2.1 w'.2.2 ε := by
    intro w w' hw hw' δ ε hδ hε hrule
    let p : I → E2 × E4 × E4 := fun s => (1 - (s : ℝ)) • w + (s : ℝ) • w'
    have hp : ∀ s, p s ∈ Metric.ball (χ a₀, u₀, v₀) r := fun s =>
      (convex_ball _ _) hw hw' (by linarith [s.2.2]) s.2.1 (by ring)
    have hpc : Continuous p := by fun_prop
    have hoc : Continuous fun s => e.toFun t (χ.symm (p s).1) := by
      refine (e.continuous_toFun t).comp (continuous_iff_continuousAt.2 fun s => ?_)
      exact ContinuousAt.comp (f := fun s : I => (p s).1)
        (χ.continuousAt_symm (hball (hp s)).2) hpc.fst.continuousAt
    have hε' : ∀ s : I, (1 - (s : ℝ)) * δ + (s : ℝ) * ε ∈ Ioc 0 ε₁ := fun s => by
      simpa using (convex_Ioc (0 : ℝ) ε₁) hδ hε (a := 1 - (s : ℝ)) (b := (s : ℝ))
        (by linarith [s.2.2]) s.2.1 (by ring)
    have := DiscRule.of_family hφ.isLocalCocycle hV hoc hpc.snd.fst hpc.snd.snd
      (ε := fun s : I => (1 - (s : ℝ)) * δ + (s : ℝ) * ε) (by fun_prop)
      (fun s => hPQ (hball (hp s)).1 (hεQ (hε' s))) (by simpa [p] using hrule)
    simpa [p] using this
  have e1 : χ.symm (χ z.1, z.2).1 = z.1 := χ.left_inv hzs
  have e0 : χ.symm ((χ a₀, u₀, v₀) : E2 × E4 × E4).1 = a₀ := χ.left_inv (A.mem_source a₀)
  constructor
  · intro hh
    obtain ⟨δ, hδ, hδ'⟩ := (hh.and (Ioc_mem_nhdsGT hε₁)).exists
    filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
    have := key _ _ hz (Metric.mem_ball_self hr) δ ε hδ' hε (by rw [e1]; exact hδ)
    rwa [e0] at this
  · intro hh
    obtain ⟨δ, hδ, hδ'⟩ := (hh.and (Ioc_mem_nhdsGT hε₁)).exists
    filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
    have := key _ _ (Metric.mem_ball_self hr) hz δ ε hδ' hε (by rw [e0]; exact hδ)
    rwa [e1] at this

include hφ hc h hfin in
/-- **The rule holds at the small discs of all positive frames.** -/
theorem IsGermCocycle.eventually_discRule (hV : e.IsSeed t c φ U V) {a : M}
    (haU : e.toFun t a ∈ U) {u v : E4} (hpos : 0 < e.frameDet t a u v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), e.DiscRule t φ V (e.toFun t a) u v ε := by
  have himm : ∀ a, e.toFun t a ∈ U → e.IsImmersedAt t a → ∀ u v, 0 < e.frameDet t a u v →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), e.DiscRule t φ V (e.toFun t a) u v ε := by
    intro a haU ha
    let G : E4 → E4 → Prop := fun u v =>
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), e.DiscRule t φ V (e.toFun t a) u v ε
    have hloc : ∀ u v, 0 < e.frameDet t a u v → ∀ᶠ w : E4 × E4 in 𝓝 (u, v), G w.1 w.2 ↔ G u v :=
      fun u v hv => (Continuous.tendsto (f := fun w : E4 × E4 => (a, w)) (by fun_prop)
        (u, v)).eventually (eventually_eventually_discRule_iff hφ hV hv.ne' haU)
    -- the second vector may move in a half-space
    have hsnd : ∀ u v v', 0 < e.frameDet t a u v → 0 < e.frameDet t a u v' → G u v → G u v' := by
      intro u v v' hv hv'
      have hlin : ∀ (p q : E4) (α β : ℝ), e.frameDet t a u (α • p + β • q) =
          α * e.frameDet t a u p + β * e.frameDet t a u q := fun p q α β => by
        simp only [frameDet, ← inner_cross₄, inner_add_right, real_inner_smul_right]
      have hpre : IsPreconnected {v | 0 < e.frameDet t a u v} := by
        refine Convex.isPreconnected fun p hp q hq α β hα hβ hαβ => ?_
        show 0 < e.frameDet t a u (α • p + β • q)
        rw [hlin]
        rcases hα.eq_or_lt with rfl | hα'
        · rw [show β = 1 by linarith, zero_mul, zero_add, one_mul]
          exact hq
        · exact add_pos_of_pos_of_nonneg (mul_pos hα' hp) (mul_nonneg hβ (le_of_lt hq))
      refine hpre.induction₂' (fun x y => G u x → G u y) (fun x hx => ?_)
        (fun x y z _ _ _ f g => g ∘ f) hv hv'
      refine nhdsWithin_le_nhds (((Continuous.tendsto (f := fun y : E4 => (u, y)) (by fun_prop)
        x).eventually (hloc u x hx)).mono fun y hy => ⟨hy.2, hy.1⟩)
    have hfst : ∀ u, e.IsTransverse t a u → ∀ v, 0 < e.frameDet t a u v → G u v := by
      let H : E4 → Prop := fun u => ∀ v, 0 < e.frameDet t a u v → G u v
      have hnorm : e.IsTransverse t a (lift (e.normal t a) 0) :=
        isTransverse_of_frameDet_ne_zero (frameDet_normal_up_pos ha).ne'
      have hH : H (lift (e.normal t a) 0) := fun v hv => hsnd _ _ v (frameDet_normal_up_pos ha) hv
        (eventually_discRule_normal hφ hc h hfin hV haU ha)
      intro u hu
      refine (Ambient.isPreconnected_isTransverse (e := e) t a).induction₂' (fun x y => H x → H y)
        (fun x hx => ?_) (fun x y z _ _ _ f g => g ∘ f) hnorm hu hH
      set p := e.meridianPartner t a x
      have hp : 0 < e.frameDet t a x p := frameDet_meridianPartner_pos hx
      have hopen : ∀ᶠ y : E4 in 𝓝 x, 0 < e.frameDet t a y p :=
        ((Continuous.tendsto (f := fun y : E4 => (a, y, p)) (by fun_prop) x).eventually
          (eventually_frameDet_pos hp))
      refine nhdsWithin_le_nhds ((hopen.and ((Continuous.tendsto (f := fun y : E4 => (y, p))
        (by fun_prop) x).eventually (hloc x p hp))).mono fun y hy => ⟨fun hX v hv => ?_,
          fun hY v hv => ?_⟩)
      · exact hsnd y p v hy.1 hv (hy.2.2 (hX p hp))
      · exact hsnd x p v hp hv (hy.2.1 (hY p hy.1))
    exact fun u v hv => hfst u (isTransverse_of_frameDet_ne_zero hv.ne') v hv
  by_cases ha : e.IsImmersedAt t a
  · exact himm a haU ha u v hpos
  · have hT : Tendsto (fun a' : M => (a', u, v)) (𝓝 a) (𝓝 (a, u, v)) :=
      (continuous_id.prodMk continuous_const).tendsto a
    obtain ⟨a', ⟨⟨ha'1, ha'2⟩, ha'U⟩, ha'⟩ := exists_isImmersedAt_mem hfin
      (((hT.eventually (eventually_eventually_discRule_iff hφ hV hpos.ne' haU)).and
        (hT.eventually (eventually_frameDet_pos hpos))).and
        (((e.continuous_toFun t).tendsto a).eventually (hV.isOpen.mem_nhds haU)))
    exact ha'1.1 (himm a' ha'U ha' u v ha'2)

end Family

end SurfaceKnot
