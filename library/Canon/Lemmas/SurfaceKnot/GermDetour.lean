/-
The carried colour of a detour.
-/
import Canon.Lemmas.SurfaceKnot.GermTransport

/-!
# The colour carried along a detour

A detour from a point of the surface passes the sheets above it on their negative sides.  Along
it the colour of the point is carried, so that it is found again at the end.

## Main results

* `SurfaceKnot.Family.IsGermCocycle.eventually_legValue_detour`: small detours are legs with the
  colour of their starts.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology Quandles unitInterval
open IsLocalCocycle (Follows)

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t R : ℝ}
  {X : Type*} [Quandle X] {c : M → X}

/-- The sheets above nearby points of a vertical are those above one of them, with its own point
added below. -/
theorem IsRegularAt.eventually_sheetsAbove_vertical (h : e.IsRegularAt t) (x : E3) (h₀ : ℝ) :
    ∀ᶠ h' in 𝓝 h₀, e.sheetsAbove t (lift x h') = e.sheetsAbove t (lift x h₀) ∨
      ∃ d, e.toFun t d = lift x h₀ ∧ h' < h₀ ∧
        e.sheetsAbove t (lift x h') = d :: e.sheetsAbove t (lift x h₀) := by
  classical
  have hgap : ∀ᶠ h' in 𝓝 h₀, ∀ d ∈ {d | e.shadow t d = x}, e.level t d ≠ h₀ →
      (h' < e.level t d ↔ h₀ < e.level t d) := by
    refine (h.fibre_finite x).eventually_all.2 fun d _ => ?_
    rcases lt_trichotomy (e.level t d) h₀ with hlt | heq | hgt
    · exact (eventually_gt_nhds hlt).mono fun h' hh _ => iff_of_false hh.not_gt hlt.not_gt
    · exact Eventually.of_forall fun h' hne => absurd heq hne
    · exact (eventually_lt_nhds hgt).mono fun h' hh _ => iff_of_true hh hgt
  filter_upwards [hgap] with h' hh
  by_cases hex : ∃ d, e.toFun t d = lift x h₀ ∧ h' < h₀
  · obtain ⟨d, hd, hlt⟩ := hex
    refine Or.inr ⟨d, hd, hlt, ?_⟩
    have hd1 : e.shadow t d = x := by rw [shadow, hd, proj_lift]
    have hd2 : e.level t d = h₀ := by rw [level, hd, lastCoord_lift]
    refine h.sheetsAbove_eq (List.pairwise_cons.2 ⟨fun d' hd' => ?_, h.pairwise_sheetsAbove _⟩)
      fun d' => ?_
    · rw [hd2]
      exact (lastCoord_lift x h₀) ▸ (h.mem_sheetsAbove.1 hd').2
    · rw [List.mem_cons, h.mem_sheetsAbove, proj_lift, lastCoord_lift, proj_lift, lastCoord_lift]
      refine ⟨fun hm => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · rcases hm with rfl | ⟨h1, h2⟩
        · exact ⟨hd1, hd2 ▸ hlt⟩
        · exact ⟨h1, (hh d' h1 h2.ne').2 h2⟩
      · rcases eq_or_ne (e.level t d') h₀ with heq | hne
        · exact Or.inl (e.eq_of_shadow_level (h1.trans hd1.symm) (heq.trans hd2.symm))
        · exact Or.inr ⟨h1, (hh d' h1 hne).1 h2⟩
  · refine Or.inl (h.sheetsAbove_eq (h.pairwise_sheetsAbove _) fun d' => ?_)
    rw [h.mem_sheetsAbove, proj_lift, lastCoord_lift, proj_lift, lastCoord_lift]
    refine and_congr_right fun h1 => ?_
    rcases eq_or_ne (e.level t d') h₀ with heq | hne
    · refine iff_of_false heq.not_gt fun hlt => hex ⟨d', ?_, heq ▸ hlt⟩
      rw [← lift_proj_lastCoord (e.toFun t d'), ← heq]
      exact congrArg (fun y => lift y _) h1
    · exact (hh d' h1 hne).symm

variable [CompactSpace M] [T2Space M]

/-- The part of the projection of a point near `z` that matters for a path through it. -/
theorem IsGermColouring.eventually_vertical_step (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
    {x₀ : E3} {h₀ : ℝ} (himm : ∀ d, e.shadow t d = x₀ → h₀ ≤ e.level t d → e.IsImmersedAt t d) :
    ∀ᶠ p : E3 × ℝ in 𝓝 (x₀, h₀), (∀ d, e.toFun t d = lift x₀ h₀ →
        e.sideAt t d p.1 < 0 ∨ (e.passesAbove t (lift p.1 p.2) d = false ∧ h₀ < p.2)) →
      ∀ᶠ q : E3 × ℝ in 𝓝 p,
        e.sheetFlip t c (lift x₀ q.2) q.1 =
          e.sheetFlip t c (lift p.1 p.2) q.1 * e.sheetFlip t c (lift x₀ p.2) p.1 := by
  classical
  have hz : ∀ d, e.toFun t d = lift x₀ h₀ → e.IsImmersedAt t d := fun d hd => himm d
    (by rw [shadow, hd, proj_lift]) (by rw [level, hd, lastCoord_lift])
  have habove : ∀ d ∈ e.sheetsAbove t (lift x₀ h₀), e.IsImmersedAt t d := fun d hd => by
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    rw [proj_lift] at h1
    rw [lastCoord_lift] at h2
    exact himm d h1 h2.le
  have hT : Tendsto (fun p : E3 × ℝ => lift p.1 p.2) (𝓝 (x₀, h₀)) (𝓝 (lift x₀ h₀)) :=
    continuous_lift.tendsto (x₀, h₀)
  have hside0 : ∀ᶠ x in 𝓝 x₀, ∀ d ∈ {d | e.shadow t d = x₀},
      e.IsImmersedAt t d → ContinuousAt (e.sideAt t d) x := by
    refine (h.fibre_finite x₀).eventually_all.2 fun d hd => ?_
    by_cases him : e.IsImmersedAt t d
    · exact ((hd : e.shadow t d = x₀) ▸ continuousAt_sideAt him).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h' => absurd h' him
  filter_upwards [hT.eventually (hc.eventually_sheetFlip_eq_mul h habove hz),
    (continuous_snd.tendsto (x₀, h₀)).eventually
      (eventually_eventually_nhds.2 (h.eventually_sheetsAbove_vertical x₀ h₀)),
    (continuous_fst.tendsto (x₀, h₀)).eventually hside0] with p hp hlist hcont hside
  have hoff : ∀ d, e.toFun t d = lift x₀ h₀ → e.passesAbove t (lift p.1 p.2) d = false := by
    intro d hd
    rcases hside d hd with hneg | hpass
    · simp only [passesAbove, proj_lift, decide_eq_false_iff_not, not_and]
      exact fun h0 => absurd h0 hneg.ne
    · exact hpass.1
  -- near the step the list is that at the centre up to a sheet with a false bit
  have hsame : ∀ᶠ q : E3 × ℝ in 𝓝 p,
      e.sheetFlip t c (lift x₀ q.2) q.1 = e.sheetFlip t c (lift x₀ h₀) q.1 := by
    by_cases hex : ∃ d, e.toFun t d = lift x₀ h₀
    · obtain ⟨d, hd⟩ := hex
      rcases hside d hd with hneg | ⟨-, hlt⟩
      · have hd1 : e.shadow t d = x₀ := by rw [shadow, hd, proj_lift]
        filter_upwards [(continuous_snd.tendsto p).eventually hlist,
          (continuous_fst.tendsto p).eventually ((hcont d hd1 (hz d hd)).eventually_lt
            continuousAt_const hneg)] with q hq hq'
        rcases hq with hq | ⟨d', hd', -, hq⟩
        · rw [sheetFlip, hq]; rfl
        · obtain rfl : d' = d := e.injective t (hd'.trans hd.symm)
          rw [sheetFlip, hq, Quandle.flipProduct,
            show e.positiveSide t d' q.1 = false from decide_eq_false hq'.not_gt]
          simp [sheetFlip]
      · filter_upwards [(continuous_snd.tendsto p).eventually hlist,
          (continuous_snd.tendsto p).eventually (eventually_gt_nhds hlt)] with q hq hq'
        rcases hq with hq | ⟨d', -, hlt', -⟩
        · rw [sheetFlip, hq]; rfl
        · exact absurd hlt' hq'.not_gt
    · filter_upwards [(continuous_snd.tendsto p).eventually hlist] with q hq
      rcases hq with hq | ⟨d', hd', -⟩
      · rw [sheetFlip, hq]; rfl
      · exact absurd ⟨d', hd'⟩ hex
  have hp' := hp hoff
  rw [proj_lift] at hp'
  filter_upwards [hsame, (continuous_fst.tendsto p).eventually hp'] with q hq hq'
  rw [hq, hq', hsame.self_of_nhds]

/-- **A small detour is a leg that carries the colour of its start to its end.** -/
theorem IsGermCocycle.eventually_legValue_detour [Nonempty X]
    {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
    (hφ : e.IsGermCocycle t c φ) (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
    (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) (hR : ∀ a, e.level t a ≤ R) (a : M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ hleg : IsLeg (e.surface t) R (e.detour t a R δ ε),
        e.legValue t c φ ⟨_, hleg⟩ = c a := by
  classical
  have hfa : (e.above t a).Finite := h.above_finite a
  set x₀ := e.shadow t a with hx₀
  -- one width separating all the heights
  have hsep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ d ∈ e.above t a, δ < e.level t d - e.level t a ∧
      ∀ d' ∈ e.above t a, d' ≠ d → δ < |e.level t d' - e.level t d| := by
    refine hfa.eventually_all.2 fun d hd => ?_
    have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < e.level t d - e.level t a :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 hd.2)) fun δ hδ => hδ.2
    refine hlt.and (hfa.eventually_all.2 fun d' hd' => ?_)
    by_cases hne : d' = d
    · exact Eventually.of_forall fun _ hne' => absurd hne hne'
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 (e.level_ne hne
        (hd'.1.trans hd.1.symm))))] with δ hδ _
      exact hδ.2
  filter_upwards [hsep, eventually_mem_nhdsWithin] with δ hδ hδ0
  change (0 : ℝ) < δ at hδ0
  set η : ℝ → ℝ → E3 := fun ε hh => e.detourShift t a δ ε hh
  have hη : Continuous fun q : ℝ × ℝ => η q.1 q.2 := by
    simp only [η, detourShift, dif_pos hfa]
    fun_prop
  have hη0 : ∀ hh, η 0 hh = 0 := fun hh => by simp [η, detourShift, hfa]
  -- far from the sheets, and at the start, nothing is shifted
  have hshift : ∀ d ∈ e.above t a, ∀ ε hh, |hh - e.level t d| < δ →
      (∀ d' ∈ e.above t a, d' ≠ d → δ ≤ |hh - e.level t d'|) →
      η ε hh = (1 - |hh - e.level t d| / δ) • (-(ε • e.normal t d)) := by
    intro d hd ε hh hclose hfar
    simp only [η, detourShift, dif_pos hfa]
    rw [Finset.sum_eq_single_of_mem d (hfa.mem_toFinset.2 hd) fun d' hd' hne => ?_]
    · rw [max_eq_right (sub_nonneg.2 ((div_le_one hδ0).2 hclose.le))]
    · rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ0).2
        (hfar d' (hfa.mem_toFinset.1 hd') hne))), zero_smul]
  have hlow : ∀ ε hh, (∀ d ∈ e.above t a, δ ≤ |hh - e.level t d|) → η ε hh = 0 := by
    intro ε hh hfar
    simp only [η, detourShift, dif_pos hfa]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ0).2 (hfar d (hfa.mem_toFinset.1 hd)))), zero_smul]
  -- what is needed of each point of a detour
  set good : ℝ → ℝ → Prop := fun ε hh => e.level t a < hh →
    lift (x₀ + η ε hh) hh ∉ e.surface t ∧
      (∀ b, ¬ e.IsImmersedAt t b → proj (lift (x₀ + η ε hh) hh) = e.shadow t b →
        ¬ lastCoord (lift (x₀ + η ε hh) hh) < e.level t b) ∧
      ∀ᶠ q : E3 × ℝ in 𝓝 (x₀ + η ε hh, hh),
        e.sheetFlip t c (lift x₀ q.2) q.1 (c a) = e.sheetFlip t c (lift (x₀ + η ε hh) hh) q.1
          (e.sheetFlip t c (lift x₀ hh) (x₀ + η ε hh) (c a))
  have hgood : ∀ h₀ ∈ Icc (e.level t a) (R + 1),
      ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀, good q.1 q.2 := by
    intro h₀ hh₀
    have hT : Tendsto (fun q : ℝ × ℝ => (x₀ + η q.1 q.2, q.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀)
        (𝓝 (x₀, h₀)) := by
      have hcont : Continuous fun q : ℝ × ℝ => (x₀ + η q.1 q.2, q.2) := by fun_prop
      have h1 := hcont.tendsto (0, h₀)
      rw [hη0, add_zero, nhds_prod_eq] at h1
      exact h1.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    have hcl : IsClosed {y : E4 | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y = e.shadow t b ∧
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
    have hT4 : Tendsto (fun q : ℝ × ℝ => lift (x₀ + η q.1 q.2) q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀)
        (𝓝 (lift x₀ h₀)) := (continuous_lift.tendsto (x₀, h₀)).comp hT
    by_cases hbranch : ∃ b, ¬ e.IsImmersedAt t b ∧ x₀ = e.shadow t b ∧ h₀ ≤ e.level t b
    · obtain ⟨b, hb, hbx, hbh⟩ := hbranch
      obtain rfl : a = b := h.branch_alone b a hb hbx
      have hzero : ∀ ε hh, η ε hh = 0 := fun ε hh =>
        hlow ε hh fun d hd => absurd hd.2 (h.branch_alone a d hb hd.1 ▸ lt_irrefl _)
      have hnil : ∀ hh, e.level t a ≤ hh → e.sheetsAbove t (lift x₀ hh) = [] :=
        fun hh hle => List.eq_nil_iff_forall_not_mem.2 fun d hd => by
          obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
          rw [proj_lift] at h1
          rw [lastCoord_lift] at h2
          rw [h.branch_alone a d hb h1] at h2
          exact h2.not_ge hle
      obtain rfl : h₀ = e.level t a := le_antisymm hbh hh₀.1
      have hflip := hT4.eventually
        (p := fun y => ∀ x, e.sheetFlip t c y x (c a) = c a) (by
          rw [show lift x₀ (e.level t a) = e.toFun t a from lift_proj_lastCoord _]
          exact hc.eventually_sheetFlip_branch h hb)
      filter_upwards [hflip] with q hq hlt
      rw [hzero, add_zero] at hq ⊢
      refine ⟨fun ⟨d, hd⟩ => ?_, fun b' hb' hp hlt' => ?_, ?_⟩
      · have h1 : e.shadow t d = x₀ := by rw [shadow, hd, proj_lift]
        have h2 : e.level t d = q.2 := by rw [level, hd, lastCoord_lift]
        rw [h.branch_alone a d hb h1] at h2
        exact hlt.ne h2
      · rw [proj_lift] at hp
        rw [lastCoord_lift] at hlt'
        rw [h.branch_alone a b' hb hp.symm] at hlt'
        exact hlt.not_gt hlt'
      · filter_upwards [(continuous_snd.tendsto (x₀, q.2)).eventually (eventually_gt_nhds hlt)]
          with p hp
        simp only [sheetFlip, hnil _ hlt.le, hnil _ hp.le] at hq ⊢
        exact (hq p.1).symm
    · have himm : ∀ d, e.shadow t d = x₀ → h₀ ≤ e.level t d → e.IsImmersedAt t d :=
        fun d h1 h2 => by_contra fun hd => hbranch ⟨d, hd, h1.symm, h2⟩
      have hoffK : ∀ᶠ y in 𝓝 (lift x₀ h₀), ∀ b, ¬ e.IsImmersedAt t b →
          proj y = e.shadow t b → ¬ lastCoord y < e.level t b := by
        filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨b, hb, hp, hle⟩ => hbranch
          ⟨b, hb, proj_lift x₀ h₀ ▸ hp, lastCoord_lift x₀ h₀ ▸ hle⟩] with y hy b hb hp hlt
        exact hy ⟨b, hb, hp, hlt.le⟩
      -- near a sheet the shift goes to its negative side
      have hside : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀, e.level t a < q.2 →
          ∀ d, e.toFun t d = lift x₀ h₀ → e.sideAt t d (x₀ + η q.1 q.2) < 0 ∨
            (η q.1 q.2 = 0 ∧ h₀ < q.2) := by
        by_cases hex : ∃ d, e.toFun t d = lift x₀ h₀
        · obtain ⟨d, hd⟩ := hex
          have hd1 : e.shadow t d = x₀ := by rw [shadow, hd, proj_lift]
          have hd2 : e.level t d = h₀ := by rw [level, hd, lastCoord_lift]
          have hdi := himm d hd1 hd2.ge
          rcases eq_or_lt_of_le hh₀.1 with heq | hlt
          · -- the start
            have hda : d = a := e.eq_of_shadow_level hd1 (hd2.trans heq.symm)
            subst hda
            have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀,
                ∀ d' ∈ e.above t d, δ ≤ |q.2 - e.level t d'| := by
              refine hfa.eventually_all.2 fun d' hd' => ?_
              have h1 : δ < |h₀ - e.level t d'| := by
                rw [← hd2, abs_sub_comm, abs_of_pos (sub_pos.2 hd'.2)]
                exact (hδ d' hd').1
              have hc' : Tendsto (fun q : ℝ × ℝ => |q.2 - e.level t d'|)
                  (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀) (𝓝 |h₀ - e.level t d'|) :=
                ((continuous_id.sub continuous_const).abs.tendsto h₀).comp tendsto_snd
              exact (hc'.eventually (eventually_gt_nhds h1)).mono fun q hq => hq.le
            filter_upwards [hnear] with q hq hlt d' hd'
            obtain rfl : d' = d := e.injective t (hd'.trans hd.symm)
            exact Or.inr ⟨hlow _ _ hq, heq ▸ hlt⟩
          · have hda : d ∈ e.above t a := ⟨hd1, hd2 ▸ hlt⟩
            have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀, |q.2 - e.level t d| < δ / 2 ∧
                ∀ d' ∈ e.above t a, d' ≠ d → δ ≤ |q.2 - e.level t d'| := by
              refine (tendsto_snd.eventually (p := fun r : ℝ => |r - e.level t d| < δ / 2) ?_).and
                (hfa.eventually_all.2 fun d' hd' => ?_)
              · exact ((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt
                  continuousAt_const (by simp [hd2, half_pos hδ0])
              · by_cases hne : d' = d
                · exact Eventually.of_forall fun _ hne' => absurd hne hne'
                · refine (tendsto_snd.eventually (continuousAt_const.eventually_lt
                    ((continuous_id.sub continuous_const).abs.continuousAt) ?_)).mono
                      fun q hq _ => hq.le
                  show δ < |h₀ - e.level t d'|
                  rw [← hd2, abs_sub_comm]
                  exact (hδ d hda).2 d' hd' hne
            set S := e.sheetData t hdi
            have hn : 0 < ⟪e.normal t d, e.normal t d⟫ :=
              real_inner_self_nonneg.lt_of_ne fun h0 =>
                (e.isImmersedAt_iff t d).1 hdi (inner_self_eq_zero.1 h0.symm)
            have hmono := S.eventually_side_lt hn
            rw [hd1] at hmono
            have hT2 : Tendsto (fun q : ℝ × ℝ =>
                (x₀ + η q.1 q.2, (1 - |q.2 - e.level t d| / δ) * q.1))
                (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀) (𝓝 (x₀, 0)) := by
              have hcont : Continuous fun q : ℝ × ℝ =>
                  (x₀ + η q.1 q.2, (1 - |q.2 - e.level t d| / δ) * q.1) := by fun_prop
              have h1 := hcont.tendsto (0, h₀)
              rw [hη0, add_zero, mul_zero, nhds_prod_eq] at h1
              exact h1.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
            filter_upwards [hnear, hT2.eventually hmono,
              tendsto_fst.eventually (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))]
              with q hq hq' hε _ d' hd'
            obtain rfl : d' = d := e.injective t (hd'.trans hd.symm)
            left
            have hθ : 0 < 1 - |q.2 - e.level t d'| / δ := by
              rw [sub_pos, div_lt_one hδ0]
              linarith [hq.1]
            have h2 := hq' (mul_pos hθ hε)
            rw [sideAt_eq hdi]
            have he : x₀ + η q.1 q.2 + ((1 - |q.2 - e.level t d'| / δ) * q.1) • e.normal t d' =
                x₀ := by
              rw [hshift d' hda q.1 q.2 (by linarith [hq.1]) hq.2, smul_neg, smul_smul]
              abel
            rw [he] at h2
            calc S.side (t, x₀ + η q.1 q.2) < S.side (t, x₀) := h2
              _ = 0 := by rw [← hd1]; exact S.side_self
        · exact Eventually.of_forall fun q _ d hd => absurd ⟨d, hd⟩ hex
      have hsurf : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h₀,
          (∀ d, e.toFun t d = lift x₀ h₀ → e.sideAt t d (x₀ + η q.1 q.2) < 0 ∨
            (η q.1 q.2 = 0 ∧ h₀ < q.2)) →
          lift (x₀ + η q.1 q.2) q.2 ∉ e.surface t := by
        by_cases hex : ∃ d, e.toFun t d = lift x₀ h₀
        · obtain ⟨d, hd⟩ := hex
          have hd1 : e.shadow t d = x₀ := by rw [shadow, hd, proj_lift]
          have hd2 : e.level t d = h₀ := by rw [level, hd, lastCoord_lift]
          have hdi := himm d hd1 hd2.ge
          have hin : Tendsto (fun y : E4 => (t, y)) (𝓝 (lift x₀ h₀)) (𝓝 (t, e.toFun t d)) :=
            hd ▸ tendsto_const_nhds.prodMk_nhds tendsto_id
          filter_upwards [hT4.eventually (hin.eventually
            (e.sheetData t hdi).eventually_mem_surface_iff)] with q hq hs hmem
          obtain ⟨h1, h2⟩ := hq.1 hmem
          simp only [proj_lift, lastCoord_lift] at h1 h2
          rw [← sideAt_eq hdi] at h1
          rw [← levelAt_eq hdi] at h2
          rcases hs d hd with hneg | ⟨hzero, hgt⟩
          · exact hneg.ne h1
          · rw [hzero, add_zero, ← hd1, levelAt_self, hd2] at h2
            exact hgt.ne' h2
        · filter_upwards [hT4.eventually (isClosed_surface.isOpen_compl.mem_nhds
            fun ⟨d, hd⟩ => hex ⟨d, hd⟩)] with q hq _
          exact hq
      filter_upwards [hside, hsurf, hT4.eventually hoffK,
        hT.eventually (hc.eventually_vertical_step h himm)] with q hq hq' hq'' hstep hlt
      refine ⟨hq' (hq hlt), hq'', (hstep fun d hd => ?_).mono fun p hp => ?_⟩
      · refine (hq hlt d hd).imp id fun ⟨hzero, hgt⟩ => ⟨?_, hgt⟩
        simp only [passesAbove, proj_lift, lastCoord_lift, decide_eq_false_iff_not, not_and]
        intro _
        rw [hzero, add_zero, show x₀ = e.shadow t d by rw [shadow, hd, proj_lift], levelAt_self]
        rw [show e.level t d = h₀ by rw [level, hd, lastCoord_lift]]
        exact hgt.not_gt
      rw [hp]
      rfl
  -- the smallness of the shift
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hh ∈ Icc (e.level t a) (R + 1), good ε hh := by
    refine isCompact_Icc.induction_on (p := fun S => ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hh ∈ S, good ε hh)
      (by simp) (fun S T hST hT => hT.mono fun ε hε hh hhS => hε hh (hST hhS))
      (fun S T hS hT => (hS.and hT).mono fun ε hε hh hh' => hh'.elim (hε.1 hh) (hε.2 hh))
      fun h₀ hh₀ => ?_
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hgood h₀ hh₀)
    exact ⟨{hh | Q hh}, mem_nhdsWithin_of_mem_nhds hQ, hP.mono fun ε hε hh hQh => hPQ hε hQh⟩
  filter_upwards [hev] with ε hε
  have hla : e.level t a < R + 1 := by linarith [hR a]
  have hmem : ∀ s : I, e.detourHeight t a R s ∈ Icc (e.level t a) (R + 1) := fun s => by
    simp only [detourHeight, mem_Icc]
    constructor <;> nlinarith [s.2.1, s.2.2]
  have hpos : ∀ s : I, s ≠ 0 → e.level t a < e.detourHeight t a R s := fun s hs => by
    have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
    simp only [detourHeight]
    nlinarith
  have hstart : e.detour t a R δ ε 0 = e.toFun t a := by
    show lift (_ + e.detourShift t a δ ε _) _ = _
    rw [show e.detourHeight t a R 0 = e.level t a by simp [detourHeight],
      show e.detourShift t a δ ε (e.level t a) = 0 from hlow ε _ fun d hd => by
        rw [abs_sub_comm]; exact (hδ d hd).1.le.trans (le_abs_self _), add_zero]
    exact lift_proj_lastCoord _
  have hend : e.detourHeight t a R 1 = R + 1 := by simp [detourHeight]
  have hleg : IsLeg (e.surface t) R (e.detour t a R δ ε) := by
    refine ⟨⟨a, hstart.symm⟩, ?_, fun s hs => (hε _ (hmem s) (hpos s hs)).1⟩
    show R < lastCoord (lift _ _)
    rw [lastCoord_lift, hend]
    linarith
  refine ⟨hleg, ?_⟩
  obtain ⟨U, v, hv, haU⟩ := hφ.exists_isSeed hc h hfin a
  obtain ⟨N, hN, hNsub⟩ := mem_comap.1 (hv.eventually_eq a haU)
  set γ : Leg (e.surface t) R := ⟨_, hleg⟩
  set g : I → X := fun s => e.sheetFlip t c (lift x₀ (e.detourHeight t a R s))
    (x₀ + η ε (e.detourHeight t a R s)) (c a)
  have hnear0 : ∀ᶠ s in 𝓝 (0 : I), γ.1 s ∈ U ∧ γ.1 s ∈ N ∧
      (s ≠ 0 → g s = e.sheetFlip t c (e.toFun t a) (proj (γ.1 s)) (c a)) := by
    have hh : Tendsto (e.detourHeight t a R) (𝓝 0) (𝓝 (e.level t a)) := by
      have hcont : Continuous (e.detourHeight t a R) := by unfold detourHeight; fun_prop
      simpa [detourHeight] using hcont.tendsto 0
    have h1 := (γ.1.continuous.tendsto 0).eventually
      (show ∀ᶠ y in 𝓝 (γ.1 0), y ∈ U ∧ y ∈ N by
        rw [show γ.1 0 = e.toFun t a from hstart]
        exact Filter.inter_mem (hv.isOpen.mem_nhds haU) hN)
    filter_upwards [h1, hh.eventually (h.eventually_sheetsAbove_vertical x₀ (e.level t a))]
      with s hs hlist
    refine ⟨hs.1, hs.2, fun hs0 => ?_⟩
    have hea : lift x₀ (e.level t a) = e.toFun t a := lift_proj_lastCoord _
    rcases hlist with hlist | ⟨d, -, hlt, -⟩
    · simp only [g, sheetFlip, hlist, hea]
      rw [show proj (γ.1 s) = x₀ + η ε (e.detourHeight t a R s) from proj_lift _ _]
    · exact absurd hlt (hpos s hs0).not_gt
  obtain ⟨κ, hκ, hκU⟩ := exists_ne_zero_forall_le hnear0
  have hmax : Continuous fun s : I => max κ s := continuous_const.max continuous_id
  have hne : ∀ s : I, max κ s ≠ 0 := fun s h0 =>
    hκ (le_antisymm (h0 ▸ le_max_left κ s) κ.2.1)
  have hbelow : ∀ s : I, γ.tail κ hκ s ∉ e.belowBranch t := fun s ⟨b, hb, hp, hlt⟩ =>
    (hε _ (hmem _) (hpos _ (hne s))).2.1 b hb hp hlt
  refine hφ.legValue_eq hc h hfin ⟨U, v, hv, κ, hκ, fun s hs => (hκU s hs).1, g ∘ (max κ ·),
    fun s => ?_, ?_, ?_⟩
  · have hcur : Continuous fun s : I =>
        (x₀ + η ε (e.detourHeight t a R (max κ s)), e.detourHeight t a R (max κ s)) := by
      have : Continuous fun s : I => e.detourHeight t a R (max κ s) := by
        unfold detourHeight; fun_prop
      fun_prop
    filter_upwards [(hcur.tendsto s).eventually (hε _ (hmem _) (hpos _ (hne s))).2.2] with s' hs'
    rw [hφ.apply_eq _ (hbelow s) _ (hbelow s'), eq_comm, Equiv.symm_apply_eq]
    show g (max κ s') = e.sheetFlip t c (γ.1 (max κ s)) (proj (γ.1 (max κ s'))) (g (max κ s))
    rw [show proj (γ.1 (max κ s')) = x₀ + η ε (e.detourHeight t a R (max κ s')) from
      proj_lift _ _]
    exact hs'
  · have h0 : max κ 0 = κ := max_eq_left (show 0 ≤ κ from κ.2.1)
    show g (max κ 0) = _
    rw [h0, (hκU κ le_rfl).2.2 hκ]
    have h1 : (γ.tail κ hκ 0).1 = γ.1 κ := congrArg γ.1 h0
    refine ((hNsub (show (γ.tail κ hκ 0).1 ∈ N from h1 ▸ (hκU κ le_rfl).2.1) (hbelow 0)).trans
      ?_).symm
    rw [h1]
  · show g (max κ 1) = c a
    rw [max_eq_right (show κ ≤ 1 from κ.2.2)]
    simp only [g, hend]
    have hnil : e.sheetsAbove t (lift x₀ (R + 1)) = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun d hd => by
        have h2 := (h.mem_sheetsAbove.1 hd).2
        rw [lastCoord_lift] at h2
        linarith [hR d]
    rw [sheetFlip, hnil]
    rfl

end Family

end SurfaceKnot
