/-
Colourings of legs and colourings of a projection.
-/
import Canon.Lemmas.SurfaceKnot.ColourDetermines
import Canon.Lemmas.SurfaceKnot.ColourNear
import Canon.Lemmas.SurfaceKnot.GermToColouring
import Canon.Lemmas.SurfaceKnot.BranchPair

/-!
# Colourings of legs are colourings of the projection

At a time at which the projection is generic, the colours of the points in a colouring of legs
form a colouring of the projection, and this is a bijection.  Near each point the colours obey one
rule for all colourings at once, so over a finite quandle there are finitely many.

## Main results

* `SurfaceKnot.Family.IsRegularAt.eventually_colour_eq`: the rule of the colours.
* `SurfaceKnot.Family.IsRegularAt.colouringEquivGerm`: the bijection.
* `SurfaceKnot.Family.IsRegularAt.finite_colouring`: finiteness.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t R : ℝ} {X : Type*} [Quandle X] [Nonempty X] (H : e.Ambient)
  (h : e.IsRegularAt t) (hR : ∀ d, e.level t d ≤ R)

include h hR in
/-- Near a branch point all points have its colour. -/
theorem IsRegularAt.eventually_colour_eq_branch {b : M} (hb : ¬ e.IsImmersedAt t b) :
    ∀ᶠ a in 𝓝 b, ∀ K : e.Colouring t R X, K.colour a = K.colour b := by
  obtain ⟨W, -, hW⟩ := e.exists_isShortDomain (t := t) b (N := univ) univ_mem
  obtain ⟨r, hr, hrW⟩ : ∃ r > 0, ∀ x : E3, ∀ u : ℝ, dist x (e.shadow t b) < r →
      dist u (e.level t b) < r → lift x u ∈ W := by
    have hc : Continuous fun q : E3 × ℝ => lift q.1 q.2 := continuous_lift
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto (e.shadow t b, e.level t b)).eventually (hW.isOpen.mem_nhds
        (show lift (e.shadow t b, e.level t b).1 (e.shadow t b, e.level t b).2 ∈ W from
          (lift_proj_lastCoord (e.toFun t b)).symm ▸ hW.mem)))
    exact ⟨r, hr, fun x u hx hu => @hball (x, u) (by rw [Prod.dist_eq]; exact max_lt hx hu)⟩
  have hsh : Continuous (e.shadow t) := proj.continuous.comp (e.continuous_toFun t)
  have hlev : Continuous (e.level t) := lastCoord.continuous.comp (e.continuous_toFun t)
  set κ := min (r / 2) 1 with hκ
  have hκ0 : 0 < κ := lt_min (half_pos hr) one_pos
  -- over nearby points of three-space the surface stays low
  obtain ⟨ρ, hρ, hlow⟩ := Metric.eventually_nhds_iff.1 (eventually_fibre_subset (e := e) (t := t)
    (x := e.shadow t b) (N := {d | dist (e.level t d) (e.level t b) < κ / 4}) fun d hd => by
      rw [h.branch_alone b d hb hd]
      exact (hlev.dist continuous_const).continuousAt.eventually_lt continuousAt_const
        (by rw [dist_self]; positivity))
  filter_upwards [(hsh.dist continuous_const).continuousAt.eventually_lt continuousAt_const
    (show dist (e.shadow t b) (e.shadow t b) < min ρ (r / 2) by
      rw [dist_self]; exact lt_min hρ (half_pos hr))] with a ha K
  have haρ : dist (e.shadow t a) (e.shadow t b) < ρ := ha.trans_le (min_le_left _ _)
  have har : dist (e.shadow t a) (e.shadow t b) < r / 2 := ha.trans_le (min_le_right _ _)
  set h₁ := e.level t b + κ with hh₁
  have hh₁R : h₁ ≤ R + 1 := by linarith [hR b, min_le_right (r / 2) 1]
  have hla : ∀ {d}, dist (e.shadow t d) (e.shadow t b) < ρ → e.level t d < h₁ := fun {d} hd => by
    have := hlow hd d rfl
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at this
    linarith
  have hclean : ∀ x u, dist x (e.shadow t b) < ρ → h₁ ≤ u → lift x u ∉ e.surface t := by
    rintro x u hx hu ⟨d, hd⟩
    have h1 : e.shadow t d = x := by rw [Family.shadow, hd, proj_lift]
    have h2 : e.level t d = u := by rw [Family.level, hd, lastCoord_lift]
    linarith [hla (d := d) (h1 ▸ hx)]
  have hbb : dist (e.shadow t b) (e.shadow t b) < ρ := by rwa [dist_self]
  -- a detour in two stages
  have stages : ∀ {d : M}, dist (e.shadow t d) (e.shadow t b) < ρ →
      dist (e.shadow t d) (e.shadow t b) < r / 2 → ∀ {y}, K.HasColour d y →
      ∃ (κ₁ : Path (e.toFun t d) (lift (e.shadow t d) h₁))
        (hl : IsLeg (e.surface t) R (κ₁.trans (upPath R (lift (e.shadow t d) h₁))).toContinuousMap),
        (∀ s, κ₁ s ∈ W) ∧ (∀ s, s ≠ 0 → κ₁ s ∉ e.surface t) ∧ K.toFun ⟨_, hl⟩ = y := by
    intro d hdρ hdr y hy
    have hfin := h.above_finite d
    have hup : ∀ u, h₁ ≤ u → ∀ d' ∈ e.above t d, ∀ δ ≤ κ / 4, δ ≤ |u - e.level t d'| := by
      intro u hu d' hd' δ hδ
      have h1 := hlow hdρ d' hd'.1
      simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1
      rw [abs_of_pos (by linarith)]
      linarith
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ∑ d' ∈ hfin.toFinset, ‖e.normal t d'‖ < r / 2 :=
      nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using half_pos hr))
    have hgap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ d' ∈ e.above t d, δ ≤ e.level t d' - e.level t d :=
      hfin.eventually_all.2 fun d' hd' => nhdsWithin_le_nhds (eventually_le_nhds (sub_pos.2 hd'.2))
    obtain ⟨δ, ⟨hyδ, hδ⟩, hδgap⟩ :=
      ((hy.and (Ioo_mem_nhdsGT (show (0 : ℝ) < κ / 4 by positivity))).and hgap).exists
    obtain ⟨ε, ⟨⟨hleg, hK⟩, hεs⟩, hε⟩ := ((hyδ.and hsmall).and eventually_mem_nhdsWithin).exists
    set G := e.detourCurve t d δ ε
    have hG : ∀ u, h₁ ≤ u → G u = lift (e.shadow t d) u := fun u hu => by
      show lift _ u = lift _ u
      rw [detourShift, dif_pos hfin, Finset.sum_eq_zero, add_zero]
      intro d' hd'
      rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ.1).2
        (hup u hu d' (hfin.mem_toFinset.1 hd') δ hδ.2.le))), zero_smul]
    let κ₁ : Path (e.toFun t d) (lift (e.shadow t d) h₁) := curvePath G (e.level t d) h₁ (by
      show lift (_ + e.detourShift t d δ ε _) _ = _
      rw [detourShift, dif_pos hfin, Finset.sum_eq_zero, add_zero]
      · exact lift_proj_lastCoord _
      intro d' hd'
      have := hδgap d' (hfin.mem_toFinset.1 hd')
      rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ.1).2
        (by rw [abs_sub_comm, abs_of_pos (by linarith [hδ.1])]; linarith))), zero_smul])
      (hG h₁ le_rfl)
    obtain ⟨hoff, -, hl, hj⟩ := e.joined_two_stages (κ := κ₁)
      (β := upPath R (lift (e.shadow t d) h₁)) hleg (hla hdρ) hh₁R (fun _ => rfl) fun s => by
        rw [upPath_apply, proj_lift, lastCoord_lift]
        exact (hG _ (by nlinarith [s.2.1])).symm
    refine ⟨κ₁, hl, fun s => ?_, hoff, (K.joined _ _ hj).trans hK⟩
    have hI : (1 - (s : ℝ)) * e.level t d + (s : ℝ) * h₁ ∈ Icc (e.level t d) h₁ :=
      convex_Icc _ _ ⟨le_rfl, (hla hdρ).le⟩ ⟨(hla hdρ).le, le_rfl⟩ (by linarith [s.2.2]) s.2.1
        (by ring)
    refine hrW _ _ ?_ ?_
    · calc dist (e.shadow t d + e.detourShift t d δ ε _) (e.shadow t b)
          ≤ dist (e.shadow t d + e.detourShift t d δ ε _) (e.shadow t d) +
            dist (e.shadow t d) (e.shadow t b) := dist_triangle _ _ _
        _ < r := by
          rw [dist_self_add_left]
          linarith [e.norm_detourShift_le hfin hδ.1 (le_of_lt hε)
            ((1 - (s : ℝ)) * e.level t d + (s : ℝ) * h₁)]
    · have h1 := hlow hdρ d rfl
      simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hI.1, hI.2, min_le_left (r / 2) 1]
  obtain ⟨y, hy⟩ := h.exists_hasColour hR a K
  obtain ⟨x, hx⟩ := h.exists_hasColour hR b K
  rw [Colouring.colour_eq hy, Colouring.colour_eq hx]
  obtain ⟨κa, hla', hκaW, hκa, rfl⟩ := stages haρ har hy
  obtain ⟨κb, hlb', hκbW, hκb, rfl⟩ := stages hbb (by rw [dist_self]; exact half_pos hr) hx
  -- the verticals slide over each other
  let Y := lift (e.shadow t b) h₁
  let m : I → E4 := fun u =>
    lift ((1 - (u : ℝ)) • e.shadow t b + (u : ℝ) • e.shadow t a) h₁
  have hm : ∀ u : I, dist ((1 - (u : ℝ)) • e.shadow t b + (u : ℝ) • e.shadow t a) (e.shadow t b) <
      min ρ (r / 2) := fun u => convex_ball _ _ (Metric.mem_ball_self (lt_min hρ (half_pos hr)))
        (Metric.mem_ball.2 ha) (by linarith [u.2.2]) u.2.1 (by ring)
  have hsegm : ∀ u s : I, ∃ x, dist x (e.shadow t b) < min ρ (r / 2) ∧
      Path.segment Y (m u) s = lift x h₁ := fun u s => by
    refine ⟨(1 - (s : ℝ)) • e.shadow t b + (s : ℝ) •
      ((1 - (u : ℝ)) • e.shadow t b + (u : ℝ) • e.shadow t a),
      convex_ball _ _ (Metric.mem_ball_self (lt_min hρ (half_pos hr))) (Metric.mem_ball.2 (hm u))
        (by linarith [s.2.2]) s.2.1 (by ring), ?_⟩
    rw [Path.segment_apply, AffineMap.lineMap_apply_module]
    refine eq_of_proj_lastCoord ?_ ?_
    · simp [m, Y, map_add, map_smul]
    · simp [m, Y, lift]
      ring
  let P : ∀ u : I, Path (e.toFun t b) (lift (proj (m u)) (R + 1)) := fun u =>
    (κb.trans (Path.segment Y (m u))).trans (upPath R (m u))
  have hq : ∀ x : E3, R < lastCoord (lift x (R + 1)) := fun x => by rw [lastCoord_lift]; linarith
  have hstem : ∀ u s, s ≠ 0 → κb.trans (Path.segment Y (m u)) s ∉ e.surface t := fun u s hs =>
    trans_notMem_of_ne_zero hκb (fun s' => by
      obtain ⟨x, hx, he⟩ := hsegm u s'
      rw [he]
      exact hclean x h₁ (hx.trans_le (min_le_left _ _)) le_rfl) hs
  have hleg : ∀ u, IsLeg (e.surface t) R (P u).toContinuousMap := fun u =>
    IsLeg.of_parts ⟨b, rfl⟩ (hq _) (hstem u) fun s => by
      rw [upPath_apply]
      exact hclean _ _ (by simpa [m] using (hm u).trans_le (min_le_left _ _))
        (by rw [lastCoord_lift]; nlinarith [s.2.1])
  have hW' : ∀ u s, κb.trans (Path.segment Y (m u)) s ∈ W := fun u s => by
    rw [Path.trans_apply]
    split_ifs
    · exact hκbW _
    · obtain ⟨x, hx, he⟩ := hsegm u _
      rw [he]
      refine hrW _ _ (hx.trans_le ((min_le_right _ _).trans (by linarith))) ?_
      rw [Real.dist_eq, hh₁, add_sub_cancel_left, abs_of_pos hκ0]
      linarith [min_le_left (r / 2) 1]
  have hj : Joined (⟨_, hleg 0⟩ : Leg (e.surface t) R) ⟨_, hleg 1⟩ :=
    Leg.joined_of_family (fun u => P u)
      (Path.trans_continuous_family _ (Path.trans_continuous_family (fun _ => κb)
        (κb.continuous.comp continuous_snd) (fun u => Path.segment Y (m u)) (by
          show Continuous fun q : I × I => Path.segment Y (m q.1) q.2
          simp only [Path.segment_apply, AffineMap.lineMap_apply_module, m]
          fun_prop)) (fun u => upPath R (m u)) (by
          show Continuous fun q : I × I => upPath R (m q.1) q.2
          simp only [upPath_apply, m]
          fun_prop))
      hleg (fun _ => rfl) fun _ => rfl
  have short : ∀ {p y₁ y₂ : E4} (st : Path p y₂) (hy : y₁ = y₂) (u : I), m u = y₁ →
      p ∈ e.surface t → (∀ s, s ≠ 0 → st s ∉ e.surface t) → (∀ s, st s ∈ W) →
      ∀ hl : IsLeg (e.surface t) R (st.trans (upPath R y₂)).toContinuousMap,
        K.toFun ⟨_, hleg u⟩ = K.toFun ⟨_, hl⟩ := by
    intro p y₁ y₂ st hy u hu hp hst hstW hl
    subst hy hu
    exact K.joined _ _ (hW.joined _ _ _ _ _ (hW' u) hstW)
  rw [← short κb rfl 0 (by simp [m]) ⟨b, rfl⟩ hκb hκbW hlb',
    ← short κa rfl 1 (by simp [m]) ⟨a, rfl⟩ hκa hκaW hla']
  exact (K.joined _ _ hj).symm

include H h hR in
/-- **The colours obey the rule of a colouring of the projection**, near each point at once for
all colourings. -/
theorem IsRegularAt.eventually_colour_eq (a : M) :
    ∀ᶠ a' in 𝓝 a, ∀ K : e.Colouring t R X,
      K.colour a' = e.sheetFlip t K.colour (e.toFun t a) (e.shadow t a') (K.colour a) := by
  classical
  have himm : ∀ d ∈ e.above t a, e.IsImmersedAt t d := fun d hd => by
    by_contra hn
    obtain rfl : a = d := h.branch_alone d a hn hd.1.symm
    exact lt_irrefl _ hd.2
  by_cases ha : e.IsImmersedAt t a
  swap
  · have hnil : e.sheetsAbove t (e.toFun t a) = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd => by
      obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
      rw [h.branch_alone a d ha h1] at h2
      exact lt_irrefl _ h2
    refine (h.eventually_colour_eq_branch (X := X) hR ha).mono fun a' ha' K => ?_
    rw [ha', sheetFlip, hnil]
    rfl
  have hev := ((Continuous.prodMk_right t).tendsto a).eventually
    (H.eventually_hasColour (X := X) (convex_singleton t)
      (fun τ hτ => (show τ = t from hτ) ▸ hR) rfl ha _ (h.pairwise_sheetsAbove _)
      (fun d => h.mem_sheetsAbove) fun d hd => himm d (h.mem_sheetsAbove.1 hd))
  filter_upwards [hev] with a' ha' K
  have h' := ha' rfl (fun d => e.positiveSide t d (e.shadow t a')) (fun d hd => by
    simp [positiveSide, sideAt_eq (himm d (h.mem_sheetsAbove.1 hd))]) K
  rw [show H.moveColouring (convex_singleton t) (fun τ hτ => (show τ = t from hτ) ▸ hR) rfl rfl K
    = K from Colouring.ext (funext fun γ => K.joined _ _ (H.joined_transfer_self (convex_singleton t)
      (fun τ hτ => (show τ = t from hτ) ▸ hR) rfl γ))] at h'
  exact Colouring.colour_eq h'

include H h hR in
/-- The colours form a colouring of the projection. -/
theorem IsRegularAt.isGermColouring_colour (K : e.Colouring t R X) :
    e.IsGermColouring t K.colour :=
  fun a => (h.eventually_colour_eq H hR a).mono fun _ ha => ha K

/-- **Colourings of legs correspond to colourings of the projection** by their colours. -/
def IsRegularAt.colouringEquivGerm (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) :
    e.Colouring t R X ≃ {c : M → X // e.IsGermColouring t c} where
  toFun K := ⟨K.colour, h.isGermColouring_colour H hR K⟩
  invFun c := (c.2.exists_colouring h hfin hR).choose
  left_inv K := h.colouring_ext hR hfin fun a => Colouring.colour_eq
    (((h.isGermColouring_colour H hR K).exists_colouring h hfin hR).choose_spec a)
  right_inv c := Subtype.ext (funext fun a => Colouring.colour_eq
    ((c.2.exists_colouring h hfin hR).choose_spec a))

include H h hR in
/-- A finite quandle has finitely many colourings. -/
theorem IsRegularAt.finite_colouring (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) [Finite X] :
    Finite (e.Colouring t R X) := by
  choose N hN hrule using fun a => eventually_iff_exists_mem.1 (h.eventually_colour_eq (X := X) H hR a)
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover N fun a _ => hN a
  let F : Set M := ⋃ a ∈ s, insert a {d | d ∈ e.sheetsAbove t (e.toFun t a)}
  have hF : F.Finite :=
    s.finite_toSet.biUnion fun a _ => (List.finite_toSet _).insert a
  have : Finite F := hF.to_subtype
  refine Finite.of_injective (fun K (a : F) => K.colour a.1) fun K K' hKK => ?_
  refine h.colouring_ext hR hfin fun a' => ?_
  obtain ⟨a, ha, haN⟩ : ∃ a ∈ s, a' ∈ N a := by simpa using hs (mem_univ a')
  have hag : ∀ d ∈ insert a {d | d ∈ e.sheetsAbove t (e.toFun t a)}, K.colour d = K'.colour d :=
    fun d hd => congrFun hKK ⟨d, mem_iUnion₂.2 ⟨a, ha, hd⟩⟩
  rw [hrule a a' haN K, hrule a a' haN K', hag a (mem_insert _ _), sheetFlip, sheetFlip,
    Quandle.flipProduct_congr fun d hd => ⟨rfl, fun _ => hag d (mem_insert_of_mem _ hd)⟩]

end Family

end SurfaceKnot
