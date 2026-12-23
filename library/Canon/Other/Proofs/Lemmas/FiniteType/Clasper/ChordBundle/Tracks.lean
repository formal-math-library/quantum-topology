import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Arcs
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Twist
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChordBundle.Surgery
import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation

/-!
# The finger as a track

A curve over the line through the right leaf of the placed clasper gives an arc in the slab. Once
lifted by a multiple of the parameter that undoes the turn of the placement it rises uniformly
and so is a track, and that track is homotopic to one turn of the slot at `3` round the one
at `2`.

## Main definitions

* `Canon.Clasper.ChordBundle.eastClasp`: the turn of the slot at `3`.

## Main results

* `Canon.Clasper.ChordBundle.isArcs_slotArc`
* `Canon.Clasper.ChordBundle.homotopic_fingerTrack`
-/

noncomputable section

open Set Real Filter Function
open scoped ContDiff Topology

namespace Canon.Clasper.ChordBundle

open UnknotTube (V)
open PlaneMotion (point shadow slotPoint IsArcs IsTracks Homotopic IsHomotopyStep twist)

variable {s : ℝ} {S : Set ℂ} {x c : ℝ → ℝ}

/-- The parameter of the line through the right leaf at a height. -/
def lineParam (s z : ℝ) : ℝ := s * (100 * (z - 1 / 2))

theorem contDiff_lineParam (s : ℝ) : ContDiff ℝ ∞ (lineParam s) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem abs_lineParam (hs : s = 1 ∨ s = -1) (z : ℝ) :
    |lineParam s z| = 100 * |z - 1 / 2| := by
  rcases hs with rfl | rfl <;> simp [lineParam, abs_mul]

theorem two_le_abs_lineParam (hs : s = 1 ∨ s = -1) {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    2 ≤ |lineParam s z| := by
  rw [abs_lineParam hs]
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

open Classical in
/-- The arcs with the curve `(x u, u, c u)`, placed, in the place of the line over the slot at
`3`, and straight lines elsewhere. -/
def slotArc (s : ℝ) (x c : ℝ → ℝ) (q : ℂ) (z : ℝ) : V :=
  if q = slotPoint 2 then place s !₂[x (lineParam s z), lineParam s z, c (lineParam s z)]
  else point q z

theorem slotArc_slot (s : ℝ) (x c : ℝ → ℝ) (z : ℝ) : slotArc s x c (slotPoint 2) z =
    place s !₂[x (lineParam s z), lineParam s z, c (lineParam s z)] := if_pos rfl

theorem slotArc_other (s : ℝ) (x c : ℝ → ℝ) {q : ℂ} (hq : q ≠ slotPoint 2) (z : ℝ) :
    slotArc s x c q z = point q z := if_neg hq

/-- The line through the right leaf is placed over the slot at `3`. -/
theorem place_line (hs : s = 1 ∨ s = -1) (z : ℝ) :
    place s !₂[9, lineParam s z, 0] = point (slotPoint 2) z := by
  obtain ⟨hc, hn⟩ := cos_turn_of_ge hs (show (6 : ℝ) ≤ 9 by norm_num)
  ext i
  rw [place_apply]
  fin_cases i <;> simp [axisTurn, hc, hn, placeMaps, point, slotPoint_two, placeX_nine,
    placeY_eq.1 0 (by norm_num), placeZ]
  rcases hs with rfl | rfl <;> simp [lineParam]

/-- Curves that are the straight line from the parameter `2` on, lifted by at most the parameter,
and that miss the other lines at the parameter `0`, give arcs. -/
theorem isArcs_slotArc (hs : s = 1 ∨ s = -1)
    (hS : S ⊆ {slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps) (hSC : S ⊆ plan)
    (hx : ContDiff ℝ ∞ x) (hc : ContDiff ℝ ∞ c) (hout : ∀ u, 2 ≤ |u| → x u = 9 ∧ c u = 0)
    (hxb : ∀ u, |x u| ≤ 13) (hcb : ∀ u, |c u| ≤ |u|)
    (h0 : x 0 ∉ Icc (-21 / 2 : ℝ) (-6)) : IsArcs plan S (slotArc s x c) := by
  have hline : ∀ z, 2 ≤ |lineParam s z| →
      slotArc s x c (slotPoint 2) z = point (slotPoint 2) z := fun z hz => by
    rw [slotArc_slot, (hout _ hz).1, (hout _ hz).2, place_line hs]
  have hcurve : ContDiff ℝ ∞ fun z =>
      (!₂[x (lineParam s z), lineParam s z, c (lineParam s z)] : V) := by
    have hu := contDiff_lineParam s
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [hx.comp hu, hu, hc.comp hu]
  -- an arc does not meet the other lines
  have hmiss : ∀ q ∈ S, q ≠ slotPoint 2 → ∀ z z',
      slotArc s x c (slotPoint 2) z ≠ point q z' := by
    intro q hq hne z z' e
    rw [slotArc_slot] at e
    set u := lineParam s z
    have hsh : shadow (place s !₂[x u, u, c u]) = q := by rw [e]; simp
    rcases lines_cases hs (hsh.symm ▸ hS hq) with ⟨e0, e2⟩ | ⟨e0, e1, -⟩ | ⟨e0, e1⟩
    · refine hne ?_
      have : (!₂[x u, u, c u] : V) = !₂[9, lineParam s z, 0] := by
        simp at e0 e2
        simp [e0, e2, u]
      rw [← hsh, this, place_line hs]
      simp
    · simp at e0 e1
      rw [e1] at e0
      exact h0 ⟨e0.1.le, e0.2.le⟩
    · simp at e0 e1
      have := (hout u (by rw [abs_of_neg (by linarith [e1.2])]; linarith [e1.2])).1
      linarith
  refine ⟨fun q _ => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_, fun q _ z _ => ?_,
    fun q hq q' hq' z _ z' _ e => ?_⟩
  · by_cases h : q = slotPoint 2
    · subst h
      rw [show slotArc s x c (slotPoint 2) = _ from funext (slotArc_slot s x c)]
      exact (contDiff_place s).comp hcurve
    · rw [show slotArc s x c q = point q from funext (slotArc_other s x c h)]
      exact PlaneMotion.contDiff_point_left q
  · by_cases h : q = slotPoint 2
    · exact h ▸ hline z (two_le_abs_lineParam hs hz)
    · exact slotArc_other s x c h z
  · by_cases h : q = slotPoint 2
    · subst h
      rcases le_or_gt 2 |lineParam s z| with hu | hu
      · rw [hline z hu]
        exact ⟨by simpa using hSC hq, by simpa using hz⟩
      · set u := lineParam s z
        set p : V := !₂[x u, u, c u]
        obtain ⟨hy, hw⟩ := abs_axisTurn_le s (p := p) (A := 2) (by simpa [p] using hu.le)
          (by simpa [p] using (hcb u).trans hu.le)
        norm_num at hy hw
        rw [slotArc_slot]
        refine ⟨interior_subset (mem_interior_plan ?_ ?_), ?_⟩
        · simp only [shadow, place_apply, axisTurn_zero]
          exact (placeX_bounds (by simpa [p] using hxb u)).trans (by norm_num)
        · simp only [shadow, place_apply]
          exact placeY_bounds hy
        · rw [place_apply, show placeMaps 2 = placeZ from rfl, placeZ, mem_Icc]
          constructor <;> linarith [(abs_le.1 hw).1, (abs_le.1 hw).2]
    · rw [slotArc_other s x c h]
      exact ⟨by simpa using hSC hq, by simpa using hz⟩
  · by_cases h : q = slotPoint 2
    · subst h
      rw [show slotArc s x c (slotPoint 2) = _ from funext (slotArc_slot s x c)]
      have hd := (hcurve.differentiable (by simp) z).hasDerivAt
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt z hd
      have hu : HasDerivAt (lineParam s) (s * (100 * 1)) z :=
        (((hasDerivAt_id z).sub_const _).const_mul 100).const_mul s
      have hv := (h1.congr_of_eventuallyEq (.of_forall fun w => by simp)).unique hu
      refine fun e0 => ?_
      have := ((contDiff_place s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z hd
      rw [show (fun z => place s !₂[x (lineParam s z), lineParam s z, c (lineParam s z)]) =
        place s ∘ fun z => !₂[x (lineParam s z), lineParam s z, c (lineParam s z)] from rfl,
        this.deriv, ← map_zero (fderiv ℝ (place s)
          (!₂[x (lineParam s z), lineParam s z, c (lineParam s z)] : V))] at e0
      rw [(bijective_fderiv_place s _).1 e0] at hv
      simp at hv
      rcases hs with rfl | rfl <;> norm_num at hv
    · rw [show slotArc s x c q = point q from funext (slotArc_other s x c h),
        (PlaneMotion.hasDerivAt_point q z).deriv]
      exact fun h0 => one_ne_zero (α := ℝ) (by simpa using congrArg (fun y : V => y 2) h0)
  · by_cases h : q = slotPoint 2 <;> by_cases h' : q' = slotPoint 2
    · subst h h'
      rw [slotArc_slot, slotArc_slot] at e
      have := congrArg (fun y : V => y 1) (place_injective s e)
      simp at this
      refine ⟨rfl, ?_⟩
      rcases hs with rfl | rfl <;> simp [lineParam] at this <;> linarith
    · subst h
      rw [slotArc_other s x c h'] at e
      exact absurd e (hmiss q' hq' h' z z')
    · subst h'
      rw [slotArc_other s x c h] at e
      exact absurd e.symm (hmiss q hq h z' z)
    · rw [slotArc_other s x c h, slotArc_other s x c h'] at e
      exact PlaneMotion.point_inj.1 e

/-- The lift that undoes the turn, as a factor of the parameter, up to the sign. -/
def liftFactor (t : ℝ) : ℝ := cos (turnAngle t) / (1 + sin (turnAngle t))

theorem contDiff_liftFactor : ContDiff ℝ ∞ liftFactor :=
  contDiff_turnAngle.cos.div (contDiff_const.add contDiff_turnAngle.sin) fun t => by
    linarith [sin_nonneg_of_nonneg_of_le_pi (turnAngle_mem t).1
      ((turnAngle_mem t).2.trans (by linarith [pi_pos]))]

theorem liftFactor_mem (t : ℝ) : liftFactor t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := turnAngle_mem t
  have hs := sin_nonneg_of_nonneg_of_le_pi a (b.trans (by linarith [pi_pos]))
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], b⟩
  refine ⟨div_nonneg hc (by linarith), (div_le_one (by linarith)).2 ?_⟩
  linarith [cos_le_one (turnAngle t)]

theorem liftFactor_of_ge {t : ℝ} (h : 6 ≤ t) : liftFactor t = 0 := by
  simp [liftFactor, turnAngle_of_ge h]

theorem six_le_of_liftFactor_eq_zero {t : ℝ} (h : liftFactor t = 0) : 6 ≤ t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b⟩ := turnAngle_mem t
  have h1 : smoothTransition (t / 6) < 1 := by
    have := smoothTransition.pos_of_pos (x := 1 - t / 6) (by linarith)
    rw [smoothTransition_one_sub] at this
    linarith
  have hlt' : turnAngle t < π / 2 := mul_lt_of_lt_one_right (by positivity) h1
  refine (div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt'⟩) ?_).ne' h
  linarith [sin_nonneg_of_nonneg_of_le_pi a (b.trans (by linarith [pi_pos]))]

/-- Lifted by the factor times the parameter a point rises uniformly. -/
theorem axisTurn_lift (hs : s = 1 ∨ s = -1) (t u : ℝ) :
    axisTurn s !₂[t, u, s * (liftFactor t * u)] 1 = liftFactor t * u ∧
      axisTurn s !₂[t, u, s * (liftFactor t * u)] 2 = s * u := by
  have h1 : (0 : ℝ) < 1 + sin (turnAngle t) := by
    linarith [sin_nonneg_of_nonneg_of_le_pi (turnAngle_mem t).1
      ((turnAngle_mem t).2.trans (by linarith [pi_pos]))]
  have hp := sin_sq_add_cos_sq (turnAngle t)
  rcases hs with rfl | rfl <;> simp [axisTurn, liftFactor] <;>
    refine ⟨?_, ?_⟩ <;> field_simp <;>
    first
      | ring1
      | linear_combination u * hp
      | linear_combination (-u) * hp

open Classical in
/-- The track of the finger `G`. -/
def fingerTrack (s : ℝ) (G : ℝ → ℝ) (q : ℂ) (z : ℝ) : ℂ :=
  if q = slotPoint 2 then
    ⟨placeX (G (lineParam s z)), placeY (liftFactor (G (lineParam s z)) * lineParam s z)⟩
  else q

theorem fingerTrack_slot (s : ℝ) (G : ℝ → ℝ) (z : ℝ) : fingerTrack s G (slotPoint 2) z =
    ⟨placeX (G (lineParam s z)), placeY (liftFactor (G (lineParam s z)) * lineParam s z)⟩ :=
  if_pos rfl

theorem fingerTrack_other (s : ℝ) (G : ℝ → ℝ) {q : ℂ} (hq : q ≠ slotPoint 2) (z : ℝ) :
    fingerTrack s G q z = q := if_neg hq

/-- The lifted finger is the arc of its track. -/
theorem slotArc_lift (hs : s = 1 ∨ s = -1) (G : ℝ → ℝ) (q : ℂ) (z : ℝ) :
    slotArc s G (fun u => s * (liftFactor (G u) * u)) q z = point (fingerTrack s G q z) z := by
  by_cases h : q = slotPoint 2
  · subst h
    obtain ⟨e1, e2⟩ := axisTurn_lift hs (G (lineParam s z)) (lineParam s z)
    rw [slotArc_slot, fingerTrack_slot]
    ext i
    rw [place_apply]
    fin_cases i
    · simp [placeMaps, axisTurn, point]
    · simp [placeMaps, e1, point]
    · simp [placeMaps, e2, point, placeZ]
      rcases hs with rfl | rfl <;> simp [lineParam]
  · rw [slotArc_other s _ _ h, fingerTrack_other s G h]

/-- The turn of the slot at `3`, once round the slot at `2`, in the sense `n`. -/
def eastClasp (n : ℤ) : PlaneMotion := twist (9 / 4 : ℂ) (1 / 8) (1 / 2) (5 / 8) (9 / 10) n

theorem sq_norm_sub_centre (w : ℂ) :
    ‖w - (9 / 4 : ℂ)‖ ^ 2 = (w.re - 9 / 4) ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The turn moves nothing in the leaf's rectangle nor beside the leaf. -/
theorem eastClasp_fixed (n : ℤ) {w : ℂ}
    (hw : w ∈ planRect leafMaps (-3) 6 (-2) 2 ∪ leafSide leafMaps) (z : ℝ) :
    (eastClasp n).toFun z w = w := by
  refine PlaneMotion.twist_toFun_eq_self (by norm_num) (by norm_num) ?_ n z
  rw [sq_norm_sub_centre]
  rcases hw with ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩
  · left
    simp [leafMaps, placeX_eq.1 (a - 10) (by linarith), placeY_eq.1 b (by linarith [hb.1])]
    nlinarith [hb.1, hb.2]
  · right
    simp [leafMaps, placeY_eq.2 b (by linarith)]
    nlinarith

/-- The turn moves nothing outside the plan or in the leaf's rectangle. -/
theorem supportedIn_eastClasp (n : ℤ) :
    (eastClasp n).SupportedIn (plan \ planRect leafMaps (-3) 6 (-2) 2) := fun z w hw => by
  by_cases hr : w ∈ planRect leafMaps (-3) 6 (-2) 2
  · exact eastClasp_fixed n (.inl hr) z
  refine PlaneMotion.twist_toFun_eq_self (by norm_num) (by norm_num) (.inr ?_) n z
  rw [sq_norm_sub_centre]
  by_contra hlt
  refine hw ⟨interior_subset (mem_interior_plan ?_ ?_), hr⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

theorem eastClasp_slot (n : ℤ) (z : ℝ) : (eastClasp n).toFun z (slotPoint 2) =
    ⟨9 / 4 + 3 / 4 * cos (2 * π * (n * smoothTransition z)),
      3 / 4 * sin (2 * π * (n * smoothTransition z))⟩ := by
  rw [eastClasp, PlaneMotion.twist_toFun_of_mem_band (by norm_num) (by norm_num)
    (by rw [sq_norm_sub_centre, slotPoint_two]; norm_num)]
  rw [slotPoint_two]
  generalize 2 * π * (↑n * smoothTransition z) = φ
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

theorem eastClasp_slot_one (n : ℤ) : (eastClasp n).toFun 1 (slotPoint 2) = slotPoint 2 :=
  PlaneMotion.twist_toFun_one (by norm_num) (by norm_num)
    (.inr (.inr (by rw [sq_norm_sub_centre, slotPoint_two]; norm_num))) n

/-- The tracks of the turn. -/
theorem isTracks_eastClasp (n : ℤ) (hS : S ⊆ {slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps)
    (hSC : S ⊆ plan) : IsTracks plan S (eastClasp n).tracks := by
  refine PlaneMotion.isTracks_tracks ((supportedIn_eastClasp n).mono sdiff_subset) hSC
    fun q hq => ?_
  rcases hS hq with (h | h) | h
  · exact mem_singleton_iff.1 h ▸ eastClasp_slot_one n
  · exact eastClasp_fixed n (.inl (leafAxis_subset_planRect h)) 1
  · exact eastClasp_fixed n (.inr h) 1

/-- The track of a finger which passes west of the leaf is homotopic to the turn. -/
theorem homotopic_fingerTrack {n : ℤ} (hn : n = 1 ∨ n = -1) (hs : s = -(n : ℝ))
    (hS : S ⊆ {slotPoint 2} ∪ leafAxis leafMaps ∪ leafSide leafMaps) (hSC : S ⊆ plan)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hout : ∀ u, 2 ≤ |u| → G u = 9) (hb : ∀ u, |G u| ≤ 13)
    (h0 : G 0 < -23 / 2) :
    Homotopic plan S (fingerTrack s G) (eastClasp n).tracks := by
  classical
  have hs' : s = 1 ∨ s = -1 := by rcases hn with rfl | rfl <;> simp [hs]
  have hT := isTracks_eastClasp n hS hSC
  -- the finger's track lies in the disc
  have hlow : ∀ u, |liftFactor (G u) * u| ≤ 2 := fun u => by
    rcases le_or_gt 2 |u| with h | h
    · simp [hout u h, liftFactor_of_ge (show (6 : ℝ) ≤ 9 by norm_num)]
    · rw [abs_mul, abs_of_nonneg (liftFactor_mem _).1]
      nlinarith [liftFactor_mem (G u) |>.2, abs_nonneg u, (liftFactor_mem (G u)).1]
  have hY : ∀ u, placeY (liftFactor (G u) * u) = liftFactor (G u) * u / 100 := fun u =>
    placeY_eq.1 _ (by linarith [(abs_le.1 (hlow u)).1])
  set Γ : ℝ → ℂ → ℝ → ℂ := fun t q z =>
    (1 - t) • fingerTrack s G q z + t • (eastClasp n).tracks q z
  have hgd : ∀ q ∈ S, ContDiff ℝ ∞ (fingerTrack s G q) := fun q _ => by
    by_cases h : q = slotPoint 2
    · subst h
      rw [show fingerTrack s G (slotPoint 2) = fun z => ((placeX (G (lineParam s z)) : ℝ) : ℂ) +
          ((placeY (liftFactor (G (lineParam s z)) * lineParam s z) : ℝ) : ℂ) * Complex.I from
        funext fun z => by rw [fingerTrack_slot]; apply Complex.ext <;> simp]
      have hu := contDiff_lineParam s
      exact (Complex.ofRealCLM.contDiff.comp ((contDiff_placeMaps 0).comp (hG.comp hu))).add
        ((Complex.ofRealCLM.contDiff.comp ((contDiff_placeMaps 1).comp
          ((contDiff_liftFactor.comp (hG.comp hu)).mul hu))).mul contDiff_const)
    · rw [show fingerTrack s G q = fun _ => q from funext (fingerTrack_other s G h)]
      exact contDiff_const
  have hends : ∀ q, ∀ z ∉ Ioo (0 : ℝ) 1, fingerTrack s G q z = q := fun q z hz => by
    by_cases h : q = slotPoint 2
    · subst h
      rw [fingerTrack_slot, hY, hout _ (two_le_abs_lineParam hs' hz), placeX_nine,
        liftFactor_of_ge (by norm_num), slotPoint_two]
      simp
    · exact fingerTrack_other s G h z
  have hmem : ∀ q ∈ S, ∀ z, fingerTrack s G q z ∈ plan := fun q hq z => by
    by_cases h : q = slotPoint 2
    · subst h
      rw [fingerTrack_slot]
      refine interior_subset (mem_interior_plan ?_ ?_)
      · exact (placeX_bounds (hb _)).trans (by norm_num)
      · exact placeY_bounds ((hlow _).trans (by norm_num))
    · rw [fingerTrack_other s G h]
      exact hSC hq
  -- no track meets the moving one
  have hmiss : ∀ q ∈ S, q ≠ slotPoint 2 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      Γ t (slotPoint 2) z ≠ q := by
    intro q hq hne t ht z e
    set u := lineParam s z with hu
    have er : (1 - t) * placeX (G u) +
        t * (9 / 4 + 3 / 4 * cos (2 * π * (n * smoothTransition z))) = q.re := by
      rw [← e]; simp [Γ, PlaneMotion.tracks, fingerTrack_slot, eastClasp_slot, u]
    have ei : (1 - t) * (liftFactor (G u) * u / 100) +
        t * (3 / 4 * sin (2 * π * (n * smoothTransition z))) = q.im := by
      rw [← e]; simp [Γ, PlaneMotion.tracks, fingerTrack_slot, eastClasp_slot, u, hY]
    have hY' := abs_le.1 (hlow u)
    rcases hS hq with (h | ⟨a, ⟨ha, ha'⟩, rfl⟩) | ⟨b, hb', rfl⟩
    · exact hne (mem_singleton_iff.1 h)
    swap
    · simp [leafMaps, placeY_eq.2 b (by linarith [hb'.2])] at ei
      nlinarith [ht.1, ht.2, hb'.2, neg_one_le_sin (2 * π * (n * smoothTransition z))]
    have hX : leafMaps 0 a = 2 + (a - 1) / 100 := by
      simp [leafMaps, placeX_eq.1 (a - 10) (by linarith)]; ring
    simp only [hX] at er
    simp [leafMaps, placeY_eq.1 0 (by norm_num)] at ei
    have hsign : ∀ w : ℝ, cos (2 * π * (n * w)) = cos (2 * π * w) ∧
        sin (2 * π * (n * w)) = n * sin (2 * π * w) := fun w => by
      rcases hn with rfl | rfl <;> simp
    rw [(hsign _).1] at er
    rw [(hsign _).2] at ei
    set σ := smoothTransition z with hσdef
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    swap
    · rw [hout u (two_le_abs_lineParam hs' hz), placeX_nine] at er
      have hσ : cos (2 * π * σ) = 1 := by
        rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
        · simp [σ, smoothTransition.zero_of_nonpos h]
        · simp [σ, smoothTransition.one_of_one_le h]
      rw [hσ] at er
      linarith
    have hzero :
        (1 - t) * (liftFactor (G u) * (1 / 2 - z)) + t * (3 / 4 * sin (2 * π * σ)) = 0 := by
      rcases hn with rfl | rfl <;> simp [hu, hs, lineParam] at ei ⊢ <;> linarith
    have hend : t = 0 → z ≠ 1 / 2 → False := fun h0' hne' => by
      rw [h0'] at hzero er
      have h6 := six_le_of_liftFactor_eq_zero ((mul_eq_zero.1 (by linarith :
        liftFactor (G u) * (1 / 2 - z) = 0)).resolve_right (fun h => hne' (by linarith)))
      rw [placeX_eq.2 _ h6] at er
      linarith
    have hL := (liftFactor_mem (G u)).1
    rcases lt_trichotomy z (1 / 2) with hlt | heq | hgt
    · have hσ0 : 0 < σ := smoothTransition.pos_of_pos hz.1
      have hσ1 : σ < 1 / 2 := smoothTransition_lt_half hlt
      have hP := sin_pos_of_pos_of_lt_pi (x := 2 * π * σ) (by positivity)
        (by nlinarith [pi_pos])
      refine hend ?_ hlt.ne
      have h2 : 0 ≤ (1 - t) * (liftFactor (G u) * (1 / 2 - z)) :=
        mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg hL (by linarith))
      by_contra h
      nlinarith [mul_pos (ht.1.lt_of_ne' h) hP]
    · subst heq
      have hσ : σ = 1 / 2 := by
        have := smoothTransition_one_sub (1 / 2 : ℝ)
        norm_num at this
        simp only [σ]
        linarith
      rw [hσ, show 2 * π * (1 / 2) = π by ring, cos_pi] at er
      have hu0 : u = 0 := by simp [hu, lineParam]
      rw [hu0, placeX_eq.1 _ (by linarith)] at er
      nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 ht.2)]
    · have hσ0 : 1 / 2 < σ := by
        have := smoothTransition_lt_half (x := 1 - z) (by linarith)
        rw [smoothTransition_one_sub] at this
        linarith
      have hσ1 : σ < 1 := by
        have := smoothTransition.pos_of_pos (x := 1 - z) (by linarith [hz.2])
        rw [smoothTransition_one_sub] at this
        linarith
      have hP := sin_pos_of_pos_of_lt_pi (x := 2 * π * σ - π) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
      rw [sin_sub_pi] at hP
      refine hend ?_ hgt.ne'
      have h2 : (1 - t) * (liftFactor (G u) * (1 / 2 - z)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2)
          (mul_nonpos_of_nonneg_of_nonpos hL (by linarith))
      by_contra h
      nlinarith [mul_pos (ht.1.lt_of_ne' h) hP]
  refine .single (IsHomotopyStep.of_family (Γ := Γ) (fun q hq => ?_) (fun t ht => ?_)
    (fun q _ => by funext z; simp [Γ]) fun q _ => by funext z; simp [Γ])
  · exact ((contDiff_const.sub contDiff_fst).smul ((hgd q hq).comp contDiff_snd)).add
      (contDiff_fst.smul ((hT.contDiff q hq).comp contDiff_snd))
  · refine ⟨fun q hq => ((hgd q hq).const_smul (1 - t)).add ((hT.contDiff q hq).const_smul t),
      fun q hq z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
    · simp only [Γ]
      rw [hends q z hz, hT.ends q hq z hz, ← add_smul, sub_add_cancel, one_smul]
    · exact (convex_closedBall (2 : ℂ) 9) (hmem q hq z) (hT.mem q hq z) (sub_nonneg.2 ht.2) ht.1
        (by ring)
    · have hfix : ∀ r ∈ S, r ≠ slotPoint 2 → Γ t r z = r := fun r hr hne => by
        have hr' : r ∈ planRect leafMaps (-3) 6 (-2) 2 ∪ leafSide leafMaps := by
          rcases hS hr with (h | h) | h
          · exact absurd (mem_singleton_iff.1 h) hne
          · exact .inl (leafAxis_subset_planRect h)
          · exact .inr h
        simp only [Γ, PlaneMotion.tracks]
        rw [fingerTrack_other s G hne, eastClasp_fixed n hr', ← add_smul, sub_add_cancel, one_smul]
      by_cases h : q = slotPoint 2 <;> by_cases h' : q' = slotPoint 2
      · exact h.trans h'.symm
      · exact absurd (h ▸ e.trans (hfix q' hq' h')) (hmiss q' hq' h' t ht z)
      · exact absurd (h' ▸ e.symm.trans (hfix q hq h)) (hmiss q hq h t ht z)
      · exact (hfix q hq h).symm.trans (e.trans (hfix q' hq' h'))

end Canon.Clasper.ChordBundle
