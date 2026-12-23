import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.LegCrossings
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Strand

/-!
# How the arcs of the picture meet

The curves of the strands, the meridians and the turned middles of the blocks are smooth and
regular. They meet only where a strand passes from its leg to the arch of its pair, and there the
one is the other after an affine change of parameter.

## Main definitions

* `Canon.ChainMail.strandForward`: the direction of a strand along its leg;
* `Canon.ChainMail.runCurve`: a curve run forwards or backwards.

## Main results

* `Canon.ChainMail.legStrand_overlap_archStrand`: the overlap of a leg and an arch;
* `Canon.ChainMail.legStrand_inj`, `archStrand_inj`, `core_inj`;
* `Canon.ChainMail.legStrand_ne_archStrand`, `legStrand_ne_core`, `legStrand_ne_pairMeridian`.
-/

open Set Real Filter
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Whether the strand `m` of a side runs away from its block: on a positive side the first two
do, on a negative one the first. -/
def strandForward (b : Bool) (m : Fin 3) : Bool := if b then decide (m ≠ 2) else decide (m = 0)

theorem strandForward_rev (m : Fin 3) : strandForward true m.rev = !strandForward false m := by
  revert m; decide

/-- The sign of a direction. -/
def dirSign (d : Bool) : ℝ := if d then 1 else -1

theorem dirSign_mul_self (d : Bool) : dirSign d * dirSign d = 1 := by cases d <;> simp [dirSign]

theorem dirSign_ne_zero (d : Bool) : dirSign d ≠ 0 := by cases d <;> simp [dirSign]

theorem dirSign_not (d : Bool) : dirSign (!d) = -dirSign d := by cases d <;> simp [dirSign]

/-- A curve run forwards for `d` true and backwards otherwise. -/
def runCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  γ (dirSign d * t)

theorem deriv_runCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d : Bool) (t : ℝ) :
    deriv (runCurve γ d) t = dirSign d • deriv γ (dirSign d * t) := by
  show deriv (fun t => γ (dirSign d * t)) t = _
  rw [deriv_comp_mul_left]

/-- Curves that agree after an affine change of parameter of the sign of their directions overlap
once both are run in their directions. -/
theorem overlap_runCurve {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} {d d' : Bool} {s t c : ℝ}
    (hc : 0 < dirSign d * c * dirSign d') (h : ∀ᶠ v in 𝓝 t, δ v = γ (s + c * (v - t))) :
    Link.Overlap (runCurve γ d) (runCurve δ d') (dirSign d * s) (dirSign d' * t) := by
  have hlim : Tendsto (fun u => dirSign d' * u) (𝓝 (dirSign d' * t)) (𝓝 t) := by
    have : Continuous fun u => dirSign d' * u := by fun_prop
    simpa [← mul_assoc, dirSign_mul_self] using this.tendsto (dirSign d' * t)
  refine ⟨_, hc, (hlim.eventually h).mono fun u hu => ?_⟩
  rw [runCurve, runCurve, hu]
  congr 1
  linear_combination (-(s + c * (dirSign d' * u)) + c * t * (dirSign d' * dirSign d')) *
    dirSign_mul_self d + c * t * dirSign_mul_self d'

theorem image_runCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d : Bool) (I : Set ℝ) :
    runCurve γ d '' ((dirSign d * ·) ⁻¹' I) = γ '' I := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨dirSign d * t, by simpa [← mul_assoc, dirSign_mul_self] using ht,
      by simp [runCurve, ← mul_assoc, dirSign_mul_self]⟩

theorem runsAlong_of_runCurve {L : Link} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {d : Bool} {I : Set ℝ}
    (h : L.RunsAlong (runCurve γ d) ((dirSign d * ·) ⁻¹' I) true) : L.RunsAlong γ I d := by
  intro i u t ht e
  obtain ⟨r, hr, hd⟩ := h i u (dirSign d * t) (by simpa [← mul_assoc, dirSign_mul_self] using ht)
    (by simpa [runCurve, ← mul_assoc, dirSign_mul_self] using e)
  refine ⟨r * dirSign d, by cases d <;> simpa [dirSign] using hr, ?_⟩
  rw [hd, deriv_runCurve, smul_smul, ← mul_assoc, dirSign_mul_self, one_mul]

theorem contDiff_archPoint (c H r v : ℝ) : ContDiff ℝ ∞ (archPoint c H r v) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [archPoint] using contDiff_const.add (contDiff_const.mul contDiff_archTurn)
  · simpa [archPoint] using contDiff_const.add (contDiff_const.mul contDiff_archRise)
  · simpa [archPoint] using contDiff_const

theorem deriv_archPoint_ne_zero (c H : ℝ) {r : ℝ} (hr : r ≠ 0) (v t : ℝ) :
    deriv (archPoint c H r v) t ≠ 0 := fun e => by
  have hd := ((contDiff_archPoint c H r v).differentiable (by simp) t).hasDerivAt
  rw [e] at hd
  have hc : ∀ i : Fin 3, HasDerivAt (fun u => archPoint c H r v u i) 0 t := fun i => by
    have := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := archPoint c H r v t) i
      ).hasFDerivAt.comp_hasDerivAt t hd
    simpa [Function.comp_def] using this
  refine deriv_archShadow_ne_zero c H hr t ?_
  refine (((hc 0).prodMk (hc 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => ?_)).deriv
  exact archShadow_eq _ _ _ v u

/-- Arches over left legs meet only in one arch at one parameter. -/
theorem archPoint_pair_inj {p q : ℕ} (hp : p % 2 = 0) (hq : q % 2 = 0) {H u u' v v' s t : ℝ}
    (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8)
    (e : archPoint (archCentre p) H (archRadius p u) v s =
      archPoint (archCentre q) H (archRadius q u') v' t) :
    p = q ∧ u = u' ∧ s = t := by
  obtain ⟨hpq, hr, hst⟩ := (archShadow_eq_iff (H := H) hu hu').1
    (show archShadow (archCentre p) H (archRadius p u) s =
      archShadow (archCentre q) H (archRadius q u') t by
      rw [archShadow_eq _ _ _ v, archShadow_eq _ _ _ v']
      exact Prod.ext (congrArg (fun p : E3 => p 0) e) (congrArg (fun p : E3 => p 1) e))
  simp only [archRadius, if_pos hp, if_pos hq] at hr
  exact ⟨by omega, by linarith, hst⟩

theorem neg_one_le_archRise {t : ℝ} (ht : |t| ≤ 1) : -1 ≤ archRise t := by
  rcases ht.eq_or_lt with h | h
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · rw [archRise_of_one_le le_rfl]
    · rw [archRise_of_le_neg_one le_rfl]
  · exact (neg_one_lt_archRise h).le

variable {β : Type*} [DecidableEq β] {L L' : List β}

theorem injective_strandDisc_fst : Function.Injective fun m => (strandDisc m).1 := by
  obtain ⟨h1, h0, h2, -⟩ := strandDisc_props
  intro m m' e
  fin_cases m <;> fin_cases m' <;> simp at e ⊢ <;> linarith

theorem legInterval_bounds {x : β} {m : Fin 3} {h : ℝ} (hh : h ∈ legInterval L L' x m) :
    3 / 2 < h ∧ h < archHeight L' - 63 / 8 :=
  ⟨(legHeight_one_mem _ (abs_strandDisc_fst_le m)).1.trans_lt hh.1,
    hh.2.trans_le (by linarith [(archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)).1])⟩

theorem contDiff_legStrand {n : ℕ} {D : Fin n → ℝ × ℝ} (x : β) (m : Fin n) :
    ContDiff ℝ ∞ (legStrand D L L' x m) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [legStrand, legPoint] using
      (contDiff_legCentre x).add ((contDiff_legScale x).mul contDiff_const)
  · simp [legStrand, legPoint]
    exact contDiff_id
  · simpa [legStrand, legPoint] using (contDiff_legLift x).add contDiff_const

theorem deriv_legStrand_ne_zero (x : β) (m : Fin 3) (h : ℝ) :
    deriv (legStrand strandDisc L L' x m) h ≠ 0 := fun e => by
  have hd := ((contDiff_legStrand (D := strandDisc) (L := L) (L' := L') x m).differentiable
    (by simp) h).hasDerivAt
  rw [e] at hd
  have h1 := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := legStrand strandDisc L L' x m h)
      (1 : Fin 3)
    ).hasFDerivAt.comp_hasDerivAt h hd
  simp only [map_zero] at h1
  have h2 : HasDerivAt (fun u : ℝ => u) 0 h := h1.congr_of_eventuallyEq
    (Eventually.of_forall fun u => by simp [legStrand, legPoint])
  exact one_ne_zero ((hasDerivAt_id' h).unique h2)

theorem contDiff_archStrand (x : β) (m : Fin 3) : ContDiff ℝ ∞ (archStrand strandDisc L' x m) :=
  contDiff_archPoint _ _ _ _

theorem deriv_archStrand_ne_zero (x : β) (m : Fin 3) (t : ℝ) :
    deriv (archStrand strandDisc L' x m) t ≠ 0 :=
  deriv_archPoint_ne_zero _ _
    (by linarith [(archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)).1]) _ t

omit [DecidableEq β] in
theorem contDiff_pairMeridian (p : ℕ) : ContDiff ℝ ∞ (pairMeridian L' p) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [pairMeridian] <;> fun_prop

omit [DecidableEq β] in
theorem deriv_pairMeridian_ne_zero (p : ℕ) (θ : ℝ) : deriv (pairMeridian L' p) θ ≠ 0 := fun e => by
  have hd := ((contDiff_pairMeridian (L' := L') p).differentiable (by simp) θ).hasDerivAt
  rw [e] at hd
  have hc : ∀ i : Fin 3, HasDerivAt (fun u => pairMeridian L' p u i) 0 θ := fun i => by
    have := (PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) 2 (f := pairMeridian L' p θ) i
      ).hasFDerivAt.comp_hasDerivAt θ hd
    simpa [Function.comp_def] using this
  refine deriv_meridianShadow_ne_zero L' p θ ?_
  exact (((hc 0).prodMk (hc 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => meridianShadow_eq L' p u)).deriv

omit [DecidableEq β] in
theorem pairMeridian_periodic (p : ℕ) : Function.Periodic (pairMeridian L' p) (2 * π) := by
  intro θ
  simp [pairMeridian]

omit [DecidableEq β] in
theorem pairMeridian_inj {p q : ℕ} {θ θ' : ℝ}
    (e : pairMeridian L' p θ = pairMeridian L' q θ') :
    p = q ∧ ∃ k : ℤ, θ' = θ + k * (2 * π) :=
  (meridianShadow_eq_iff L').1 (by rw [meridianShadow_eq, meridianShadow_eq, e])

variable (hp : L.Perm L') (hn : L'.Nodup)
include hp

/-- High up a leg strand and an arch of its pair overlap. -/
theorem legStrand_overlap_archStrand (x : β) (m : Fin 3) {h : ℝ}
    (h₀ : stepStart L'.length < h)
    (h₁ : h < archHeight L' - archRadius (L'.idxOf x) (strandDisc m).1) :
    ∃ t c : ℝ, 1 < |t| ∧ |t| ≤ (archHeight L' - stepStart L'.length) /
        archRadius (L'.idxOf x) (strandDisc m).1 ∧
      (if L'.idxOf x % 2 = 0 then 0 < c else c < 0) ∧
      ∀ᶠ u in 𝓝 h,
        legStrand strandDisc L L' x m u = archStrand strandDisc L' x m (t + c * (u - h)) := by
  set r := archRadius (L'.idxOf x) (strandDisc m).1
  have hr : 0 < r := by linarith [(archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)).1]
  set σ : ℝ := if L'.idxOf x % 2 = 0 then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  refine ⟨σ * ((archHeight L' - h) / r), -σ / r, ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, hσ1, one_mul, lt_abs, one_lt_div hr]
    exact .inl (by linarith)
  · rw [abs_mul, hσ1, one_mul, abs_div, abs_of_pos hr,
      abs_of_pos (by linarith : 0 < archHeight L' - h)]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  · simp only [σ]
    split_ifs
    · simpa using hr
    · exact div_neg_of_neg_of_pos (by norm_num) hr
  · filter_upwards [Ioo_mem_nhds h₀ h₁] with u hu
    rw [legStrand_eq_archStrand isStrandPlacement_strandDisc hp x m hu.1.le hu.2.le, ← hσ]
    congr 1
    ring

include hn

/-- Leg strands meet only in one strand at one height. -/
theorem legStrand_inj {x y : β} (hx : x ∈ L) (hy : y ∈ L) {m m' : Fin 3} {h h' : ℝ}
    (hh : 3 / 2 ≤ h) (e : legStrand strandDisc L L' x m h = legStrand strandDisc L L' y m' h') :
    x = y ∧ m = m' ∧ h = h' := by
  obtain ⟨rfl, rfl, eu, -⟩ := legPoint_inj hp hn hx hy hh (abs_strandDisc_fst_le m)
    (abs_strandDisc_fst_le m') ((abs_strandDisc_le m).2.trans (by norm_num))
    ((abs_strandDisc_le m').2.trans (by norm_num)) e
  exact ⟨rfl, injective_strandDisc_fst eu, rfl⟩

omit hp hn in
/-- Arches meet only in one arch at one parameter. -/
theorem archStrand_inj {x y : β} (hx : x ∈ L') (hx2 : L'.idxOf x % 2 = 0)
    (hy2 : L'.idxOf y % 2 = 0) {m m' : Fin 3} {s t : ℝ}
    (e : archStrand strandDisc L' x m s = archStrand strandDisc L' y m' t) :
    x = y ∧ m = m' ∧ s = t := by
  obtain ⟨hpq, hu, hst⟩ := archPoint_pair_inj hx2 hy2 (abs_strandDisc_fst_le m)
    (abs_strandDisc_fst_le m') e
  exact ⟨(List.idxOf_inj hx).1 hpq, injective_strandDisc_fst hu, hst⟩

omit hn in
/-- A leg meets no middle of an arch. -/
theorem legStrand_ne_archStrand {x y y' : β}
    (hy2 : L'.idxOf y % 2 = 0) (hxy : x = y ∨ x = y') (hy' : L'.idxOf y' = L'.idxOf y + 1)
    {m m' : Fin 3} {h t : ℝ} (hh : h ∈ legInterval L L' x m) (ht : |t| ≤ 1)
    (z : β) (hz : z ∈ L') (hz2 : L'.idxOf z % 2 = 0) :
    legStrand strandDisc L L' x m h ≠ archStrand strandDisc L' z m' t := by
  intro e
  have e1 : h = archHeight L' + archRadius (L'.idxOf z) (strandDisc m').1 * archRise t := by
    simpa [legStrand, legPoint, archStrand, archPoint] using congrArg (fun p : E3 => p 1) e
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf z) (abs_strandDisc_fst_le m')
  have hlow : stepStart L'.length < h := by
    have := neg_one_le_archRise ht
    simp only [archHeight] at e1
    nlinarith
  obtain ⟨s, c, hs, -, -, hev⟩ := legStrand_overlap_archStrand hp x m hlow hh.2
  have e2 := hev.self_of_nhds
  rw [sub_self, mul_zero, add_zero, e] at e2
  rcases hxy with rfl | rfl
  · obtain ⟨-, -, rfl⟩ := archStrand_inj hz hz2 hy2 e2
    linarith
  · rw [← Fin.rev_rev m, archStrand_mirror isStrandPlacement_strandDisc hy2 hy' m.rev] at e2
    obtain ⟨-, -, rfl⟩ := archStrand_inj hz hz2 hy2 e2
    linarith

/-- A leg meets no meridian. -/
theorem legStrand_ne_pairMeridian {x y : β} (hx : x ∈ L) (hy : y ∈ L) {m : Fin 3} {h θ : ℝ}
    (hh : h ∈ legInterval L L' x m) :
    legStrand strandDisc L L' x m h ≠ pairMeridian L' (L'.idxOf y) θ := by
  intro e
  rw [pairMeridian_eq_legPoint hp y θ] at e
  have hc : |3 / 40 * cos θ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_cos_le_one θ]
  have hs : |3 / 40 * sin θ| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40)]
    nlinarith [abs_sin_le_one θ]
  obtain ⟨-, -, eu, ev⟩ := legPoint_inj hp hn hx hy (legInterval_bounds hh).1.le
    (abs_strandDisc_fst_le m) hc ((abs_strandDisc_le m).2.trans (by norm_num)) hs e
  have := strandDisc_props.2.2.2.2.2 m
  rw [eu, ev] at this
  nlinarith [sin_sq_add_cos_sq θ]

omit hp hn in
/-- A middle of an arch meets no meridian. -/
theorem archStrand_ne_pairMeridian (x : β) (m : Fin 3) (p : ℕ) {t : ℝ} (ht : |t| ≤ 1) (θ : ℝ) :
    archStrand strandDisc L' x m t ≠ pairMeridian L' p θ := by
  intro e
  have e1 : archHeight L' + archRadius (L'.idxOf x) (strandDisc m).1 * archRise t =
      joinHeight L' + 3 / 40 * sin θ / 4 := by
    simpa [archStrand, archPoint, pairMeridian] using congrArg (fun p : E3 => p 1) e
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)
  have := neg_one_le_archRise ht
  simp only [archHeight, joinHeight] at e1
  nlinarith [sin_le_one θ]

section Core

variable {ι : Type*} {pos : ι → ℕ}

omit hp hn in
/-- The middle of a turned block stays low. -/
theorem core_apply_one_le (t : ι) {q : E3} (hq : IsModelPoint q) :
    (!₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q) 1 ≤ 12 := by
  simpa using (upturn_bounds hq.1).2

omit hp hn in
/-- A leg above the start of its route meets no middle of a block. -/
theorem legStrand_ne_core {x : β}
    {m : Fin 3} {h : ℝ} (hh : legHeight (holeOf L x) 1 (strandDisc m).1 < h) (t : ι) {q : E3}
    (hq : IsModelPoint q) (hc : q ∈ coreRegion) :
    legStrand strandDisc L L' x m h ≠ !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q := by
  intro e
  have hu := abs_strandDisc_fst_le m
  obtain ⟨b0, b1⟩ := upturn_bounds hq.1
  have ey : h = upturn q 1 := by
    simpa [legStrand, legPoint] using congrArg (fun p : E3 => p 1) e
  obtain ⟨s, hs, e'⟩ := exists_axis_of_legPoint (L' := L') x hu hh.le (by linarith)
    (strandDisc m).2
  have hs1 : 1 < s := by
    refine hs.lt_of_ne fun e1 => ?_
    subst e1
    have := congrArg (fun p : E3 => p 1) e'
    rw [upturn_axisPoint _ (by linarith [(abs_strandDisc_le m).1])] at this
    simp [legPoint] at this
    linarith
  have hblock : blockMiddle L x = 16 * (4 * (pos t : ℝ) + 3 / 2) := by
    have ex := congrArg (fun p : E3 => p 0) e
    simp only [legStrand, legPoint,
      (legCentre_eq_slanted (L' := L') x (show h ≤ 17 by linarith)).1] at ex
    simp at ex
    have hslope : |legSlope (holeOf L x) * h| ≤ 6 := by
      rw [abs_mul]
      have : |legSlope (holeOf L x)| ≤ 1 / 2 := by
        generalize holeOf L x = k
        fin_cases k <;> norm_num [legSlope]
      nlinarith [abs_of_nonneg (show 0 ≤ h by linarith [(legHeight_one_mem (holeOf L x) hu).1]),
        abs_nonneg (legSlope (holeOf L x))]
    have := abs_le.1 (abs_legScale_mul_le (L := L) x h hu)
    have := abs_le.1 hslope
    have := abs_le.1 b0
    rw [blockMiddle] at ex ⊢
    rcases lt_trichotomy (L.idxOf x / 4) (pos t) with c | c | c
    · have : ((L.idxOf x / 4 : ℕ) : ℝ) + 1 ≤ pos t := by exact_mod_cast c
      linarith
    · rw [c]
    · have : (pos t : ℝ) + 1 ≤ (L.idxOf x / 4 : ℕ) := by exact_mod_cast c
      linarith
  rw [legStrand, e', hblock] at e
  have hq' := upturn_injective (add_left_cancel e)
  have := hc (holeOf L x)
  rw [← hq', axisCoord_axisPoint] at this
  rcases this with h' | h' | h'
  · exact absurd h' (not_le.2 hs1)
  · linarith [(abs_strandDisc_le m).1]
  · linarith [(abs_strandDisc_le m).2]

omit hp hn in
/-- A middle of an arch meets no middle of a block. -/
theorem archStrand_ne_core (x : β) (m : Fin 3) {s : ℝ} (hs : |s| ≤ 1) (t : ι) {q : E3}
    (hq : IsModelPoint q) :
    archStrand strandDisc L' x m s ≠ !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q := by
  intro e
  have h := core_apply_one_le (pos := pos) t hq
  rw [← e] at h
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)
  have := neg_one_le_archRise hs
  have := twentyFive_le_stepStart L'.length
  simp [archStrand, archPoint, archHeight] at h
  nlinarith

omit hp hn [DecidableEq β] in
/-- A meridian meets no middle of a block. -/
theorem pairMeridian_ne_core (p : ℕ) (θ : ℝ) (t : ι) {q : E3} (hq : IsModelPoint q) :
    pairMeridian L' p θ ≠ !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q := by
  intro e
  have h := core_apply_one_le (pos := pos) t hq
  rw [← e] at h
  have := twentyFive_le_stepStart L'.length
  simp [pairMeridian, joinHeight] at h
  nlinarith [neg_one_le_sin θ]

omit hp hn in
/-- Turned blocks at different places are apart. -/
theorem core_inj (hpos : Function.Injective pos) {t t' : ι} {q q' : E3} (hq : IsModelPoint q)
    (hq' : IsModelPoint q')
    (e : !₂[16 * (4 * (pos t : ℝ) + 3 / 2), 0, 0] + upturn q =
      !₂[16 * (4 * (pos t' : ℝ) + 3 / 2), 0, 0] + upturn q') : t = t' ∧ q = q' := by
  obtain rfl : t = t' := hpos (by
    have ex := congrArg (fun p : E3 => p 0) e
    simp at ex
    have := abs_le.1 (upturn_bounds hq.1).1
    have := abs_le.1 (upturn_bounds hq'.1).1
    rcases lt_trichotomy (pos t) (pos t') with c | c | c
    · have : (pos t : ℝ) + 1 ≤ pos t' := by exact_mod_cast c
      linarith
    · exact c
    · have : (pos t' : ℝ) + 1 ≤ pos t := by exact_mod_cast c
      linarith)
  exact ⟨rfl, upturn_injective (add_left_cancel e)⟩

end Core

end Canon.ChainMail

end
