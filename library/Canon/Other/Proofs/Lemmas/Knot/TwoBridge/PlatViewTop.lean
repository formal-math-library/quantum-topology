import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatView

/-!
# The view of a whole plat

Above the bands the view of a plat of a twist word is four vertical segments and two caps, seen
apart. Its shadow is immersed.

## Main results

* `Canon.PlatModel.mem_lowerView_of_shadow_eq`
* `Canon.PlatModel.deriv_shadow_ne_zero`
-/

noncomputable section

open scoped ContDiff Topology Manifold
open Real Set Filter

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The view of the plat of a twist word. -/
def viewSet (h : Bool) (l : List ℤ) : Set E := pictureMap h l '' platSet (twistWord h l)

/-- The point seen of a point of the circles above the plane. -/
def upperPoint (h : Bool) (l : List ℤ) (b : E) : E :=
  sideView (cupPoint b) (b 2 * depthFactor h l (cupPoint b))

lemma pictureMap_lowerMap (h : Bool) (l : List ℤ) (b : E) :
    pictureMap h l (lowerMap (twistWord h l) b) = lowerPoint h l b := by
  have hp : ((lowerMap (twistWord h l) b) 0, (lowerMap (twistWord h l) b) 1) =
      twistWord h l (cupPoint b) := by
    simp [lowerMap_apply, planeLift_apply, cupPoint]
  have hz : pictureHeight h l (lowerMap (twistWord h l) b) = cupHeight b := by
    rw [pictureHeight, depthFactor, hp, Diffeomorph.symm_apply_apply, lowerMap_apply_two]
    rfl
  rw [pictureMap_apply, picturePoint, hz, hp, Diffeomorph.symm_apply_apply]
  rfl

lemma pictureMap_straighten (h : Bool) (l : List ℤ) {b : E} (hb : 0 ≤ b 2) :
    pictureMap h l (straighten b) = upperPoint h l b := by
  have hz : pictureHeight h l (straighten b) = b 2 * depthFactor h l (cupPoint b) := by
    rw [pictureHeight, straighten_apply_two, straighten_apply_one, cupPoint]
  rw [pictureMap_apply, picturePoint_of_ge h l, hz, straighten_apply_one]
  · rfl
  · rw [hz]
    exact (bandBottom_neg _).le.trans (mul_nonneg hb (cupDepth_pos _).le)

lemma lowerView_subset_viewSet (h : Bool) (l : List ℤ) : lowerView h l ⊆ viewSet h l := by
  rintro _ ⟨b, ⟨hb, hz⟩, rfl⟩
  refine ⟨_, .inr ⟨b, ⟨hb, ?_⟩, rfl⟩, pictureMap_lowerMap h l b⟩
  have hneg : cupHeight b < 0 := hz.trans_lt (bandBottom_neg _)
  simp only [mem_ofPred_eq]
  by_contra hcon
  exact hneg.not_ge (mul_nonneg (not_le.1 hcon).le (cupDepth_pos _).le)

lemma upperPoint_mem_viewSet (h : Bool) (l : List ℤ) {b : E} (hb : b ∈ cups) (hb2 : 0 ≤ b 2) :
    upperPoint h l b ∈ viewSet h l :=
  ⟨_, .inl ⟨b, ⟨hb, hb2⟩, rfl⟩, pictureMap_straighten h l hb2⟩

lemma segment_mem_viewSet (h : Bool) (l : List ℤ) (i : Fin 4) {z : ℝ}
    (hz : z ∈ Icc (bandBottom l.length) 0) : sideView (endPt i) z ∈ viewSet h l := by
  obtain ⟨b, hb, hbz, hbp⟩ := (exists_cups_iff ⟨(monotone_bandBottom (Nat.zero_le _)).trans hz.1,
    hz.2⟩ ((twistWord h l).symm (endPt i))).2 (by
      rw [← mem_endPoints_iff (twistWord_image h l), Diffeomorph.apply_symm_apply]
      exact endPt_mem i)
  refine ⟨_, .inr ⟨b, ⟨hb, ?_⟩, rfl⟩, ?_⟩
  · simp only [mem_ofPred_eq]
    by_contra hcon
    have := mul_pos (not_le.1 hcon) (cupDepth_pos (b 1))
    rw [show b 2 * cupDepth (b 1) = z from hbz] at this
    linarith [hz.2]
  · rw [pictureMap_lowerMap, lowerPoint, hbz, hbp, wordMotion_of_ge h l hz.1,
      Diffeomorph.apply_symm_apply]

/-- The view is the lower view, four segments and the caps. -/
lemma mem_viewSet_cases (h : Bool) (l : List ℤ) {q : E} (hq : q ∈ viewSet h l) :
    q ∈ lowerView h l ∨
      (q 1 ∈ Ioc (bandBottom l.length) 0 ∧ ∃ i, sideView (endPt i) (q 1) = q) ∨
      ∃ b ∈ cups, 0 < b 2 ∧ upperPoint h l b = q := by
  have hseg : ∀ b ∈ cups, bandBottom l.length < cupHeight b → cupHeight b ≤ 0 →
      cupHeight b ∈ Ioc (bandBottom l.length) 0 ∧
        ∃ i, sideView (endPt i) (cupHeight b) = lowerPoint h l b := by
    intro b hb h1 h2
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hp := (exists_cups_iff ⟨(monotone_bandBottom (Nat.zero_le _)).trans h1.le, h2⟩ _).1
      ⟨b, hb, rfl, rfl⟩
    obtain ⟨i, hi⟩ := mem_endPoints_iff_exists.1 ((mem_endPoints_iff (twistWord_image h l) _).2 hp)
    exact ⟨i, by rw [lowerPoint, wordMotion_of_ge h l h1.le, hi]⟩
  obtain ⟨c, ⟨b, ⟨hb, hb2⟩, rfl⟩ | ⟨b, ⟨hb, hb2⟩, rfl⟩, rfl⟩ := hq
  · simp only [mem_ofPred_eq] at hb2
    rw [pictureMap_straighten h l hb2]
    rcases hb2.eq_or_lt with e | hpos
    · have hp : cupPoint b ∈ endPoints := (straighten_mem_endPoints (by simp [← e])).2 hb
      obtain ⟨i, hi⟩ := mem_endPoints_iff_exists.1 hp
      refine .inr (.inl ⟨?_, i, ?_⟩)
      · simp [upperPoint, ← e, bandBottom_neg]
      · simp [upperPoint, ← e, hi]
    · exact .inr (.inr ⟨b, hb, hpos, rfl⟩)
  · rw [pictureMap_lowerMap]
    rcases le_or_gt (cupHeight b) (bandBottom l.length) with hle | hgt
    · exact .inl ⟨b, ⟨hb, hle⟩, rfl⟩
    · exact .inr (.inl (hseg b hb hgt (mul_nonpos_of_nonpos_of_nonneg hb2 (cupDepth_pos _).le)))

/-- Two points of the view over one point of the plane are in the lower view. -/
theorem mem_lowerView_of_shadow_eq (h : Bool) (l : List ℤ) {q q' : E} (hq : q ∈ viewSet h l)
    (hq' : q' ∈ viewSet h l) (hne : q' ≠ q) (h0 : q' 0 = q 0) (h1 : q' 1 = q 1) :
    q ∈ lowerView h l := by
  rcases mem_viewSet_cases h l hq with hA | ⟨hz, i, hi⟩ | ⟨b, hb, hpos, hbq⟩
  · exact hA
  · exfalso
    rcases mem_viewSet_cases h l hq' with hA' | ⟨-, j, hj⟩ | ⟨b', -, hpos', rfl⟩
    · linarith [lowerView_apply_one_le hA', hz.1]
    · rw [h1] at hj
      rw [← hi, ← hj] at h0 hne
      exact hne (congrArg (sideView · (q 1))
        (viewX_eq_imp (endPt_mem j) (endPt_mem i) h0))
    · have : 0 < b' 2 * depthFactor h l (cupPoint b') := mul_pos hpos' (cupDepth_pos _)
      change b' 2 * depthFactor h l (cupPoint b') = q 1 at h1
      linarith [hz.2]
  · exfalso
    subst hbq
    have hz : 0 < b 2 * depthFactor h l (cupPoint b) := mul_pos hpos (cupDepth_pos _)
    rcases mem_viewSet_cases h l hq' with hA' | ⟨hz', -⟩ | ⟨b', hb', -, rfl⟩
    · have := lowerView_apply_one_le hA'
      rw [h1] at this
      simp only [upperPoint, sideView_apply_one] at this
      linarith [bandBottom_neg l.length]
    · rw [h1] at hz'
      simp only [upperPoint, sideView_apply_one] at hz'
      linarith [hz'.2]
    · simp only [upperPoint, sideView_apply_zero, sideView_apply_one] at h0 h1
      have hy : b' 1 = b 1 := by
        have := exp_pos (-straighten b 0 / 4)
        have := exp_pos (-straighten b' 0 / 4)
        rcases sq_eq_one_iff.1 hb.2 with e | e <;> rcases sq_eq_one_iff.1 hb'.2 with e' | e' <;>
          simp [viewX, cupPoint, e, e'] at h0 ⊢ <;> linarith
      have hx : straighten b' 0 = straighten b 0 := by
        rcases sq_eq_one_iff.1 hb.2 with e | e <;>
          simp [viewX, cupPoint, hy, e] at h0 <;> linarith
      have hp : cupPoint b' = cupPoint b := Prod.ext hx hy
      rw [hp] at h1
      exact hne (congrArg (upperPoint h l)
        (eq_of_cupPoint_eq hx hy (mul_right_cancel₀ (cupDepth_pos _).ne' h1)))

/-- No three points of the view lie over one point of the plane. -/
theorem viewSet_no_triple (h : Bool) (l : List ℤ) {q q' q'' : E} (hq : q ∈ viewSet h l)
    (hq' : q' ∈ viewSet h l) (hq'' : q'' ∈ viewSet h l) (h0 : q' 0 = q 0) (h1 : q' 1 = q 1)
    (h0' : q'' 0 = q 0) (h1' : q'' 1 = q 1) : q = q' ∨ q = q'' ∨ q' = q'' := by
  by_contra hne
  simp only [not_or] at hne
  rcases lowerView_no_triple h l (mem_lowerView_of_shadow_eq h l hq hq' (Ne.symm hne.1) h0 h1)
    (mem_lowerView_of_shadow_eq h l hq' hq hne.1 h0.symm h1.symm)
    (mem_lowerView_of_shadow_eq h l hq'' hq hne.2.1 h0'.symm h1'.symm) h0 h1 h0' h1'
    with e | e | e
  exacts [hne.1 e, hne.2.1 e, hne.2.2 e]

lemma eventuallyEq_of_mem_finite {α : Type*} [TopologicalSpace α] [T1Space α] {S : Set α}
    (hS : S.Finite) {f : ℝ → α} {t : ℝ} (hf : ContinuousAt f t)
    (h : ∀ᶠ s in 𝓝 t, f s ∈ S) : f =ᶠ[𝓝 t] fun _ => f t := by
  filter_upwards [h, hf.preimage_mem_nhds
    ((hS.sdiff (t := {f t})).isClosed.isOpen_compl.mem_nhds (x := f t) (by simp))] with s hs hs'
  by_contra hne
  exact hs' ⟨hs, hne⟩

/-- A curve with velocity in the view of a plat has an immersed shadow. -/
theorem deriv_shadow_ne_zero (h : Bool) (l : List ℤ) {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (hmem : ∀ s, γ s ∈ viewSet h l) {t : ℝ} (ht : deriv γ t ≠ 0) :
    deriv (fun s => (γ s 0, γ s 1)) t ≠ 0 := by
  intro h0
  set W := twistWord h l
  set c : ℝ → E := fun s => (pictureMap h l).symm (γ s) with hc
  have hγc : ∀ s, pictureMap h l (c s) = γ s := fun s => (pictureMap h l).apply_symm_apply _
  have hcd : Differentiable ℝ c :=
    ((pictureMap h l).symm.contDiff.differentiable (by simp)).comp hγ
  have hcmem : ∀ s, c s ∈ platSet W := fun s => by
    obtain ⟨x, hx, e⟩ := hmem s
    show (pictureMap h l).symm (γ s) ∈ _
    rwa [← e, Diffeomorph.symm_apply_apply]
  have hcoord : ∀ i, HasDerivAt (fun s => γ s i) (deriv γ t i) t :=
    fun i => hasDerivAt_coords.1 (hγ t).hasDerivAt i
  rw [((hcoord 0).prodMk (hcoord 1)).deriv, Prod.mk_eq_zero] at h0
  have hd0 : HasDerivAt (fun s => γ s 0) 0 t := h0.1 ▸ hcoord 0
  have hd1 : HasDerivAt (fun s => γ s 1) 0 t := h0.2 ▸ hcoord 1
  have hci : ∀ i, HasDerivAt (fun s => c s i) (deriv c t i) t :=
    fun i => hasDerivAt_coords.1 (hcd t).hasDerivAt i
  have hfinish : HasDerivAt c 0 t → False := fun hz => ht <| by
    have := (((pictureMap h l).contDiff.differentiable (by simp)) (c t)).hasFDerivAt.comp_hasDerivAt
      t hz
    rw [map_zero] at this
    exact (this.congr_of_eventuallyEq (.of_forall fun s => (hγc s).symm)).deriv
  have hsq : {x : ℝ | x ^ 2 = 1}.Finite := ({1, -1} : Set ℝ).toFinite.subset fun x hx => by
    simpa [sq_eq_one_iff] using hx
  have hfin : endPoints.Finite := ((hsq.prod hsq).subset fun p hp => hp)
  rcases lt_or_ge |c t 2| (1 / 4) with hmid | hout
  · have hev : ∀ᶠ s in 𝓝 t, (c s 0, c s 1) ∈ endPoints := by
      filter_upwards [((hci 2).continuousAt.abs).eventually (eventually_lt_nhds hmid)] with s hs
      obtain ⟨b, hb, e⟩ :=
        (mem_platSet_iff_of_le (twistWord_image h l) (abs_lt.1 hs).2.le).1 (hcmem s)
      rw [← e]
      exact lowerMap_mem_endPoints (twistWord_image h l) (by rw [← e] at hs; simpa using hs) hb
    have hconst := eventuallyEq_of_mem_finite hfin
      ((hci 0).continuousAt.prodMk (hci 1).continuousAt) hev
    have e0 := (hci 0).unique ((hasDerivAt_const t (c t 0)).congr_of_eventuallyEq
      (hconst.mono fun s hs => congrArg Prod.fst hs))
    have e1 := (hci 1).unique ((hasDerivAt_const t (c t 1)).congr_of_eventuallyEq
      (hconst.mono fun s hs => congrArg Prod.snd hs))
    have e2 := hd1.unique (((hci 2).mul_const (depthFactor h l (c t 0, c t 1))).congr_of_eventuallyEq
      (hconst.mono fun s hs => by
        simp only [← hγc s, pictureMap_apply, sideView_apply_one, pictureHeight]
        rw [show (c s 0, c s 1) = _ from hs]))
    refine hfinish (hasDerivAt_coords.2 fun i => ?_)
    have := hci i
    fin_cases i
    · simpa [e0] using this
    · simpa [e1] using this
    · have : deriv c t 2 = 0 := (mul_eq_zero.1 e2.symm).resolve_right (cupDepth_pos _).ne'
      simpa [this] using hci 2
  rcases le_abs.1 hout with hup | hdown
  · have hpos : ∀ᶠ s in 𝓝 t, 0 < c s 2 :=
      (hci 2).continuousAt.eventually (eventually_gt_nhds (show (0 : ℝ) < c t 2 by linarith))
    have hconst : (fun s => c s 1) =ᶠ[𝓝 t] fun _ => c t 1 := by
      refine eventuallyEq_of_mem_finite hsq (hci 1).continuousAt (hpos.mono fun s hs => ?_)
      obtain ⟨b, hb, e⟩ := (mem_platSet_iff_of_nonneg (twistWord_image h l) hs.le).1 (hcmem s)
      show c s 1 ^ 2 = 1
      rw [← e, straighten_apply_one]
      exact hb.2
    have hy : c t 1 ≠ 0 := fun hy => by
      obtain ⟨b, hb, e⟩ :=
        (mem_platSet_iff_of_nonneg (twistWord_image h l) hpos.self_of_nhds.le).1 (hcmem t)
      have := hb.2
      rw [← straighten_apply_one b, e, hy] at this
      norm_num at this
    have e1 := (hci 1).unique ((hasDerivAt_const t (c t 1)).congr_of_eventuallyEq hconst)
    have e0 := hd0.unique (((((hci 0).neg.div_const 4).exp).const_mul (-c t 1)).congr_of_eventuallyEq
      ((hpos.and hconst).mono fun s hs => by
        simp only [← hγc s, pictureMap_apply, sideView_apply_zero, viewX]
        rw [picturePoint_of_ge h l ((bandBottom_neg _).le.trans
          (mul_nonneg hs.1.le (cupDepth_pos _).le))]
        simp only [hs.2, Pi.neg_apply]))
    have e0' : deriv c t 0 = 0 := by
      simpa [hy, (exp_pos _).ne'] using e0.symm
    have hpair : HasDerivAt (fun s => (c s 0, c s 1)) (0 : ℝ × ℝ) t := by
      have := (hci 0).prodMk (hci 1)
      rwa [e0', e1] at this
    have hdep := ((contDiff_depthFactor h l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      t hpair
    rw [map_zero] at hdep
    have e2 := hd1.unique (((hci 2).mul hdep).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [← hγc s, pictureMap_apply, sideView_apply_one, pictureHeight]
      rfl))
    refine hfinish (hasDerivAt_coords.2 fun i => ?_)
    fin_cases i
    · simpa [e0'] using hci 0
    · simpa [e1] using hci 1
    · rw [mul_zero, add_zero] at e2
      have : deriv c t 2 = 0 := (mul_eq_zero.1 e2.symm).resolve_right (cupDepth_pos _).ne'
      simpa [this] using hci 2
  · set s₁ : ℝ → E := fun s => (planeLift W).symm (c s) with hs₁
    have hsd : Differentiable ℝ s₁ :=
      ((planeLift W).symm.contDiff.differentiable (by simp)).comp hcd
    have hsi : ∀ i, HasDerivAt (fun s => s₁ s i) (deriv s₁ t i) t :=
      fun i => hasDerivAt_coords.1 (hsd t).hasDerivAt i
    have hcs : ∀ s, planeLift W (s₁ s) = c s := fun s => (planeLift W).apply_symm_apply _
    have hev : ∀ᶠ s in 𝓝 t, ∃ b ∈ cups, straighten b = s₁ s ∧ cupHeight b ≤ bandBottom 0 := by
      filter_upwards [(hci 2).continuousAt.eventually
        (eventually_lt_nhds (show c t 2 < -(2 / 9) by linarith))] with s hs
      obtain ⟨b, hb, e⟩ :=
        (mem_platSet_iff_of_le (twistWord_image h l) (show c s 2 ≤ 1 / 4 by linarith)).1 (hcmem s)
      refine ⟨b, hb, ?_, ?_⟩
      · show straighten b = (planeLift W).symm (c s)
        rw [← e, lowerMap_apply, Diffeomorph.symm_apply_apply]
      · have e2 : b 2 = c s 2 := by rw [← e]; simp
        have := (cupDepth_mem (b 1)).1
        rw [cupHeight, e2, show bandBottom 0 = -(1 / 5) by norm_num [bandBottom]]
        nlinarith
    obtain ⟨y, hy, hyconst⟩ : ∃ y : ℝ, y ^ 2 = 1 ∧ ∀ᶠ s in 𝓝 t, s₁ s 1 = y := by
      refine ⟨s₁ t 1, ?_, eventuallyEq_of_mem_finite hsq (hsi 1).continuousAt
        (hev.mono fun s ⟨b, hb, e, _⟩ => ?_)⟩
      · obtain ⟨b, hb, e, -⟩ := hev.self_of_nhds
        rw [← e, straighten_apply_one]
        exact hb.2
      · show s₁ s 1 ^ 2 = 1
        rw [← e, straighten_apply_one]
        exact hb.2
    have hview : ∀ᶠ s in 𝓝 t,
        γ s = sideView (baseTurn (wordBase h l) (s₁ s 0, y)) (s₁ s 2 * cupDepth y) := by
      filter_upwards [hev, hyconst] with s ⟨b, hb, e, hz⟩ hs
      have hb1 : b 1 = y := by rw [← straighten_apply_one b, e, hs]
      rw [← hγc s, ← hcs s, ← e, ← lowerMap_apply, pictureMap_lowerMap, lowerPoint,
        wordMotion_of_le h l hz, cupPoint, cupHeight, hb1, straighten_apply_two]
    have e1 := (hsi 1).unique ((hasDerivAt_const t y).congr_of_eventuallyEq hyconst)
    have e2 := hd1.unique (((hsi 2).mul_const (cupDepth y)).congr_of_eventuallyEq
      (hview.mono fun s hs => by simp [hs]))
    have e2' : deriv s₁ t 2 = 0 := (mul_eq_zero.1 e2.symm).resolve_right (cupDepth_pos _).ne'
    have hy0 : y ≠ 0 := fun e => by simp [e] at hy
    have e0 : deriv s₁ t 0 = 0 := by
      cases hb : wordBase h l
      · have := hd0.unique (((hsi 0).neg.mul_const (exp (y / 4))).congr_of_eventuallyEq
          (hview.mono fun s hs => by simp [hs, hb, baseTurn, viewX]))
        simpa [(exp_pos _).ne'] using this.symm
      · have := hd0.unique
          ((((hsi 0).neg.div_const 4).exp.const_mul (-y)).congr_of_eventuallyEq
            (hview.mono fun s hs => by simp [hs, hb, baseTurn, viewX]))
        simpa [hy0, (exp_pos _).ne'] using this.symm
    refine hfinish ?_
    have hs0 : HasDerivAt s₁ 0 t := hasDerivAt_coords.2 fun i => by
      fin_cases i
      exacts [by simpa [e0] using hsi 0, by simpa [e1] using hsi 1, by simpa [e2'] using hsi 2]
    have := (((planeLift W).contDiff.differentiable (by simp)) (s₁ t)).hasFDerivAt.comp_hasDerivAt
      t hs0
    rw [map_zero] at this
    exact this.congr_of_eventuallyEq (.of_forall fun s => (hcs s).symm)

end Canon.PlatModel

end
