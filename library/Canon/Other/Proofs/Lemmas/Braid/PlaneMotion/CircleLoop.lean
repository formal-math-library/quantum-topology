import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.GraphLoop
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Twist
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Loops of one point pushed vertically on to two graphs

A closed path of one point that meets a vertical line half way, the other points being at rest, is
homotopic to the loop out along a graph and back along another if no other point lies vertically
between its halves and the graphs. In particular the track of a point on the band of a twist with
a real centre, a circle, gives the loop along a graph over the upper half and one under the lower.

## Main results

* `Canon.PlaneMotion.homotopic_moveOne_graphLoop`
* `Canon.PlaneMotion.homotopic_twist_graphLoop`
* `Canon.PlaneMotion.homotopic_graphLoop_prolong`
-/

noncomputable section

open Set
open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.PlaneMotion

variable {C S : Set ℂ}

/-- The time that runs through the first half and waits. -/
private def outTime (z : ℝ) : ℝ := smoothTransition (2 * z) / 2

/-- The time that waits and runs through the second half. -/
private def backTime (z : ℝ) : ℝ := 1 / 2 + smoothTransition (2 * z - 1) / 2

/-- The time that stops half way. -/
private def stopTime (z : ℝ) : ℝ := outTime z + (backTime z - 1 / 2)

private lemma stopTime_of_le {z : ℝ} (h : z ≤ 1 / 2) :
    backTime z = 1 / 2 ∧ stopTime z = outTime z := by
  simp [stopTime, backTime, smoothTransition.zero_of_nonpos (show 2 * z - 1 ≤ 0 by linarith)]

private lemma stopTime_of_ge {z : ℝ} (h : 1 / 2 ≤ z) :
    outTime z = 1 / 2 ∧ stopTime z = backTime z := by
  simp [stopTime, outTime, smoothTransition.one_of_one_le (show 1 ≤ 2 * z by linarith)]

private lemma outTime_mem (z : ℝ) : outTime z ∈ Icc (0 : ℝ) (1 / 2) := by
  constructor <;>
    linarith [smoothTransition.nonneg (2 * z), smoothTransition.le_one (2 * z),
      show outTime z = smoothTransition (2 * z) / 2 from rfl]

private lemma backTime_mem (z : ℝ) : backTime z ∈ Icc (1 / 2 : ℝ) 1 := by
  constructor <;>
    linarith [smoothTransition.nonneg (2 * z - 1), smoothTransition.le_one (2 * z - 1),
      show backTime z = 1 / 2 + smoothTransition (2 * z - 1) / 2 from rfl]

private lemma times_ends {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) :
    z ≤ 0 ∧ stopTime z = 0 ∧ outTime z = 0 ∧ backTime z = 1 / 2 ∨
      1 ≤ z ∧ stopTime z = 1 ∧ outTime z = 1 / 2 ∧ backTime z = 1 := by
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · exact .inl ⟨h, by simp [stopTime, outTime, backTime,
      smoothTransition.zero_of_nonpos (show 2 * z ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show 2 * z - 1 ≤ 0 by linarith)]⟩
  · exact .inr ⟨h, by norm_num [stopTime, outTime, backTime,
      smoothTransition.one_of_one_le (show 1 ≤ 2 * z by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * z - 1 by linarith)]⟩

private lemma contDiff_times :
    ContDiff ℝ ∞ stopTime ∧ ContDiff ℝ ∞ outTime ∧ ContDiff ℝ ∞ backTime := by
  have h0 : ContDiff ℝ ∞ outTime :=
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const _
  have h1 : ContDiff ℝ ∞ backTime := contDiff_const.add
    ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)
  exact ⟨h0.add (h1.sub contDiff_const), h0, h1⟩

/-- The point of the two legs with the abscissae `x` and `y`. -/
private def twoLegs (r : ℝ) (f g : ℝ → ℝ) (x y : ℝ) : ℂ :=
  graphPoint f x + (graphPoint g y - graphPoint g r)

private lemma contDiff_twoLegs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (r : ℝ) {u v : X → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun x => twoLegs r f g (u x) (v x) :=
  (contDiff_graphPoint (hf.comp hu) hu).add
    ((contDiff_graphPoint (hg.comp hv) hv).sub contDiff_const)

private lemma twoLegs_clear {e : ℂ} {r : ℝ} {f g : ℝ → ℝ} (hf : IsClearGraph C S e r f)
    (hg : IsClearGraph C S e r g) (hfg : f r = g r) {x y : ℝ} (hx : x ∈ uIcc e.re r)
    (hy : y ∈ uIcc e.re r) (h : x = r ∨ y = r) :
    twoLegs r f g x y ∈ C ∧ (twoLegs r f g x y ∈ S → twoLegs r f g x y = e) := by
  have hr : graphPoint f r = graphPoint g r := Complex.ext rfl hfg
  rcases h with rfl | rfl
  · rw [show twoLegs x f g x y = graphPoint g y by simp [twoLegs, hr]]
    exact hg.clear _ hy
  · rw [show twoLegs y f g x y = graphPoint f x by simp [twoLegs]]
    exact hf.clear _ hx

private lemma twoLegs_start {e : ℂ} {r : ℝ} {f g : ℝ → ℝ} (hf : IsClearGraph C S e r f)
    (hg : IsClearGraph C S e r g) (hfg : f r = g r) {x y : ℝ}
    (h : x = e.re ∧ y = r ∨ x = r ∧ y = e.re) : twoLegs r f g x y = e := by
  have hr : graphPoint f r = graphPoint g r := Complex.ext rfl hfg
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [twoLegs, hf.graphPoint_start]
  · simp [twoLegs, hr, hg.graphPoint_start]

/-- A smooth family of closed paths of `e` that miss the other points gives homotopic tracks. -/
theorem homotopic_moveOne (hS : S ⊆ C) {e : ℂ} {c : ℝ → ℝ → ℂ}
    (hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => c x.1 x.2)
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∉ Ioo (0 : ℝ) 1, c s z = e)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, c s z ∈ C ∧ (c s z ∈ S → c s z = e)) :
    Homotopic C S (moveOne e (c 0)) (moveOne e (c 1)) := by
  refine .single (IsHomotopyStep.of_family (Γ := fun s => moveOne e (c s)) (fun q _ => ?_)
    (fun s hs => isTracks_moveOne hS (hc.comp (f := fun z : ℝ => (s, z))
      (contDiff_const.prodMk contDiff_id)) (hends s hs) (hmem s hs)) (fun _ _ => rfl)
      fun _ _ => rfl)
  rcases eq_or_ne q e with rfl | hq
  · simpa only [moveOne_self] using hc
  · simpa only [moveOne_of_ne hq] using contDiff_const

variable {e : ℂ} {r : ℝ} {c : ℝ → ℂ} {f g : ℝ → ℝ}

/-- A closed path retimed so that it stops half way. -/
private lemma homotopic_retime (hS : S ⊆ C) (hc : ContDiff ℝ ∞ c)
    (hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = e) (hmem : ∀ z, c z ∈ C ∧ (c z ∈ S → c z = e)) :
    Homotopic C S (moveOne e c) (moveOne e fun z => c (stopTime z)) := by
  have hτ : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * x.2 + x.1 * stopTime x.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (contDiff_times.1.comp contDiff_snd))
  have := homotopic_moveOne hS (e := e) (c := fun s z => c ((1 - s) * z + s * stopTime z))
    (hc.comp hτ)
    (fun s hs z hz => by
      refine hends _ fun h => ?_
      rcases times_ends hz with ⟨h', e', -, -⟩ | ⟨h', e', -, -⟩ <;>
        simp only [e', mem_Ioo] at h <;> nlinarith [hs.1, hs.2])
    fun s _ z => hmem _
  simpa using this

/-- A retimed path pushed vertically on to the two graphs. -/
private lemma homotopic_push (hC : Convex ℝ C) (hS : S ⊆ C) (hc : ContDiff ℝ ∞ c)
    (hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = e) (hmem : ∀ z, c z ∈ C ∧ (c z ∈ S → c z = e))
    (hf : IsClearGraph C S e r f) (hg : IsClearGraph C S e r g) (hfg : f r = g r)
    (hmid : (c (1 / 2)).re = r) (hre : ∀ z, (c z).re ∈ uIcc e.re r)
    (hfirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ S, q ≠ e → q.re = (c z).re →
      q.im ∉ uIcc (c z).im (f q.re))
    (hsecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1, ∀ q ∈ S, q ≠ e → q.re = (c z).re →
      q.im ∉ uIcc (c z).im (g q.re)) :
    Homotopic C S (moveOne e fun z => c (stopTime z))
      (moveOne e fun z => twoLegs r f g (c (outTime z)).re (c (backTime z)).re) := by
  obtain ⟨cs, cu, cv⟩ := contDiff_times
  have hre' : ContDiff ℝ ∞ fun z => (c z).re := Complex.reCLM.contDiff.comp hc
  have c1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => c (stopTime x.2) := hc.comp (cs.comp contDiff_snd)
  have c2 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      twoLegs r f g (c (outTime x.2)).re (c (backTime x.2)).re :=
    contDiff_twoLegs hf.contDiff hg.contDiff r (hre'.comp (cu.comp contDiff_snd))
      (hre'.comp (cv.comp contDiff_snd))
  have c3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) • c (stopTime x.2) +
      x.1 • twoLegs r f g (c (outTime x.2)).re (c (backTime x.2)).re :=
    ((contDiff_const.sub contDiff_fst).smul c1).add (contDiff_fst.smul c2)
  have h01 : c 0 = e ∧ c 1 = e := ⟨hends 0 (by simp), hends 1 (by simp)⟩
  have := homotopic_moveOne hS (e := e) (c := fun s z => (1 - s) • c (stopTime z) +
      s • twoLegs r f g (c (outTime z)).re (c (backTime z)).re) c3
    (fun s _ z hz => by
      rw [twoLegs_start hf hg hfg ?_, show c (stopTime z) = e by
        rcases times_ends hz with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;> simp [h, h01]]
      · rw [← add_smul, sub_add_cancel, one_smul]
      · rcases times_ends hz with ⟨-, -, h, h'⟩ | ⟨-, -, h, h'⟩
        · exact .inl ⟨by rw [h, h01.1], by rw [h', hmid]⟩
        · exact .inr ⟨by rw [h, hmid], by rw [h', h01.2]⟩)
    fun s hs z => by
      have hone : (c (outTime z)).re = r ∨ (c (backTime z)).re = r :=
        (le_total z (1 / 2)).elim (fun h => .inr (by rw [(stopTime_of_le h).1, hmid]))
          fun h => .inl (by rw [(stopTime_of_ge h).1, hmid])
      refine ⟨hC (hmem _).1 (twoLegs_clear hf hg hfg (hre _) (hre _) hone).1 (sub_nonneg.2 hs.2)
        hs.1 (sub_add_cancel _ _), fun hq => ?_⟩
      by_contra hne
      set q := (1 - s) • c (stopTime z) + s • twoLegs r f g (c (outTime z)).re (c (backTime z)).re
        with hqdef
      have hy : q.im ∈ uIcc (c (stopTime z)).im
          (twoLegs r f g (c (outTime z)).re (c (backTime z)).re).im := by
        rw [← segment_eq_uIcc]
        exact ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, sub_add_cancel _ _, by simp [hqdef]⟩
      rcases le_total z (1 / 2) with h | h
      · obtain ⟨e1, e2⟩ := stopTime_of_le h
        rw [e1, e2, hmid] at hy hqdef
        have hx : q.re = (c (outTime z)).re := by
          simp [hqdef, twoLegs, graphPoint]
          ring
        refine hfirst _ (outTime_mem z) q hq hne hx ?_
        simpa [twoLegs, graphPoint, hx] using hy
      · obtain ⟨e1, e2⟩ := stopTime_of_ge h
        rw [e1, e2, hmid] at hy hqdef
        have hx : q.re = (c (backTime z)).re := by
          simp [hqdef, twoLegs, graphPoint]
          ring
        refine hsecond _ (backTime_mem z) q hq hne hx ?_
        simpa [twoLegs, graphPoint, hfg, hx] using hy
  simpa using this

/-- Two ways of spending the time on the legs. -/
private lemma homotopic_spend (hS : S ⊆ C) (hc : ContDiff ℝ ∞ c)
    (hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = e) (hf : IsClearGraph C S e r f)
    (hg : IsClearGraph C S e r g) (hfg : f r = g r) (hmid : (c (1 / 2)).re = r)
    (hre : ∀ z, (c z).re ∈ uIcc e.re r) :
    Homotopic C S (moveOne e fun z => twoLegs r f g (c (outTime z)).re (c (backTime z)).re)
      (graphLoop e r f g) := by
  obtain ⟨-, cu, cv⟩ := contDiff_times
  have hre' : ContDiff ℝ ∞ fun z => (c z).re := Complex.reCLM.contDiff.comp hc
  have hw : ∀ {a : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ fun x => wayPoint e.re r (smoothTransition (a x)) :=
    fun ha => contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp ha))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => 2 * x.2 := contDiff_const.mul contDiff_snd
  have c1 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (1 - x.1) * (c (outTime x.2)).re + x.1 * wayPoint e.re r (smoothTransition (2 * x.2)) :=
    ((contDiff_const.sub contDiff_fst).mul (hre'.comp (cu.comp contDiff_snd))).add
      (contDiff_fst.mul (hw h2))
  have c2 : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      (1 - x.1) * (c (backTime x.2)).re + x.1 * wayPoint e.re r (smoothTransition (2 - 2 * x.2)) :=
    ((contDiff_const.sub contDiff_fst).mul (hre'.comp (cv.comp contDiff_snd))).add
      (contDiff_fst.mul (hw (contDiff_const.sub h2)))
  have h01 : (c 0).re = e.re ∧ (c 1).re = e.re := by simp [hends 0, hends 1]
  have hσ : ∀ t, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  have := homotopic_moveOne hS (e := e) (c := fun s z => twoLegs r f g
      ((1 - s) * (c (outTime z)).re + s * wayPoint e.re r (smoothTransition (2 * z)))
      ((1 - s) * (c (backTime z)).re + s * wayPoint e.re r (smoothTransition (2 - 2 * z))))
    (contDiff_twoLegs hf.contDiff hg.contDiff r c1 c2)
    (fun s _ z hz => by
      refine twoLegs_start hf hg hfg ?_
      rcases times_ends hz with ⟨h, -, h', h''⟩ | ⟨h, -, h', h''⟩
      · refine .inl ⟨?_, ?_⟩
        · rw [h', h01.1, smoothTransition.zero_of_nonpos (show 2 * z ≤ 0 by linarith),
            wayPoint_zero]
          ring
        · rw [h'', hmid, smoothTransition.one_of_one_le (show 1 ≤ 2 - 2 * z by linarith),
            wayPoint_one]
          ring
      · refine .inr ⟨?_, ?_⟩
        · rw [h', hmid, smoothTransition.one_of_one_le (show 1 ≤ 2 * z by linarith), wayPoint_one]
          ring
        · rw [h'', h01.2, smoothTransition.zero_of_nonpos (show 2 - 2 * z ≤ 0 by linarith),
            wayPoint_zero]
          ring)
    fun s hs z => by
      refine twoLegs_clear hf hg hfg
        (convex_uIcc _ _ (hre _) (wayPoint_mem _ _ (hσ _)) (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel _ _))
        (convex_uIcc _ _ (hre _) (wayPoint_mem _ _ (hσ _)) (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel _ _)) ?_
      rcases le_total z (1 / 2) with h | h
      · refine .inr ?_
        rw [(stopTime_of_le h).1, hmid,
          smoothTransition.one_of_one_le (show 1 ≤ 2 - 2 * z by linarith), wayPoint_one]
        ring
      · refine .inl ?_
        rw [(stopTime_of_ge h).1, hmid,
          smoothTransition.one_of_one_le (show 1 ≤ 2 * z by linarith), wayPoint_one]
        ring
  simpa [graphLoop, legs, twoLegs] using this

/-- A closed path of `e` that meets the line at `r` half way, staying between `e` and that line,
is homotopic to the loop along two graphs if no other point lies vertically between its first
half and the first graph or between its second half and the second graph. -/
theorem homotopic_moveOne_graphLoop (hC : Convex ℝ C) (hS : S ⊆ C)
    (hc : IsTracks C S (moveOne e c)) (hf : IsClearGraph C S e r f)
    (hg : IsClearGraph C S e r g) (hfg : f r = g r) (hmid : (c (1 / 2)).re = r)
    (hre : ∀ z, (c z).re ∈ uIcc e.re r)
    (hfirst : ∀ z ∈ Icc (0 : ℝ) (1 / 2), ∀ q ∈ S, q ≠ e → q.re = (c z).re →
      q.im ∉ uIcc (c z).im (f q.re))
    (hsecond : ∀ z ∈ Icc (1 / 2 : ℝ) 1, ∀ q ∈ S, q ≠ e → q.re = (c z).re →
      q.im ∉ uIcc (c z).im (g q.re)) :
    Homotopic C S (moveOne e c) (graphLoop e r f g) := by
  by_cases he : e ∈ S
  swap
  · refine .of_eq hc fun q hq => ?_
    have hne : q ≠ e := fun h => he (h ▸ hq)
    simp [graphLoop, moveOne_of_ne hne]
  have hself : moveOne e c e = c := funext (moveOne_self e c)
  have hd : ContDiff ℝ ∞ c := hself ▸ hc.contDiff e he
  have hends : ∀ z ∉ Ioo (0 : ℝ) 1, c z = e := fun z hz => by simpa [hself] using hc.ends e he z hz
  have hmem : ∀ z, c z ∈ C ∧ (c z ∈ S → c z = e) := fun z => by
    refine ⟨by simpa [hself] using hc.mem e he z, fun hq => ?_⟩
    by_contra hne
    refine hne (hc.injective _ hq e he z ?_)
    rw [moveOne_self, moveOne_of_ne hne]
  exact (homotopic_retime hS hd hends hmem).trans
    ((homotopic_push hC hS hd hends hmem hf hg hfg hmid hre hfirst hsecond).trans
      (homotopic_spend hS hd hends hf hg hfg hmid hre))

/-- The turn of a point once round the real centre `m`, the others off its band, is homotopic to
the loop out along a graph over the upper half of its circle and back along one under the lower
half, if no other point lies between the circle and the graphs. -/
theorem homotopic_twist_graphLoop (hC : Convex ℝ C) (hS : S ⊆ C) {m r a b b' d : ℝ} (hr : 0 < r)
    (hab : a < b) (hbd : b' < d) (hrb : r ^ 2 ∈ Icc b b')
    (hdisc : ∀ v : ℂ, ‖v - m‖ ^ 2 ≤ d → v ∈ C) {f g : ℝ → ℝ}
    (hf : IsClearGraph C S ((m + r : ℝ) : ℂ) (m - r) f)
    (hg : IsClearGraph C S ((m + r : ℝ) : ℂ) (m - r) g) (hfg : f (m - r) = g (m - r))
    (hstatic : ∀ q ∈ S, q ≠ ((m + r : ℝ) : ℂ) → ‖q - m‖ ^ 2 ≤ a ∨ d ≤ ‖q - m‖ ^ 2)
    (hseg : ∀ q ∈ S, q ≠ ((m + r : ℝ) : ℂ) → q.re ∈ Icc (m - r) (m + r) →
      q.im ∉ uIcc (√(r ^ 2 - (q.re - m) ^ 2)) (f q.re) ∧
        q.im ∉ uIcc (-√(r ^ 2 - (q.re - m) ^ 2)) (g q.re)) :
    Homotopic C S (twist (m : ℂ) a b b' d 1).tracks
      (graphLoop ((m + r : ℝ) : ℂ) (m - r) f g) := by
  set e : ℂ := ((m + r : ℝ) : ℂ) with he
  set c : ℝ → ℂ := fun z => circleMap m r (2 * π * smoothTransition z) with hcdef
  have hre : ∀ z, (c z).re = m + r * Real.cos (2 * π * smoothTransition z) := fun z => by
    simp [hcdef, circleMap, Complex.exp_re, mul_assoc]
  have him : ∀ z, (c z).im = r * Real.sin (2 * π * smoothTransition z) := fun z => by
    simp [hcdef, circleMap, Complex.exp_im, mul_assoc]
  have hmemc : ∀ z, c z ∈ C ∧ (c z ∈ S → c z = e) := fun z => by
    have hn : ‖c z - m‖ ^ 2 = r ^ 2 := by simp [hcdef, circleMap, Complex.norm_exp]
    refine ⟨hdisc _ (by linarith [hrb.2]), fun hq => ?_⟩
    by_contra hne
    rcases hstatic _ hq hne with h | h <;> linarith [hrb.1, hrb.2]
  have hc : IsTracks C S (moveOne e c) := by
    refine isTracks_moveOne hS (contDiff_const.add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul smoothTransition.contDiff)).mul
        contDiff_const).cexp)) (fun z hz => ?_) hmemc
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · simp [hcdef, circleMap, smoothTransition.zero_of_nonpos h, he]
    · simp [hcdef, circleMap, smoothTransition.one_of_one_le h, he, Complex.exp_two_pi_mul_I]
  have hmid : (c (1 / 2)).re = m - r := by
    rw [hre, smoothTransition_half, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    ring
  have hrange : ∀ z, (c z).re ∈ Icc (m - r) (m + r) := fun z => by
    obtain ⟨c1, c2⟩ := abs_le.1 (Real.abs_cos_le_one (2 * π * smoothTransition z))
    rw [hre]
    constructor <;> nlinarith
  have hroot : ∀ z, r ^ 2 - ((c z).re - m) ^ 2 = (c z).im ^ 2 := fun z => by
    rw [hre, him]
    linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * smoothTransition z)
  refine (Homotopic.of_eq hc fun q hq => ?_).symm.trans
    (homotopic_moveOne_graphLoop hC hS hc hf hg hfg hmid (fun z => ?_) (fun z hz q hq hne hx => ?_)
      fun z hz q hq hne hx => ?_)
  · funext z
    rw [tracks]
    rcases eq_or_ne q e with rfl | hne
    · rw [moveOne_self, twist_toFun_of_mem_band hab hbd (by simp [he, hrb])]
      apply Complex.ext <;>
        simp [he, hcdef, circleMap, Complex.exp_re, Complex.exp_im] <;> ring_nf
    · rw [moveOne_of_ne hne, twist_toFun_eq_self hab hbd (hstatic q hq hne)]
  · rw [show e.re = m + r by simp [he], uIcc_of_ge (by linarith)]
    exact hrange z
  · have h := (hseg q hq hne (hx ▸ hrange z)).1
    have hσ := smoothTransition.monotone hz.2
    rw [smoothTransition_half] at hσ
    have hs : 0 ≤ (c z).im := by
      rw [him]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by have := smoothTransition.nonneg z; positivity) (by nlinarith [Real.pi_pos]))
    rwa [hx, hroot, Real.sqrt_sq hs, ← hx] at h
  · have h := (hseg q hq hne (hx ▸ hrange z)).2
    have hσ := smoothTransition.monotone hz.1
    rw [smoothTransition_half] at hσ
    have hs : (c z).im ≤ 0 := by
      rw [him, ← Real.sin_sub_two_pi]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (by nlinarith [Real.pi_pos, smoothTransition.le_one z]) (by nlinarith [Real.pi_pos]))
    rwa [hx, hroot, Real.sqrt_sq_eq_abs, abs_of_nonpos hs, neg_neg, ← hx] at h

/-- Where the two graphs agree beyond the line the loop may be drawn further. -/
theorem homotopic_graphLoop_prolong (hS : S ⊆ C) {e : ℂ} {r r' : ℝ} {f g : ℝ → ℝ}
    (heq : ∀ x ∈ uIcc r r', f x = g x)
    (hf : ∀ x ∈ uIcc r r', IsClearGraph C S e x f)
    (hg : ∀ x ∈ uIcc r r', IsClearGraph C S e x g) :
    Homotopic C S (graphLoop e r f g) (graphLoop e r' f g) := by
  have h : ∀ {k : ℝ → ℝ}, ContDiff ℝ ∞ k → ContDiff ℝ ∞ fun x : ℝ × ℝ => k x.2 :=
    fun hk => hk.comp contDiff_snd
  have := homotopic_graphLoop hS (e := e) (r := wayPoint r r') (f := fun _ => f) (g := fun _ => g)
    (contDiff_const.add (contDiff_const.mul contDiff_id))
    (h (hf r left_mem_uIcc).contDiff) (h (hg r left_mem_uIcc).contDiff) fun s hs =>
      ⟨hf _ (wayPoint_mem r r' hs), hg _ (wayPoint_mem r r' hs), heq _ (wayPoint_mem r r' hs)⟩
  simpa using this

end Canon.PlaneMotion
