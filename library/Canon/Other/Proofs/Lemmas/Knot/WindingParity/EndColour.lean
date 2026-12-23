import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.Sides
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction

/-!
# The winding colour of ends and circles

An end at a point of a link, with a flag for the direction that counts, has as colour the parity
of the winding just to the left of the strand a short way off in that direction; a circle has that
of each of its points. A strand keeps this colour between crossings, and the colour does not
depend on the parameters of the components.

## Main definitions

* `Canon.Link.endColour`, `Canon.Link.circleColour`.

## Main results

* `Canon.Link.endColour_eq_of_gap`, `Canon.Link.endColour_through`,
  `Canon.Link.endColour_eq_circleColour`, `Canon.Link.exists_endColour_crossing`;
* `Canon.Link.endColour_reparam`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Link

variable (L : Link)

open scoped Classical in
/-- The parity on the left a short way after the end, if its flag is `true`, and before it if
not. -/
def endColour (e : PictureEnd) : Bool :=
  decide (∀ i t, L.curve i t = e.1 →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), L.leftOdd i (if e.2 then t + a else t - a) = true)

open scoped Classical in
/-- The colour of the ends at the points of a circle. -/
def circleColour (C : Set (EuclideanSpace ℝ (Fin 3))) : Bool :=
  decide (∀ i, range (L.curve i) = C → L.endColour (L.curve i 0, true) = true)

variable {L} {i j : Fin L.numComponents} {t u : ℝ}

open scoped Classical in
lemma endColour_eq {fl v : Bool}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), L.leftOdd i (if fl then t + a else t - a) = v) :
    L.endColour (L.curve i t, fl) = v := by
  cases v
  · refine decide_eq_false fun h' => ?_
    obtain ⟨a, ha, ha'⟩ := (h.and (h' i t rfl)).exists
    rw [ha] at ha'
    exact Bool.false_ne_true ha'
  · refine decide_eq_true fun j u hju => ?_
    obtain ⟨rfl, k, rfl⟩ := L.eq_imp i j t u hju.symm
    refine h.mono fun a ha => ?_
    cases fl <;> simp only [Bool.false_eq_true, if_false, if_true] at ha ⊢
    · rwa [show t + k - a = t - a + k by ring, leftOdd_add_int]
    · rwa [show t + k + a = t + a + k by ring, leftOdd_add_int]

/-- **At a point that is no crossing both colours are the parity on the left.** -/
theorem endColour_eq_leftOdd (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t)) (fl : Bool) :
    L.endColour (L.curve i t, fl) = L.leftOdd i t := by
  have hlim : Tendsto (fun a : ℝ => if fl then t + a else t - a) (𝓝[>] 0) (𝓝 t) := by
    have : Continuous fun a : ℝ => if fl then t + a else t - a := by
      cases fl <;> simp <;> fun_prop
    exact (this.tendsto' 0 t (by cases fl <;> simp)).mono_left nhdsWithin_le_nhds
  exact endColour_eq (hlim.eventually (eventually_leftOdd_eq hL hs))

/-- Through a point that is no crossing the colour is kept. -/
theorem endColour_through (hL : L.IsGeneric) (hs : ¬L.IsDoublePoint (i, t)) :
    L.endColour (L.curve i t, true) = L.endColour (L.curve i t, false) := by
  rw [endColour_eq_leftOdd hL hs, endColour_eq_leftOdd hL hs]

/-- **Along a stretch without crossings the colour is kept.** -/
theorem endColour_eq_of_gap (hL : L.IsGeneric) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u ∈ Ioo t (t + δ), ¬L.IsDoublePoint (i, u)) :
    L.endColour (L.curve i t, true) = L.endColour (L.curve i (t + δ), false) := by
  have hmid : t + δ / 2 ∈ Ioo t (t + δ) := ⟨by linarith, by linarith⟩
  have hconst : ∀ u ∈ Ioo t (t + δ), L.leftOdd i u = L.leftOdd i (t + δ / 2) := fun u hu =>
    leftOdd_eq_of_isPreconnected hL isPreconnected_Ioo hgap hmid hu
  rw [endColour_eq (fl := true) (v := L.leftOdd i (t + δ / 2)) (mem_of_superset
      (Ioo_mem_nhdsGT hδ) fun a ha => hconst _ ⟨by simpa using ha.1, by simpa using ha.2⟩),
    endColour_eq (fl := false) (v := L.leftOdd i (t + δ / 2)) (mem_of_superset
      (Ioo_mem_nhdsGT hδ) fun a ha => hconst _ ⟨by simp; linarith [ha.2], by simpa using ha.1⟩)]

open scoped Classical in
/-- Along a component without crossings the colour is that of the circle. -/
theorem endColour_eq_circleColour (hL : L.IsGeneric) (hfree : ∀ u, ¬L.IsDoublePoint (i, u))
    (t : ℝ) (fl : Bool) :
    L.endColour (L.curve i t, fl) = L.circleColour (range (L.curve i)) := by
  have hconst : ∀ u, L.leftOdd i u = L.leftOdd i t := fun u =>
    leftOdd_eq_of_isPreconnected hL isPreconnected_univ (fun a _ => hfree a) (mem_univ t)
      (mem_univ u)
  have h0 : L.endColour (L.curve i 0, true) = L.leftOdd i t :=
    (endColour_eq_leftOdd hL (hfree 0) true).trans (hconst 0)
  rw [endColour_eq_leftOdd hL (hfree t), ← h0]
  refine Bool.eq_iff_iff.2 (Iff.trans ⟨fun h j hj => ?_, fun h => h i rfl⟩ decide_eq_true_iff.symm)
  obtain ⟨u, hu⟩ : L.curve j 0 ∈ range (L.curve i) := hj ▸ mem_range_self 0
  obtain ⟨rfl, -⟩ := L.eq_imp j i 0 u hu.symm
  exact h

/-- The colours at a crossing of the strands through `(i, t)` and `(j, u)`. -/
theorem exists_endColour_crossing (hL : L.IsGeneric) (hne : ¬SameParam (i, t) (j, u))
    (hmeet : L.shadow i t = L.shadow j u) :
    ∃ v, L.endColour (L.curve i t, false) = v ∧ L.endColour (L.curve j u, true) = v ∧
      L.endColour (L.curve i t, true) = !v ∧ L.endColour (L.curve j u, false) = !v := by
  obtain ⟨v, hv⟩ := exists_leftOdd_crossing hL hne hmeet
  exact ⟨v, endColour_eq (hv.mono fun a h => by simpa using h.1),
    endColour_eq (hv.mono fun a h => by simpa using h.2.1),
    endColour_eq (hv.mono fun a h => by simpa using h.2.2.1),
    endColour_eq (hv.mono fun a h => by simpa using h.2.2.2)⟩

/-- At every end the parity on the left has a limit from the side of the flag. -/
theorem exists_eventually_leftOdd_eq (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ)
    (fl : Bool) : ∃ v, ∀ᶠ a in 𝓝[>] (0 : ℝ), L.leftOdd i (if fl then t + a else t - a) = v := by
  by_cases h : L.IsDoublePoint (i, t)
  · obtain ⟨⟨j, u⟩, -, hne, he⟩ := h
    have hne' : ¬SameParam (i, t) (j, u) := fun ⟨e, k, hk⟩ =>
      hne ⟨e.symm, -k, by simp only at hk ⊢; push_cast; linarith⟩
    obtain ⟨v, hv⟩ := exists_leftOdd_crossing hL hne' he.symm
    cases fl
    exacts [⟨v, hv.mono fun a h => by simpa using h.1⟩,
      ⟨!v, hv.mono fun a h => by simpa using h.2.2.1⟩]
  · refine ⟨L.leftOdd i t, ?_⟩
    have hlim : Tendsto (fun a : ℝ => if fl then t + a else t - a) (𝓝[>] 0) (𝓝 t) := by
      have : Continuous fun a : ℝ => if fl then t + a else t - a := by
        cases fl <;> simp <;> fun_prop
      exact (this.tendsto' 0 t (by cases fl <;> simp)).mono_left nhdsWithin_le_nhds
    exact hlim.eventually (eventually_leftOdd_eq hL h)

/-- The parity on the left near an end is its colour. -/
theorem eventually_leftOdd_eq_endColour (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ)
    (fl : Bool) : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      L.leftOdd i (if fl then t + a else t - a) = L.endColour (L.curve i t, fl) := by
  obtain ⟨v, hv⟩ := exists_eventually_leftOdd_eq hL i t fl
  rwa [endColour_eq hv]

section Reparam

variable {M : Link} {e : Fin L.numComponents ≃ Fin M.numComponents}
  {g : Fin L.numComponents → CircleReparam}
  (H : ∀ i u, L.curve i u = M.curve (e i) ((g i).toFun u))
include H

private lemma shadow_reparam (i : Fin L.numComponents) (u : ℝ) :
    L.shadow i u = M.shadow (e i) ((g i).toFun u) := by
  simp only [shadow, H i u]

/-- The parity does not depend on the parameters. -/
theorem windingOdd_reparam {p : ℝ × ℝ} (hp : M.IsOffShadow p) :
    L.windingOdd p = M.windingOdd p := by
  have key : ∀ i, L.shadowWinding i p = M.shadowWinding (e i) p := fun i => by
    refine shadowWinding_eq ?_
    have hc := (M.contDiff_shadow_infty (e i)).continuous
    have hg : Continuous (g i).toFun := (g i).smooth.continuous
    let F : ℝ → ℝ → ℂ := fun s t =>
      toComplex (M.shadow (e i) (t + s * ((g i).toFun t - t))) - toComplex p
    have h := hasLogShift_of_homotopy (F := F) (a := 0) (by fun_prop) (fun s t => ?_)
      (fun s t h => hp _ _ (toComplex_injective (sub_eq_zero.1 h)))
      (k := M.shadowWinding (e i) p)
      (by simpa [F] using hasLogShift_shadowWinding (e i) (hp (e i))) 1
    · simpa [F, ← shadow_reparam H] using h
    · simp only [F, (g i).map_add_one,
        show (g i).toFun t + 1 - (t + 1) = (g i).toFun t - t by ring,
        show t + 1 + s * ((g i).toFun t - t) = t + s * ((g i).toFun t - t) + 1 by ring,
        M.shadow_periodic (e i) _]
  simp only [windingOdd, key, e.sum_comp fun j => M.shadowWinding j p]

/-- The parity on the left does not depend on the parameters, away from crossings. -/
theorem leftOdd_reparam (hM : M.IsGeneric) {i : Fin L.numComponents} {t : ℝ}
    (hs : ¬M.IsDoublePoint (e i, (g i).toFun t)) :
    L.leftOdd i t = M.leftOdd (e i) ((g i).toFun t) := by
  have hd : HasDerivAt (L.shadow i)
      (deriv (g i).toFun t • deriv (M.shadow (e i)) ((g i).toFun t)) t := by
    have h := ((M.contDiff_shadow_infty (e i)).differentiable (by simp) _).hasDerivAt.scomp t
      ((g i).differentiable t).hasDerivAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => shadow_reparam H i u)
  set v := deriv (M.shadow (e i)) ((g i).toFun t)
  have hpos : 0 < planeCross v (turnLeft (deriv (g i).toFun t • v)) := by
    have h := mul_pos ((g i).deriv_pos t) (planeCross_turnLeft_pos (hM.immersed (e i) _ : v ≠ 0))
    simp only [planeCross, turnLeft, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    linarith
  refine leftOdd_eq ((eventually_windingOdd_of_crosses hM hs
    (c := fun h => L.shadow i t + h • turnLeft (deriv (L.shadow i) t)) ?_
    (by simp [shadow_reparam H i t]) hpos).mono fun h hh => ?_)
  · rw [hd.deriv]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (L.shadow i t)
  · rw [windingOdd_reparam H hh.1.1, hh.1.2]

/-- **The colour of an end does not depend on the parameters.** -/
theorem endColour_reparam (hM : M.IsGeneric) (i : Fin L.numComponents) (t : ℝ) (fl : Bool) :
    L.endColour (L.curve i t, fl) = M.endColour (L.curve i t, fl) := by
  rw [show M.endColour (L.curve i t, fl) = M.endColour (M.curve (e i) ((g i).toFun t), fl) by
    rw [H i t]]
  refine endColour_eq ?_
  obtain ⟨D, hD⟩ := hM.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  set s : ℝ := if fl then 1 else -1
  let b : ℝ → ℝ := fun a => s * ((g i).toFun (t + s * a) - (g i).toFun t)
  have hb : Tendsto b (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_⟩
    · have hc : Continuous b := by
        have := (g i).smooth.continuous
        fun_prop
      exact (hc.tendsto' 0 0 (by simp [b])).mono_left nhdsWithin_le_nhds
    · have := (g i).strictMono
      cases fl
      · have := this (show t - a < t by linarith)
        simp only [b, s, Bool.false_eq_true, if_false, Set.mem_Ioi]
        rw [show t + -1 * a = t - a by ring]
        linarith
      · have := this (show t < t + a by linarith)
        simp only [b, s, if_true, Set.mem_Ioi, one_mul]
        linarith
  have hsimple : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ¬M.IsDoublePoint (e i, (g i).toFun (if fl then t + a else t - a)) := by
    have hlim : Tendsto (fun a : ℝ => (g i).toFun (if fl then t + a else t - a)) (𝓝[>] 0)
        (𝓝[≠] ((g i).toFun t)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨?_, eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) h => ?_⟩
      · have hc : Continuous fun a : ℝ => (g i).toFun (if fl then t + a else t - a) := by
          have := (g i).smooth.continuous
          cases fl <;> simp <;> fun_prop
        exact (hc.tendsto' 0 _ (by cases fl <;> simp)).mono_left nhdsWithin_le_nhds
      · have := (g i).strictMono.injective h
        cases fl <;> simp [ha.ne'] at this
    exact hlim.eventually (V.eventually_not_isDoublePoint _ _)
  filter_upwards [hsimple,
    hb.eventually (eventually_leftOdd_eq_endColour hM (e i) ((g i).toFun t) fl)]
    with a ha hba
  rw [leftOdd_reparam H hM ha, ← hba]
  congr 1
  cases fl <;> simp [b, s, sub_eq_add_neg]

end Reparam

end Canon.Link

end
