/-
The numberings of a set without crossings whose complement has two pieces.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Basic
import Canon.Lemmas.MarkedSurface.CircleDiagram
import Canon.Lemmas.MarkedSurface.DiscLensRegions

/-!
# Numberings of an arc that cuts the surface in two

Let `K` be a line in a chart at each of its points that is not marked, and let its complement
be the union of two disjoint preconnected open sets `U` and `V`, both of which accumulate at
every unmarked point of `K`.  A numbering of the complement of `K` that vanishes at a point of
`U` vanishes on `U` and is constant on `V`, with a value other than `0`; so there are exactly two
numberings, the function `1` on `V` and the function `2` on `V`.

In the closed unit disc with marked points on the unit circle, among them `1` and `-1`, this
applies to the real diameter, with the two open half-discs, and to the circular arc through
`1`, `i / 3` and `-1`, with the parts of the disc below and above it.

* `MarkedSurface.setOf_isNumbering_eq_pair`: the two numberings.
* `MarkedSurface.finsum_mem_pair_indicator`: a sum over the two numberings has two terms.
* `MarkedSurface.setOf_isNumbering_disc_diameter`,
  `MarkedSurface.setOf_isNumbering_disc_circleArc`: the numberings of the real diameter and of
  the circular arc of the closed unit disc.
-/

open Topology Filter Set Metric

namespace MarkedSurface

/-- A sum over the two functions with the value `1`, respectively `2`, on a set `V` and `0`
elsewhere has two terms: the two functions are different if `V` is not empty. -/
theorem finsum_mem_pair_indicator {S R : Type*} [AddCommMonoid R] {V : Set S} (hV : V.Nonempty)
    (wt : (S → ZMod 3) → R) :
    ∑ᶠ χ ∈ ({V.indicator fun _ => 1, V.indicator fun _ => 2} : Set (S → ZMod 3)), wt χ =
      wt (V.indicator fun _ => 1) + wt (V.indicator fun _ => 2) := by
  obtain ⟨v₀, hv₀⟩ := hV
  refine finsum_mem_pair fun h => ?_
  have h' := congrFun h v₀
  rw [indicator_of_mem hv₀, indicator_of_mem hv₀] at h'
  exact absurd h' (by decide)

section General

variable {S : Type*} [TopologicalSpace S] {M K U V : Set S} {b : S}

/-- **Two regions.**  Let the complement of `K` be the union of two disjoint preconnected open
sets `U` and `V`, and let `K` be, at each of its points that is not marked, a line in a chart
and in the closure of both `U` and `V`; let `K` have a point that is not marked.  Then the
complement of `K` has exactly two numberings that vanish at a point `b` of `U`: the functions
with the value `1`, respectively `2`, on `V` and `0` elsewhere. -/
theorem setOf_isNumbering_eq_pair (hU : IsOpen U) (hV : IsOpen V) (hUc : IsPreconnected U)
    (hVc : IsPreconnected V) (hK : Kᶜ = U ∪ V) (hUV : Disjoint U V) (hb : b ∈ U)
    (hline : ∀ z ∈ K, z ∉ M → PlanarAt K z {u | u.im = 0} ∧ z ∈ closure U ∧ z ∈ closure V)
    (hne : ∃ z ∈ K, z ∉ M) :
    {χ : S → ZMod 3 | IsNumbering M K b χ} =
      {V.indicator fun _ => 1, V.indicator fun _ => 2} := by
  have hUK : ∀ w ∈ U, w ∉ K := fun w hw hwK =>
    (hK ▸ (Or.inl hw : w ∈ U ∪ V) : w ∈ Kᶜ) hwK
  have hVK : ∀ w ∈ V, w ∉ K := fun w hw hwK =>
    (hK ▸ (Or.inr hw : w ∈ U ∪ V) : w ∈ Kᶜ) hwK
  have hcases : ∀ w, w ∈ K ∨ w ∈ U ∨ w ∈ V := fun w => by
    by_cases hw : w ∈ K
    · exact Or.inl hw
    · exact Or.inr (hK ▸ (hw : w ∈ Kᶜ) : w ∈ U ∪ V)
  have hUV' : ∀ w ∈ U, w ∉ V := fun w hwU hwV => Set.disjoint_left.1 hUV hwU hwV
  -- the function with a value other than `0` on `V` is a numbering
  have hind : ∀ c : ZMod 3, c ≠ 0 → IsNumbering M K b (V.indicator fun _ => c) := by
    intro c hc
    refine ⟨indicator_of_notMem (hUV' b hb) _, fun z => ?_⟩
    rcases hcases z with hz | hz | hz
    · have h0 : V.indicator (fun _ => c) z = 0 := indicator_of_notMem (fun h => hVK z h hz) _
      refine ⟨fun _ => h0, fun h => absurd hz h, fun _ hzM => Or.inl ⟨(hline z hz hzM).1, ?_⟩⟩
      rintro ⟨a, ha⟩
      obtain ⟨w, hwU, hw⟩ :=
        ((mem_closure_iff_frequently.1 (hline z hz hzM).2.1).and_eventually ha).exists
      obtain ⟨w', hw'V, hw'⟩ :=
        ((mem_closure_iff_frequently.1 (hline z hz hzM).2.2).and_eventually ha).exists
      have h1 := hw (hUK w hwU)
      have h2 := hw' (hVK w' hw'V)
      rw [indicator_of_notMem (hUV' w hwU)] at h1
      rw [indicator_of_mem hw'V] at h2
      exact hc (h2.trans h1.symm)
    · refine isNumberingAt_of_notMem (hUK z hz) ?_
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [indicator_of_notMem (hUV' w hw), indicator_of_notMem (hUV' z hz)]
    · refine isNumberingAt_of_notMem (hVK z hz) ?_
      filter_upwards [hV.mem_nhds hz] with w hw
      rw [indicator_of_mem hw, indicator_of_mem hz]
  ext χ
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hχb, hχ⟩
    obtain ⟨z, hz, hzM⟩ := hne
    obtain ⟨v₀, hv₀⟩ : V.Nonempty := closure_nonempty_iff.1 ⟨z, (hline z hz hzM).2.2⟩
    have hχU : ∀ w ∈ U, χ w = 0 := fun w hw =>
      (eq_of_isNumberingAt hUc hUK (fun y _ => hχ y) hw hb).trans hχb
    have hχV : ∀ w ∈ V, χ w = χ v₀ := fun w hw =>
      eq_of_isNumberingAt hVc hVK (fun y _ => hχ y) hw hv₀
    have hχeq : χ = V.indicator fun _ => χ v₀ := by
      funext w
      rcases hcases w with hw | hw | hw
      · rw [indicator_of_notMem (fun h => hVK w h hw), (hχ w).1 hw]
      · rw [indicator_of_notMem (hUV' w hw), hχU w hw]
      · rw [indicator_of_mem hw, hχV w hw]
    have hc : χ v₀ ≠ 0 := by
      intro h0
      refine (hχ z).not_eventually_const hz hzM ⟨0, Eventually.of_forall fun w hwK => ?_⟩
      rcases hcases w with hw | hw | hw
      · exact absurd hw hwK
      · exact hχU w hw
      · rw [hχV w hw, h0]
    have h12 : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
    rcases h12 _ hc with h | h
    · left
      rw [hχeq, h]
    · right
      rw [hχeq, h]
  · rintro (rfl | rfl)
    · exact hind 1 (by decide)
    · exact hind 2 (by decide)

end General

section disc

variable {M : Set (closedBall (0 : ℂ) 1)} {b : closedBall (0 : ℂ) 1}

/-- **The numberings of a diameter.**  In the closed unit disc with marked points on the unit
circle, among them `1` and `-1`, the real diameter has exactly two numberings that vanish at a
point of the open lower half-disc: the functions with the value `1`, respectively `2`, on the
open upper half-disc and `0` elsewhere. -/
theorem setOf_isNumbering_disc_diameter (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    (hb : (b : ℂ).im < 0) :
    {χ : closedBall (0 : ℂ) 1 → ZMod 3 |
        IsNumbering M {x : closedBall (0 : ℂ) 1 | (x : ℂ).im = 0} b χ} =
      {{x : closedBall (0 : ℂ) 1 | 0 < (x : ℂ).im}.indicator fun _ => 1,
        {x : closedBall (0 : ℂ) 1 | 0 < (x : ℂ).im}.indicator fun _ => 2} := by
  have him : Continuous fun x : closedBall (0 : ℂ) 1 => (x : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine setOf_isNumbering_eq_pair (U := {x : closedBall (0 : ℂ) 1 | (x : ℂ).im < 0})
    (isOpen_lt him continuous_const) (isOpen_lt continuous_const him)
    isPreconnected_disc_im_neg isPreconnected_disc_im_pos ?_ ?_ hb (fun z hz hzM => ?_) ?_
  · ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim (fun h => h.ne) fun h => h.ne'⟩
  · exact Set.disjoint_left.2 fun x (hx : (x : ℂ).im < 0) (hx' : 0 < (x : ℂ).im) =>
      lt_asymm hx hx'
  · have hz' : (z : ℂ).im = 0 := hz
    have hlt : ‖(z : ℂ)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun hn => hzM (h1 z ?_)
      exact eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one hz' hn
    refine ⟨?_, mem_closure_disc_im_neg hz', mem_closure_disc_im_pos hz'⟩
    have h := planarAt_diameter (p := 1) norm_one (x := z)
      ⟨(z : ℂ).re, by rw [mul_one]; exact Complex.ext (by simp) (by simpa using hz')⟩ hlt
    rwa [diameter_one] at h
  · refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, fun h0 => ?_⟩
    have := hM _ h0
    simp at this

/-- **The numberings of the circular arc.**  In the closed unit disc with marked points on the
unit circle, among them `1` and `-1`, the circular arc through `1`, `i / 3` and `-1` has exactly
two numberings that vanish at a point of the disc below the arc: the functions with the value
`1`, respectively `2`, on the part of the disc above the arc and `0` elsewhere. -/
theorem setOf_isNumbering_disc_circleArc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    (hb : 3 * ((b : ℂ).re ^ 2 + (b : ℂ).im ^ 2) + 8 * (b : ℂ).im < 3) :
    {χ : closedBall (0 : ℂ) 1 → ZMod 3 | IsNumbering M {x : closedBall (0 : ℂ) 1 |
        3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im = 3} b χ} =
      {{x : closedBall (0 : ℂ) 1 |
          3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im}.indicator fun _ => 1,
        {x : closedBall (0 : ℂ) 1 |
          3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im}.indicator fun _ => 2} := by
  have hq : Continuous fun x : closedBall (0 : ℂ) 1 =>
      3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im := by
    have hre : Continuous fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun x : closedBall (0 : ℂ) 1 => (x : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fun_prop
  refine setOf_isNumbering_eq_pair
    (U := {x : closedBall (0 : ℂ) 1 | 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im < 3})
    (isOpen_lt hq continuous_const) (isOpen_lt continuous_const hq)
    isPreconnected_disc_below_circleArc isPreconnected_disc_above_circleArc ?_ ?_ hb
    (fun z hz hzM => ?_) ?_
  · ext x
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union]
    exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim (fun h => h.ne) fun h => h.ne'⟩
  · exact Set.disjoint_left.2 fun x
      (hx : 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im < 3)
      (hx' : 3 < 3 * ((x : ℂ).re ^ 2 + (x : ℂ).im ^ 2) + 8 * (x : ℂ).im) => lt_asymm hx hx'
  · have hz' : 3 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) + 8 * (z : ℂ).im = 3 := hz
    have hlt : ‖(z : ℂ)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun hn => hzM (h1 z ?_)
      exact eq_one_or_eq_neg_one_of_mem_circleArc hz' hn
    exact ⟨planarAt_disc_circleArc hz' hlt, mem_closure_disc_below_circleArc hz',
      mem_closure_disc_above_circleArc hz'⟩
  · have hmem : (Complex.I / 3 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      simp
      norm_num
    refine ⟨⟨Complex.I / 3, hmem⟩, ?_, fun h0 => ?_⟩
    · change 3 * ((Complex.I / 3 : ℂ).re ^ 2 + (Complex.I / 3 : ℂ).im ^ 2) +
        8 * (Complex.I / 3 : ℂ).im = 3
      simp
      norm_num
    · have := hM _ h0
      simp at this

end disc

end MarkedSurface
