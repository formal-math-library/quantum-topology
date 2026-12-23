/-
A banded graph of two loops and one marked point in the plane without two points.
-/
import Canon.Lemmas.Skein.TwoPointGraph

/-!
# Two loops and one marked point

In the graph of two loops and two teeth the right tooth is removed and the part of the path
around it becomes one strip.  The result has two loops, whose sticks meet in a trivalent vertex,
and an edge from that vertex to a univalent one.  The plane without two points retracts by
deformation onto it: after retracting onto the graph with two teeth, the right tooth is lowered.

## Main results

* `Skein.TrunkGraph.graph`: the banded graph.
* `Skein.TrunkGraph.isDeformationRetract_support`: the plane without two points retracts onto it.
-/

open scoped Manifold ContDiff
open Set Skein.TwicePuncturedPlane
open Skein.RingGraph (sign)
open Skein.TwoPointGraph (rect unitStep toothMiddle tooth)

noncomputable section

namespace Skein.TrunkGraph

/-- The wide strip of the path, from the middle vertex to the right cell. -/
def wide (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-1 / 10 + 3 * unitStep q.1 / 5) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (3 * (1 + q.2) / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The coordinates on the wide strip. -/
theorem wide_apply (q : ℝ × ℝ) :
    wide q 0 = -1 / 10 + 3 * unitStep q.1 / 5 ∧ wide q 1 = 3 * (1 + q.2) / 2 := by
  simp [wide]

/-- On the square the wide strip is a box. -/
theorem wide_mem {q : ℝ × ℝ} (hq : q ∈ rect) :
    -1 / 10 ≤ wide q 0 ∧ wide q 0 ≤ 1 / 2 ∧ 0 ≤ wide q 1 ∧ wide q 1 ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := TwoPointGraph.unitStep_mem_Icc hq.1
  rw [(wide_apply q).1, (wide_apply q).2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hq.2.1, hq.2.2]

/-- The wide strip avoids the two centres. -/
theorem wide_mem_region (q : ℝ × ℝ) : wide q ∈ region := by
  obtain ⟨h₁, h₂⟩ := TwoPointGraph.unitStep_mem q.1
  refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;>
    · have := (wide_apply q).1
      rw [he] at this
      simp [TwicePuncturedPlane.centre] at this
      linarith

/-- The edge of the graph with two teeth with the same strip, for every edge but the wide one. -/
def edge : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]

/-- The vertex of the graph with two teeth with the same disc. -/
def vertex : Fin 4 → Fin 6 := ![0, 1, 2, 4]

/-- The ends of the edges: two loops, two sticks from the loops to the middle vertex, and the
edge to the univalent vertex. -/
def ends : Fin 5 → Bool → Fin 4
  | 0, _ => 0
  | 1, _ => 1
  | 2, b => if b then 2 else 0
  | 3, b => if b then 1 else 2
  | 4, b => if b then 3 else 2

/-- The strips in the plane without two points. -/
def strip (e : Fin 5) (q : ℝ × ℝ) : region :=
  if e = 3 then ⟨wide q, wide_mem_region q⟩ else TwoPointGraph.strip (edge e) q

/-- The wide strip. -/
theorem strip_three (q : ℝ × ℝ) : (strip 3 q : EuclideanSpace ℝ (Fin 2)) = wide q := rfl

/-- The other strips are those of the graph with two teeth. -/
theorem strip_of_ne {e : Fin 5} (he : e ≠ 3) : strip e = TwoPointGraph.strip (edge e) := by
  funext q; simp [strip, he]

/-- The strips are smooth. -/
theorem contMDiff_strip (e : Fin 5) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (strip e) := by
  by_cases he : e = 3
  · subst he
    have hr : ContDiff ℝ ∞ unitStep :=
      ((contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub contDiff_const
    have h : ContDiff ℝ ∞ wide := by unfold wide; fun_prop
    exact fun q => (ContMDiffWithinAt.subtypeVal_comp_iff region (strip 3) univ q).1
      (h.contMDiff q)
  · rw [strip_of_ne he]
    exact TwoPointGraph.contMDiff_strip _

/-- The strips are immersed. -/
theorem mfderivWithin_strip_injective (e : Fin 5) :
    ∀ q ∈ rect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (strip e) rect q) := by
  intro q hq
  by_cases he : e = 3
  · subst he
    refine LollipopTwoGraph.mfderivWithin_injective_of_val (contMDiff_strip _) hq ?_
    obtain ⟨d, hd, hφ⟩ := TwoPointGraph.hasDerivAt_unitStep q.1
    have hp := hφ.comp_hasFDerivAt q (hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hs := hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    show Function.Injective (fderiv ℝ wide q)
    have hder : fderiv ℝ wide q = _ :=
      (((((hp.const_mul 3).mul_const (5 : ℝ)⁻¹).const_add (-1 / 10)).smul_const
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      ((((hs.const_add (1 : ℝ)).const_mul 3).mul_const (2 : ℝ)⁻¹).smul_const
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [hd] at e₀ e₁
    exact Prod.ext e₀ e₁
  · rw [strip_of_ne he]
    exact TwoPointGraph.mfderivWithin_strip_injective _ q hq

/-- A point of one of the other strips is beside the wide strip or lies on a loop below it. -/
theorem outside_wide {e : Fin 5} (he : e ≠ 3) {q : ℝ × ℝ} (hq : q ∈ rect) :
    TwoPointGraph.stripPlane (edge e) q 0 < -1 / 10 ∨
      1 ≤ TwoPointGraph.stripPlane (edge e) q 0 := by
  have hl := LollipopTwoGraph.one_le_loop false hq
  have hr := LollipopTwoGraph.one_le_loop true hq
  have hs := (TwoPointGraph.slice_mem (a := (-1 / 2 : ℝ)) hq).2.1
  have hb := TwoPointGraph.stub_mem (b := false) hq
  have hb' := abs_le.1
    (show |TwoPointGraph.stub false q 0 - toothMiddle false| ≤ 1 / 20 by linarith [hb.1, hb.2.2])
  simp [toothMiddle, sign] at hl hr hb'
  fin_cases e <;> simp [edge, TwoPointGraph.stripPlane] at he ⊢
  · exact Or.inl (by linarith)
  · exact Or.inr hr.1
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)

/-- Two points of strips are equal only with equal edges and parameters. -/
theorem strip_eq {e e' : Fin 5} {q q' : ℝ × ℝ} (hq : q ∈ rect) (hq' : q' ∈ rect)
    (h : strip e q = strip e' q') : e = e' ∧ q = q' := by
  have hw : ∀ {f : Fin 5} {p p' : ℝ × ℝ}, p ∈ rect → p' ∈ rect → f ≠ 3 →
      strip 3 p ≠ strip f p' := fun {f p p'} hp hp' hf heq => by
    rw [strip_of_ne hf] at heq
    have h0 : wide p 0 = TwoPointGraph.stripPlane (edge f) p' 0 :=
      congrArg (fun x : region => (x : EuclideanSpace ℝ (Fin 2)) 0) heq
    rcases outside_wide hf hp' with h' | h' <;> linarith [(wide_mem hp).1, (wide_mem hp).2.1]
  by_cases he : e = 3 <;> by_cases he' : e' = 3
  · subst he he'
    have h' : wide q = wide q' := congrArg Subtype.val h
    have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h'
    have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h'
    simp only [(wide_apply q).1, (wide_apply q').1] at h₀
    simp only [(wide_apply q).2, (wide_apply q').2] at h₁
    exact ⟨rfl, Prod.ext (TwoPointGraph.unitStep_strictMono.injective (by linarith))
      (by linarith)⟩
  · subst he; exact absurd h (hw hq hq' he')
  · subst he'; exact absurd h.symm (hw hq' hq he)
  · rw [strip_of_ne he, strip_of_ne he'] at h
    obtain ⟨h₁, h₂⟩ := TwoPointGraph.strip_eq hq hq' (congrArg Subtype.val h)
    exact ⟨(show Function.Injective edge by decide) h₁, h₂⟩

/-- The banded graph: two loops, their sticks to a middle vertex, and an edge from there to a
univalent vertex. -/
def graph : StripGraph region 4 5 where
  ends := ends
  disc v := TwoPointGraph.graph.disc (vertex v)
  strip := strip
  valence_le := by decide
  disc_homeomorph v := TwoPointGraph.graph.disc_homeomorph (vertex v)
  disjoint_disc v w h := TwoPointGraph.graph.disjoint_disc _ _
    fun he => h ((show Function.Injective vertex by decide) he)
  contMDiffOn_strip e := (contMDiff_strip e).contMDiffOn
  mfderivWithin_strip_injective := mfderivWithin_strip_injective
  strip_injective _ _ _ hq _ hq' h := strip_eq hq hq' h
  strip_inter_disc e v := by
    obtain ⟨h0, h1⟩ := TwoPointGraph.unitStep_zero_one
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      change (strip e q : EuclideanSpace ℝ (Fin 2)) ∈ TwoPointGraph.discPlane (vertex v) at hx
      suffices ∃ b : Bool, ends e b = v ∧ q.1 = if b then 1 else 0 by
        obtain ⟨b, hb, hq1⟩ := this
        exact ⟨b, hb, q.2, hq.2, by rw [← hq1]⟩
      by_cases he : e = 3
      · subst he
        rw [strip_three] at hx
        obtain ⟨a₁, a₂, a₃, a₄⟩ := wide_mem hq
        have hu := (wide_apply q).1
        fin_cases v <;>
          simp [vertex, TwoPointGraph.discPlane, TwoPointGraph.mid, TwoPointGraph.tip,
            LollipopTwoGraph.cell, LadderGraph.box, sign, ends] at hx ⊢
        · linarith [hx.1.1]
        · refine TwoPointGraph.unitStep_strictMono.injective ?_
          rw [h1]; linarith [hx.1.1]
        · refine TwoPointGraph.unitStep_strictMono.injective ?_
          rw [h0]; linarith [hx.1.2]
        · linarith [hx.1]
      · rw [strip_of_ne he] at hx
        obtain ⟨b, hb, hq1⟩ := TwoPointGraph.end_of_mem_disc hq hx
        refine ⟨b, ?_, hq1⟩
        fin_cases e <;> cases b <;> fin_cases v <;> first
          | rfl
          | exact absurd rfl he
          | exact absurd hb (by decide)
    · rintro ⟨b, rfl, s, hs, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨by cases b <;> simp, hs⟩, ?_⟩
      by_cases he : e = 3
      · subst he
        show wide (if b then 1 else 0, s) ∈ TwoPointGraph.discPlane (vertex (ends 3 b))
        cases b <;>
          simp [wide, vertex, ends, TwoPointGraph.discPlane, TwoPointGraph.mid,
            LollipopTwoGraph.cell, LollipopTwoGraph.tent, LadderGraph.box, sign, h0, h1] <;>
          norm_num <;> (repeat' constructor) <;> linarith [hs.1, hs.2]
      · show (strip e (if b then 1 else 0, s)).1 ∈ TwoPointGraph.discPlane (vertex (ends e b))
        rw [strip_of_ne he, show vertex (ends e b) = TwoPointGraph.ends (edge e) b by
          fin_cases e <;> cases b <;> first | rfl | exact absurd rfl he]
        exact TwoPointGraph.end_mem_disc (edge e) b hs

/-- A point at height at most `3` in the middle is a point of the rectangle without the holes. -/
theorem mem_holed {x : EuclideanSpace ℝ (Fin 2)} (h₀ : |x 0| ≤ 1 / 2)
    (h₁ : x 1 ∈ Icc (0 : ℝ) 3) : x ∈ holed := by
  have h := abs_le.1 h₀
  refine ⟨⟨⟨by linarith, by linarith⟩, h₁⟩, ?_⟩
  rintro (hh | hh) <;> have := (mem_hole_iff _ _).1 hh <;> simp at this <;>
    linarith [le_abs_self (x 0 - 3), neg_le_abs (x 0 - 3), le_abs_self (x 0 + 3),
      neg_le_abs (x 0 + 3)]

/-- A point over a tooth lies within `1 / 20` of its middle. -/
theorem abs_le_of_mem_tooth {b : Bool} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tooth b) :
    |x 0 - toothMiddle b| ≤ 1 / 20 := by
  linarith [hx.1, hx.2]

/-- The discs and strips make the rectangle without the holes and the left tooth. -/
theorem support_graph : graph.support = (↑) ⁻¹' (holed ∪ tooth false) := by
  have hold := TwoPointGraph.support_graph
  ext x
  rw [mem_preimage]
  constructor
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      have hx : x ∈ TwoPointGraph.graph.support := Or.inl (mem_iUnion.2 ⟨vertex v, hv⟩)
      rw [hold] at hx
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
      · have h' := abs_le.1 (abs_le_of_mem_tooth hx)
        have hv' : x.1 ∈ TwoPointGraph.discPlane (vertex v) := hv
        simp [toothMiddle, sign] at h'
        fin_cases v <;>
          simp [vertex, TwoPointGraph.discPlane, TwoPointGraph.mid, TwoPointGraph.tip,
            LollipopTwoGraph.cell, LadderGraph.box, toothMiddle, sign] at hv'
        · linarith [hv'.1.1]
        · linarith [hv'.1.1]
        · linarith [hv'.1.2]
        · have := abs_le.1 (show |x.1 0 + 1 / 5| ≤ 1 / 40 by
            rw [show x.1 0 + 1 / 5 = x.1 0 - -1 / 5 by ring]
            have := hv'.2; ring_nf at this ⊢; linarith [hv'.1])
          linarith
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
      change ((strip e q : EuclideanSpace ℝ (Fin 2))) ∈ _
      by_cases he : e = 3
      · subst he
        rw [strip_three]
        obtain ⟨a₁, a₂, a₃, a₄⟩ := wide_mem hq
        exact Or.inl (mem_holed (abs_le.2 ⟨by linarith, a₂⟩) ⟨a₃, a₄⟩)
      · have hx : strip e q ∈ TwoPointGraph.graph.support := by
          rw [strip_of_ne he]
          exact Or.inr (mem_iUnion.2 ⟨edge e, q, hq, rfl⟩)
        rw [hold, mem_preimage, strip_of_ne he] at hx
        rw [strip_of_ne he]
        rcases hx with hx | hx | hx
        · exact Or.inl hx
        · exact Or.inr hx
        · have h' := abs_le.1 (abs_le_of_mem_tooth hx)
          simp [toothMiddle, sign] at h'
          rcases outside_wide he hq with ho | ho <;> simp [TwoPointGraph.strip] at h' <;> linarith
  · intro hx
    have hwide : x.1 0 ∈ Icc (-1 / 10 : ℝ) (1 / 2) → x.1 1 ∈ Icc (0 : ℝ) 3 →
        x ∈ graph.support := fun h₀ h₁ => by
      obtain ⟨t, ht, htu⟩ := TwoPointGraph.exists_unitStep_eq
        (u := 5 * (x.1 0 + 1 / 10) / 3) ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
      refine Or.inr (mem_iUnion.2 ⟨3, (t, 2 * x.1 1 / 3 - 1),
        ⟨ht, by linarith [h₁.1], by linarith [h₁.2]⟩, Subtype.ext ?_⟩)
      show wide _ = x.1
      ext i
      fin_cases i <;> simp [wide, htu] <;> ring
    have hheight : 0 ≤ x.1 1 ∧ (x.1 1 ≤ 3 ∨ x.1 0 ≤ -3 / 20) := by
      rcases hx with ⟨⟨-, h₀, h₃⟩, -⟩ | hx
      · exact ⟨h₀, Or.inl h₃⟩
      · have h' := abs_le.1 (abs_le_of_mem_tooth hx)
        simp [toothMiddle, sign] at h'
        exact ⟨by linarith [hx.1], Or.inr (by linarith)⟩
    have hold' : x ∈ TwoPointGraph.graph.support := by
      rw [hold]
      exact hx.imp_right Or.inl
    have hdisc : ∀ v, x.1 ∈ TwoPointGraph.discPlane (vertex v) → x ∈ graph.support := fun v hv =>
      Or.inl (mem_iUnion.2 ⟨v, hv⟩)
    have hstrip : ∀ e, e ≠ 3 → ∀ q ∈ rect, TwoPointGraph.strip (edge e) q = x →
        x ∈ graph.support := fun e he q hq hp =>
      Or.inr (mem_iUnion.2 ⟨e, q, hq, (congrFun (strip_of_ne he) q).trans hp⟩)
    have hright : -1 / 10 ≤ x.1 0 → x.1 0 ≤ 1 / 2 → x ∈ graph.support := fun h₀ h₁ =>
      hwide ⟨h₀, h₁⟩ ⟨hheight.1, hheight.2.resolve_right (by linarith)⟩
    rcases hold' with h | h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      have hv' : x.1 ∈ TwoPointGraph.discPlane v := hv
      fin_cases v
      · exact hdisc 0 hv'
      · exact hdisc 1 hv'
      · exact hdisc 2 hv'
      · obtain ⟨⟨a, b⟩, -⟩ := hv'
        exact hright (by linarith) (by linarith)
      · exact hdisc 3 hv'
      · obtain ⟨h4, h5⟩ := hv'
        have h' := abs_le.1 (show |x.1 0 - toothMiddle true| ≤ 1 / 40 by linarith)
        simp [toothMiddle, sign] at h'
        exact hright (by linarith) (by linarith)
    · obtain ⟨e, q, hq, hp⟩ := mem_iUnion.1 h
      have hp' : TwoPointGraph.stripPlane e q = x.1 := congrArg Subtype.val hp
      fin_cases e
      · exact hstrip 0 (by decide) q hq hp
      · exact hstrip 1 (by decide) q hq hp
      · exact hstrip 2 (by decide) q hq hp
      · obtain ⟨a, b, -, -⟩ := TwoPointGraph.slice_mem (a := (-1 / 10 : ℝ)) hq
        exact hright (hp' ▸ a) (by rw [← hp']; exact b.trans (by norm_num))
      · obtain ⟨a, b, -, -⟩ := TwoPointGraph.slice_mem (a := (3 / 10 : ℝ)) hq
        exact hright (by rw [← hp']; exact le_trans (by norm_num) a)
          (by rw [← hp']; exact b.trans (by norm_num))
      · exact hstrip 4 (by decide) q hq hp
      · have hb := TwoPointGraph.stub_mem (b := true) hq
        have h' := abs_le.1 (show |TwoPointGraph.stub true q 0 - toothMiddle true| ≤ 1 / 20 by
          linarith [hb.1, hb.2.2])
        simp [toothMiddle, sign] at h'
        exact hright (by rw [← hp']; exact (show _ ≤ TwoPointGraph.stub true q 0 by linarith))
          (by rw [← hp']; exact (show TwoPointGraph.stub true q 0 ≤ _ by linarith))

/-- The weight which is `0` over the left tooth and `1` over the right one. -/
def weight (u : ℝ) : ℝ := max 0 (min 1 (20 * u - 1))

/-- Lowering the right tooth to the height `3` by the time `t`. -/
def lower (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1 - t * (weight (x 0) * max 0 (x 1 - 3))]

/-- Lowering keeps the plane without two points. -/
theorem lower_mem_region {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ region) : lower t x ∈ region := by
  rcases le_or_gt (x 1) 3 with h | h
  · have : lower t x = x := by
      ext i; fin_cases i <;> simp [lower, max_eq_left (show x 1 - 3 ≤ 0 by linarith)]
    rwa [this]
  · have hw : weight (x 0) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hw0 : 0 ≤ weight (x 0) := le_max_left _ _
    have h3 : 3 ≤ lower t x 1 := by
      simp [lower, max_eq_right (show 0 ≤ x 1 - 3 by linarith)]
      nlinarith [ht.1, ht.2, mul_le_mul ht.2 hw hw0 zero_le_one]
    refine mem_region_iff.2 ⟨fun he => ?_, fun he => ?_⟩ <;>
      · rw [he] at h3
        simp [TwicePuncturedPlane.centre] at h3
        linarith

/-- Lowering fixes the rectangle without the holes and the left tooth. -/
theorem lower_eq {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ holed ∪ tooth false) :
    lower t x = x := by
  rcases hx with ⟨⟨-, -, h⟩, -⟩ | hx
  · ext i; fin_cases i <;> simp [lower, max_eq_left (show x 1 - 3 ≤ 0 by linarith)]
  · have h' := abs_le.1 (abs_le_of_mem_tooth hx)
    simp [toothMiddle, sign] at h'
    have hw : weight (x 0) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    ext i; fin_cases i <;> simp [lower, hw]

/-- The plane without two points retracts by deformation onto the graph. -/
theorem isDeformationRetract_support : Topology.IsDeformationRetract graph.support := by
  obtain ⟨r, hr, ⟨H⟩⟩ := TwoPointGraph.isDeformationRetract_support
  rw [support_graph]
  let K : C(unitInterval × region, region) :=
    ⟨fun p => ⟨lower p.1 p.2, lower_mem_region p.1.2 p.2.2⟩, by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      have hc : ∀ j, Continuous fun p : unitInterval × region => (p.2 : EuclideanSpace ℝ (Fin 2)) j :=
        fun j => (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp
          ((continuous_subtype_val : Continuous ((↑) : region → EuclideanSpace ℝ (Fin 2))).comp
            continuous_snd)
      fin_cases i
      · exact hc 0
      · exact (hc 1).sub ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_const.max (continuous_const.min
            ((continuous_const.mul (hc 0)).sub continuous_const))).mul
              (continuous_const.max ((hc 1).sub continuous_const))))⟩
  refine ⟨(K.comp (.prodMk (.const _ 1) (.id _))).comp r, fun x => ?_,
    ⟨{ toFun := fun p => K (p.1, H p)
       continuous_toFun := by fun_prop
       map_zero_left := fun x => Subtype.ext ?_
       map_one_left := fun x => ?_
       prop' := fun t x hx => Subtype.ext ?_ }⟩⟩
  · show lower 1 (r x) ∈ holed ∪ tooth false
    have hx := hr x
    rw [TwoPointGraph.support_graph] at hx
    rcases hx with hx | hx | hx
    · rw [lower_eq (Or.inl hx)]; exact Or.inl hx
    · rw [lower_eq (Or.inr hx)]; exact Or.inr hx
    · have h' := abs_le.1 (abs_le_of_mem_tooth hx)
      simp [toothMiddle, sign] at h'
      have hw : weight ((r x : EuclideanSpace ℝ (Fin 2)) 0) = 1 := by
        rw [weight, min_eq_left (by linarith), max_eq_right zero_le_one]
      refine Or.inl (mem_holed ?_ ?_)
      · simp [lower]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · simp [lower, hw, max_eq_right (show 0 ≤ (r x : EuclideanSpace ℝ (Fin 2)) 1 - 3 by
          linarith [hx.1])]
  · show lower 0 (H (0, x)) = _
    rw [H.apply_zero]
    ext i; fin_cases i <;> simp [lower]
  · show K (1, H (1, x)) = _
    rw [H.apply_one]
    rfl
  · have hold : x ∈ TwoPointGraph.graph.support := by
      rw [TwoPointGraph.support_graph]
      exact hx.imp_right Or.inl
    show lower t (H (t, x)) = _
    rw [H.eq_fst t hold]
    exact lower_eq hx

end Skein.TrunkGraph

end
