/-
The crossing of the swapped sheet with the first one.
-/
import Canon.Lemmas.Topology.ComponentCount
import Canon.Lemmas.Topology.FinitePieces
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.ChiBound

/-!
# The crossing after the swap

The swapped sheet meets the first one in a copy of the part of the crossing where the arc on the
side opposite the shift is not in the part.  If the part misses the box about the crossing, the
swapped sheet is the sheet less the part.

## Main results

* `Manifold3.JunkSwap.IsPart.card_crossing_lt`, `Manifold3.JunkSwap.IsPart.card_crossing_eq`
* `Manifold3.JunkSwap.IsPart.swap_eq_of_disjoint`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ} {D : CrossingFlows f g r} {T : Set N}

/-- The label that decides whether the swapped sheet meets the first one over a crossing point. -/
def crossLabel (D : CrossingFlows f g r) (T : Set N) (δ : ℝ) (c : N) : Bool :=
  arcLabel D T (decide (δ < 0)) c

/-- A part that meets the box has an arc over the crossing. -/
theorem IsPart.exists_arcLabel (h : IsPart D T w δ) (hne : (T ∩ crossingBox f g r).Nonempty) :
    ∃ k, ∃ c ∈ crossingSet f g, arcLabel D T k c = true := by
  obtain ⟨x, hx, hb⟩ := hne
  obtain ⟨k, hk⟩ := (mem_doubleSum_iff h.pos (D.abs_lt_half hb.1) (D.abs_lt_half hb.2)).1
    (h.subset hx)
  exact ⟨k, D.foot x, D.foot_mem hb, (mem_iff_arcLabel h.isClopen h.pos h.lt_quarter hb hk).1 hx⟩

/-- A part that misses the box has no arc over the crossing. -/
theorem arcLabel_eq_false_of_disjoint (hdisj : T ∩ crossingBox f g r = ∅)
    (k : Bool) {c : N} (hc : c ∈ crossingSet f g) : arcLabel D T k c = false := by
  have hl : D.place c (arcEnd r k, 0) ∉ T := fun hT => by
    have hmem : D.place c (arcEnd r k, 0) ∈ T ∩ crossingBox f g r :=
      ⟨hT, D.place_mem hc (by rw [abs_arcEnd D]; linarith [D.pos]) (by simpa using D.pos)⟩
    rwa [hdisj] at hmem
  simp [arcLabel, hl]

variable [T2Space N] [CompactSpace N]

/-- The crossing after the swap is the part of the crossing where the deciding label is off. -/
theorem IsPart.nonempty_homeomorph_crossing (h : IsPart D T w δ)
    (hcont : Continuous (swapMap D T w δ)) :
    Nonempty (↥{x | f x = 1 ∧ swapMap D T w δ x = 1} ≃ₜ
      ↥{c | c ∈ crossingSet f g ∧ crossLabel D T δ c = false}) := by
  have hw := h.pos
  have hδ0 := h.shift_ne
  have hsw : |-δ| < w := by rw [abs_neg, h.abs_shift]; linarith
  have hlab : ∀ c, (if -δ < 0 then arcLabel D T false c else arcLabel D T true c) =
      crossLabel D T δ c := fun c => by
    rcases lt_or_gt_of_ne hδ0 with hd | hd
    · rw [if_neg (by linarith), crossLabel, decide_eq_true hd]
    · rw [if_pos (by linarith), crossLabel, decide_eq_false (not_lt.2 hd.le)]
  set C2 : Set N := {x | f x = 1 ∧ swapMap D T w δ x = 1}
  have hbox : ∀ x ∈ C2, x ∈ shiftBox f g r δ := fun x ⟨hfx, hx⟩ => by
    have hu : phase f x = 0 := Circle.phase_eq_zero_iff.2 hfx
    rcases h.swapMap_eq_one_cases hx with hb | ⟨hu', -⟩ | ⟨-, -, hu', -⟩
    · exact hb
    · rw [hu, abs_zero] at hu'; linarith
    · exact absurd (hu'.symm.trans hu) hδ0
  have hslice : ∀ x ∈ C2, phase g x ∈ {t | (-δ, t) ∈ swapCurve w
      (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x))} := fun x hx => by
    have := (h.swapMap_eq_one_iff_box (hbox x hx)).1 hx.2
    rwa [Circle.phase_eq_zero_iff.2 hx.1, zero_sub] at this
  have hcompact : CompactSpace C2 := isCompact_iff_compactSpace.1
    ((isClosed_eq f.continuous continuous_const).inter
      (isClosed_eq hcont continuous_const)).isCompact
  let φ : C2 → {c | c ∈ crossingSet f g ∧ crossLabel D T δ c = false} := fun x =>
    ⟨D.foot x, D.foot_mem (h.shiftBox_subset (hbox x x.2)), by
      rw [← hlab]
      rcases swapCurve_slice hw (arcLabel D T false (D.foot x)) (arcLabel D T true (D.foot x))
        (neg_ne_zero.2 hδ0) hsw with ⟨t, -, -, hl⟩ | ⟨he, -⟩
      · exact hl
      · exact absurd (hslice x x.2) (by rw [he]; exact notMem_empty _)⟩
  have hφ : Continuous φ := (D.continuousOn_foot.comp_continuous continuous_subtype_val
    fun x => h.shiftBox_subset (hbox x x.2)).subtype_mk _
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have hfoot : D.foot (x : N) = D.foot (y : N) := congrArg Subtype.val hxy
      obtain ⟨t, ht, -, -⟩ | ⟨he, -⟩ := swapCurve_slice hw (arcLabel D T false (D.foot (x : N)))
        (arcLabel D T true (D.foot (x : N))) (neg_ne_zero.2 hδ0) hsw
      · have hx := hslice x x.2
        have hy := hslice y y.2
        rw [← hfoot] at hy
        rw [ht, mem_singleton_iff] at hx hy
        refine Subtype.ext ?_
        rw [← D.place_foot (x := (x : N)), ← D.place_foot (x := (y : N)), hfoot, hx, hy,
          Circle.phase_eq_zero_iff.2 x.2.1, Circle.phase_eq_zero_iff.2 y.2.1]
      · exact absurd (hslice x x.2) (by rw [he]; exact notMem_empty _)
    · rintro ⟨c, hc, hl⟩
      obtain ⟨t, ht, htw, -⟩ | ⟨-, hl'⟩ := swapCurve_slice hw (arcLabel D T false c)
        (arcLabel D T true c) (neg_ne_zero.2 hδ0) hsw
      · have htr : |t| < r := by linarith [h.lt, D.pos]
        obtain ⟨e1, e2⟩ := D.phase_place hc (q := (0, t)) (by simpa using D.pos) htr
        have hb : D.place c (0, t) ∈ shiftBox f g r δ := by
          refine ⟨?_, by rw [e2]; linarith [h.lt]⟩
          rw [e1, zero_sub]
          linarith [h.lt]
        have hfoot : D.foot (D.place c (0, t)) = c :=
          D.foot_place hc (by simpa using D.pos) htr
        refine ⟨⟨D.place c (0, t), Circle.phase_eq_zero_iff.1 e1,
          (h.swapMap_eq_one_iff_box hb).2 ?_⟩, Subtype.ext hfoot⟩
        rw [hfoot, e1, e2, zero_sub]
        exact ht.superset rfl
      · rw [hlab] at hl'
        rw [hl'] at hl
        simp at hl
  exact ⟨hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)⟩

variable [IsManifold (𝓡∂ 3) ∞ N]

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- A label on at the deciding side lowers the number of components of the crossing. -/
theorem IsPart.card_crossing_lt (h : IsPart D T w δ)
    (hcont : Continuous (swapMap D T w δ))
    (hex : ∃ c ∈ crossingSet f g, crossLabel D T δ c = true) :
    Nat.card (ConnectedComponents ↥{x | f x = 1 ∧ swapMap D T w δ x = 1}) <
      Nat.card (ConnectedComponents ↥(crossingSet f g)) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_crossing hcont
  rw [FinitePieces.card_connectedComponents_congr e]
  have := finite_connectedComponents_crossingSet D
  set K := {c | c ∈ crossingSet f g ∧ crossLabel D T δ c = false}
  have hKC : K ⊆ crossingSet f g := fun c hc => hc.1
  have hK : IsClopen (Subtype.val ⁻¹' K : Set (crossingSet f g)) := by
    have hcl := (h.isCrossingPart_arcLabel (decide (δ < 0))).isClopen.compl
    rw [show (Subtype.val ⁻¹' K : Set (crossingSet f g)) = (Subtype.val ⁻¹'
        {c | c ∈ crossingSet f g ∧ arcLabel D T (decide (δ < 0)) c = true})ᶜ from Set.ext fun c =>
      ⟨fun hc hc' => Bool.false_ne_true ((hc.2.symm.trans hc'.2 : (false : Bool) = true)),
        fun hc => ⟨c.2, Bool.eq_false_iff.2 fun e => hc ⟨c.2, e⟩⟩⟩]
    exact hcl
  refine (card_connectedComponents_lt hKC ?_ fun y hy => ?_).2
  · intro e
    obtain ⟨c, hc, hl⟩ := hex
    exact Bool.false_ne_true ((e.symm.subset hc).2.symm.trans hl)
  · rw [connectedComponentIn_eq_image (hKC hy)]
    rintro _ ⟨z, hz, rfl⟩
    exact hK.connectedComponent_subset (show (⟨y, hKC hy⟩ : crossingSet f g) ∈ _ from hy) hz

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- Without arcs the crossing is unchanged. -/
theorem IsPart.card_crossing_eq (h : IsPart D T w δ) (hcont : Continuous (swapMap D T w δ))
    (hdisj : T ∩ crossingBox f g r = ∅) :
    Nat.card (ConnectedComponents ↥{x | f x = 1 ∧ swapMap D T w δ x = 1}) =
      Nat.card (ConnectedComponents ↥(crossingSet f g)) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_crossing hcont
  rw [FinitePieces.card_connectedComponents_congr e]
  refine FinitePieces.card_connectedComponents_congr (Homeomorph.setCongr
    (Set.ext fun c => ⟨fun hc => hc.1, fun hc => ⟨hc, arcLabel_eq_false_of_disjoint hdisj _ hc⟩⟩))

omit [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A connected part that misses the box and is not on the first sheet is on the second one, and
the swapped sheet is that one less the part. -/
theorem IsPart.swap_eq_of_disjoint (h : IsPart D T w δ) (hdisj : T ∩ crossingBox f g r = ∅)
    (hconn : IsConnected T) (hne : ∃ x ∈ T, f x ≠ 1) :
    T ⊆ g ⁻¹' {1} ∧ {x | swapMap D T w δ x = 1} = g ⁻¹' {1} \ T := by
  have hr := D.pos
  have hw := h.pos
  have hwr := h.lt
  have hout : ∀ x ∈ T, r ≤ |phase f x| ∨ r ≤ |phase g x| := fun x hx => by
    by_contra hc
    push Not at hc
    have hmem : x ∈ T ∩ crossingBox f g r := ⟨hx, hc⟩
    rwa [hdisj] at hmem
  have hfst : ∀ x ∈ T, r ≤ |phase f x| → g x = 1 := fun x hx hu =>
    (mem_doubleSum_iff_of_fst_off hw h.lt_half (by linarith)).1 (h.subset hx)
  have hsnd : ∀ x ∈ T, r ≤ |phase g x| → f x = 1 := fun x hx hv =>
    (mem_doubleSum_iff_of_snd_off hw h.lt_half (by linarith)).1 (h.subset hx)
  have hTsub : T ⊆ g ⁻¹' {1} := by
    set A : Set N := {x | r ≤ |phase f x|}
    set B : Set N := {x | r ≤ |phase g x|}
    have hA : IsClosed A := isClosed_le continuous_const (Circle.continuous_abs_phase f.continuous)
    have hB : IsClosed B := isClosed_le continuous_const (Circle.continuous_abs_phase g.continuous)
    intro x hx
    refine hfst x hx ?_
    by_contra hxA
    obtain ⟨y, hy, hfy⟩ := hne
    obtain ⟨z, hz, hzA, hzB⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected A B hA hB hout
      ⟨y, hy, (hout y hy).resolve_right fun hv => hfy (hsnd y hy hv)⟩
      ⟨x, hx, (hout x hx).resolve_left hxA⟩
    have hzu : phase f z = 0 := Circle.phase_eq_zero_iff.2 (hsnd z hz hzB)
    rw [mem_ofPred_eq, hzu, abs_zero] at hzA
    linarith
  have hTu : ∀ x ∈ T, r ≤ |phase f x| := fun x hx => (hout x hx).resolve_right fun hv => by
    rw [Circle.phase_eq_zero_iff.2 (hTsub hx : g x = 1), abs_zero] at hv
    linarith
  have hlev : ∀ {x : N}, g x = 1 → w < |phase f x - δ| → (swapMap D T w δ x = 1 ↔ x ∉ T) :=
    fun {x} hg hu => by
    rw [h.swapMap_eq_one_iff_level hg hu, sideLabel_eq_false_iff]
    rcases le_or_gt (r / 2) |phase f x| with hge | hlt
    · rw [D.side_of_level hg hge]
    · refine iff_of_true (fun hT => ?_) fun hT => by linarith [hTu x hT]
      obtain ⟨-, h2, -⟩ := side_far D hg (phase_ne_zero_of_off h.isSmall.shift hu)
      have hne' := phase_ne_zero_of_off h.isSmall.shift hu
      rw [side_eq_place D hg hlt hne'] at hT
      have := arcLabel_eq_false_of_disjoint (D := D) hdisj (decide (0 < phase f x))
        (D.foot_mem (mem_crossingBox_of_level D hg (show |phase f x| < r by linarith)))
      simp [arcLabel, hT] at this
  refine ⟨hTsub, Set.ext fun x => ?_⟩
  rcases IsGlued.cases (f := f) (g := g) hw hwr h.abs_shift x with
    hb | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hb' := h.shiftBox_subset hb
    have hc := D.foot_mem hb'
    show swapMap D T w δ x = 1 ↔ g x = 1 ∧ x ∉ T
    rw [h.swapMap_eq_one_iff_box hb, arcLabel_eq_false_of_disjoint hdisj false hc,
      arcLabel_eq_false_of_disjoint hdisj true hc,
      and_iff_left fun hT => by linarith [hTu x hT, hb'.1]]
    exact Circle.phase_eq_zero_iff
  · show swapMap D T w δ x = 1 ↔ g x = 1 ∧ x ∉ T
    by_cases hg : g x = 1
    · rw [hlev hg (by linarith [abs_sub_abs_le_abs_sub (phase f x) δ, h.abs_shift]),
        and_iff_right hg]
    · exact iff_of_false (fun hs => hg ((h.swapMap_eq_one_iff_fst hu).1 hs).1) fun h' => hg h'.1
  · show swapMap D T w δ x = 1 ↔ g x = 1 ∧ x ∉ T
    refine iff_of_false (fun hs => ?_) fun h' => ?_
    · obtain ⟨-, hl⟩ := (h.swapMap_eq_one_iff_snd hv).1 hs
      obtain ⟨hs1, hs2, -⟩ := D.symm.phase_side
        (h.abs_phase_lt_of_le hu) (fun h0 => by rw [h0, abs_zero] at hv; linarith)
      rw [Circle.phase_eq_zero_iff.2 (hTsub (sideLabel_eq_true_iff.1 hl) : g _ = 1),
        abs_zero] at hs2
      linarith
    · rw [Circle.phase_eq_zero_iff.2 h'.1, abs_zero] at hv
      linarith
  · show swapMap D T w δ x = 1 ↔ g x = 1 ∧ x ∉ T
    refine iff_of_false (fun hs => ?_) fun h' => ?_
    · rw [swapMap, h.isGlued_swap.pick_off h hu hv] at hs
      exact Circle.exp_pi_ne_one hs
    · rw [Circle.phase_eq_zero_iff.2 h'.1, abs_zero] at hv
      linarith

end Manifold3.JunkSwap

end
