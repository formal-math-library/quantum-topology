import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Graphs
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The closed braid of polar graphs with its positions

The link of polar graphs whose crossings come after time zero is a labelled closure of the braid
of its word: the position `p` is that of the strand with `p` graphs further out at time zero.

## Main results

* `Canon.BraidedGraphs.isLabelledClosure`: the labelled closure.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

namespace BraidedGraphs

variable {m : ℕ} (G : BraidedGraphs m)

/-- Two graphs with no common crossing during an interval keep their order. -/
lemma radius_lt_iff {i j : Fin m} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hfree : ∀ g ∈ G.crossings, g.time ∈ Icc a b →
      ¬ ((g.upper = i ∧ g.lower = j) ∨ (g.upper = j ∧ g.lower = i))) :
    G.radius i a < G.radius j a ↔ G.radius i b < G.radius j b := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  have hne' : ∀ t ∈ Icc a b, G.radius i t ≠ G.radius j t := fun t ht he => by
    obtain ⟨g, hg, hgt, hor⟩ := G.complete t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩ i j hne he
    exact hfree g hg (hgt ▸ ht) hor
  have hc : ContinuousOn (fun t => G.radius j t - G.radius i t) (Icc a b) :=
    ((G.contDiff_radius j).continuous.sub (G.contDiff_radius i).continuous).continuousOn
  constructor <;> intro h <;> by_contra h'
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' hab hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 h'], by linarith⟩)
    exact hne' t ht (by simp only at h0; linarith)
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hab hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [not_lt.1 h'], by linarith⟩)
    exact hne' t ht (by simp only at h0; linarith)

/-- The number of graphs further out is kept while a strand has no crossing. -/
lemma card_outside_eq {i : Fin m} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hfree : ∀ g ∈ G.crossings, g.time ∈ Icc a b → g.upper ≠ i ∧ g.lower ≠ i) :
    (Finset.univ.filter fun j => G.radius i a < G.radius j a).card =
      (Finset.univ.filter fun j => G.radius i b < G.radius j b).card := by
  refine congrArg Finset.card (Finset.filter_congr fun j _ => G.radius_lt_iff ha hab hb ?_)
  rintro g hg ht (⟨h, -⟩ | ⟨-, h⟩)
  · exact (hfree g hg ht).1 h
  · exact (hfree g hg ht).2 h

/-- Between strands that cross, the one that overtakes was further in before. -/
private lemma exists_radius_lt {i j : Fin m} {t : ℝ} (ht : 0 < t)
    (he : G.radius i t = G.radius j t) (hd : deriv (G.radius j) t < deriv (G.radius i) t) :
    ∃ s ∈ Ioo 0 t, G.radius i s < G.radius j s := by
  have hdi := ((G.contDiff_radius i).differentiable (by simp) t).hasDerivAt
  have hdj := ((G.contDiff_radius j).differentiable (by simp) t).hasDerivAt
  have hsl := hasDerivAt_iff_tendsto_slope.1 (hdj.sub hdi)
  have hl : ∀ᶠ s in 𝓝[<] t, slope (G.radius j - G.radius i) t s < 0 :=
    (hsl.eventually_lt_const (sub_neg.2 hd)).filter_mono
      (nhdsWithin_mono _ fun s hs => ne_of_lt hs)
  obtain ⟨s, hs, hs'⟩ := (hl.and (Ioo_mem_nhdsLT ht)).exists
  refine ⟨s, hs', ?_⟩
  rw [slope_def_field, div_lt_iff_of_neg (by linarith [hs'.2]), Pi.sub_apply, Pi.sub_apply] at hs
  linarith

/-- At the start a strand stood in the position in which its first crossing finds it. -/
lemma card_outside_zero {g : GraphCrossing m} (hg : g ∈ G.crossings) (h0 : 0 < g.time) (b : Bool)
    (hfirst : ∀ g' ∈ G.crossings, g'.time < g.time →
      g'.upper ≠ (if b then g.upper else g.lower) ∧
        g'.lower ≠ (if b then g.upper else g.lower)) :
    (Finset.univ.filter fun j =>
        G.radius (if b then g.upper else g.lower) 0 < G.radius j 0).card =
      (G.letter g).1 + if ((G.letter g).2 = b) then 1 else 0 := by
  classical
  set i := if b then g.upper else g.lower with hi
  set k := if b then g.lower else g.upper with hk
  have hne := G.upper_ne_lower g hg
  have hik : i ≠ k := by cases b <;> simp [hi, hk, hne, hne.symm]
  have hmeet : G.radius i g.time = G.radius k g.time := by
    cases b <;> simp [hi, hk, G.meet g hg]
  have ht1 := (G.time_mem g hg).2
  have hfree : ∀ j s, 0 ≤ s → s ≤ g.time → (j = k → s < g.time) →
      (G.radius i 0 < G.radius j 0 ↔ G.radius i s < G.radius j s) := by
    intro j s hs hst hj
    refine G.radius_lt_iff le_rfl hs (hst.trans_lt ht1) fun g' hg' ht' hor => ?_
    rcases (ht'.2.trans hst).lt_or_eq with hlt | heq
    · rcases hor with ⟨h, -⟩ | ⟨-, h⟩
      · exact (hfirst g' hg' hlt).1 h
      · exact (hfirst g' hg' hlt).2 h
    · obtain rfl := G.crossing_ext hg' hg heq
      have hjk : j = k := by
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b <;>
          simp only [hi, hk, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;>
          first
            | exact h2.symm
            | exact h1.symm
            | exact absurd h1 hne
            | exact absurd h1.symm hne
            | exact absurd h2 hne
            | exact absurd h2.symm hne
      linarith [hj hjk, ht'.2]
  have hsplit : (Finset.univ.filter fun j => G.radius i 0 < G.radius j 0) =
      (Finset.univ.filter fun j => G.radius g.upper g.time < G.radius j g.time) ∪
        (if G.radius i 0 < G.radius k 0 then {k} else ∅) := by
    have hu : G.radius g.upper g.time = G.radius i g.time := by
      cases b <;> simp [hi, G.meet g hg]
    ext j
    rcases eq_or_ne j k with rfl | hj
    · by_cases h : G.radius i 0 < G.radius k 0 <;> simp [h, hu, hmeet]
    · have := hfree j g.time h0.le le_rfl fun h => absurd h hj
      by_cases h : G.radius i 0 < G.radius k 0 <;> simp [h, hj, hu, this]
  have hout : G.radius i 0 < G.radius k 0 ↔ (G.letter g).2 = b := by
    have hd : deriv (G.radius i) g.time ≠ deriv (G.radius k) g.time := by
      cases b
      · simpa [hi, hk] using (G.transverse g hg).symm
      · simpa [hi, hk] using G.transverse g hg
    have hiff : deriv (G.radius k) g.time < deriv (G.radius i) g.time ↔ (G.letter g).2 = b := by
      cases b
      · simp only [hi, hk, letter, Bool.false_eq_true, if_false, decide_eq_false_iff_not, not_lt]
        exact ⟨le_of_lt, fun h => h.lt_of_ne (G.transverse g hg)⟩
      · simp [hi, hk, letter]
    rw [← hiff]
    constructor
    · intro h
      by_contra hnot
      obtain ⟨s, hs, hs'⟩ := G.exists_radius_lt h0 hmeet.symm
        ((not_lt.1 hnot).lt_of_ne hd)
      exact hs'.not_gt ((hfree k s hs.1.le hs.2.le fun _ => hs.2).1 h)
    · intro h
      obtain ⟨s, hs, hs'⟩ := G.exists_radius_lt h0 hmeet h
      exact (hfree k s hs.1.le hs.2.le fun _ => hs.2).2 hs'
  rw [hsplit, Finset.card_union_of_disjoint]
  · show _ + _ = _ + _
    congr 1
    by_cases h : (G.letter g).2 = b
    · simp [hout.2 h, h]
    · simp [mt hout.1 h, h]
  · have hu : G.radius g.upper g.time = G.radius i g.time := by
      cases b <;> simp [hi, G.meet g hg]
    split <;> simp [hu, hmeet]

/-- A strand without crossings up to a crossing of others is out of the positions of that
crossing. -/
lemma card_outside_ne_letter {i : Fin m} {g : GraphCrossing m} (hg : g ∈ G.crossings)
    (hfree : ∀ g' ∈ G.crossings, g'.time ≤ g.time → g'.upper ≠ i ∧ g'.lower ≠ i) :
    (Finset.univ.filter fun j => G.radius i 0 < G.radius j 0).card ≠ (G.letter g).1 ∧
      (Finset.univ.filter fun j => G.radius i 0 < G.radius j 0).card ≠ (G.letter g).1 + 1 := by
  classical
  have ht := G.time_mem g hg
  rw [G.card_outside_eq le_rfl ht.1 ht.2 fun g' hg' h => hfree g' hg' h.2]
  obtain ⟨hui, hli⟩ := hfree g hg le_rfl
  have hne : G.radius i g.time ≠ G.radius g.upper g.time := fun he => by
    obtain ⟨g', hg', ht', hor⟩ := G.complete _ ht i g.upper hui.symm he
    rcases hor with ⟨h, -⟩ | ⟨-, h⟩
    · exact (hfree g' hg' ht'.le).1 h
    · exact (hfree g' hg' ht'.le).2 h
  have hm := G.meet g hg
  set U := Finset.univ.filter fun j => G.radius g.upper g.time < G.radius j g.time
  set V := Finset.univ.filter fun j => G.radius i g.time < G.radius j g.time
  show V.card ≠ U.card ∧ V.card ≠ U.card + 1
  rcases hne.lt_or_gt with hlt | hgt
  · have hsub : U ∪ {g.upper, g.lower} ⊆ V := fun j hj => by
      simp only [U, V, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with hj | rfl | rfl
      · exact hlt.trans hj
      · exact hlt
      · exact hm ▸ hlt
    have hd : Disjoint U {g.upper, g.lower} := by
      simp [U, Finset.disjoint_left, hm]
      intro j hj
      constructor <;> rintro rfl <;> simp [hm] at hj
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair (G.upper_ne_lower g hg)] at this
    omega
  · have hsub : insert i V ⊆ U := fun j hj => by
      simp only [U, V, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj
      · exact hgt
      · exact hgt.trans hj
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [V])] at this
    omega

/-- The link of graphs with crossings after time zero, framed by the blackboard, is the closure of
the braid of its word, the position `p` naming the strand with `p` graphs further out at zero. -/
theorem isLabelledClosure {w : BraidWord m} (hw : w.map (Prod.map Fin.val id) = G.word)
    (h0 : ∀ g ∈ G.crossings, 0 < g.time) (f : Fin m → Fin m)
    (hf : ∀ p, (Finset.univ.filter fun j => G.radius (f p) 0 < G.radius j 0).card = p) :
    (BraidGroup.ofWord w).IsLabelledClosure (G.link.blackboard G.isGeneric.immersed) f := by
  classical
  obtain ⟨place, hs, hplace⟩ := G.exists_isProjectionVia_closureDiagram hw
  refine ⟨w, rfl, G.link, G.isGeneric, place, Equiv.refl _, hs, ?_,
    SpatialFramedLink.isIsotopicVia_refl _⟩
  have hfinj : Function.Injective f := fun p q h => Fin.ext (by rw [← hf p, ← hf q, h])
  have hlen : w.length = G.crossings.length := by
    have := congrArg List.length hw
    simpa [word] using this
  have hget : ∀ (c : Fin w.length) (h : (c : ℕ) < G.crossings.length),
      ((w.get c).1 : ℕ) = (G.letter G.crossings[(c : ℕ)]).1 ∧
        (w.get c).2 = (G.letter G.crossings[(c : ℕ)]).2 := fun c h => by
    have e := List.getElem_of_eq hw (i := c) (by simp)
    simp only [word, List.getElem_map] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hslot : ∀ (c : Fin w.length) (h : (c : ℕ) < G.crossings.length) (b : Bool),
      (w.slotPos (c, w.closureDiagram.inSlot c b) : ℕ) = (G.letter G.crossings[(c : ℕ)]).1 +
        if ((G.letter G.crossings[(c : ℕ)]).2 = b) then 1 else 0 := fun c h b => by
    obtain ⟨h1, h2⟩ := hget c h
    rw [← h1, ← h2]
    cases hp : (w.get c).2 <;> cases b <;>
      simp_all [BraidWord.slotPos, LinkDiagram.inSlot, BraidWord.closureDiagram,
        BraidWord.slotIsRight, BraidGroup.left, BraidGroup.right]
  -- the crossings of a strand that stands in a position at the start
  have hmeets : ∀ (c : Fin w.length) (p : Fin m) (b : Bool), (place (c, b)).1 = f p →
      ∃ d ≤ c, w.Touches d p ∧
        (d = c → w.slotPos (c, w.closureDiagram.inSlot c b) = p) := by
    intro c p b hcb
    let S : Finset (Fin w.length) :=
      Finset.univ.filter fun d => ∃ b', (place (d, b')).1 = f p
    obtain ⟨d, hd, hmin⟩ := S.exists_min_image id
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hcb⟩⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, id] at hd hmin
    obtain ⟨b', hb'⟩ := hd
    obtain ⟨h, hp⟩ := hplace d b'
    rw [hp] at hb'
    have key := G.card_outside_zero (List.getElem_mem h) (h0 _ (List.getElem_mem h)) b'
      fun g' hg' hlt => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg'
        have hkd : k < d := by
          by_contra hle
          rcases (not_lt.1 hle).lt_or_eq with hdk | hdk
          · exact hlt.not_gt (List.pairwise_iff_getElem.1 G.sorted _ _ h hk hdk)
          · subst hdk; exact lt_irrefl _ hlt
        rw [show (if b' then G.crossings[(d : ℕ)].upper else G.crossings[(d : ℕ)].lower) = f p
          from hb']
        refine ⟨fun e => ?_, fun e => ?_⟩
        all_goals
          refine absurd (hmin ⟨k, by omega⟩ ?_) (not_le.2 hkd)
        · obtain ⟨_, hq⟩ := hplace ⟨k, by omega⟩ true
          exact ⟨true, by rw [hq]; exact e⟩
        · obtain ⟨_, hq⟩ := hplace ⟨k, by omega⟩ false
          exact ⟨false, by rw [hq]; exact e⟩
    simp only at hb'
    rw [show (if b' then G.crossings[(d : ℕ)].upper else G.crossings[(d : ℕ)].lower) = f p
      from hb', hf, ← hslot d h b'] at key
    refine ⟨d, hmin c ⟨b, hcb⟩, (Fin.ext key).symm ▸ w.touches_slotPos _, fun e => ?_⟩
    subst e
    obtain ⟨_, hq⟩ := hplace d b
    have hbb : b' = b := by
      rw [hq] at hcb
      have hne := G.upper_ne_lower _ (List.getElem_mem h)
      cases b <;> cases b' <;> first
        | rfl
        | exact absurd (hb'.trans hcb.symm) hne
        | exact absurd (hcb.trans hb'.symm) hne
    subst hbb
    exact (Fin.ext key).symm
  refine ⟨fun c b hfirst => ?_, hfinj.injOn, fun p hp x hx => ?_⟩
  · set p := w.slotPos (c, w.closureDiagram.inSlot c b) with hp
    show f p = _
    have h : (c : ℕ) < G.crossings.length := hlen ▸ c.isLt
    have hin : ∃ b', (place (c, b')).1 = f p := by
      by_contra hno
      have hfree : ∀ g' ∈ G.crossings, g'.time ≤ G.crossings[(c : ℕ)].time →
          g'.upper ≠ f p ∧ g'.lower ≠ f p := by
        intro g' hg' hle
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg'
        set k' : Fin w.length := ⟨k, by omega⟩
        have hkc : k' ≤ c := by
          by_contra hgt
          exact hle.not_gt (List.pairwise_iff_getElem.1 G.sorted _ _ h hk (not_le.1 hgt))
        by_contra hor
        obtain ⟨b', hb'⟩ : ∃ b', (place (k', b')).1 = f p := by
          rcases not_and_or.1 hor with e | e
          · obtain ⟨_, hq⟩ := hplace k' true
            exact ⟨true, by rw [hq]; exact not_ne_iff.1 e⟩
          · obtain ⟨_, hq⟩ := hplace k' false
            exact ⟨false, by rw [hq]; exact not_ne_iff.1 e⟩
        obtain ⟨d, hd, htd, -⟩ := hmeets _ p b' hb'
        rcases (hd.trans hkc).lt_or_eq with hlt | heq
        · exact hfirst d hlt htd
        · exact hno ⟨b', le_antisymm hkc (heq ▸ hd) ▸ hb'⟩
      obtain ⟨h1, h2⟩ := G.card_outside_ne_letter (List.getElem_mem h) hfree
      rw [hf] at h1 h2
      have h3 := hslot c h b
      rw [← hp] at h3
      split_ifs at h3 <;> omega
    obtain ⟨b', hb'⟩ := hin
    obtain ⟨d, hd, htd, hdp⟩ := hmeets c p b' hb'
    obtain rfl : d = c := hd.eq_of_not_lt fun hlt => hfirst d hlt htd
    have e := congrArg Fin.val (hdp rfl)
    rw [hp, hslot d h b', hslot d h b] at e
    have hbb : b' = b := by
      revert e
      generalize (G.letter G.crossings[(d : ℕ)]).2 = q
      cases q <;> cases b <;> cases b' <;> simp
    rw [← hb', hbb]
  · obtain ⟨d, -, htd, -⟩ := hmeets x.1 p x.2 hx
    exact hp d htd

end BraidedGraphs

end Canon
