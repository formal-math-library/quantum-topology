/-
The blackboard number of a closed curve with a word as the writhe of the word.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BoardCrossings

/-!
# The writhe of a word

The diagram of a closed tangle of one curve that reads as a word of slabs crosses itself once in
every slab with a crossing and nowhere else, so its blackboard number is the sum of the signs of
these crossings.

* `TangleB.slabSign`: the sign of the crossing of a slab.
* `TangleB.IsMorseWord.boardNumber_eq_sum_slabSign`: the blackboard number is the writhe.
-/

open Set Autonomous.WordCat

namespace TangleB

/-- The sign of the crossing of a slab, and zero for a cup or a cap. -/
def slabSign (x : Slab RibbonCat.sig) : ℤ :=
  match x.gen with
  | .box g => if (g.1 = true ↔ g.2.1 = g.2.2) then 1 else -1
  | _ => 0

/-- **The blackboard number is the writhe of the word.** -/
theorem IsMorseWord.boardNumber_eq_sum_slabSign {T : TangleB 0 1}
    {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) :
    boardNumber T (Sum.inr 0) = (((w.map slabSign).sum : ℤ) : ℝ) := by
  classical
  obtain ⟨zs, ws, hpw, -, hitem, hw, hreg⟩ := id h
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hitem
  have hlayer : ∀ i : Fin zs.length, ∃ (s : Slab RibbonCat.sig) (x : ℝ),
      ws[i.1]'(hlen ▸ i.2) = [s] ∧ T.IsNode (x, zs[i.1]) s.gen ∧
        T.IsStrandWord 0 x zs[i.1] s.left ∧ T.IsStrandWord x T.width zs[i.1] s.right := by
    intro i
    obtain ⟨s, ⟨-, x, -, -, hn, hl, hr⟩, hs⟩ :=
      isItemAt_nil_iff.1 (hget i.1 i.2 (hlen ▸ i.2))
    exact ⟨s, x, hs, hn, hl, hr⟩
  choose S X hS hnode hleft hright using hlayer
  have hwS : w = List.ofFn S := by
    have hws : ws = List.ofFn fun i => [S i] := by
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp only [List.getElem_ofFn]
      exact hS ⟨i, by simpa using h₂⟩
    rw [hw, hws]
    simp [List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map,
      ← List.map_eq_flatMap]
  let P : Fin zs.length → Prop := fun i => ∃ g, (S i).gen = Gen.box g
  let q : Fin zs.length → ℝ × ℝ := fun i => (X i, zs[i.1])
  let ε : ℝ × ℝ → ℤ := fun r =>
    if h : ∃ g : Bool × Bool × Bool, T.IsCross r g.1 g.2.1 g.2.2 then
      if (h.choose.1 = true ↔ h.choose.2.1 = h.choose.2.2) then 1 else -1 else 0
  have hε : ∀ {r p s t}, T.IsCross r p s t → ε r = if (p = true ↔ s = t) then 1 else -1 := by
    intro r p s t hc
    have hex : ∃ g : Bool × Bool × Bool, T.IsCross r g.1 g.2.1 g.2.2 := ⟨(p, s, t), hc⟩
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec.unique hc
    simp only [ε, dif_pos hex, h1, h2, h3]
  have hjet : ∀ σ, (T.circle 0 σ, deriv (T.circle 0) σ) ∈ T.jets := fun σ => Or.inr ⟨0, σ, rfl⟩
  rw [boardNumber_circle_eq_sum_selfCrossings h 0 ((Finset.univ.filter P).image q) ?_ ε
    fun r _ p s t hc => hε hc]
  · rw [Finset.sum_image, hwS, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
    · norm_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · obtain ⟨g, hg⟩ := hi
        have hn := hnode i
        rw [hg] at hn
        rw [hε (show T.IsCross (q i) g.1 g.2.1 g.2.2 from hn)]
        simp [slabSign, hg]
      · cases hg : (S i).gen with
        | box g => exact absurd ⟨g, hg⟩ hi
        | cup s => simp [slabSign, hg]
        | cap s => simp [slabSign, hg]
    · intro i _ j _ e
      exact Fin.ext <| (List.Nodup.getElem_inj_iff (hpw.imp fun hab => hab.ne)).1
        (congrArg Prod.snd e)
  · intro r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨g, hg⟩, rfl⟩
      have hn := hnode i
      rw [hg] at hn
      obtain ⟨j, hj, j', hj', hq, hq', hne, -⟩ := (show T.IsCross (q i) g.1 g.2.1 g.2.2 from hn)
      rcases hj with ⟨k, -⟩ | ⟨k, σ, rfl⟩
      · exact k.elim0
      rcases hj' with ⟨k', -⟩ | ⟨k', σ', rfl⟩
      · exact k'.elim0
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain rfl : k' = 0 := Subsingleton.elim _ _
      exact ⟨σ, σ', fun e => hne (by simp [e]), hq, hq'⟩
    · rintro ⟨σ, σ', hne, rfl, hσ'⟩
      have halone : ¬ ∀ j' ∈ T.jets, proj j'.1 = proj (T.circle 0 σ) → j'.1 = T.circle 0 σ :=
        fun halone => hne (halone _ (hjet σ') hσ').symm
      set z := (T.circle 0 σ).2.2 with hz
      have hin : (T.circle 0 σ, deriv (T.circle 0) σ).1.1 ∈ Ioo 0 T.width :=
        T.fst_mem_Ioo_of_mem_jets (hjet σ)
      by_cases hzs : z ∈ zs
      · obtain ⟨i, hi, hiz⟩ := List.mem_iff_getElem.1 hzs
        have hx : (T.circle 0 σ).1 = X ⟨i, hi⟩ := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact halone ((hleft ⟨i, hi⟩).ne_zero_and_alone
              ⟨hjet σ, by simp [← hz, hiz], hin.1, hlt⟩).2
          · exact halone ((hright ⟨i, hi⟩).ne_zero_and_alone
              ⟨hjet σ, by simp [← hz, hiz], hgt, hin.2⟩).2
        have hqe : proj (T.circle 0 σ) = q ⟨i, hi⟩ := Prod.ext hx (hz.symm.trans hiz.symm)
        refine ⟨⟨i, hi⟩, ?_, hqe.symm⟩
        have hn := hnode ⟨i, hi⟩
        cases hg : (S ⟨i, hi⟩).gen with
        | box g => exact ⟨g, hg⟩
        | cup s | cap s =>
          rw [hg] at hn
          obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hn
          exact absurd ((hall _ (hjet σ) hqe).trans
            (hall _ (hjet σ') (hσ'.trans hqe)).symm) hne
      · obtain ⟨l, -, hl⟩ := (hreg z (T.height_mem_Icc_of_mem_jets (hjet σ)) hzs).1
        exact absurd (hl.ne_zero_and_alone ⟨hjet σ, rfl, hin.1, hin.2⟩).2 halone

end TangleB
