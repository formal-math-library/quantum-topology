/-
One more kept pair: a block cut between two marked angles that separate its other pairs.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Sides
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Split

/-!
# One more kept pair

A block of balanced blocks with two pairs that are not kept is cut between two marked angles
having such arcs on either side.  If a pair then joins the two sides it is glued, and the chord
is an essential rectangle as it is crossed; if none does, the chord is an essential rectangle as
each side has a pair glued in itself.  Either way one more pair is kept.

## Main definitions

* `SkeinStructure.Guts.Blocks.Separates`: two marked angles with arcs on either side.

## Main results

* `SkeinStructure.Guts.Blocks.exists_step`: one more kept pair.
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ}

/-- Two marked angles of the block `r` off the arcs, with arcs of pairs that are not kept on
either side, in a block with two such pairs. -/
structure Separates (B : Blocks P W b k) (keep : Finset (Fin k)) (r : Fin b) (φ ψ : ℝ) : Prop where
  lt : φ < ψ
  lt_turn : ψ < φ + 2 * π
  marked_left : anglePoint φ ∈ B.marked r
  marked_right : anglePoint ψ ∈ B.marked r
  off_left (j : Fin k × Bool) (hj : B.owner j = r) : anglePoint φ ∉ range (B.arc j)
  off_right (j : Fin k × Bool) (hj : B.owner j = r) : anglePoint ψ ∉ range (B.arc j)
  inside : ∃ i, i ∉ keep ∧ ∃ o, B.owner (i, o) = r ∧
    range (B.arc (i, o)) ⊆ anglePoint '' Ioo φ ψ
  outside : ∃ i, i ∉ keep ∧ ∃ o, B.owner (i, o) = r ∧
    range (B.arc (i, o)) ⊆ anglePoint '' Ioo ψ (φ + 2 * π)
  two : ∃ i i', i ∉ keep ∧ i' ∉ keep ∧ i ≠ i' ∧ B.owner (i, false) = r ∧ B.owner (i', false) = r

/-- **One more kept pair.** -/
theorem exists_step [T2Space X] (hX : IsTopologicalManifold 3 X) (hP : P ⊆ boundary 3 X)
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w))
    {B : Blocks P W b k} {keep : Finset (Fin k)} (hB : B.Balanced keep) {r : Fin b} {φ ψ : ℝ}
    (hS : B.Separates keep r φ ψ) :
    ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep' : Finset (Fin k')), B'.Balanced keep' ∧
      B.rectangle '' (keep : Set (Fin k)) ⊆ B'.rectangle '' (keep' : Set (Fin k')) ∧
      (k' : ℤ) - b' = k - b ∧ keep'.card = keep.card + 1 := by
  classical
  obtain ⟨F, M, h⟩ := B.exists_isSplit r hS.lt hS.lt_turn hS.off_left hS.off_right
  let keepF : Finset (Fin (k + 1)) := insert (Fin.last k) (keep.map Fin.castSuccEmb)
  have hk : ∀ i : Fin k, i.castSucc ∈ keepF ↔ i ∈ keep := fun i => by
    simp [keepF, (Fin.castSucc_lt_last i).ne]
  have hcard : keepF.card = keep.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map]
    simp [(Fin.castSucc_lt_last _).ne]
  have himage : B.rectangle '' (keep : Set (Fin k)) ⊆ F.rectangle '' (keepF : Set (Fin (k + 1))) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, (hk i).2 hi, by rw [h.refines.rectangle_eq, Fin.succAbove_last]⟩
  have hends := h.chord_ends hS.lt hS.lt_turn hS.marked_left hS.marked_right
  have hm := h.marked_nonempty hB
    ⟨_, h.marked_first (left_mem_Icc.2 hS.lt.le) hS.marked_left⟩
    ⟨_, h.marked_last (left_mem_Icc.2 hS.lt_turn.le) hS.marked_right⟩
  by_cases hcross : ∃ i, i ∉ keep ∧ F.owner (i.castSucc, false) ≠ F.owner (i.castSucc, true)
  · obtain ⟨i, hi, hne⟩ := hcross
    have hr : B.owner (i, false) = r := by
      by_contra hr
      refine hne ?_
      rw [h.eq_castSucc hr (h.index_owner i false),
        h.eq_castSucc hr ((h.index_owner i true).trans (hB.self i hi).symm)]
    have hess : IsEssentialProductDisc P (F.rectangle (Fin.last k)) := by
      refine F.isEssential_rectangle hX hP hinj hends
        (Or.inl ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, fun o => ?_⟩)
      rcases h.eq_side ((h.index_owner i false).trans hr) with h0 | h0 <;>
        rcases h.eq_side ((h.index_owner i true).trans ((hB.self i hi).symm.trans hr)) with
          h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · cases o
        · exact ⟨false, h0.trans h.owner_chord_false.symm⟩
        · exact ⟨true, h1.trans h.owner_chord_true.symm⟩
      · cases o
        · exact ⟨true, h1.trans h.owner_chord_false.symm⟩
        · exact ⟨false, h0.trans h.owner_chord_true.symm⟩
      · exact absurd (h0.trans h1.symm) hne
    have htwo : ∃ p, p ∉ keep ∧ p ≠ i ∧ B.owner (p, false) = r := by
      obtain ⟨p, p', hp, hp', hpp, hpr, hpr'⟩ := hS.two
      by_cases hpi : p = i
      · exact ⟨p', hp', fun h' => hpp (hpi.trans h'.symm), hpr'⟩
      · exact ⟨p, hp, hpi, hpr⟩
    obtain ⟨G, M', hG, -, hGb⟩ := h.exists_merge_balanced hB hk
      (h.admissible hk hB.toAdmissible fun _ => ⟨hends, hess⟩) hm hi hne htwo
    have he : i.castSucc ∉ keepF := fun h' => hi ((hk i).1 h')
    refine ⟨b, k, G, _, hGb, himage.trans (hG.image_rectangle he).ge, rfl, ?_⟩
    rw [card_filter_succAbove he, hcard]
  · simp only [not_exists, not_and, not_not] at hcross
    have hA : ∃ i, i ∉ keep ∧ F.owner (i.castSucc, false) = r.castSucc := by
      obtain ⟨i, hi, o, ho, hsub⟩ := hS.inside
      obtain ⟨θ, hθ, ht⟩ := hsub (mem_range_self 0)
      have := (h.arc_first ho (Ioo_subset_Icc_self hθ) ht.symm).1
      refine ⟨i, hi, ?_⟩
      cases o
      · exact this
      · exact (hcross i hi).trans this
    have hZ : ∃ i, i ∉ keep ∧ F.owner (i.castSucc, false) = Fin.last b := by
      obtain ⟨i, hi, o, ho, hsub⟩ := hS.outside
      obtain ⟨θ, hθ, ht⟩ := hsub (mem_range_self 0)
      have := h.arc_last ho (Ioo_subset_Icc_self hθ) ht.symm
      refine ⟨i, hi, ?_⟩
      cases o
      · exact this
      · exact (hcross i hi).trans this
    have hess : IsEssentialProductDisc P (F.rectangle (Fin.last k)) := by
      refine F.isEssential_rectangle hX hP hinj hends (Or.inr fun o => ?_)
      cases o
      · obtain ⟨i, hi, ho⟩ := hA
        exact ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, ho.trans h.owner_chord_false.symm,
          (hcross i hi).symm.trans (ho.trans h.owner_chord_false.symm)⟩
      · obtain ⟨i, hi, ho⟩ := hZ
        exact ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, ho.trans h.owner_chord_true.symm,
          (hcross i hi).symm.trans (ho.trans h.owner_chord_true.symm)⟩
    refine ⟨b + 1, k + 1, F, keepF,
      ⟨h.admissible hk hB.toAdmissible fun _ => ⟨hends, hess⟩, fun e he => ?_, fun x => ?_, hm⟩,
      himage, by push_cast; ring, hcard⟩
    · induction e using Fin.lastCases with
      | last => exact absurd (Finset.mem_insert_self _ _) he
      | cast i => exact hcross i fun hi => he ((hk i).2 hi)
    · induction x using Fin.lastCases with
      | last =>
        obtain ⟨i, hi, ho⟩ := hZ
        exact ⟨i.castSucc, fun h' => hi ((hk i).1 h'), ho⟩
      | cast r' =>
        by_cases hr : r' = r
        · obtain ⟨i, hi, ho⟩ := hA
          exact ⟨i.castSucc, fun h' => hi ((hk i).1 h'), hr ▸ ho⟩
        · obtain ⟨i, hi, ho⟩ := hB.hasSelf r'
          exact ⟨i.castSucc, fun h' => hi ((hk i).1 h'),
            h.eq_castSucc hr ((h.index_owner i false).trans ho)⟩

end Blocks

end SkeinStructure.Guts

end
