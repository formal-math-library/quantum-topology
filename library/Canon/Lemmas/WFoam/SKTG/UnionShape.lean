import Canon.Lemmas.WFoam.SKTG.OpenedSkeleton
import Canon.Lemmas.WFoam.ArrowCoproductJuxt
import Canon.Lemmas.WFoam.WirePass

/-!
# Disjoint unions with the closed components cut open

Cut open, the disjoint union of two diagrams with one end each is the disjoint union of the two
diagrams cut open with the ends numbered anew: the two first ends first, then the pairs of the
second diagram, then those of the first. Directing the chords commutes with the disjoint union.

## Main results

* `WFoamB.Diagram.strandPerm_openLoops_juxt`: the disjoint union cut open.
* `WFoamB.SKTG.toFoam_juxt`: the foam of a disjoint union.
* `WFoamB.ArrowSpace.mk_orientSum_juxt`: the chords directed.
-/

namespace WFoamB

open Diagram SKTG
open IsFoamOf (toFoam foamType)

namespace Diagram

variable {σ : Type}

/-- The new number of the end `i` in a disjoint union of a diagram with one end and `L` pairs
and a diagram with one end and `M` pairs. -/
def unionPerm (L M i : ℕ) : ℕ :=
  if i = 0 then 0 else if i ≤ 2 * L then i + (2 * M + 1) else i - 2 * L

/-- The old number of the end `p` of the disjoint union. -/
def unionPermInv (L M p : ℕ) : ℕ :=
  if p = 0 then 0 else if p ≤ 2 * M + 1 then p + 2 * L else p - (2 * M + 1)

theorem unionPerm_spec {L M i : ℕ} (hi : i < 2 + 2 * L + 2 * M) :
    unionPerm L M i < 2 + 2 * L + 2 * M ∧ unionPermInv L M i < 2 + 2 * L + 2 * M ∧
      unionPermInv L M (unionPerm L M i) = i ∧ unionPerm L M (unionPermInv L M i) = i := by
  unfold unionPerm unionPermInv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | contradiction

/-- **The disjoint union cut open**, up to the order of the edges. -/
theorem strandPerm_openLoops_juxt {a b : Diagram σ} (ha : a.HasSkeleton) (hb : b.HasSkeleton)
    (hae : a.ends = 1) (hbe : b.ends = 1) :
    StrandPerm ((juxt (openLoops a) (openLoops b)).mapEnds
        (End.map (unionPerm a.loops.length b.loops.length) id id)) (openLoops (juxt a b)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [openLoops, juxt, Diagram.mapEnds, setStrands, ends_mk, loops_mk, strands_mk,
      vertices_mk, caps_mk, chords_mk, List.length_append, List.length_map, hae, hbe]
    omega
  · simp only [openLoops, juxt, Diagram.mapEnds, setStrands, ends_mk, loops_mk, strands_mk,
      vertices_mk, caps_mk, chords_mk, List.map_append, List.map_map, List.reverse_append,
      List.zipIdx_append, ← List.map_reverse, List.zipIdx_map, hae, hbe, List.length_reverse,
      List.length_map, List.append_assoc]
    refine List.Perm.trans (List.Perm.append ?_ (List.Perm.append ?_ (List.Perm.append ?_ ?_)))
      (List.Perm.append_left _
        ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans List.perm_append_comm))
    · refine List.Perm.of_eq (((List.map_congr_left fun s hs => ?_).trans
        (List.map_id' _)).symm)
      have key : ∀ e, e = s.1 ∨ e = s.2.2 →
          End.map (unionPerm a.loops.length b.loops.length) id id e = e := by
        rintro (i | ⟨v, l⟩ | c) he
        · have := ha.lt_ends_of_mem hs (l := i) (he.imp Eq.symm Eq.symm)
          obtain rfl : i = 0 := by omega
          rfl
        · rfl
        · rfl
      rw [key _ (Or.inl rfl), key _ (Or.inr rfl)]
    · refine List.Perm.of_eq (List.map_congr_left fun s hs => ?_)
      have key : ∀ e, e = s.1 ∨ e = s.2.2 → End.map (unionPerm a.loops.length b.loops.length) id id
          (End.map (· + (1 + 2 * a.loops.length)) (· + a.vertices.length) (· + a.caps) e) =
          End.map (· + 1) (· + a.vertices.length) (· + a.caps) e := by
        rintro (i | ⟨v, l⟩ | c) he
        · have := hb.lt_ends_of_mem hs (l := i) (he.imp Eq.symm Eq.symm)
          obtain rfl : i = 0 := by omega
          exact congrArg End.tangle (by unfold unionPerm; (try dsimp only); split_ifs <;> omega)
        · rfl
        · rfl
      simp only [Function.comp_apply]
      rw [key _ (Or.inl rfl), key _ (Or.inr rfl)]
    · refine List.Perm.of_eq (List.map_congr_left fun x hx => ?_)
      obtain ⟨w, j⟩ := x
      obtain ⟨-, hj, -⟩ := List.mem_zipIdx hx
      rw [List.length_reverse, Nat.zero_add] at hj
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      exact congrArg₂ (fun p q : End => ((p, _, q) : Strand))
        (congrArg End.tangle (by unfold unionPerm; (try dsimp only); split_ifs <;> omega))
        (congrArg End.tangle (by unfold unionPerm; (try dsimp only); split_ifs <;> omega))
    · refine List.Perm.of_eq ?_
      rw [Nat.zero_add, List.zipIdx_eq_map_add, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨w, j⟩ := x
      obtain ⟨-, hj, -⟩ := List.mem_zipIdx hx
      rw [List.length_reverse, Nat.zero_add] at hj
      simp only [Function.comp_apply]
      exact congrArg₂ (fun p q : End => ((p, w, q) : Strand))
        (congrArg End.tangle (by unfold unionPerm; split_ifs <;> omega))
        (congrArg End.tangle (by unfold unionPerm; split_ifs <;> omega))

/-- The edges of a disjoint union of diagrams on two skeleta lie on the disjoint union. -/
theorem SameEdges.juxt {τ : Type} {a b : Diagram σ} {a' b' : Diagram τ} (ha : SameEdges a a')
    (hb : SameEdges b b') : SameEdges (Diagram.juxt a b) (Diagram.juxt a' b') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨k1, k2, k3, k4, k5⟩ := hb
  refine ⟨by simp [Diagram.juxt, h1, k1], by simp [Diagram.juxt, h2, k2],
    by simp [Diagram.juxt, h3, k3], ?_, by simp [Diagram.juxt, h5, k5]⟩
  simp only [Diagram.juxt, strands_mk, List.map_append, List.map_map, h1, h2, h3]
  refine List.Perm.append h4 ?_
  have := k4.map fun p : End × End =>
    (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) p.1,
      End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) p.2)
  simpa [List.map_map, Function.comp_def] using this

/-- Directing the chords of both parts of a disjoint union. -/
theorem juxt_flipMark {A b : Diagram Unit} (hA : A.Valid) {T₁ T₂ : Finset ℕ}
    (h₁ : T₁ ⊆ Finset.range A.chords.length) :
    (juxt A b).mapMarks (flipMark (T₁ ∪ T₂.image (· + A.chords.length))) =
      juxt (A.mapMarks (flipMark T₁)) (b.mapMarks (flipMark T₂)) := by
  set n := A.chords.length
  have hfA : ∀ z ∈ A.marks, flipMark (T₁ ∪ T₂.image (· + n)) z = flipMark T₁ z := fun z hz => by
    have hc : ∀ c, Mark.chord z = some c → (c ∈ T₁ ∪ T₂.image (· + n) ↔ c ∈ T₁) := fun c hc => by
      have := hA.chord_lt hz hc
      simp only [Finset.mem_union, Finset.mem_image]
      exact or_iff_left fun ⟨i, _, hi⟩ => by omega
    rcases ArrowFlow.mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · exact if_congr (hc c rfl) rfl rfl
    · exact if_congr (hc c rfl) rfl rfl
    · rfl
  have hfb : ∀ z : Mark, flipMark (T₁ ∪ T₂.image (· + n)) (z.map (· + n)) =
      (flipMark T₂ z).map (· + n) := by
    intro z
    have hm : ∀ c, c + n ∈ T₁ ∪ T₂.image (· + n) ↔ c ∈ T₂ := fun c => by
      simp only [Finset.mem_union, (add_left_injective n).mem_finset_image]
      exact or_iff_right fun h => by
        have := Finset.mem_range.1 (h₁ h)
        omega
    rcases ArrowFlow.mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · show (if _ then _ else _) = (if _ then _ else _ : Mark).map _
      rw [apply_ite (Mark.map _)]
      exact if_congr (hm c) rfl rfl
    · show (if _ then _ else _) = (if _ then _ else _ : Mark).map _
      rw [apply_ite (Mark.map _)]
      exact if_congr (hm c) rfl rfl
    · rfl
  simp only [Diagram.juxt, Diagram.mapMarks, setStrands, setLoops, strands_mk, loops_mk, ends_mk,
    vertices_mk, caps_mk, chords_mk, List.map_append, List.map_map]
  refine congrArg₂ (fun s l => Diagram.mk _ _ _ s l _) (congrArg₂ (· ++ ·)
    (List.map_congr_left fun s hs => ?_) (List.map_congr_left fun s _ => ?_))
    (congrArg₂ (· ++ ·) (List.map_congr_left fun w hw => ?_) (List.map_congr_left fun w _ => ?_))
  · refine congrArg (fun x => (_, x, _)) (List.map_congr_left fun z hz => hfA z ?_)
    exact List.mem_flatten.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem hs), hz⟩
  · simp only [Function.comp_apply, List.map_map]
    exact congrArg (fun x => (_, x, _)) (List.map_congr_left fun z _ => hfb z)
  · exact List.map_congr_left fun z hz => hfA z
      (List.mem_flatten.2 ⟨_, List.mem_append_right _ hw, hz⟩)
  · simp only [Function.comp_apply, List.map_map]
    exact List.map_congr_left fun z _ => hfb z

end Diagram

namespace SKTG

variable {σ : Type}

/-- The foam types of a disjoint union are those of the parts. -/
theorem foamType_juxt {a b : Diagram σ} (ha : a.HasSkeleton) (v : ℕ) :
    foamType (juxt a b) v = if v < a.vertices.length then foamType a v
      else foamType b (v - a.vertices.length) := by
  have key : ∀ l, ((juxt a b).strandFrom (End.leg v l)).isSome =
      if v < a.vertices.length then (a.strandFrom (End.leg v l)).isSome
        else (b.strandFrom (End.leg (v - a.vertices.length) l)).isSome := fun l => by
    rw [Bool.eq_iff_iff, strandFrom_isSome_iff,
      show (juxt a b).starts = a.starts ++
          b.starts.map (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps)) by
        simp [Diagram.starts, juxt, Function.comp_def],
      List.mem_append, List.mem_map]
    split_ifs with hv
    · rw [strandFrom_isSome_iff]
      refine or_iff_left ?_
      rintro ⟨(i | ⟨u, j⟩ | c), -, he⟩
      · cases he
      · obtain ⟨rfl, -⟩ := leg_inj.1 he
        exact absurd hv (Nat.not_lt.2 (Nat.le_add_left _ _))
      · cases he
    · rw [strandFrom_isSome_iff, or_iff_right ?_]
      · constructor
        · rintro ⟨(i | ⟨u, j⟩ | c), hu, he⟩
          · cases he
          · obtain ⟨rfl, rfl⟩ := leg_inj.1 he
            rwa [Nat.add_sub_cancel]
          · cases he
        · exact fun h => ⟨_, h, leg_inj.2 ⟨Nat.sub_add_cancel (Nat.le_of_not_lt hv), rfl⟩⟩
      · intro h
        obtain ⟨s, hs, hse⟩ := List.mem_map.1 h
        have hm : End.leg v l ∈ a.skeletonEnds :=
          ha.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, by simp [hse]⟩)
        exact hv (lt_of_mem_skeletonEnds.2.1 hm)
  unfold IsFoamOf.foamType
  rw [key, key]
  split_ifs with hv
  · simp [juxt, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
  · simp [juxt, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hv)]

/-- **The foam of a disjoint union** is the disjoint union of the foams. -/
theorem toFoam_juxt {a b : Diagram σ} (ha : a.HasSkeleton) :
    toFoam (juxt a b) = juxt (toFoam a) (toFoam b) := by
  have hE : ∀ e ∈ a.strandEnds, flipEnd (foamType (juxt a b)) e = flipEnd (foamType a) e := by
    rintro (i | ⟨v, l⟩ | c) he
    · rfl
    · change End.leg v _ = End.leg v _
      rw [foamType_juxt ha, if_pos (lt_of_mem_skeletonEnds.2.1 (ha.mem_iff.1 he))]
    · rfl
  have hB : ∀ e, flipEnd (foamType (juxt a b))
      (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) e) =
      End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) (flipEnd (foamType b) e) := by
    rintro (i | ⟨v, l⟩ | c)
    · rfl
    · change End.leg _ _ = End.leg _ _
      rw [foamType_juxt ha, if_neg (Nat.not_lt.2 (Nat.le_add_left _ _)), Nat.add_sub_cancel]
    · rfl
  simp only [toFoam_eq_relabel, relabel, juxt, Diagram.mapEnds, setStrands, setVertices,
    strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_append,
    List.map_map, List.length_append, List.length_map, List.length_range]
  refine congrArg₂ (fun vs ss => Diagram.mk _ vs _ ss _ _) ?_ (congrArg₂ (· ++ ·)
    (List.map_congr_left fun s hs => ?_) (List.map_congr_left fun s _ => ?_))
  · rw [List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun v hv => ?_)
      (List.map_congr_left fun v _ => ?_)
    · exact (foamType_juxt ha v).trans (if_pos (List.mem_range.1 hv))
    · exact (foamType_juxt ha _).trans ((if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans
        (congrArg _ (Nat.add_sub_cancel_left _ _)))
  · refine congrArg₂ (fun p q : End => ((p, _, q) : Strand)) (hE _ ?_) (hE _ ?_) <;>
      exact List.mem_flatMap.2 ⟨s, hs, by simp⟩
  · simp only [Function.comp_apply]
    exact congrArg₂ (fun p q : End => ((p, _, q) : Strand)) (hB _) (hB _)

end SKTG

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- **The chords of a disjoint union directed.** -/
theorem mk_orientSum_juxt {A b : Diagram Unit} (hA : A.Valid) (hb : b.Valid) :
    juxt K true (mk K true (Orientation.orientSum K A)) (mk K true (Orientation.orientSum K b)) =
      mk K true (Orientation.orientSum K (Diagram.juxt A b)) := by
  classical
  simp only [Orientation.mk_orientSum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm, ← Finset.sum_product']
  set n := A.chords.length
  have hlen : (Diagram.juxt A b).chords.length = n + b.chords.length := List.length_append
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2.image (· + n))
    (fun S => (S.filter (· < n), (S.filter (n ≤ ·)).image (· - n))) (fun p hp => ?_)
    (fun S hS => ?_)
    (fun p hp => ?_) (fun S hS => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2 ⊢
    intro c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · have := Finset.mem_range.1 (h1 hc)
      exact Finset.mem_range.2 (by omega)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have := Finset.mem_range.1 (h2 hd)
      exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_powerset] at hS
    refine Finset.mem_product.2 ⟨Finset.mem_powerset.2 fun c hc => ?_,
      Finset.mem_powerset.2 fun c hc => ?_⟩
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hc).2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      have := Finset.mem_range.1 (hS (Finset.mem_filter.1 hd).1)
      have := (Finset.mem_filter.1 hd).2
      exact Finset.mem_range.2 (by omega)
  · obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1
    refine Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun c => ?_)
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      exact ⟨fun ⟨h, hc⟩ => h.resolve_right fun ⟨d, _, hd⟩ => by omega,
        fun h => ⟨Or.inl h, Finset.mem_range.1 (h1 h)⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨d, ⟨h | ⟨e, he, rfl⟩, hd⟩, rfl⟩
        · have := Finset.mem_range.1 (h1 h)
          omega
        · rwa [Nat.add_sub_cancel]
      · exact fun h => ⟨c + n, ⟨Or.inr ⟨c, h, rfl⟩, Nat.le_add_left _ _⟩, Nat.add_sub_cancel _ _⟩
  · refine Finset.ext fun c => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨h, -⟩ | ⟨d, ⟨e, ⟨he, hn⟩, rfl⟩, rfl⟩)
      · exact h
      · rwa [Nat.sub_add_cancel hn]
    · intro h
      by_cases hc : c < n
      · exact Or.inl ⟨h, hc⟩
      · exact Or.inr ⟨c - n, ⟨c, ⟨h, by omega⟩, rfl⟩, by omega⟩
  · obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
    rw [juxt_flipMark hA (Finset.mem_powerset.1 h1),
      juxt_of K true (Orientation.valid_flip hA _) (Orientation.valid_flip hb _)]

end ArrowSpace

end WFoamB
