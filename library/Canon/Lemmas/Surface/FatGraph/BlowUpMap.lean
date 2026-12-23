/-
The map of blown up graphs induced by a fat map.
-/
import Canon.Lemmas.Surface.FatGraph.Junction

/-!
# The blown up map

* `Surface.FatGraph.FatMap.innerWord`: the image of a dart without the junctions at its two ends,
  built one strand at a time.
* `Surface.FatGraph.FatMap.exists_blowUpMap`: the blown up words form a map of graphs.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

/-! ### Chosen darts of the vertices -/

theorem rep_of_mem {d : G.Dart} (h : d ∈ G.marked) : rep G d = d :=
  if_pos h

theorem sameVertex_rep (d : G.Dart) : G.SameVertex (rep G d) d := by
  unfold rep
  split_ifs
  · exact SameVertex.refl G d
  · exact Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) d))

theorem rep_eq_rep {d e : G.Dart} (h : G.SameVertex d e) (hd : d ∉ G.marked) :
    rep G d = rep G e := by
  rw [rep, rep, if_neg hd, if_neg fun he => hd (h.mem_marked.2 he)]
  exact congrArg Quotient.out (Quotient.sound h)

theorem rep_mem_marked {d : G.Dart} : rep G d ∈ G.marked ↔ d ∈ G.marked :=
  (sameVertex_rep d).mem_marked

variable (g : FatMap G H)

theorem sameVertex_first {d e : G.Dart} (h : G.SameVertex d e) :
    (g.first d).SameVertex (g.first e) :=
  .inl ⟨rfl, rfl, h⟩

theorem sameVertex_first_rep (d : G.Dart) : (g.first (rep G d)).SameVertex (g.first d) :=
  g.sameVertex_first (sameVertex_rep d)

theorem isMarked_first_iff {d : G.Dart} : (g.first d).IsMarked ↔ d ∈ G.marked :=
  ⟨And.right, g.isMarked_first⟩

/-- The junction from the chosen dart of a vertex. -/
theorem revWalk_junction_rep (d : G.Dart) :
    H.blowUp.revWalk (g.junction (g.first (rep G d)) (g.first d)) =
      g.junction (g.first d) (g.first (rep G d)) := by
  by_cases h : d ∈ G.marked
  · simp [rep_of_mem h, junction_self]
  · exact g.revWalk_junction (g.sameVertex_first_rep d)
      fun hm => h (rep_mem_marked.1 hm.2)

/-! ### The image of a dart strand by strand -/

/-- The junction before the strand at place `k` of a dart; empty at both ends. -/
def junctionAt (d : G.Dart) (k : ℕ) : List H.blowUp.Dart :=
  if h : 0 < k ∧ k < (g.word d).length then
    g.junction ⟨G.τ d, ⟨(g.word d).length - k, by
      rw [g.length_word_reverse]
      omega⟩⟩ ⟨d, ⟨k, h.2⟩⟩
  else []

/-- The image of the first strands of a dart with the junctions between them. -/
def innerWord (d : G.Dart) : ℕ → List H.blowUp.Dart
  | 0 => []
  | k + 1 => innerWord d k ++
      if h : k < (g.word d).length then
        g.junctionAt d k ++ ([Sum.inl ((g.word d)[k])] : List H.blowUp.Dart)
      else []

theorem innerWord_succ {d : G.Dart} {k : ℕ} (h : k < (g.word d).length) :
    g.innerWord d (k + 1) =
      g.innerWord d k ++ (g.junctionAt d k ++
          ([Sum.inl ((g.word d)[k])] : List H.blowUp.Dart)) := by
  rw [innerWord, dif_pos h]

theorem junctionAt_of_pos {d : G.Dart} {k : ℕ} (h0 : 0 < k) (h : k < (g.word d).length) :
    g.junctionAt d k = g.junction (g.strandCross ⟨d, ⟨k, h⟩⟩ h0.ne') ⟨d, ⟨k, h⟩⟩ :=
  dif_pos ⟨h0, h⟩

@[simp] theorem junctionAt_zero (d : G.Dart) : g.junctionAt d 0 = [] :=
  dif_neg (by simp)

theorem edgeWord_eq (d : G.Dart) :
    g.edgeWord d = g.junction (g.first (rep G d)) (g.first d) ++
      g.innerWord d (g.word d).length ++
      g.junction (g.first (G.τ d)) (g.first (rep G (G.τ d))) := by
  unfold edgeWord
  congr 2
  have key : ∀ k, (hk : k ≤ (g.word d).length) →
      ((List.finRange k).flatMap fun i : Fin k =>
        g.junctionAt d i ++ ([Sum.inl ((g.word d)[(i : ℕ)]'(lt_of_lt_of_le i.2 hk))] :
          List H.blowUp.Dart)) = g.innerWord d k := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      rw [innerWord_succ g (by omega), ← ih (by omega), List.finRange_succ_last,
        List.flatMap_append, List.flatMap_map]
      simp
  rw [← key _ le_rfl]
  congr 1
  funext i
  congr 1
  unfold junctionAt
  by_cases h : 0 < (i : ℕ)
  · rw [dif_pos h, dif_pos ⟨h, i.2⟩]
  · rw [dif_neg h, dif_neg fun h' => h h'.1]

/-- The strand at an interior place is not marked. -/
theorem not_isMarked_of_ne_zero {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) : ¬ s.IsMarked :=
  fun hm => h hm.1

theorem sameVertex_strandCross {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) :
    (g.strandCross s h).SameVertex s := by
  have := s.2.2
  have hl := g.length_word_reverse s.1
  refine .inr ⟨by simp only [strandCross]; omega, .inr ⟨(G.τ_τ _).symm, ?_⟩⟩
  simp only [strandCross]
  omega

theorem revWalk_junctionAt {d : G.Dart} {k : ℕ} (hk : k ≤ (g.word d).length) :
    H.blowUp.revWalk (g.junctionAt d k) = g.junctionAt (G.τ d) ((g.word d).length - k) := by
  have hl := g.length_word_reverse d
  by_cases h : 0 < k ∧ k < (g.word d).length
  · rw [g.junctionAt_of_pos h.1 h.2, g.junctionAt_of_pos (by omega) (by omega),
      g.revWalk_junction (g.sameVertex_strandCross (s := ⟨d, ⟨k, h.2⟩⟩) (by simp; omega))
        (g.not_isMarked_of_ne_zero (by simp only [strandCross]; omega))]
    refine congrArg₂ g.junction (strand_ext ?_ ?_) (strand_ext rfl rfl) <;>
      simp only [strandCross]
    · exact (G.τ_τ d).symm
    · omega
  · unfold junctionAt
    rw [dif_neg h, dif_neg fun h' => h (by omega), revWalk_nil]

theorem revWalk_innerWord {d : G.Dart} :
    ∀ k, 0 < k → k ≤ (g.word d).length →
      g.innerWord (G.τ d) (g.word d).length = g.innerWord (G.τ d) ((g.word d).length - k) ++
        g.junctionAt (G.τ d) ((g.word d).length - k) ++ H.blowUp.revWalk (g.innerWord d k) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    have hl := g.length_word_reverse d
    have hidx : (g.word d).length - (k + 1) < (g.word (G.τ d)).length := by omega
    have e : (g.word (G.τ d))[(g.word d).length - (k + 1)] = H.τ ((g.word d)[k]) := by
      rw [List.getElem_of_eq (g.word_τ d) hidx]
      simp only [revWalk, List.getElem_map, List.getElem_reverse]
      congr 2
      omega
    have hs : g.innerWord (G.τ d) ((g.word d).length - k) =
        g.innerWord (G.τ d) ((g.word d).length - (k + 1)) ++
          (g.junctionAt (G.τ d) ((g.word d).length - (k + 1)) ++
            ([Sum.inl (H.τ ((g.word d)[k]))] : List H.blowUp.Dart)) := by
      rw [show (g.word d).length - k = (g.word d).length - (k + 1) + 1 by omega,
        innerWord_succ g hidx, e]
    rw [innerWord_succ g (by omega)]
    rcases k.eq_zero_or_pos with rfl | hk0
    · rw [Nat.sub_zero] at hs
      rw [hs]
      simp [innerWord]
      rfl
    · rw [ih hk0 (by omega), hs, revWalk_append, revWalk_append,
        g.revWalk_junctionAt (by omega)]
      simp only [List.append_assoc]
      rfl

theorem revWalk_innerWord_length (d : G.Dart) :
    H.blowUp.revWalk (g.innerWord d (g.word d).length) =
      g.innerWord (G.τ d) (g.word (G.τ d)).length := by
  rw [g.length_word_reverse,
    g.revWalk_innerWord _ (List.length_pos_of_ne_nil (g.word_ne_nil d)) le_rfl, Nat.sub_self,
    junctionAt_zero]
  rfl

theorem revWalk_edgeWord (d : G.Dart) :
    H.blowUp.revWalk (g.edgeWord d) = g.edgeWord (G.τ d) := by
  have h := congrArg H.blowUp.revWalk (g.revWalk_junction_rep (G.τ d))
  rw [revWalk_revWalk] at h
  rw [edgeWord_eq, edgeWord_eq, revWalk_append, revWalk_append, g.revWalk_junction_rep d,
    g.revWalk_innerWord_length, ← h, G.τ_τ, List.append_assoc]

theorem isWalk_innerWord {d : G.Dart} : ∀ k, (hk : k < (g.word d).length) →
    H.blowUp.IsWalk (.inl (g.first d).over) (g.innerWord d (k + 1))
      (.inl (H.τ ((g.word d)[k]))) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [innerWord_succ g hk, junctionAt_zero]
    exact isWalk_singleton (G := H.blowUp) (.inl (g.word d)[0])
  | succ k ih =>
    intro hk
    rw [innerWord_succ g hk, g.junctionAt_of_pos k.succ_pos hk]
    have hl := g.length_word_reverse d
    have e : Strand.over (g.strandCross ⟨d, ⟨k + 1, hk⟩⟩ k.succ_ne_zero) =
        H.τ ((g.word d)[k]) := by
      simp only [Strand.over, strandCross, Fin.getElem_fin, g.word_τ, revWalk, List.getElem_map,
        List.getElem_reverse]
      congr 2
      omega
    refine (ih (by omega)).append (IsWalk.append ?_
      (isWalk_singleton (G := H.blowUp) (.inl (g.word d)[k + 1])))
    rw [← e]
    exact g.isWalk_junction (g.sameVertex_over (g.sameVertex_strandCross (s := ⟨d, ⟨k + 1, hk⟩⟩) _))

theorem isWalk_edgeWord (d : G.Dart) :
    H.blowUp.IsWalk (.inl (g.base (rep G d))) (g.edgeWord d)
      (.inl (g.base (rep G (G.τ d)))) := by
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil d)
  rw [edgeWord_eq, ← g.over_first, ← g.over_first]
  refine ((g.isWalk_junction (g.sameVertex_over (g.sameVertex_first_rep d))).append ?_).append
    (g.isWalk_junction (g.sameVertex_over (g.sameVertex_first (sameVertex_rep (G.τ d)).symm)))
  have h := g.isWalk_innerWord ((g.word d).length - 1) (by omega) (d := d)
  rw [Nat.sub_add_cancel hlen] at h
  have e : Strand.over (g.first (G.τ d)) =
      H.τ ((g.word d)[(g.word d).length - 1]) := by
    simp [Strand.over, first, g.word_τ, revWalk]
  rw [e]
  exact h

/-! ### The map of blown up graphs -/

theorem blowUpBase_σ (x : G.blowUp.Dart) :
    H.blowUp.SameVertex (g.blowUpBase x) (g.blowUpBase (G.blowUp.σ x)) := by
  rcases x with d | ⟨d, _ | _⟩
  · by_cases hd : d ∈ G.marked
    · rw [G.blowUp_σ_inl hd]
      simp only [blowUpBase, rep_of_mem hd]
      rfl
    · have e : G.blowUp.σ (.inl d) = .inl (G.σ d) := dif_neg hd
      rw [e]
      simp only [blowUpBase, rep_eq_rep (sameVertex_σ d) hd]
      rfl
  · show H.blowUp.SameVertex (.inl (g.base (G.σ d.1))) (.inl (g.base (rep G (G.σ d.1))))
    rw [rep_of_mem ((G.σ_mem_marked _).2 d.2)]
    exact SameVertex.refl _ _
  · show H.blowUp.SameVertex (.inl (g.base d.1)) (.inl (g.base (G.σ (G.σ⁻¹ d.1))))
    rw [show G.σ (G.σ⁻¹ d.1) = d.1 from G.σ.apply_symm_apply d.1]
    exact SameVertex.refl _ _

/-- The blown up words form a map of the blown up graphs. -/
theorem exists_blowUpMap :
    ∃ gb : WalkMap G.blowUp H.blowUp, gb.word = g.blowUpWord ∧ gb.base = g.blowUpBase := by
  refine ⟨⟨g.blowUpBase, g.blowUpWord, g.blowUpBase_σ, ?_, ?_⟩, rfl, rfl⟩
  · rintro (d | ⟨d, _ | _⟩)
    · exact (g.revWalk_edgeWord d).symm
    · exact (revWalk_revWalk _).symm
    · rfl
  · have hv : ∀ d : {d // d ∈ G.marked},
        H.SameVertex (g.first d.1).over (g.first (G.σ d.1)).over := fun d =>
      g.sameVertex_over (g.sameVertex_first (sameVertex_σ d.1))
    rintro (d | ⟨d, _ | _⟩)
    · exact g.isWalk_edgeWord d
    · have h := (g.isWalk_forwardArc (hv d)).revWalk
      rw [g.over_first, g.over_first] at h
      exact h
    · have h := g.isWalk_forwardArc (hv d)
      rw [g.over_first, g.over_first] at h
      exact h

end FatMap

end FatGraph

end Surface

end
