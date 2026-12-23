/-
The images of invariant chords are paths in the classes.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Efficient.Split
import Canon.Lemmas.Surface.FatGraph.Efficient.Turn
import Canon.Lemmas.Surface.FatGraph.Efficient.Weights
import Canon.Lemmas.Surface.FatGraph.Splitting.Classes
import Canon.Lemmas.Surface.FatGraph.Splitting.Expansion

/-!
# Images of chords

A forward chord of an invariant system becomes, on the graph with loops at the punctures, a path
in an expansion along the classes: empty, or once round the loop.  So the turns and the images of
chords are such paths.

* `Surface.FatGraph.Expansion.IsLiftWalk`: edge paths which lift to the expansion.
* `Surface.FatGraph.Cut.collapse_circle`: a whole circle goes to its loop.
* `Surface.FatGraph.Cut.IsGood.isLiftWalk_circleArc`: the arc of a forward chord lifts.
* `Surface.FatGraph.FatMap.IsSplit.isLiftWalk_innerWord`: so does the inside of an image.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

namespace Expansion

variable {Y : FatGraph} (X : Y.Expansion) {u v w : Y.Dart} {l m : List Y.Dart}

/-- The lifts of the darts form an edge path. -/
def IsLiftWalk (u : Y.Dart) (l : List Y.Dart) (v : Y.Dart) : Prop :=
  X.graph.IsWalk (X.lift u) (l.map X.lift) (X.lift v)

variable {X}

theorem revWalk_map_lift (l : List Y.Dart) :
    (Y.revWalk l).map X.lift = X.graph.revWalk (l.map X.lift) := by
  simp [FatGraph.revWalk, List.map_reverse, Function.comp_def, X.lift_τ]

theorem IsLiftWalk.append (h : X.IsLiftWalk u l v) (h' : X.IsLiftWalk v m w) :
    X.IsLiftWalk u (l ++ m) w := by
  unfold IsLiftWalk
  rw [List.map_append]
  exact IsWalk.append h h'

theorem IsLiftWalk.revWalk (h : X.IsLiftWalk u l v) : X.IsLiftWalk v (Y.revWalk l) u := by
  unfold IsLiftWalk
  rw [revWalk_map_lift]
  exact IsWalk.revWalk h

theorem isLiftWalk_singleton (a : Y.Dart) : X.IsLiftWalk a [a] (Y.τ a) := by
  unfold IsLiftWalk
  rw [X.lift_τ]
  exact isWalk_singleton _

end Expansion

namespace Cut

variable (C : G.Cut)

theorem collapse_circleArc_eq_nil {h : G.Dart} {k : ℕ}
    (hcut : ∀ t < k, (G.σ ^ t) h ∉ C.cuts) : C.collapse.wordImage (G.circleArc k h) = [] := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    by_cases hm : h ∈ G.marked
    · rw [circleArc, dif_pos hm]
      show C.collapse.word (.inr (⟨h, hm⟩, true)) ++ _ = []
      rw [collapse_inr_of_notMem C (d := ⟨h, hm⟩) (hcut 0 k.succ_pos), List.nil_append]
      refine ih fun t ht => ?_
      have := hcut (t + 1) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at this
    · rw [circleArc_of_notMem hm]
      rfl

theorem pow_notMem_cuts {c : G.Dart} (hc : c ∈ C.cuts) {i : ℕ} (hi : i + 1 < G.valence c) :
    (G.σ ^ i) (G.σ c) ∉ C.cuts := fun h => by
  have e := C.eq_of_sameVertex _ h c hc
    ((sameVertex_σ c).trans (sameVertex_σ_pow _ i)).symm
  rw [← Equiv.Perm.mul_apply, ← pow_succ] at e
  exact pow_ne_pow (i := 0) (a := c) i.succ_pos (show i + 1 < 0 + G.valence c by omega) e.symm

/-- An arc which stops before the cut vanishes. -/
theorem collapse_circleArc_of_lt {c : G.Dart} (hc : c ∈ C.cuts) {i k : ℕ}
    (h : i + k < G.valence c) :
    C.collapse.wordImage (G.circleArc k ((G.σ ^ i) (G.σ c))) = [] := by
  refine C.collapse_circleArc_eq_nil fun t ht => ?_
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  exact C.pow_notMem_cuts hc (by omega)

/-- An arc up to the cut goes to the loop. -/
theorem collapse_circleArc_of_eq {c : G.Dart} (hc : c ∈ C.cuts) {i k : ℕ}
    (hk : 0 < k) (h : i + k = G.valence c) :
    C.collapse.wordImage (G.circleArc k ((G.σ ^ i) (G.σ c))) = [.inr (⟨c, hc⟩, true)] := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : (G.σ ^ k) ((G.σ ^ i) (G.σ c)) = c := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, show k + i = G.valence c - 1 by omega,
      pow_valence_sub_one]
  rw [circleArc_add, WalkMap.wordImage_append, C.collapse_circleArc_of_lt hc (by omega), e,
    List.nil_append, circleArc, dif_pos (C.mem_marked c hc)]
  show C.collapse.word (.inr (⟨c, C.mem_marked c hc⟩, true)) ++ [] = _
  rw [collapse_inr_of_mem C (d := ⟨c, C.mem_marked c hc⟩) hc, List.append_nil]

/-- **A whole circle goes to its loop.** -/
theorem collapse_circle {c h : G.Dart} (hc : c ∈ C.cuts) (hv : G.SameVertex c h) :
    C.collapse.wordImage (G.circleArc (G.valence c) h) = [.inr (⟨c, hc⟩, true)] := by
  obtain ⟨i, hi, rfl⟩ := ((sameVertex_σ c).symm.trans hv).exists_pow_lt
  rw [valence_σ] at hi
  conv_lhs => rw [show G.valence c = G.valence c - i + i from (Nat.sub_add_cancel hi.le).symm]
  rw [circleArc_add, WalkMap.wordImage_append,
    C.collapse_circleArc_of_eq hc (by omega) (by omega), ← Equiv.Perm.mul_apply (G.σ ^ _),
    ← pow_add, Nat.sub_add_cancel hi.le, ← valence_σ c, σ_pow_valence,
    show C.collapse.wordImage (G.circleArc i (G.σ c)) = [] by
      simpa using C.collapse_circleArc_of_lt hc (i := 0) (k := i) (by omega)]
  rfl

namespace IsGood

variable {C} {E : Set (G.Dart × ℕ)} (hC : C.IsGood E) (hE : G.IsChordSystem E)
  {X : C.graph.Expansion}
  (hX : ∀ a b, X.graph.SameVertex (X.lift a) (X.lift b) ↔ C.Related E a b)

include hC hX hE

/-- **The free arc of a forward chord lifts.** -/
theorem isLiftWalk_circleArc {a : G.Dart} {k : ℕ} (ha : (a, k) ∈ E) (hm : a ∈ G.marked)
    (hk : k ≤ G.valence a) :
    X.IsLiftWalk (.inl a) (C.collapse.wordImage (G.circleArc k a)) (.inl ((G.σ ^ k) a)) := by
  obtain ⟨c, hc, hv⟩ := C.exists_mem a hm
  obtain ⟨i, hi, rfl⟩ := ((sameVertex_σ c).symm.trans hv.symm).exists_pow_lt
  rw [valence_σ] at hi
  rw [valence_σ_pow, valence_σ] at hk
  have hk0 := hE.pos_of_mem ha
  have hle := hC c hc i k hi hk ha
  have hrel := hC.related_of_forward hc hi hk0 hk ha
  rw [← Equiv.Perm.mul_apply (G.σ ^ k), ← pow_add, Nat.add_comm k i]
  rcases eq_or_lt_of_le hle with he | hlt
  · rw [C.collapse_circleArc_of_eq hc hk0 he]
    have hr : C.Related E (.inl ((G.σ ^ i) (G.σ c))) (.inr (⟨c, hc⟩, true)) := by
      refine Relation.ReflTransGen.single (Or.inl (Or.inr ⟨c, hc, i, G.valence c,
        Or.inl ⟨hi, by omega, le_rfl, ?_⟩, (C.pow_σ_start hc hi).symm, (C.pow_σ_valence hc).symm⟩))
      rwa [← he, Nat.add_sub_cancel_left]
    refine ⟨(hX _ _).2 hr, ?_⟩
    show X.graph.SameVertex (X.graph.τ (X.lift _)) (X.lift _)
    rw [← X.lift_τ]
    refine (hX _ _).2 ?_
    show C.Related E (.inr (⟨c, hc⟩, !true)) _
    have hcr : G.IsCrossedCorner E c := ⟨i, k, hi, hk, ha, he⟩
    rw [he, ← valence_σ c, σ_pow_valence]
    exact Relation.ReflTransGen.single (Or.inr (Or.inr ⟨c, hc, 0, G.valence c + 1,
      Or.inr (Or.inr ⟨hcr, rfl, rfl⟩), rfl, (C.pow_σ_valence_succ hc).symm⟩))
  · rw [C.collapse_circleArc_of_lt hc hlt]
    exact (hX _ _).2 hrel

end IsGood

end Cut

namespace FatMap

namespace IsSplit

variable {g : FatMap G G} {E : Set (G.Dart × ℕ)} (hg : g.IsSplit E)

include hg

theorem isChordSystem : G.IsChordSystem E :=
  ⟨hg.isChordEnd, hg.mate_mem, hg.isNoncrossing, hg.exists_mem⟩

variable {C : G.Cut} (hC : C.IsGood E) {X : C.graph.Expansion}
  (hX : ∀ a b, X.graph.SameVertex (X.lift a) (X.lift b) ↔ C.Related E a b)

include hC hX

/-- A turn whose key is among the chords lifts. -/
theorem isLiftWalk_junction {x y : g.Strands} (hxy : x.SameVertex y) (hx : ¬ x.IsMarked)
    (hne : x ≠ y) (hk : (x.over, g.turnKey x y) ∈ E) :
    X.IsLiftWalk (.inl x.over) (C.collapse.wordImage (g.junction x y)) (.inl y.over) := by
  have hE := hg.isChordSystem
  have hk0 : g.turnKey x y ≠ 0 := (hE.pos_of_mem hk).ne'
  have hmate := ((g.turnKey_mate hxy hx hne).2 hk0).2
  by_cases hm : x.over ∈ G.marked
  swap
  · rw [g.junction_of_notMem hxy hm]
    refine (hX _ _).2 ?_
    have h := hC.related_mateDart hE hk
    rwa [← mate_fst, hmate] at h
  have hv := g.sameVertex_over hxy
  by_cases hf : g.IsFree x y
  · rw [junction, if_neg hne, if_pos hf, forwardArc_eq, ← g.pow_arcLen hv]
    rw [g.turnKey_of_isFree hm hf] at hk
    exact hC.isLiftWalk_circleArc hE hX hk hm (g.arcLen_le_valence hv)
  · have hf' : g.IsFree y x := by
      by_contra h
      exact hf ((g.isFree_iff_not_isFree hxy hx hne hm).2 h)
    have hk' := hE.mate_mem _ hk
    rw [hmate, g.turnKey_of_isFree (hv.mem_marked.1 hm) hf'] at hk'
    rw [junction, if_neg hne, if_neg hf, forwardArc_eq, WalkMap.wordImage_revWalk]
    refine Expansion.IsLiftWalk.revWalk ?_
    rw [← g.pow_arcLen hv.symm]
    exact hC.isLiftWalk_circleArc hE hX hk' (hv.mem_marked.1 hm)
      (g.arcLen_le_valence hv.symm)

/-- The inside of the image of a dart lifts. -/
theorem isLiftWalk_innerWord {d : G.Dart} : ∀ k, (hk : k < (g.word d).length) →
    X.IsLiftWalk (.inl (g.base d)) (C.collapse.wordImage (g.innerWord d (k + 1)))
      (.inl (G.τ ((g.word d)[k]))) := by
  have hl : ∀ e : G.Dart, C.collapse.wordImage [(.inl e : G.blowUp.Dart)] = [.inl e] := fun e =>
    rfl
  intro k
  induction k with
  | zero =>
    intro hk
    rw [innerWord_succ g hk, junctionAt_zero, ← g.over_first]
    exact Expansion.isLiftWalk_singleton (X := X) (.inl (g.word d)[0])
  | succ k ih =>
    intro hk
    rw [innerWord_succ g hk, g.junctionAt_of_pos k.succ_pos hk, WalkMap.wordImage_append,
      WalkMap.wordImage_append, hl]
    set s : g.Strands := ⟨d, ⟨k + 1, hk⟩⟩ with hs
    have h0 : (s.2 : ℕ) ≠ 0 := k.succ_ne_zero
    obtain ⟨h₁, h₂, h₃, -, -⟩ := g.nextStrand_spec h0
    have e : g.nextStrand s = g.strandCross s h0 := by
      show g.strandStep G.σ s = _
      unfold strandStep
      exact dif_neg h0
    have hturn := hg.isLiftWalk_junction hC hX h₁ (g.not_isMarked_of_ne_zero h0) h₂
      (hg.turn_mem s h0)
    have eo : Strand.over (g.nextStrand s) = G.τ ((g.word d)[k]) := by
      rw [e]
      simp only [Strand.over, strandCross, s, Fin.getElem_fin, g.word_τ, revWalk,
        List.getElem_map, List.getElem_reverse]
      congr 2
      omega
    rw [eo, e] at hturn
    have hback := hturn.revWalk
    rw [← WalkMap.wordImage_revWalk,
      g.revWalk_junction (e ▸ h₁) (g.not_isMarked_of_ne_zero h0)] at hback
    exact (ih (by omega)).append
      (hback.append (Expansion.isLiftWalk_singleton (X := X) (.inl (g.word d)[k + 1])))

end IsSplit

end FatMap

end FatGraph

end Surface

end
