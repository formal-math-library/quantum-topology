import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CapSlide

/-!
# Clusters paired off by cups drop out

A series placed on clusters of strands and standing at the bottom of a glued series may forget
the strands of a cluster that are paired off by cups; at the top, those paired off by caps.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing

variable {R : Type*} [CommRing R] {N c k n m m' i j : ℕ} {p : Fin c → List (Fin m × Bool)}

namespace FramedChordSpace

/-- The clusters that a strand belongs to, as a list of at most one. -/
def clusterList (f : Fin N → Fin (k + 1)) (s : Fin N) : List (Fin k) :=
  (List.finRange k).filter fun a => Fin.castSuccEmb a = f s

/-- A series placed on clusters is a substitution. -/
theorem pullStrands_extendStrands_castSucc (f : Fin N → Fin (k + 1))
    (x : FramedChordSpace R (Skeleton.strands k) n) :
    pullStrands f (extendStrands Fin.castSuccEmb x) = substStrands (clusterList f) x := by
  rw [extendStrands_eq_filter, pullStrands_eq_subst, substStrands_comp]
  exact congrArg (fun σ => substStrands σ x) (funext fun s => by simp [clusterList])

/-- Forgetting a strand kills a diagram with an end on it and keeps any other. -/
theorem substStrands_forget_ofDiagram (s₀ : Fin (m' + 1))
    (w : ChordWord (Skeleton.strands (m' + 1)) (Fin n)) :
    substStrands (fun j => if j = s₀ then [] else [j]) (ofDiagram R (.mk w)) =
      if w.word (.inr s₀) = [] then ofDiagram R (.mk w) else 0 := by
  have e := fun L : List (Fin (m' + 1) × Fin n) =>
    substEnds_eq (P := {t // t ≠ s₀}) (fun j => if j = s₀ then [] else [j]) Subtype.val
      (fun j => if h : j = s₀ then [] else [⟨j, h⟩])
      (fun j => by by_cases h : j = s₀ <;> simp [h])
      (fun j => by by_cases h : j = s₀ <;> simp [h])
      (fun a b q ha hb => by
        by_cases h : a = s₀ <;> by_cases h' : b = s₀ <;> simp [h, h'] at ha hb
        exact congrArg Subtype.val (ha.symm.trans hb))
      (fun q => ⟨q.1, by simp [q.2]⟩) L
  rw [substStrands_ofDiagram, ChordWord.substLifts, e,
    liftEnds_injective Subtype.val_injective]
  by_cases hw : w.word (.inr s₀) = []
  · rw [if_pos hw, if_pos fun q hq => ⟨⟨q.1, fun h => by
      obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      obtain rfl : t = s₀ := h
      exact absurd ha (by simp [hw])⟩, rfl⟩]
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    rw [← ChordWord.classOf_word_fin]
    refine congrArg _ (funext fun d => ?_)
    rcases d with d | d
    · exact d.elim0
    simp only [Sum.elim_inr]
    by_cases hd : d = s₀
    · subst hd
      simp [hw]
    · rw [dif_neg hd, List.flatMap_singleton, ChordWord.ends,
        filter_flatMap_tag (List.nodup_finRange _) (List.mem_finRange d), List.map_map]
      exact List.map_id' _
  · rw [if_neg hw, if_neg fun h => ?_]
    · simp
    obtain ⟨a, l, ha⟩ := List.exists_cons_of_ne_nil hw
    obtain ⟨t, ht⟩ := h (s₀, a) (List.mem_flatMap.2 ⟨s₀, List.mem_finRange _,
      List.mem_map.2 ⟨a, by simp [ha], rfl⟩⟩)
    exact t.2 ht

/-- A linear map that kills the pulled-back diagrams with an end on one strand does not see that
strand. -/
theorem map_pullStrands_forget {M : Type*} [AddCommGroup M] [Module R M] (f : Fin N → Fin (m' + 1))
    (Λ : FramedChordSpace R (Skeleton.strands N) j →ₗ[R] M) (s₀ : Fin (m' + 1))
    (hΛ : ∀ w : ChordWord (Skeleton.strands (m' + 1)) (Fin j), w.word (.inr s₀) ≠ [] →
      Λ (pullStrands f (ofDiagram R (.mk w))) = 0)
    (z : FramedChordSpace R (Skeleton.strands (m' + 1)) j) :
    Λ (pullStrands f z) =
      Λ (pullStrands f (substStrands (fun t => if t = s₀ then [] else [t]) z)) := by
  induction z using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [substStrands_forget_ofDiagram]
    by_cases hw : w.word (.inr s₀) = []
    · rw [if_pos hw]
    · rw [if_neg hw, hΛ w hw]
      simp
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- A linear map that kills the diagrams with an end on a set of strands of one cluster sees the
clusters without them. -/
theorem map_clusters_congr {M : Type*} [AddCommGroup M] [Module R M]
    (Λ : FramedChordSpace R (Skeleton.strands N) j →ₗ[R] M) (f f' : Fin N → Fin (k + 1))
    (P : Finset (Fin N)) (a : Fin k) (hP : ∀ s ∈ P, f s = a.castSucc ∧ f' s = Fin.last k)
    (hP' : ∀ s ∉ P, f' s = f s)
    (hΛ : ∀ (g : Fin N → Fin (k + 2)) (s₀ : Fin (k + 2)), (∀ s, g s = s₀ ↔ s ∈ P) →
      ∀ w : ChordWord (Skeleton.strands (k + 2)) (Fin j), w.word (.inr s₀) ≠ [] →
        Λ (pullStrands g (ofDiagram R (.mk w))) = 0)
    (y : FramedChordSpace R (Skeleton.strands k) j) :
    Λ (substStrands (clusterList f) y) = Λ (substStrands (clusterList f') y) := by
  let g : Fin N → Fin (k + 2) := fun s =>
    if s ∈ P then (Fin.last k).castSucc else
      if f s = Fin.last k then Fin.last (k + 1) else (f s).castSucc
  let h : Fin (k + 1) → Fin k := Fin.snoc id a
  have hg : ∀ s, g s = (Fin.last k).castSucc ↔ s ∈ P := fun s => by
    by_cases hs : s ∈ P
    · simp [g, hs]
    · simp only [g, if_neg hs, hs, iff_false]
      split_ifs with hl
      · simp [Fin.ext_iff]
      · exact fun e => hl (Fin.castSucc_injective _ e)
  let z := extendStrands Fin.castSuccEmb (pullStrands h y)
  have key := map_pullStrands_forget g Λ (Fin.last k).castSucc (hΛ g _ hg) z
  simp only [z, pullStrands_eq_subst, extendStrands_eq_filter, substStrands_comp] at key
  have fil : ∀ {l : ℕ} (b : Fin l), ((List.finRange l).filter fun t => decide (t = b)) = [b] :=
    fun b => filter_finRange_eq_singleton fun t => Iff.rfl
  refine Eq.trans (congrArg (fun σ => Λ (substStrands σ y)) (funext fun s => ?_))
    (key.trans (congrArg (fun σ => Λ (substStrands σ y)) (funext fun s => ?_)))
  all_goals
    by_cases hs : s ∈ P
    · obtain ⟨h1, h2⟩ := hP s hs
      simp only [g, clusterList, if_pos hs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        h1, h2]
      simp [fil, h, Fin.castSucc_ne_last]
    · rcases Fin.eq_castSucc_or_eq_last (f s) with ⟨b, hb⟩ | hb
      · simp [g, clusterList, hs, hP' s hs, hb, h, fil, Fin.castSucc_ne_last]
      · simp [g, clusterList, hs, hP' s hs, hb, h, (Fin.castSucc_ne_last _).symm]

/-- At the bottom, a set of strands of one cluster that is paired off by cups may be left bare. -/
theorem glue_stack_clusters_congr (hp : IsGluing p)
    (x : FramedChordSpace R (Skeleton.strands m) i) (f f' : Fin m → Fin (k + 1))
    (P : Finset (Fin m)) (a : Fin k) (hP : ∀ s ∈ P, f s = a.castSucc ∧ f' s = Fin.last k)
    (hP' : ∀ s ∉ P, f' s = f s) (τ : Fin m → Fin m)
    (hτ : ∀ s ∈ P, τ s ∈ P ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (IsCup p s (τ s) ∨ IsCup p (τ s) s))
    (y : FramedChordSpace R (Skeleton.strands k) j) :
    glue hp (stack x (substStrands (clusterList f) y)) =
      glue hp (stack x (substStrands (clusterList f') y)) :=
  map_clusters_congr ((glue hp).comp (stack x)) f f' P a hP hP' (fun g s₀ hg w hw =>
    glue_stack_pullStrands_eq_zero hp x g w s₀ hw τ fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hτ s ((hg s).1 hs)
      exact ⟨(hg _).2 h1, h2, h3, h4⟩) y

/-- At the top, a set of strands of one cluster that is paired off by caps may be left bare. -/
theorem glue_clusters_stack_congr (hp : IsGluing p) (f f' : Fin m → Fin (k + 1))
    (P : Finset (Fin m)) (a : Fin k) (hP : ∀ s ∈ P, f s = a.castSucc ∧ f' s = Fin.last k)
    (hP' : ∀ s ∉ P, f' s = f s) (τ : Fin m → Fin m)
    (hτ : ∀ s ∈ P, τ s ∈ P ∧ τ (τ s) = s ∧ τ s ≠ s ∧ (IsCap p s (τ s) ∨ IsCap p (τ s) s))
    (y : FramedChordSpace R (Skeleton.strands k) j)
    (x : FramedChordSpace R (Skeleton.strands m) i) :
    glue hp (stack (substStrands (clusterList f) y) x) =
      glue hp (stack (substStrands (clusterList f') y) x) :=
  map_clusters_congr ((glue hp).comp (stack.flip x)) f f' P a hP hP' (fun g s₀ hg w hw =>
    glue_pullStrands_stack_eq_zero hp g w s₀ hw x τ fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hτ s ((hg s).1 hs)
      exact ⟨(hg _).2 h1, h2, h3, h4⟩) y

end FramedChordSpace

end Canon.FiniteType
