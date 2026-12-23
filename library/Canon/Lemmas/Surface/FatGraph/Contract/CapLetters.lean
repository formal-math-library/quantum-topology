/-
The images of a fat map with the letters of invariant monogons deleted.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.LetterDeletion
import Canon.Lemmas.Surface.FatGraph.Contract.LoopPeriod
import Canon.Lemmas.Surface.FatGraph.Contract.Monogon

/-!
# Letters of monogons

A fat map of a graph to itself carries the monogons of an invariant set to one another: each
goes once round exactly one of them, and different ones round different ones.  The letters of
the monogons can be deleted without moving a vertex.

## Main definitions

* `Surface.FatGraph.FatMap.IsLoopInvariant`: invariant monogons round which the map winds.
* `Surface.FatGraph.FatMap.capLetters`: the images with their letters deleted.

## Main results

* `Surface.FatGraph.FatMap.IsLoopInvariant.exists_isLoopOver`,
  `Surface.FatGraph.FatMap.IsLoopInvariant.exists_over_target`: the permutation of the monogons.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart}

namespace FatMap

/-- An invariant set of monogons: their images stay on them and go round them, and every other
image leaves them. -/
structure IsLoopInvariant (g : FatMap G G) (L : Set G.Dart) : Prop where
  /-- The images of the monogons stay on them. -/
  mem_loop : ∀ b ∈ L, ∀ e ∈ g.word b, G.OnLoop L e
  /-- The other images leave them. -/
  exists_off : ∀ d, ¬ G.OnLoop L d → ∃ e ∈ g.word d, ¬ G.OnLoop L e
  /-- The images of the monogons wind round them. -/
  level_ne : ∀ b ∈ L, ∀ c ∈ L, (∀ e ∈ g.word b, e = c ∨ e = G.τ c) →
    g.runLevel c b (g.word b).length ≠ 0

/-- The images with the letters of the monogons deleted. -/
def capLetters (hL : G.IsMonogonSet L) (g : FatMap G G) (x : (G.capLoops hL).Dart) :
    List (G.capLoops hL).Dart :=
  (g.word x.1).filterMap fun a => if h : G.OnLoop L a then none else some ⟨a, h⟩

theorem isLetterDeletion_capLetters (hL : G.IsMonogonSet L) (g : FatMap G G) :
    g.IsLetterDeletion (H := G.capLoops hL) (K' := G.capLoops hL) (fun x => x.1) (fun x => x.1)
      (g.capLetters hL) where
  val_injective := Subtype.val_injective
  val_τ _ := rfl
  ι_injective := Subtype.val_injective
  ι_τ _ := rfl
  map_word x := by
    simp only [capLetters]
    induction g.word x.1 with
    | nil => rfl
    | cons a l ih =>
      have hr : a ∈ Set.range (fun x : (G.capLoops hL).Dart => x.1) ↔ ¬ G.OnLoop L a :=
        ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩
      by_cases h : G.OnLoop L a
      · rw [List.filterMap_cons_none (by rw [dif_pos h]),
          List.filter_cons_of_neg (by simpa [hr] using h)]
        exact ih
      · rw [List.filterMap_cons_some (dif_neg h), List.filter_cons_of_pos (by simpa [hr] using h),
          List.map_cons, ih]

/-- A new strand as a strand of the given map. -/
abbrev capKeep (hL : G.IsMonogonSet L) (g : FatMap G G) (s : Strand (g.capLetters hL)) :
    g.Strands :=
  (g.isLetterDeletion_capLetters hL).keep s

namespace IsLoopInvariant

variable {g : FatMap G G} (hL : G.IsMonogonSet L)
include hL

theorem not_onLoop_capKeep (s : Strand (g.capLetters hL)) :
    ¬ G.OnLoop L (g.capKeep hL s).over := by
  rw [(g.isLetterDeletion_capLetters hL).over_keep]
  exact s.over.2

theorem sameVertex_τ_of_onLoop {a : G.Dart} (h : G.OnLoop L a) : G.SameVertex a (G.τ a) := by
  rcases h with h | h
  · exact hL.sameVertex_τ h
  · exact (by simpa [G.τ_τ] using hL.sameVertex_τ h : G.SameVertex (G.τ a) a).symm

/-- A run over monogons stays at one vertex. -/
theorem sameVertex_run {d : G.Dart} {i j : ℕ} (hij : i ≤ j) (hj : j < (g.word d).length)
    (h : ∀ k (hk : k < j), i ≤ k → G.OnLoop L ((g.word d)[k]'(hk.trans hj))) :
    G.SameVertex ((g.word d)[i]'(by omega)) (g.word d)[j] := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · obtain ⟨r, hr⟩ := g.toWalkMap.exists_isRev (g.strandAt d j (by omega))
      have hsv : (g.strandAt d (j + 1) hj).SameVertex r := by
        refine Or.inr ⟨Nat.succ_ne_zero j, Or.inr ⟨hr.1, ?_⟩⟩
        have := hr.2
        simp only [strandAt] at this ⊢
        omega
      have hv := g.sameVertex_over hsv
      rw [g.toWalkMap.over_of_isRev hr] at hv
      exact ((ih (by omega) (by omega) fun k hk hik => h k (by omega) hik).trans
        (sameVertex_τ_of_onLoop hL (h j (Nat.lt_succ_self j) (by omega)))).trans hv.symm

/-- Between strands which follow each other after the deletion all letters are deleted. -/
theorem onLoop_between {u t : Strand (g.capLetters hL)} (h : u.1 = t.1)
    (h' : (u.2 : ℕ) + 1 = t.2) {k : ℕ} (hlow : ((g.capKeep hL u).2 : ℕ) < k)
    (hk : k < ((g.capKeep hL t).2 : ℕ)) :
    G.OnLoop L ((g.word t.1.1)[k]'(hk.trans (g.capKeep hL t).2.2)) := by
  by_contra hne
  refine (g.isLetterDeletion_capLetters hL).notMem_range_of_lt hk (fun v hv hv' => ?_)
    ⟨⟨_, hne⟩, rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 (h' ▸ hv') with hv' | hv'
  · exact ((g.isLetterDeletion_capLetters hL).keep_lt_of_lt (s := v) (t := u)
      (hv.trans h.symm) hv').trans hlow
  · rw [FatMap.strand_ext (t := u) (hv.trans h.symm) hv']
    exact hlow

/-- Deleting letters does not move the tail. -/
theorem sameVertex_base_capKeep (t : Strand (g.capLetters hL)) (ht : (t.2 : ℕ) = 0) :
    G.SameVertex (g.base t.1.1) (g.capKeep hL t).over := by
  have h := sameVertex_run (g := g) hL (d := t.1.1) (Nat.zero_le ((g.capKeep hL t).2 : ℕ))
    (g.capKeep hL t).2.2 fun k hk _ => by
      have := (g.isLetterDeletion_capLetters hL).notMem_range_of_first ht hk
      by_contra hk'
      exact this ⟨⟨_, hk'⟩, rfl⟩
  exact g.over_first t.1.1 ▸ h

theorem capLetters_revWalk (l : List G.Dart) :
    ((G.revWalk l).filterMap fun a => if h : G.OnLoop L a then none else
        some (⟨a, h⟩ : (G.capLoops hL).Dart)) =
      (G.capLoops hL).revWalk
        (l.filterMap fun a => if h : G.OnLoop L a then none else some ⟨a, h⟩) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : G.OnLoop L a
    · simp [h, ih, onLoop_τ_iff.2 h]
    · have h' : ¬ G.OnLoop L (G.τ a) := fun k => h (onLoop_τ_iff.1 k)
      simp [h, ih, h']
      exact (revWalk_cons (G := G.capLoops hL) ⟨a, h⟩ _).symm

/-- An edge path without the letters of monogons joins the same vertices. -/
theorem isWalk_capLetters {u v : G.Dart} {l : List G.Dart} (h : G.IsWalk u l v)
    {a b : (G.capLoops hL).Dart} (ha : G.SameVertex a.1 u) (hb : G.SameVertex b.1 v) :
    (G.capLoops hL).IsWalk a
      (l.filterMap fun x => if hx : G.OnLoop L x then none else some ⟨x, hx⟩) b := by
  induction l generalizing u a with
  | nil => exact (IsMonogonSet.sameVertex_iff hL).2 (ha.trans (SameVertex.trans h hb.symm))
  | cons x l ih =>
    by_cases hx : G.OnLoop L x
    · simp only [List.filterMap_cons, dif_pos hx]
      exact ih h.2 ((ha.trans h.1).trans (sameVertex_τ_of_onLoop hL hx))
    · simp only [List.filterMap_cons, dif_neg hx]
      exact ⟨(IsMonogonSet.sameVertex_iff hL).2 (ha.trans h.1), ih h.2 (SameVertex.refl _ _)⟩

theorem eq_or_eq_τ_of_sameVertex {b a : G.Dart} (hb : b ∈ L) (hv : G.SameVertex b a)
    (ha : G.OnLoop L a) : a = b ∨ a = G.τ b := by
  rcases ha with ha | ha
  · exact Or.inl (hL.eq_of_sameVertex b hb a ha hv).symm
  · refine Or.inr ?_
    rw [hL.eq_of_sameVertex b hb _ ha (hv.trans (sameVertex_τ_of_onLoop hL (Or.inr ha))), G.τ_τ]

variable (hg : g.IsLoopInvariant L)
include hg

theorem capLetters_ne_nil (x : (G.capLoops hL).Dart) : g.capLetters hL x ≠ [] := by
  obtain ⟨e, he, hne⟩ := hg.exists_off x.1 x.2
  intro h
  have : (⟨e, hne⟩ : (G.capLoops hL).Dart) ∈ g.capLetters hL x :=
    List.mem_filterMap.2 ⟨e, he, dif_neg hne⟩
  simp [h] at this

/-- A monogon goes along one monogon. -/
theorem exists_isLoopOver {b : G.Dart} (hb : b ∈ L) : ∃ c ∈ L, g.IsLoopOver c b := by
  have hlen := List.length_pos_of_ne_nil (g.word_ne_nil b)
  obtain ⟨c, hc, hcv⟩ := hL.atLoop_of_onLoop (hg.mem_loop b hb _ (List.getElem_mem hlen))
  have hmem : ∀ e ∈ g.word b, e = c ∨ e = G.τ c := fun e he => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    exact eq_or_eq_τ_of_sameVertex hL hc (hcv.trans (sameVertex_run hL (Nat.zero_le n) hn
      fun k hk _ => hg.mem_loop b hb _ (List.getElem_mem _))) (hg.mem_loop b hb _ he)
  refine ⟨c, hc, hL.next_eq c hc, hL.next_eq b hb, hL.σ_ne b hb, hmem, hg.level_ne b hb c hc hmem,
    fun a ha h₁ h₂ => ?_⟩
  obtain ⟨e, he, hne⟩ := hg.exists_off a fun h =>
    (eq_or_eq_τ_of_sameVertex hL hb ha h).elim h₁ h₂
  exact ⟨e, he, fun k => hne (Or.inl (k ▸ hc)), fun k => hne (k ▸ onLoop_τ_iff.2 (Or.inl hc))⟩

omit hg in
/-- Different monogons go along different monogons. -/
theorem eq_of_isLoopOver {b b' c : G.Dart} (hb : b ∈ L) (hb' : b' ∈ L) (H : g.IsLoopOver c b)
    (H' : g.IsLoopOver c b') : b = b' := by
  by_contra hne
  have hv : ¬ G.SameVertex b b' := fun h => hne (hL.eq_of_sameVertex b hb b' hb' h)
  obtain ⟨m, hm, hleg⟩ := H.exists_anchor
  obtain ⟨m', hm', hleg'⟩ := H'.exists_anchor
  set N := 2 * Fintype.card g.Strands + 2 + 1 with hN
  have hlt : 2 * Fintype.card g.Strands + 2 < N := Nat.lt_succ_self _
  have hD := H'.level_eq (N := N) hm' hleg' hlt
  have hper := H'.isLinked_period (N := N) hleg' 0
  rw [hD] at hper
  set r := g.runLevel c m'.1 m'.2 with hr
  have hmm : m' ≠ m := fun e => hv (by
    have h₁ : G.σ b' = G.σ b := by rw [← hm', e, hm]
    exact (sameVertex_σ b).trans (h₁ ▸ (sameVertex_σ b').symm))
  have hP : chord (g.first m'.1, (0 : ZMod N)) (g.first b', 0) +
      chord (g.first (G.τ b'), 0 + ((-1 : ℤ) : ZMod N)) (g.first m'.1, 0 + ((-1 : ℤ) : ZMod N)) ∈
        AddSubgroup.closure (g.piecesOff N c b) := by
    have hsv := IsLoopOver.first_sameVertex (g := g) (b := b') (m := m') hm'
    have key : ∀ a, G.SameVertex b' a → ¬ (g.first a).SameVertex (g.first b) := fun a ha h => by
      rcases h with ⟨-, -, k⟩ | ⟨k, -⟩
      · exact hv (ha.trans k).symm
      · exact k rfl
    refine add_mem (AddSubgroup.subset_closure ⟨_, _, _, hsv b' (SameVertex.refl G b'),
      (hleg'.isLinked (N := N) H.next_target 0).1, key _ (hm' ▸ sameVertex_σ b'), rfl⟩)
      (AddSubgroup.subset_closure ⟨_, _, _,
        g.strandSameVertex_symm (hsv _ (hL.sameVertex_τ hb')), ?_, key _ (hL.sameVertex_τ hb'),
        rfl⟩)
    rw [g.over_first]
    exact H'.sameVertex_base_of (hL.sameVertex_τ hb')
  obtain ⟨j, ⟨h₁, h₂⟩, h₃, h₄⟩ := H.exists_window (N := N) hm hleg hlt (s := m') (t := m')
    (k := r) (k' := r - 1) hleg'.1 hleg'.1 hmm hmm ⟨by omega, by omega⟩ hP (by
      push_cast at hper ⊢
      simpa [sub_eq_neg_add] using hper)
  simp only [height, sub_mul, add_mul, one_mul] at h₁ h₂ h₃ h₄
  omega

/-- Every monogon is gone along by one. -/
theorem exists_over_target {c : G.Dart} (hc : c ∈ L) : ∃ b ∈ L, g.IsLoopOver c b := by
  choose t ht hover using fun b : L => exists_isLoopOver hL hg b.2
  let T : L → L := fun b => ⟨t b, ht b⟩
  have hinj : Function.Injective T := fun b b' h => Subtype.ext (eq_of_isLoopOver hL b.2 b'.2
    (hover b) (by rw [show t b = t b' from congrArg Subtype.val h]; exact hover b'))
  obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨c, hc⟩
  exact ⟨b.1, b.2, (show t b = c from congrArg Subtype.val hb) ▸ hover b⟩

end IsLoopInvariant

end FatMap

end FatGraph

end Surface

end
