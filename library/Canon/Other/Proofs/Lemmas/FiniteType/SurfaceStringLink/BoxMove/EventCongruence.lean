import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventExtend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Kernel

/-!
# A move seen from either side of a further strand

Seen from behind a further slot and from in front of it, the braid of a move differs from itself
by conjugates of commutators with loops round single strands. These are trees with one more slot,
so the two insertions give tangles congruent modulo heavier moves.

## Main results

* `Canon.SlabTangle.isCongruent_of_carriedWord`
-/

noncomputable section

open scoped commutatorElement
open Set Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N m : ℕ}

/-- A conjugate of a pure braid with an insertion has one, the obstacles carried along. -/
theorem IsInsertion.exists_insertion_conj {obst obst' : Finset (Fin m)} {g : BraidGroup m}
    {X : Fin m → Set V} (hX : IsInsertion obst g X) (hg : BraidGroup.toPerm g = 1)
    (s : BraidGroup m) (hobst : ∀ p, p ∈ obst' ↔ (BraidGroup.toPerm s)⁻¹ p ∈ obst) :
    ∃ X', IsInsertion obst' (s * g * s⁻¹) X' := by
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective s
  obtain ⟨j, -, -, -, -, hj⟩ := exists_conj a
  exact ⟨_, hj obst obst' g X hobst hg hX⟩

/-- With one more slot there is at most one more obstacle. -/
theorem MoveData.card_obstacles_extend_le (d : MoveData n h N) (k : Fin (N + 3))
    (c : Fin n ⊕ Fin h) : (d.extend k c).obstacles.card ≤ d.obstacles.card + 1 := by
  refine le_trans (Finset.card_le_card (t := insert k (d.obstacles.map k.succAboveEmb))
    fun q hq => ?_)
    ((Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_map]))
  rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨p, ?_, rfl⟩)
    have h1 : ((d.extend k c).colour (k.succAbove p)).isRight = true :=
      (Finset.mem_filter.1 hq).2
    have h2 : (d.extend k c).colour (k.succAbove p) = d.colour p :=
      Fin.insertNth_apply_succAbove (α := fun _ => Fin n ⊕ Fin h) k c d.colour p
    rw [h2] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩

open BraidGroup in
/-- The braid of the data and a loop round one of its strands have their commutator among the
braids changing tangles by heavier moves only, if some obstacles on one more slot allow an
insertion of the braid. -/
theorem commutator_lastLoop_mem_insertionKernel (d : MoveData n h N)
    {obst : Finset (Fin (N + 3))} (hobst : obst ≠ Finset.univ)
    (hcard : obst.card ≤ d.obstacles.card + 1) {X : Fin (N + 3) → Set V}
    (hX : IsInsertion obst (inclusion (N + 2).le_succ (ofWord d.word)) X) (i : Fin (N + 2)) :
    ⁅inclusion (N + 2).le_succ (ofWord d.word), lastLoop (N + 2) i⁆ ∈
      insertionKernel (IsBoxMove (n := n) (h := h) (d.weight + 1)) obst := by
  have hl : toPerm (lastLoop (N + 2) i) = 1 := toPerm_lastLoop _ i
  have key : ∀ (x : BraidWord (N + 2)), BraidWord.IsTreeWord N x →
      (∃ Y, IsInsertion obst (inclusion (N + 2).le_succ (ofWord x)) Y) →
      ⁅inclusion (N + 2).le_succ (ofWord x), lastLoop (N + 2) i⁆ ∈
        insertionKernel (IsBoxMove (n := n) (h := h) (d.weight + 1)) obst := by
    rintro x hx ⟨Y, hY⟩
    have hy : toPerm (inclusion (N + 2).le_succ (ofWord x)) = 1 :=
      toPerm_inclusion _ _ hx.isPure
    obtain ⟨Z, hZ⟩ := (hY.mirror hy).exists_insertion_conj
      (by rw [map_inv, hy, inv_one]) (lastLoop (N + 2) i) (obst' := obst) fun p => by simp [hl]
    have e := BraidWord.ofWord_grow x i
    have hex : ∃ W, IsInsertion obst
        ⁅inclusion (N + 2).le_succ (ofWord x), lastLoop (N + 2) i⁆ W :=
      ⟨_, by
        rw [commutatorElement_def]
        simpa [mul_assoc] using hY.stack hy hZ (by simp [hy, hl])⟩
    rw [← e] at hex ⊢
    have h1 : d.obstacles.card ≤ N + 2 := (Finset.card_le_univ _).trans (by simp)
    exact treeWord_mem_insertionKernel (Or.inl (hx.grow i)) hobst
      (by simp only [MoveData.weight]; omega) hex
  rcases d.isTreeWord with hw | hw
  · exact key _ hw ⟨X, hX⟩
  have hpure : toPerm (inclusion (N + 2).le_succ (ofWord d.word)) = 1 :=
    toPerm_inclusion _ _ (toPerm_treeWord d.isTreeWord)
  have hi : inclusion (N + 2).le_succ (ofWord (BraidWord.invWord d.word)) =
      (inclusion (N + 2).le_succ (ofWord d.word))⁻¹ := by
    rw [BraidWord.braid_invWord, map_inv]
  have h1 := key _ hw ⟨_, hi ▸ hX.mirror hpure⟩
  rw [hi] at h1
  have e : ⁅inclusion (N + 2).le_succ (ofWord d.word), lastLoop (N + 2) i⁆ =
      inclusion (N + 2).le_succ (ofWord d.word) *
        ⁅(inclusion (N + 2).le_succ (ofWord d.word))⁻¹, lastLoop (N + 2) i⁆⁻¹ *
        (inclusion (N + 2).le_succ (ofWord d.word))⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [e]
  exact conj_mem_insertionKernel_of_pure (inv_mem h1) hpure

open BraidGroup in
/-- The braid of a move inserted behind a further slot and in front of it gives tangles congruent
modulo heavier moves. -/
theorem isCongruent_of_carriedWord (d : MoveData n h N) (k : Fin (N + 3)) (c : Fin n ⊕ Fin h)
    {e : V → V} {γ x y : SlabTangle n h} {X Y : Fin (N + 3) → Set V}
    (hX : IsInsertion (d.extend k c).obstacles
      (ofWord (PlaneMotion.carriedWord k true d.word)) X)
    (hY : IsInsertion (d.extend k c).obstacles
      (ofWord (PlaneMotion.carriedWord k false d.word)) Y)
    (hx : IsInserted e (d.extend k c).obstacles X γ x)
    (hy : IsInserted e (d.extend k c).obstacles Y γ y) : IsCongruent (d.weight + 1) x y := by
  set L := toLast (N + 2) k
  set t := inclusion (N + 2).le_succ (ofWord d.word)
  have ht : toPerm t = 1 := toPerm_inclusion _ _ (toPerm_treeWord d.isTreeWord)
  rw [PlaneMotion.braid_carriedWord, cond_true] at hX
  rw [PlaneMotion.braid_carriedWord, cond_false, inv_inv] at hY
  have hB : toPerm (L⁻¹ * t * L) = 1 := by simp [ht]
  -- the obstacles seen with the further strand last
  set obst := (d.extend k c).obstacles.map (toPerm L).toEmbedding with hobstdef
  have hmem : ∀ p, p ∈ obst ↔ (toPerm L)⁻¹ p ∈ (d.extend k c).obstacles := fun p =>
    Finset.mem_map_equiv
  have hne : obst ≠ Finset.univ := fun hu => (d.extend k c).obstacles_ne_univ
    (Finset.eq_univ_iff_forall.2 fun p => by
      simpa using (hmem (toPerm L p)).1 (hu ▸ Finset.mem_univ _))
  obtain ⟨T, hT⟩ := hY.exists_insertion_conj hB L hmem
  rw [show L * (L⁻¹ * t * L) * L⁻¹ = t by group] at hT
  obtain ⟨a, ha, hab⟩ := behindLast_conj_mul_inv_toLast_conj
    (K := insertionKernel (IsBoxMove (n := n) (h := h) (d.weight + 1)) obst) (b := ofWord d.word)
    (fun g hg p hp => conj_mem_insertionKernel_of_pure hg (MonoidHom.mem_ker.1 hp))
    (fun i => commutator_lastLoop_mem_insertionKernel d hne
      (by rw [Finset.card_map]; exact d.card_obstacles_extend_le k c) hT i) (k : ℕ)
  have hc := conj_mem_insertionKernel ha L⁻¹ (obst' := (d.extend k c).obstacles) fun p => by
    rw [map_inv, inv_inv, hmem]
    simp
  rw [inv_inv] at hc
  rw [hab] at hX
  exact .symm _ _ (eqvGen_of_mem_insertionKernel hc hB hY hX hy hx)

end Canon.SlabTangle
