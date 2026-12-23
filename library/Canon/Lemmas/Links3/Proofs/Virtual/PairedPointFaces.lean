/-
Faces of paired points and erasures of their crossings.
-/
import Canon.GaussDiagram.RibbonGraph
import Canon.Lemmas.Links3.Proofs.Virtual.PairedPointMoves
import Canon.Published3.RibbonGraph.FacePermutation

/-!
# The faces of paired points

Paired points `Canon.PairedPoints` on circles have an end for each point and each side of it, and a
permutation that leads from an end to the next one on the boundary of the same face.  Here it is
compared with the face permutation of the ribbon graph of the Gauss diagram that the points present.
The points on no crossing divide the edges of this graph, so the face permutation of the graph is
the first return to the ends at the crossings.

## Main results

* `Published3.Links.PairedPointFaces.isFirstReturn_face`: the face permutations.
* `Published3.Links.PairedPointFaces.presents_keep_iff`: keeping some of the crossings is deleting
  the arrows of the others.
-/

open Function Canon Published3.Links.GaussDiagrams Published3.Links.PairedPointMoves
open GaussDiagramB (endFlip endFlip_apply)

namespace Published3.Links.PairedPointFaces

/-- Going back along a permutation is a first return too. -/
private theorem isFirstReturn_symm {P X : Type} {τ : Equiv.Perm P} {f : X → P} {g : Equiv.Perm X}
    (h : IsFirstReturn τ f g) : IsFirstReturn τ.symm f g.symm := by
  refine ⟨h.injective, fun x => ?_⟩
  obtain ⟨k, hk, hk', hj⟩ := h.exists_iterate (g.symm x)
  rw [g.apply_symm_apply] at hk'
  have hinv (j : ℕ) (p : P) : τ.symm^[j] (τ^[j] p) = p :=
    (LeftInverse.iterate τ.symm_apply_apply j) p
  have key (j : ℕ) (hjk : j ≤ k) : τ.symm^[j] (f x) = τ^[k - j] (f (g.symm x)) := by
    rw [← hk', ← Nat.add_sub_cancel' hjk, iterate_add_apply, hinv, Nat.add_sub_cancel' hjk]
  refine ⟨k, hk, by rw [key k le_rfl, Nat.sub_self, iterate_zero, id], fun j h0 h1 => ?_⟩
  rw [key j h1.le]
  exact hj _ (by omega) (by omega)

/-- The step along the edge at an end. -/
private def along {P : Type} (τ : Equiv.Perm P) (s : Bool) : Equiv.Perm P :=
  if s then τ else τ.symm

private theorem face_apply {P : Type} (D : PairedPoints P) (τ : Equiv.Perm P) (q : P) (s : Bool) :
    D.face τ (q, s) = D.turn (along τ s q, !s) := by
  cases s <;> rfl

/-- The face runs straight along an edge past the points on no crossing. -/
private theorem face_iterate {P : Type} (D : PairedPoints P) (τ : Equiv.Perm P) (q : P) (s : Bool)
    {k : ℕ} (h : ∀ j, 0 < j → j < k → D.mate ((along τ s)^[j] q) = (along τ s)^[j] q) (j : ℕ)
    (hj : j < k) : (D.face τ)^[j] (q, s) = ((along τ s)^[j] q, s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih (by omega), face_apply, ← iterate_succ_apply' (along τ s),
      PairedPoints.turn, if_pos (h _ j.succ_pos hj), Bool.not_not]

/-- **The face permutations.**  Let the points `D` on the circles of `τ` realise a Gauss diagram.
The inverse of the face permutation of its ribbon graph is the permutation of the points, at the
visits of the crossings. -/
theorem isFirstReturn_face {n : ℕ} (G : GaussDiagramB n) {P : Type} {τ : Equiv.Perm P}
    {D : PairedPoints P} {f : Fin G.arrows × Bool → P} (hD : D.Realises τ G.toSuccessor f) :
    IsFirstReturn (D.face τ) (Prod.map (f ∘ endFlip G.arrows) id)
      (RibbonGraph.facePerm G.ribbonGraph)⁻¹ := by
  refine ⟨(hD.follows.injective.comp (endFlip G.arrows).injective).prodMap injective_id, ?_⟩
  rintro ⟨x, s⟩
  have hf : IsFirstReturn (along τ s) f (along G.toSuccessor.next s) := by
    cases s
    exacts [isFirstReturn_symm hD.follows, hD.follows]
  obtain ⟨k, hk, hk', hj⟩ := hf.exists_iterate (endFlip _ x)
  have hit := face_iterate D τ (f (endFlip _ x)) s (k := k) fun j h0 h1 =>
    hD.mate_of_not_mem (hj j h0 h1)
  refine ⟨k, hk, ?_, fun j h0 h1 ⟨y, hy⟩ => ?_⟩
  · have hnext : along G.toSuccessor.next s (endFlip _ x) = endFlip _ (along G.next s x) := by
      cases s
      · exact (Equiv.symm_apply_eq _).2 ((G.toSuccessor_next _).trans
          (congrArg _ (G.next.apply_symm_apply x))).symm
      · exact G.toSuccessor_next x
    have harc : G.arcPerm (x, s) = (along G.next s x, !s) := by cases s <;> rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine (iterate_succ_apply' _ _ _).trans ((congrArg _ (hit j j.lt_succ_self)).trans ?_)
    rw [face_apply, ← iterate_succ_apply' (along τ s), hk', hnext]
    change _ = Prod.map (f ∘ endFlip G.arrows) id (G.sideTurn (G.arcPerm (x, s)))
    rw [harc]
    generalize along G.next s x = y
    obtain ⟨a, b⟩ := y
    rw [PairedPoints.turn, if_neg (hD.mate_apply_ne _), endFlip_apply, hD.mate_apply,
      PairedPoints.flips, hD.positive_apply, hD.over_apply]
    have key : ∀ s b u : Bool, xor (!s) (u != !b) = if u = b then !!s else !s := by decide
    exact Prod.ext rfl (key s b (decide (G.sign a = 1)))
  · refine hj j h0 h1 ⟨endFlip _ y.1, ?_⟩
    exact congrArg Prod.fst (hy.trans (hit j h1))

/-- **Keeping crossings.**  Let `f` place the ends of the arrows of `A` on the points of `D`.  When
only the crossings of the visits in `p` are kept, the points present the diagrams that are left when
the other arrows are deleted from `A`. -/
theorem presents_keep_iff {A B : LinkGaussDiagram} {P : Type} [Finite P] {τ : Equiv.Perm P}
    {D : PairedPoints P} {f : Fin A.m × Bool → P} (hD : D.Realises τ (linkGaussEquiv A) f)
    (p : P → Prop) [DecidablePred p] (hp : ∀ q, p (D.mate q) ↔ p q) :
    Presents (D.keep p hp) τ B ↔ A.IsDeletion {a | ¬ p (f (a, true))} B := by
  classical
  rw [← Erasure.exists_erasesVisits_iff hD]
  have hm (a : Fin A.m) (b : Bool) : D.mate (f (a, b)) = f (a, !b) := hD.mate_apply a b
  have hpf (a : Fin A.m) (b : Bool) : p (f (a, b)) ↔ p (f (a, true)) := by
    cases b
    · rw [← hp, hm]
      rfl
    · rfl
  have hT (q : P) : q ∈ ((({a | ¬ p (f (a, true))} : Finset (Fin A.m)) ×ˢ Finset.univ).image f) ↔
      q ∈ Set.range f ∧ ¬ p q := by
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true]
    constructor
    · rintro ⟨⟨a, b⟩, h, rfl⟩
      exact ⟨⟨_, rfl⟩, (hpf a b).not.2 h⟩
    · rintro ⟨⟨⟨a, b⟩, rfl⟩, h⟩
      exact ⟨_, (hpf a b).not.1 h, rfl⟩
  have hE : D.ErasesVisits (D.keep p hp)
      ((({a | ¬ p (f (a, true))} : Finset (Fin A.m)) ×ˢ Finset.univ).image f) := by
    have hr (q : P) (hq : q ∈ Set.range f) : D.mate q ∈ Set.range f := by
      obtain ⟨⟨a, b⟩, rfl⟩ := hq
      exact ⟨_, (hm a b).symm⟩
    refine ⟨fun q => ?_, fun q => ?_, rfl, rfl⟩
    · rw [hT, hT, hp]
      exact and_congr_left' ⟨fun h => D.mate_mate q ▸ hr _ h, hr q⟩
    · change (if p q then D.mate q else q) = _
      by_cases h : p q
      · rw [if_pos h, if_neg fun hq => ((hT q).1 hq).2 h]
      · rw [if_neg h]
        split_ifs with hq
        · rfl
        · exact (hD.mate_of_not_mem fun hf => hq ((hT q).2 ⟨hf, h⟩)).symm
  refine ⟨fun ⟨g, hg⟩ => ⟨_, g, hE, hg⟩, fun ⟨D', g, hD', hg⟩ => ⟨g, ?_⟩⟩
  rwa [show D.keep p hp = D' from PairedPoints.ext (funext fun q => (hE.mate_eq q).trans
    (hD'.mate_eq q).symm) hD'.over_eq.symm hD'.positive_eq.symm]

end Published3.Links.PairedPointFaces
