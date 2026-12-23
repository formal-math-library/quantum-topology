import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SubBox
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# Braids whose insertions do not change a class of tangles

For a relation on tangles the pure braids with insertions, all of which give tangles equivalent
under the relation and isotopy, form a subgroup. It is kept by conjugation with any braid, the
obstacles carried along, and braids that differ by a member give equivalent tangles. For box
moves it holds the heavy trees, and every box move is undone by one.

## Main definitions

* `Canon.SlabTangle.insertionKernel`

## Main results

* `Canon.SlabTangle.exists_conj_inserted`
* `Canon.SlabTangle.conj_mem_insertionKernel`
* `Canon.SlabTangle.eqvGen_of_mem_insertionKernel`
* `Canon.SlabTangle.treeWord_mem_insertionKernel`
* `Canon.SlabTangle.IsBoxMove.symm`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.BraidWord (invWord)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- Isotopic tangles are equivalent under every relation with isotopy. -/
private theorem IsIsotopic.eqvGen {R : SlabTangle n h → SlabTangle n h → Prop}
    {γ γ' : SlabTangle n h} (hi : γ.IsIsotopic γ') :
    Relation.EqvGen (fun a b => R a b ∨ Joined a b) γ γ' :=
  Relation.EqvGen.mono (fun _ _ hj => Or.inr hj) _ _ hi

/-- The pure braids with an insertion for the obstacles `obst` whose insertions all give tangles
equivalent to the old ones under `R` and isotopy. -/
def insertionKernel (R : SlabTangle n h → SlabTangle n h → Prop) (obst : Finset (Fin N)) :
    Subgroup (BraidGroup N) where
  carrier := {g | BraidGroup.toPerm g = 1 ∧ (∃ X, IsInsertion obst g X) ∧
    ∀ X e γ γ', IsInsertion obst g X → IsInserted e obst X γ γ' →
      Relation.EqvGen (fun a b => R a b ∨ Joined a b) γ γ'}
  one_mem' := ⟨map_one _, ⟨slot, isInsertion_slot obst⟩, fun _ _ _ _ hX hI =>
    IsIsotopic.eqvGen (.symm _ _ (hI.isIsotopic_of_one hX))⟩
  mul_mem' := fun {g g'} ⟨hg, ⟨X, hX⟩, hgX⟩ ⟨hg', ⟨X', hX'⟩, hgX'⟩ => by
    have hgg : BraidGroup.toPerm (g * g') = 1 := by rw [map_mul, hg, hg', one_mul]
    have hstack := hX.stack hg hX' hg'
    refine ⟨hgg, ⟨_, hstack⟩, fun Z e γ γ' hZ hI => ?_⟩
    have hL : IsInsertion obst g' (stack slot X') := by
      simpa using (isInsertion_slot obst).stack (map_one _) hX' hg'
    obtain ⟨δ, hδ⟩ := hI.crosses.exists_inserted hL hg'
    obtain ⟨ε, hε, hεZ⟩ := hδ.exists_upperHalf hX' hg' hX hg
    exact .trans _ _ _ (hgX' _ _ _ _ hL hδ) (.trans _ _ _ (hgX _ _ _ _ hX hε)
      (IsIsotopic.eqvGen (hεZ.isIsotopic_of_insertions hI hstack hZ hgg)))
  inv_mem' := fun {g} ⟨hg, ⟨X, hX⟩, hgX⟩ => by
    have hg' : BraidGroup.toPerm g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
    refine ⟨hg', ⟨_, hX.mirror hg⟩, fun Y e γ γ' hY hI => ?_⟩
    obtain ⟨e', δ, hδ, hiso⟩ := hI.exists_back hY hg' (Y := X) (by rwa [inv_inv])
    exact .trans _ _ _ (IsIsotopic.eqvGen (.symm _ _ hiso))
      (.symm _ _ (hgX _ _ _ _ hX hδ))

variable {R : SlabTangle n h → SlabTangle n h → Prop} {obst : Finset (Fin N)} {g : BraidGroup N}

/-- One insertion decides membership. -/
theorem mem_insertionKernel_of_forall {X : Fin N → Set V} (hg : BraidGroup.toPerm g = 1)
    (hX : IsInsertion obst g X) (hR : ∀ e γ γ', IsInserted e obst X γ γ' →
      Relation.EqvGen (fun a b => R a b ∨ Joined a b) γ γ') :
    g ∈ insertionKernel R obst := by
  refine ⟨hg, ⟨X, hX⟩, fun Z e γ γ' hZ hI => ?_⟩
  obtain ⟨δ, hδ⟩ := hI.crosses.exists_inserted hX hg
  exact .trans _ _ _ (hR _ _ _ hδ)
    (IsIsotopic.eqvGen (hδ.isIsotopic_of_insertions hI hX hZ hg))

/-- A union over the members of a set, carried along a bijection. -/
private theorem biUnion_comp_equiv {α : Type*} {s s' : Fin N → Prop} (π : Equiv.Perm (Fin N))
    (hs : ∀ p, s' p ↔ s (π p)) (f : Fin N → Set α) :
    (⋃ (p) (_ : s' p), f (π p)) = ⋃ (q) (_ : s q), f q := by
  rw [← π.surjective.iUnion_comp fun q => ⋃ (_ : s q), f q]
  exact iUnion_congr fun p => iUnion_congr_Prop (hs p) fun _ => rfl

/-- In a tangle that crosses a box, an insertion of a conjugate is one of the braid in a
smaller box, which the slots cross at their old places in a ninth of their height. -/
theorem exists_conj_inserted (a : BraidWord N) {obst obst' : Finset (Fin N)}
    (hobst : ∀ p, p ∈ obst' ↔ bottomPerm a p ∈ obst) {g : BraidGroup N} {X : Fin N → Set V}
    (hg : BraidGroup.toPerm g = 1) (hX : IsInsertion obst g X) :
    ∃ (j : V → V) (Z : Fin N → Set V),
      (∀ e, Skein.IsPositiveEmbedding (standardOrientation 3) e →
        Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j)) ∧
      (∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, j (BraidWord.strand [] (bottomPerm a p) z) =
        BraidWord.strand [] p ((z + 4) / 9)) ∧
      IsInsertion obst' (BraidGroup.ofWord a * g * (BraidGroup.ofWord a)⁻¹) Z ∧
      ∀ (e : V → V) (γ : SlabTangle n h), Crosses e obst' γ →
        ∃ δ, IsInserted (e ∘ j) obst X γ δ ∧ IsInserted e obst' Z γ δ := by
  obtain ⟨j, hjpos, hjbox, hjslot, hjpoint, hjins⟩ := exists_conj a
  refine ⟨j, _, hjpos, hjpoint, hjins obst obst' g X hobst hg hX, fun e γ hγ => ?_⟩
  have hj : MapsTo j (slotBox N) (slotBox N) := mapsTo_iff_image_subset.2 hjbox
  have hcarry : ∀ {P Q : Fin N → Prop}, (∀ p, P p ↔ Q (bottomPerm a p)) →
      (⋃ (p) (_ : P p), slot p) ∩ j '' slotBox N = j '' ⋃ (q) (_ : Q q), slot q := fun hPQ => by
    rw [image_iUnion₂, ← biUnion_comp_equiv (bottomPerm a) hPQ fun q => j '' slot q,
      ← image_iUnion₂]
    exact biUnion_inter_image fun p _ => (hjslot p).symm
  have hout : ∀ p, p ∉ obst' ↔ bottomPerm a p ∉ obst := fun p => not_congr (hobst p)
  have hslot := hγ.isInserted_self
  obtain ⟨δ, hδ⟩ := (hslot.crosses_sub (hjpos e hγ.isPositiveEmbedding) hj
    (hcarry hobst) (hcarry hout)).exists_inserted hX hg
  refine ⟨δ, hδ, hslot.trans_sub hδ hj ?_⟩
  rw [image_iUnion₂, ← biUnion_comp_equiv (bottomPerm a) hout fun q => j '' X q]
  exact biUnion_eq_sdiff_union fun p _ => rfl

/-- Conjugates by any braid are members for the obstacles carried along. -/
theorem conj_mem_insertionKernel (hmem : g ∈ insertionKernel R obst) (s : BraidGroup N)
    {obst' : Finset (Fin N)} (hobst : ∀ p, p ∈ obst' ↔ (BraidGroup.toPerm s)⁻¹ p ∈ obst) :
    s * g * s⁻¹ ∈ insertionKernel R obst' := by
  obtain ⟨hg, ⟨X, hX⟩, hgX⟩ := hmem
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective s
  obtain ⟨j, Z, -, -, hZ, hins⟩ := exists_conj_inserted (n := n) (h := h) a hobst hg hX
  have hperm : BraidGroup.toPerm (BraidGroup.ofWord a * g * (BraidGroup.ofWord a)⁻¹) = 1 := by
    rw [map_mul, map_mul, hg, mul_one, map_inv, mul_inv_cancel]
  refine mem_insertionKernel_of_forall hperm hZ fun e γ γ' hI => ?_
  obtain ⟨δ, hδ, hδZ⟩ := hins e γ hI.crosses
  exact .trans _ _ _ (hgX _ _ _ _ hX hδ)
    (IsIsotopic.eqvGen (hδZ.isIsotopic_of_insertions hI hZ hZ hperm))

/-- The kernel is normal among pure braids. -/
theorem conj_mem_insertionKernel_of_pure (hmem : g ∈ insertionKernel R obst) {s : BraidGroup N}
    (hs : BraidGroup.toPerm s = 1) : s * g * s⁻¹ ∈ insertionKernel R obst :=
  conj_mem_insertionKernel hmem s fun p => by simp [hs]

/-- In one chart, insertions of a braid and of it times a member give equivalent tangles. -/
theorem eqvGen_of_mem_insertionKernel {c : BraidGroup N} (hc : c ∈ insertionKernel R obst)
    {e : V → V} {X Y : Fin N → Set V} {γ δ ε : SlabTangle n h}
    (hg : BraidGroup.toPerm g = 1) (hX : IsInsertion obst g X) (hY : IsInsertion obst (c * g) Y)
    (hδ : IsInserted e obst X γ δ) (hε : IsInserted e obst Y γ ε) :
    Relation.EqvGen (fun a b => R a b ∨ Joined a b) δ ε := by
  obtain ⟨hcp, ⟨C, hC⟩, hcC⟩ := hc
  have hL : IsInsertion obst g (stack slot X) := by
    simpa using (isInsertion_slot obst).stack (map_one _) hX hg
  obtain ⟨δ', hδ'⟩ := hδ.crosses.exists_inserted hL hg
  obtain ⟨ε', hε', hεZ⟩ := hδ'.exists_upperHalf hX hg hC hcp
  exact .trans _ _ _ (IsIsotopic.eqvGen (hδ.isIsotopic_of_insertions hδ' hX hL hg))
    (.trans _ _ _ (hcC _ _ _ _ hC hε') (IsIsotopic.eqvGen (hεZ.isIsotopic_of_insertions hε
      (hC.stack hcp hX hg) hY (by rw [map_mul, hcp, hg, one_mul]))))

/-! ### Box moves -/

/-- A tree word or the inverse of one is pure. -/
theorem toPerm_treeWord {t : BraidWord (N + 2)}
    (ht : BraidWord.IsTreeWord N t ∨ BraidWord.IsTreeWord N (invWord t)) :
    BraidGroup.toPerm (BraidGroup.ofWord t) = 1 := by
  rcases ht with ht | ht
  · exact ht.isPure
  · simpa [BraidWord.braid_invWord] using ht.isPure

/-- A tree on all the slots is in the kernel of the box moves up to its weight. -/
theorem treeWord_mem_insertionKernel {w : ℕ} {t : BraidWord (N + 2)}
    (ht : BraidWord.IsTreeWord N t ∨ BraidWord.IsTreeWord N (invWord t))
    {obst : Finset (Fin (N + 2))} (hobst : obst ≠ Finset.univ)
    (hw : w ≤ N + (N + 2 - obst.card)) (hX : ∃ X, IsInsertion obst (BraidGroup.ofWord t) X) :
    BraidGroup.ofWord t ∈ insertionKernel (IsBoxMove (n := n) (h := h) w) obst :=
  ⟨toPerm_treeWord ht, hX, fun X e _ _ hX hI =>
    .rel _ _ (Or.inl ⟨N, t, obst, X, e, ht, hobst, hw, hX, hI⟩)⟩

/-- Box moves of a weight are undone by box moves of that weight. -/
theorem IsBoxMove.symm {w : ℕ} {γ γ' : SlabTangle n h} (hm : IsBoxMove w γ γ') :
    ∃ δ : SlabTangle n h, δ.IsIsotopic γ ∧ IsBoxMove w γ' δ := by
  obtain ⟨N, t, obst, X, e, ht, hobst, hw, hX, hI⟩ := hm
  have hp := toPerm_treeWord ht
  obtain ⟨e', δ, hδ, hiso⟩ := hI.exists_back hX hp (hX.mirror hp)
  have ht' : BraidWord.IsTreeWord N (invWord t) ∨
      BraidWord.IsTreeWord N (invWord (invWord t)) := by
    have e₁ : invWord (invWord t) = t := by
      simp [invWord, List.map_reverse, List.map_map, Function.comp_def]
    rw [e₁]
    exact ht.symm
  exact ⟨δ, hiso, N, invWord t, obst, _, e', ht', hobst, hw,
    by rw [BraidWord.braid_invWord]; exact hX.mirror hp, hδ⟩

end Canon.SlabTangle
