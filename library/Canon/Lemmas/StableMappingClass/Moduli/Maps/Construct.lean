/-
Stable curves from a surface with pairs of points and marked points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued

/-!
# Stable curves from pairs of points

A compact Riemann surface with disjoint pairs of distinct points and marked points off them is
the normalisation of a stable curve when it is connected through the pairs, its genera and
components count to `g`, and on every component twice the genus and the special points make at
least three.

## Main results

* `three_le_genus_add_ncard`: stability counts special points.
* `exists_stableNodalCurve`: the curve.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

/-- The special points in a set are its marks and its branches. -/
theorem ncard_special_inter {X α β : Type*} [Finite α] [Finite β] {m : α → X} {b : β → X}
    (hm : Injective m) (hb : Injective b) (hmb : ∀ i p, m i ≠ b p) (S : Set X) :
    ((range m ∪ range b) ∩ S).ncard =
      Nat.card {i // m i ∈ S} + Nat.card {p // b p ∈ S} := by
  let F : {i // m i ∈ S} ⊕ {p // b p ∈ S} → X := Sum.elim (fun i => m i.1) fun p => b p.1
  have hF : Injective F := (hm.comp Subtype.val_injective).sumElim
    (hb.comp Subtype.val_injective) fun i p => hmb i.1 p.1
  have hr : range F = (range m ∪ range b) ∩ S := by
    ext x
    constructor
    · rintro ⟨i | p, rfl⟩
      exacts [⟨Or.inl ⟨i.1, rfl⟩, i.2⟩, ⟨Or.inr ⟨p.1, rfl⟩, p.2⟩]
    · rintro ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, hS⟩
      exacts [⟨Sum.inl ⟨i, hS⟩, rfl⟩, ⟨Sum.inr ⟨p, hS⟩, rfl⟩]
  rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF, Nat.card_sum]

variable {g n : ℕ}

/-- The branches as a family indexed by the ends of the nodes. -/
theorem range_branch_eq (C : StableNodalCurve g n) :
    (range fun p : Fin C.nodes × Bool => if p.2 then (C.node p.1).2 else (C.node p.1).1) =
      C.branchSet := by
  ext x
  simp only [StableNodalCurve.branchSet, mem_range, Prod.exists, Bool.exists_bool, mem_union,
    Bool.false_eq_true, if_false, if_true]
  exact exists_or

/-- No marked point is a branch. -/
theorem mark_notMem_branchSet (C : StableNodalCurve g n) (j : Fin n) :
    C.mark j ∉ C.branchSet := by
  rw [← range_branch_eq C]
  rintro ⟨p, hp⟩
  exact C.mark_ne_branch j p hp.symm

/-- **On every component twice the genus and the special points make at least three.** -/
theorem three_le_genus_add_ncard (C : StableNodalCurve g n) (x : C.carrier) :
    3 ≤ 2 * Surface.genus (connectedComponent x) +
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard := by
  rw [← range_branch_eq C, ncard_special_inter C.injective_mark C.injective_branch C.mark_ne_branch]
  by_cases h : Surface.genus (connectedComponent x) ≤ 1
  · have := C.stable x h
    omega
  · omega

/-- The node pairs are as many as the nodes. -/
theorem ncard_nodePairs (C : StableNodalCurve g n) : C.nodePairs.ncard = C.nodes := by
  rw [StableNodalCurve.nodePairs, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (nodePair_injective C), Nat.card_fin]

variable (g) {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [Nonempty X]

/-- **A surface with pairs of points and marked points gives a stable curve.** -/
theorem exists_stableNodalCurve (P : Set (Sym2 X)) (hfin : P.Finite)
    (hdiag : ∀ z ∈ P, ¬ z.IsDiag)
    (hdisj : ∀ z ∈ P, ∀ z' ∈ P, ∀ x, x ∈ z → x ∈ z' → z = z') (mark : Fin n → X)
    (hmark : Injective mark) (hmP : ∀ i, ∀ z ∈ P, mark i ∉ z)
    (hconn : ∀ F : X → Bool, Continuous F → (∀ z ∈ P, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, F x = F y)
    (hgenus : (∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K}) +
      P.ncard + 1 = g + Nat.card (ConnectedComponents X))
    (hstable : ∀ x, 3 ≤ 2 * Surface.genus (connectedComponent x) +
      ((range mark ∪ {y | ∃ z ∈ P, y ∈ z}) ∩ connectedComponent x).ncard) :
    ∃ (C : StableNodalCurve g n) (e : RiemannSurface.Biholomorph X C.carrier),
      Sym2.map e.toEquiv '' P = C.nodePairs ∧ ∀ j, C.mark j = e.toEquiv (mark j) := by
  have : Finite P := hfin.to_subtype
  let en : Fin P.ncard ≃ P :=
    ((Finite.equivFin P).trans (finCongr (Nat.card_coe_set_eq P))).symm
  let node : Fin P.ncard → X × X := fun k => (en k).1.out
  have hnode : ∀ k, s((node k).1, (node k).2) = (en k).1 := fun k => Quot.out_eq _
  let br : Fin P.ncard × Bool → X := fun p => if p.2 then (node p.1).2 else (node p.1).1
  have hbr : ∀ p, br p ∈ (en p.1).1 := fun ⟨k, b⟩ => by
    rw [← hnode k]
    cases b <;> simp [br]
  have hrange : range br = {y | ∃ z ∈ P, y ∈ z} := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, (en p.1).2, hbr p⟩) ?_
    rintro y ⟨z, hz, hy⟩
    obtain ⟨k, hk⟩ := en.surjective ⟨z, hz⟩
    have hz' : s((node k).1, (node k).2) = z := (hnode k).trans (congrArg Subtype.val hk)
    rcases Sym2.mem_iff.1 (hz'.symm ▸ hy) with h | h
    exacts [⟨(k, false), h.symm⟩, ⟨(k, true), h.symm⟩]
  have hinj : Injective br := by
    rintro ⟨k, b⟩ ⟨l, c⟩ h
    obtain rfl : k = l := en.injective (Subtype.ext
      (hdisj _ (en k).2 _ (en l).2 _ (hbr (k, b)) (h ▸ hbr (l, c))))
    have hd := hdiag _ (en k).2
    rw [← hnode k, Sym2.mk_isDiag_iff] at hd
    cases b <;> cases c
    exacts [rfl, absurd h hd, absurd h.symm hd, rfl]
  have hmb : ∀ i p, mark i ≠ br p := fun i p h => hmP i _ (en p.1).2 (h ▸ hbr p)
  have hpre : PreconnectedSpace (Quot fun x y : X => ∃ k, node k = (x, y)) := by
    refine preconnectedSpace_of_forall_constant fun F hF p q => ?_
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    refine hconn (fun x => F (Quot.mk _ x)) (hF.comp continuous_quot_mk) (fun z hz a ha b hb => ?_)
      x y
    obtain ⟨k, hk⟩ := en.surjective ⟨z, hz⟩
    have hz' : s((node k).1, (node k).2) = z := (hnode k).trans (congrArg Subtype.val hk)
    have he : F (Quot.mk _ (node k).1) = F (Quot.mk _ (node k).2) :=
      congrArg F (Quot.sound ⟨k, rfl⟩)
    rw [← hz'] at ha hb
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
    exacts [rfl, he, he.symm, rfl]
  refine ⟨{ carrier := X, nodes := P.ncard, node := node, mark := mark, injective_branch := hinj,
            injective_mark := hmark, mark_ne_branch := hmb
            connected := { toPreconnectedSpace := hpre,
                           toNonempty := ⟨Quot.mk _ (Classical.arbitrary X)⟩ }
            genus_eq := hgenus, stable := fun x _ => ?_ }, biholRefl X, ?_, fun _ => rfl⟩
  · have h := hstable x
    rw [← hrange, ncard_special_inter hmark hinj hmb] at h
    change 3 - _ ≤ Nat.card {i // mark i ∈ connectedComponent x} +
      Nat.card {p // br p ∈ connectedComponent x}
    omega
  · change Sym2.map id '' P = range fun k => s((node k).1, (node k).2)
    rw [Sym2.map_id, image_id]
    simp only [hnode]
    exact ((range_comp Subtype.val en).trans (by simp)).symm

end StableMappingClass.Moduli
