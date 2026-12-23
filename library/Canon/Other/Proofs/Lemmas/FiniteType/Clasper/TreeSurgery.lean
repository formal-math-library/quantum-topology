import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CutEdge
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Restrict
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Split
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Trees for graph surgery, and trees with fewer nodes

Cutting the edges that close cycles turns a connected allowable graph clasper into a tree with
the same nodes and the same surgery. A tree with two nodes or more has a node with one neighbour
node; cut off, that node bears a tame clasper, and surgery on it carries the rest to a clasper
with one node fewer in the same manifold.

## Main results

* `Canon.GraphClasper.exists_parents`: every other constituent has a parent edge toward the root;
* `Canon.GraphClasper.exists_isTree_isSurgery`: every surgery is surgery on a tree;
* `Canon.GraphClasper.exists_isSurgery_pred_numNodes`: one node fewer.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

variable {G : GraphClasper o}

theorem inSameComponent_symm {v w : Fin G.numConstituents} (h : G.InSameComponent v w) :
    G.InSameComponent w v := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨i, j, hij⟩ := hadj
    exact Relation.ReflTransGen.head ⟨j, i, hij.symm⟩ ih

/-- In a connected clasper with a root every other constituent has an end whose edge leads to a
constituent of smaller rank; different constituents choose different edges. -/
theorem exists_parents (hc : G.IsConnected) (r : Fin G.numConstituents) :
    ∃ (d : Fin G.numConstituents → ℕ) (par : {v // v ≠ r} → Fin G.numEdges × Bool),
      (∀ v, (G.attach (par v)).1 = v.1 ∧ d (G.attach (G.farEnd (par v))).1 < d v.1) ∧
      Injective fun v => (par v).1 := by
  classical
  let R : ℕ → Fin G.numConstituents → Prop := fun k => Nat.rec (motive := fun _ => _ → Prop)
    (fun v => v = r) (fun _ P v => ∃ u, P u ∧ G.Adjacent u v) k
  have hR : ∀ v, ∃ k, R k v := fun v => by
    have h := hc.2 r v
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail u w _ hadj ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, u, hk, hadj⟩
  let d : Fin G.numConstituents → ℕ := fun v => Nat.find (hR v)
  have key : ∀ v : {v // v ≠ r}, ∃ i : Fin G.numEdges × Bool,
      (G.attach i).1 = v.1 ∧ d (G.attach (G.farEnd i)).1 < d v.1 := by
    rintro ⟨v, hv⟩
    have h := Nat.find_spec (hR v)
    obtain ⟨k, hk⟩ : ∃ k, d v = k + 1 := by
      rcases h0 : d v with _ | k
      · exact absurd (show v = r from (congrArg (R · v) h0).mp h) hv
      · exact ⟨k, rfl⟩
    obtain ⟨u, hu, j, l, hjl⟩ : R (k + 1) v := (congrArg (R · v) hk).mp h
    have hdu : d u < d v := lt_of_le_of_lt (Nat.find_le (h := hR u) hu) (hk ▸ Nat.lt_succ_self k)
    refine ⟨G.endEquiv ⟨v, l⟩, congrArg Sigma.fst attach_endEquiv, ?_⟩
    rcases eq_or_eq_farEnd (i := G.endEquiv ⟨v, l⟩) (k := G.endEquiv ⟨u, j⟩) hjl with he | he
    · obtain rfl : u = v := congrArg Sigma.fst (G.endEquiv.injective he)
      exact absurd hdu (lt_irrefl _)
    · rw [← he, attach_endEquiv]
      exact hdu
  choose par hpar using key
  refine ⟨d, par, hpar, fun v w hvw => ?_⟩
  rcases eq_or_eq_farEnd (i := par v) (k := par w) hvw.symm with he | he
  · exact Subtype.ext ((hpar v).1.symm.trans (he ▸ (hpar w).1))
  · have h1 := (hpar v).2
    have h2 := (hpar w).2
    rw [← he, (hpar w).1] at h1
    rw [he, farEnd_farEnd, (hpar v).1] at h2
    omega

/-- A connected clasper has at least as many edges as constituents but one. -/
theorem IsConnected.numConstituents_le (hc : G.IsConnected) :
    G.numConstituents ≤ G.numEdges + 1 := by
  classical
  obtain ⟨-, par, -, hinj⟩ := exists_parents hc (⟨0, hc.1⟩ : Fin G.numConstituents)
  have h := Fintype.card_le_of_injective _ hinj
  simp at h
  omega

variable {K : Bool → V → V} (hK : IsEdgeCut K) (e : Fin G.numEdges)

/-- Ends on an edge that is not cut stay joined. -/
theorem adjacent_cutEdge {i : Fin G.numEdges × Bool} (hi : i.1 ≠ e) :
    (G.cutEdge e hK).Adjacent (G.cutConstituent (.inl (G.attach i).1))
      (G.cutConstituent (.inl (G.attach (G.farEnd i)).1)) := by
  refine ⟨Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply _).symm) (G.attach i).2,
    Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply _).symm) (G.attach (G.farEnd i)).2, ?_⟩
  refine (congrArg Prod.fst (G.cutEnds_old e _ _)).trans
    (Eq.trans ?_ (congrArg Prod.fst (G.cutEnds_old e _ _)).symm)
  show (G.cutEnd e (G.endEquiv (G.attach i))).1 =
    (G.cutEnd e (G.endEquiv (G.attach (G.farEnd i)))).1
  rw [endEquiv_attach, endEquiv_attach, cutEnd_of_ne hi,
    cutEnd_of_ne (show (G.farEnd i).1 ≠ e from hi)]
  rfl

/-- A new leaf is joined to the end of the cut edge at its side. -/
theorem adjacent_cutEdge_new (b : Bool) :
    (G.cutEdge e hK).Adjacent (G.cutConstituent (.inl (G.attach (e, b)).1))
      (G.cutConstituent (.inr b)) := by
  refine ⟨Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply _).symm) (G.attach (e, b)).2,
    Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply _).symm) (0 : Fin 1), ?_⟩
  refine (congrArg Prod.fst (G.cutEnds_old e _ _)).trans
    (Eq.trans ?_ (congrArg Prod.fst (G.cutEnds_new e _ _)).symm)
  show (G.cutEnd e (G.endEquiv (G.attach (e, b)))).1 = _
  rw [endEquiv_attach, cutEnd_self]

/-- In the cut clasper of a connected one everything is joined to an end of the cut edge. -/
theorem IsConnected.inSameComponent_cutEdge (hc : G.IsConnected)
    (x : Fin (G.numConstituents + 2)) :
    ∃ b, (G.cutEdge e hK).InSameComponent (G.cutConstituent (.inl (G.attach (e, b)).1)) x := by
  have hold : ∀ w, ∃ b, (G.cutEdge e hK).InSameComponent
      (G.cutConstituent (.inl (G.attach (e, b)).1)) (G.cutConstituent (.inl w)) := fun w => by
    have h := hc.2 (G.attach (e, false)).1 w
    induction h with
    | refl => exact ⟨false, .refl⟩
    | @tail u w _ hadj ih =>
      obtain ⟨j, l, hjl⟩ := hadj
      by_cases he : (G.endEquiv ⟨w, l⟩).1 = e
      · refine ⟨(G.endEquiv ⟨w, l⟩).2, ?_⟩
        rw [show (e, (G.endEquiv ⟨w, l⟩).2) = G.endEquiv ⟨w, l⟩ from Prod.ext he.symm rfl,
          attach_endEquiv]
        exact .refl
      · obtain ⟨b, hb⟩ := ih
        have hne : (G.endEquiv ⟨u, j⟩).1 ≠ e := by rwa [hjl]
        rcases eq_or_eq_farEnd (i := G.endEquiv ⟨u, j⟩) (k := G.endEquiv ⟨w, l⟩) hjl.symm
          with h' | h'
        · obtain rfl : w = u := congrArg Sigma.fst (G.endEquiv.injective h')
          exact ⟨b, hb⟩
        · have := adjacent_cutEdge hK e hne
          rw [← h', attach_endEquiv, attach_endEquiv] at this
          exact ⟨b, hb.tail this⟩
  obtain ⟨w | b, rfl⟩ := G.cutConstituent.surjective x
  · exact hold w
  · exact ⟨b, .single (adjacent_cutEdge_new hK e b)⟩

/-- The nodes of the cut clasper are those of the clasper. -/
theorem numNodes_cutEdge : (G.cutEdge e hK).numNodes = G.numNodes := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun v : {v // G.kind v = .node} =>
      (⟨G.cutConstituent (.inl v.1), (G.cutKind_apply (.inl v.1)).trans v.2⟩ :
        {v // (G.cutEdge e hK).kind v = .node})) ⟨fun v w h => ?_, ?_⟩)).symm
  · exact Subtype.ext (Sum.inl_injective (G.cutConstituent.injective (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    obtain ⟨w | b, rfl⟩ := G.cutConstituent.surjective x
    · exact ⟨⟨w, (G.cutKind_apply (.inl w)).symm.trans hx⟩, rfl⟩
    · exact absurd ((G.cutKind_apply (.inr b)).symm.trans hx) (by simp)

theorem IsAllowable.ne_diskLeaf_cutEdge (ha : G.IsAllowable)
    (x : Fin (G.numConstituents + 2)) : (G.cutEdge e hK).kind x ≠ .diskLeaf := by
  obtain ⟨w | b, rfl⟩ := G.cutConstituent.surjective x
  · exact (G.cutKind_apply (.inl w)).trans_ne (ha.1 w)
  · exact (G.cutKind_apply (.inr b)).trans_ne (by simp)

variable [T2Space M] {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o' : ManifoldOrientation (𝓡 3) N}

omit hK e in
/-- Surgery on a connected allowable clasper is surgery on a tree with the same nodes. -/
theorem exists_isTree_isSurgery (hc : G.IsConnected) (ha : G.IsAllowable)
    (hs : G.IsSurgery o') :
    ∃ T : GraphClasper o,
      T.IsTree ∧ T.IsAllowable ∧ T.numNodes = G.numNodes ∧ T.IsSurgery o' := by
  classical
  induction k : G.numEdges + 1 - G.numConstituents using Nat.strong_induction_on generalizing G with
  | _ k ih =>
    subst k
    have hle := hc.numConstituents_le
    by_cases htree : G.numEdges + 1 = G.numConstituents
    · exact ⟨G, ⟨hc, htree⟩, ha, rfl, hs⟩
    set r : Fin G.numConstituents := ⟨0, hc.1⟩
    obtain ⟨d, par, hpar, hinj⟩ := exists_parents hc r
    obtain ⟨e, he⟩ : ∃ e, ∀ v, (par v).1 ≠ e := by
      by_contra hcon
      push Not at hcon
      have hcard := Fintype.card_le_of_surjective (fun v => (par v).1) hcon
      simp at hcard
      have := hc.1
      omega
    obtain ⟨K, hK, hiff⟩ := G.exists_cutEdge_isSurgery_iff e
    have hroot : ∀ n v, d v = n → (G.cutEdge e hK).InSameComponent
        (G.cutConstituent (.inl v)) (G.cutConstituent (.inl r)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        rintro v rfl
        by_cases hv : v = r
        · subst hv; exact .refl
        obtain ⟨h1, h2⟩ := hpar ⟨v, hv⟩
        have h := adjacent_cutEdge hK e (he ⟨v, hv⟩)
        rw [h1] at h
        exact Relation.ReflTransGen.head h (ihn _ h2 _ rfl)
    have hto : ∀ x, (G.cutEdge e hK).InSameComponent x (G.cutConstituent (.inl r)) := fun x => by
      obtain ⟨b, hb⟩ := hc.inSameComponent_cutEdge hK e x
      exact (inSameComponent_symm hb).trans (hroot _ _ rfl)
    have hcon : (G.cutEdge e hK).IsConnected :=
      ⟨Nat.add_pos_right _ two_pos, fun v w => (hto v).trans (inSameComponent_symm (hto w))⟩
    have hallow : (G.cutEdge e hK).IsAllowable := by
      refine ⟨ha.ne_diskLeaf_cutEdge hK e, fun v => ?_⟩
      obtain ⟨w, -, hw⟩ := ha.2 r
      exact ⟨G.cutConstituent (.inl w), hcon.2 _ _, (G.cutKind_apply (.inl w)).trans hw⟩
    obtain ⟨T, h1, h2, h3, h4⟩ := ih
      ((G.numEdges + 1) + 1 - (G.numConstituents + 2)) (by omega)
      (G := G.cutEdge e hK) hcon hallow ((hiff o').2 hs) rfl
    exact ⟨T, h1, h2, h3.trans (numNodes_cutEdge hK e), h4⟩

omit hK e [T2Space M] in
/-- A tree with two nodes or more has a node with one neighbour node. -/
theorem IsTree.exists_endNode (htree : G.IsTree) (ha : G.IsAllowable) (hn : 2 ≤ G.numNodes) :
    ∃ (v : Fin G.numConstituents) (hv : G.kind v = .node) (j₀ : Fin 3),
      G.IsCutEnd (G.nodeEnd hv j₀) ∧ (G.attach (G.farEnd (G.nodeEnd hv j₀))).1 ≠ v ∧
      ∀ j, j ≠ j₀ → ¬ G.IsCutEnd (G.nodeEnd hv j) := by
  classical
  obtain ⟨r, -, hr⟩ := ha.2 (⟨0, htree.1.1⟩ : Fin G.numConstituents)
  obtain ⟨d, par, hpar, hinj⟩ := exists_parents htree.1 r
  have hsurj : Surjective fun v => (par v).1 := by
    refine ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩).2
    have := htree.2
    simp
    omega
  have hne : (Finset.univ.filter fun v => G.kind v = .node ∧ v ≠ r).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : Subsingleton {v // G.kind v = .node} := ⟨fun a b => Subtype.ext <| by
      rw [not_ne_iff.1 fun hn => h (Finset.mem_univ a.1) ⟨a.2, hn⟩,
        not_ne_iff.1 fun hn => h (Finset.mem_univ b.1) ⟨b.2, hn⟩]⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    unfold numNodes at hn
    omega
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ d hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hmax
  obtain ⟨hvn, hvr⟩ := hv
  obtain ⟨h1, h2⟩ := hpar ⟨v, hvr⟩
  obtain ⟨j₀, hj₀'⟩ : ∃ j₀, G.nodeEnd hvn j₀ = par ⟨v, hvr⟩ := by
    have key : ∀ {u} (hu : G.kind u = .node) (i : Fin G.numEdges × Bool), (G.attach i).1 = u →
        ∃ j, G.nodeEnd hu j = i := by
      rintro u hu i rfl
      exact exists_nodeEnd hu
    exact key hvn _ h1
  refine ⟨v, hvn, j₀, ?_, fun h => h2.ne (congrArg d (hj₀' ▸ h)), fun j hj hcut => ?_⟩
  · -- the parent is a node: a leaf has no child
    show G.kind (G.attach (G.farEnd (G.nodeEnd hvn j₀))).1 = .node
    rw [hj₀']
    by_contra hu
    set u := (G.attach (G.farEnd (par ⟨v, hvr⟩))).1 with hu'
    have hur : u ≠ r := fun e => hu (e ▸ hr)
    obtain ⟨h1u, -⟩ := hpar ⟨u, hur⟩
    have hee : par ⟨u, hur⟩ = G.farEnd (par ⟨v, hvr⟩) := attach_inj_of_ne_node h1u hu
    have he : (par ⟨u, hur⟩).1 = (par ⟨v, hvr⟩).1 := by rw [hee]; rfl
    exact h2.ne (congrArg d (congrArg Subtype.val (hinj he)))
  · -- another neighbour node would have larger rank
    obtain ⟨⟨w, hwr⟩, hw⟩ := hsurj (G.nodeEnd hvn j).1
    obtain ⟨hw1, hw2⟩ := hpar ⟨w, hwr⟩
    rcases eq_or_eq_farEnd (i := G.nodeEnd hvn j) (k := par ⟨w, hwr⟩) hw with he | he
    · have hwv : w = v := hw1.symm.trans (by rw [he, attach_nodeEnd])
      subst hwv
      exact hj (nodeEnd_injective hvn (he.symm.trans hj₀'.symm))
    · rw [he, farEnd_farEnd, attach_nodeEnd] at hw2
      have hwn : G.kind w = .node := by
        rw [show w = (G.attach (G.farEnd (G.nodeEnd hvn j))).1 from hw1.symm.trans (by rw [he])]
        exact hcut
      exact (hmax w ⟨hwn, hwr⟩).not_gt hw2

omit hK e [T2Space M] in
/-- A part is connected when any two of its constituents are joined in the clasper. -/
theorem IsUnionOfComponents.inSameComponent_restrict {A : Set (Fin G.numConstituents)}
    (hA : G.IsUnionOfComponents A) {v w : Fin (Nat.card A)}
    (h : G.InSameComponent (G.restrictConstituent A v : Fin G.numConstituents)
      (G.restrictConstituent A w : Fin G.numConstituents)) :
    (G.restrict hA).InSameComponent v w := by
  suffices key : ∀ x, G.InSameComponent (G.restrictConstituent A v : Fin G.numConstituents) x →
      ∃ y, (G.restrictConstituent A y : Fin G.numConstituents) = x ∧
        (G.restrict hA).InSameComponent v y by
    obtain ⟨y, hy, hvy⟩ := key _ h
    rwa [(G.restrictConstituent A).injective (Subtype.ext hy)] at hvy
  intro x hx
  induction hx with
  | refl => exact ⟨v, rfl, .refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    have hb : b ∈ A := (hA _ _ hab).1 (G.restrictConstituent A y).2
    obtain ⟨z, hz⟩ : ∃ z, (G.restrictConstituent A z : Fin G.numConstituents) = b :=
      ⟨(G.restrictConstituent A).symm ⟨b, hb⟩,
        congrArg Subtype.val ((G.restrictConstituent A).apply_symm_apply _)⟩
    subst hz
    obtain ⟨i, j, hij⟩ := hab
    refine ⟨z, rfl, hy.tail ⟨i, j, (G.restrictEdge A).injective (Subtype.ext ?_)⟩⟩
    exact ((congrArg Prod.fst (G.restrictEnd_restrictEnds hA y i)).trans hij).trans
      (congrArg Prod.fst (G.restrictEnd_restrictEnds hA z j)).symm

omit e in
/-- At the end node of a tree, cut off, there is a part of the cut clasper with no other node on
which surgery gives the manifold back: the new end may be a disk-leaf, so it is tame. -/
theorem exists_tame_endPart (ha : G.IsAllowable) {v : Fin G.numConstituents}
    (hv : G.kind v = .node) {j₀ : Fin 3} (hcut : G.IsCutEnd (G.nodeEnd hv j₀))
    (hfar : (G.attach (G.farEnd (G.nodeEnd hv j₀))).1 ≠ v)
    (hother : ∀ j, j ≠ j₀ → ¬ G.IsCutEnd (G.nodeEnd hv j)) :
    ∃ (A : Set (Fin (G.cutEdge (G.nodeEnd hv j₀).1 hK).numConstituents))
      (hA : (G.cutEdge (G.nodeEnd hv j₀).1 hK).IsUnionOfComponents A),
      G.cutConstituent (.inl v) ∈ A ∧
      (∀ x ∈ A, (G.cutEdge (G.nodeEnd hv j₀).1 hK).kind x = .node →
        x = G.cutConstituent (.inl v)) ∧
      ((G.cutEdge (G.nodeEnd hv j₀).1 hK).restrict hA).IsSurgery o := by
  classical
  set i₀ := G.nodeEnd hv j₀ with hi₀
  set G' := G.cutEdge i₀.1 hK with hG'
  have hne : ∀ j, j ≠ j₀ → (G.nodeEnd hv j).1 ≠ i₀.1 := fun j hj h => by
    rcases eq_or_eq_farEnd (i := i₀) (k := G.nodeEnd hv j) h with h' | h'
    · exact hj (nodeEnd_injective hv h')
    · exact hfar (by rw [← h', attach_nodeEnd])
  let k : Fin 3 → Constituent := fun j => if j = j₀ then .diskLeaf else .leaf
  have hk : G.IsPieceKind hv k := fun j => by
    by_cases hj : j = j₀
    · subst hj
      refine ⟨⟨by simp [k], fun h => absurd hcut h⟩, fun j' hj' h => ?_⟩
      exact absurd h (hne j' (Ne.symm hj')).symm
    · rw [show k j = .leaf from if_neg hj]
      exact ⟨((ha.isPieceKind_leaf hv) j).1, fun _ _ _ => rfl⟩
  set Q := G.splitPiece hK hv k hk with hQdef
  -- the ends of the piece among those of the cut clasper
  let outer : Fin 3 → Fin G'.numEdges × Bool := fun j =>
    if j = j₀ then (G.cutPiece i₀.1 i₀.2, !i₀.2) else G.cutEnd i₀.1 (G.farEnd (G.nodeEnd hv j))
  let Φ : Fin 3 × Bool → Fin G'.numEdges × Bool := fun x =>
    if x.2 = (G.nodeEnd hv x.1).2 then G.cutEnd i₀.1 (G.nodeEnd hv x.1) else outer x.1
  have hΦn : ∀ j, Φ (j, (G.nodeEnd hv j).2) = G.cutEnd i₀.1 (G.nodeEnd hv j) := fun j => if_pos rfl
  have hΦo : ∀ j, Φ (j, !(G.nodeEnd hv j).2) = outer j := fun j => if_neg (Bool.not_ne_self _)
  have houter₀ : outer j₀ = (G.cutPiece i₀.1 i₀.2, !i₀.2) := if_pos rfl
  have houter₁ : ∀ j, j ≠ j₀ → outer j = G.cutEnd i₀.1 (G.farEnd (G.nodeEnd hv j)) :=
    fun j hj => if_neg hj
  have houter : ∀ j, outer j = G'.farEnd (G.cutEnd i₀.1 (G.nodeEnd hv j)) := fun j => by
    by_cases hj : j = j₀
    · subst hj
      rw [houter₀, show G.cutEnd i₀.1 (G.nodeEnd hv j) = (G.cutPiece i₀.1 i₀.2, i₀.2) from
        cutEnd_self (e := i₀.1) i₀.2]
      rfl
    · rw [houter₁ j hj, cutEnd_of_ne (hne j hj),
        cutEnd_of_ne (show (G.farEnd (G.nodeEnd hv j)).1 ≠ i₀.1 from hne j hj)]
      rfl
  have hΦfar : ∀ x, Φ (x.1, !x.2) = G'.farEnd (Φ x) := by
    rintro ⟨j, c⟩
    rcases Bool.eq_or_eq_not c (G.nodeEnd hv j).2 with rfl | rfl
    · rw [hΦo, hΦn, houter]
    · rw [Bool.not_not, hΦo, hΦn, houter]
      exact (G'.farEnd_farEnd _).symm
  have himageNode : ∀ j S, Q.halfEdgeImage ((j : Fin 3), (G.nodeEnd hv j).2) S =
      G'.halfEdgeImage (G.cutEnd i₀.1 (G.nodeEnd hv j)) S := fun j S => by
    refine (halfEdgeImage_splitPiece hK hv hk j S).1.trans
      (Eq.trans ?_ (G.halfEdgeImage_cutEdge_old i₀.1 hK (G.nodeEnd hv j) S).symm)
    rw [attach_nodeEnd, turn_node j _ rfl]
    by_cases hj : j = j₀
    · subst hj
      rw [show G.cutEnd i₀.1 (G.nodeEnd hv j) = (G.cutPiece i₀.1 i₀.2, i₀.2) from
        cutEnd_self (e := i₀.1) i₀.2]
      simp only [cutEdge, cutEdgeChart_piece, pieceEdge, if_pos hcut, i₀]
    · rw [cutEnd_of_ne (hne j hj)]
      simp only [cutEdge, G.cutEdgeChart_of_ne i₀.1 K (hne j hj), pieceEdge,
        if_neg (hother j hj)]
  have himageOuter : ∀ j S, Q.halfEdgeImage ((j : Fin 3), !(G.nodeEnd hv j).2) S =
      G'.halfEdgeImage (outer j) S := fun j S => by
    refine (halfEdgeImage_splitPiece hK hv hk j S).2.trans ?_
    by_cases hj : j = j₀
    · subst hj
      rw [houter₀]
      refine Eq.trans ?_ (G.halfEdgeImage_cutEdge_new i₀.1 hK i₀.2 S).symm
      simp only [pieceLeaf, pieceEdge, if_pos hcut, image_union, image_image, comp_apply, i₀]
    · rw [houter₁ j hj]
      refine Eq.trans ?_ (G.halfEdgeImage_cutEdge_old i₀.1 hK _ S).symm
      rw [cutEnd_of_ne (show (G.farEnd (G.nodeEnd hv j)).1 ≠ i₀.1 from hne j hj)]
      simp only [cutEdge, G.cutEdgeChart_of_ne i₀.1 K
          (show (G.farEnd (G.nodeEnd hv j)).1 ≠ i₀.1 from hne j hj), pieceEdge, pieceLeaf,
          if_neg (hother j hj), ClasperModels.turn_eq_self (hother j hj), image_id']
      rfl
  have hΦimage : ∀ x S, Q.halfEdgeImage x S = G'.halfEdgeImage (Φ x) S := by
    rintro ⟨(j : Fin 3), c⟩ S
    rcases Bool.eq_or_eq_not c (G.nodeEnd hv j).2 with rfl | rfl
    · rw [hΦn]; exact himageNode j S
    · rw [hΦo]; exact himageOuter j S
  have hΦinj : Injective Φ := fun x y h => by
    by_contra hxy
    obtain ⟨τQ, hτQ⟩ := Q.exists_isSurgeryLink
    have hd : Disjoint (G'.halfEdgeImage (Φ x) hairpin) (G'.halfEdgeImage (Φ y) hairpin) :=
      (Q.halfEdgeImage_hairpin_props.2 hxy).mono (hΦimage x hairpin).ge (hΦimage y hairpin).ge
    rw [h, disjoint_self, Set.bot_eq_empty] at hd
    exact (range_nonempty fun z : Circle => τQ y (z, 0)).ne_empty
      (((hτQ.2 y).2.1.trans (hΦimage y _)).trans hd)
  -- the constituents of the piece
  have hnodeAt : ∀ j, (G'.attach (Φ (j, (G.nodeEnd hv j).2))).1 = G.cutConstituent (.inl v) :=
    fun j => by
      rw [hΦn]
      refine (congrArg Sigma.fst (G.attach_cutEdge_old i₀.1 hK (G.nodeEnd hv j))).trans ?_
      rw [attach_nodeEnd]
  let A : Set (Fin G'.numConstituents) := range fun x => (G'.attach (Φ x)).1
  have hAnode : ∀ x ∈ A, G'.kind x = .node → x = G.cutConstituent (.inl v) := by
    rintro _ ⟨⟨j, c⟩, rfl⟩ hx
    rcases Bool.eq_or_eq_not c (G.nodeEnd hv j).2 with rfl | rfl
    · exact hnodeAt j
    exfalso
    replace hx : G'.kind (G'.attach (outer j)).1 = .node := hΦo j ▸ hx
    by_cases hj : j = j₀
    · subst hj
      rw [houter₀] at hx
      have h0 : (G'.attach (G.cutPiece i₀.1 i₀.2, !i₀.2)).1 = G.cutConstituent (.inr i₀.2) :=
        congrArg Sigma.fst (G.attach_cutEdge_new i₀.1 hK i₀.2)
      exact absurd ((G.cutKind_apply (.inr i₀.2)).symm.trans (h0 ▸ hx)) (by simp)
    · rw [houter₁ j hj] at hx
      have h0 : (G'.attach (G.cutEnd i₀.1 (G.farEnd (G.nodeEnd hv j)))).1 =
          G.cutConstituent (.inl (G.attach (G.farEnd (G.nodeEnd hv j))).1) :=
        congrArg Sigma.fst (G.attach_cutEdge_old i₀.1 hK _)
      exact hother j hj ((G.cutKind_apply (.inl _)).symm.trans (h0 ▸ hx))
  have hAends : ∀ x : Σ u, Fin (G'.kind u).numEnds, x.1 ∈ A → ∃ y, Φ y = G'.endEquiv x := by
    rintro ⟨u, a⟩ ⟨y, hy⟩
    change (G'.attach (Φ y)).1 = u at hy
    by_cases hu : G'.kind u = .node
    · obtain rfl := hAnode u ⟨y, hy⟩ hu
      let j : Fin 3 :=
        Fin.cast (congrArg Constituent.numEnds ((G.cutKind_apply (.inl v)).trans hv)) a
      exact ⟨(j, (G.nodeEnd hv j).2), (hΦn j).trans (G.cutEnds_old i₀.1 v a).symm⟩
    · refine ⟨y, attach_inj_of_ne_node (G := G') ?_ ?_⟩
      · rw [hy, attach_endEquiv]
      · rwa [attach_endEquiv]
  have hA : G'.IsUnionOfComponents A := by
    suffices key : ∀ u w, G'.Adjacent u w → u ∈ A → w ∈ A from
      fun u w h => ⟨key u w h, key w u (let ⟨i, j, hij⟩ := h; ⟨j, i, hij.symm⟩)⟩
    rintro u w ⟨i, l, hil⟩ hu
    obtain ⟨y, hy⟩ := hAends ⟨u, i⟩ hu
    rcases eq_or_eq_farEnd (G := G') (i := Φ y) (k := G'.endEquiv ⟨w, l⟩)
      (by rw [hy]; exact hil.symm) with h | h
    · exact ⟨y, congrArg Sigma.fst
        (show G'.attach (Φ y) = ⟨w, l⟩ by rw [← h, attach_endEquiv])⟩
    · exact ⟨(y.1, !y.2), congrArg Sigma.fst
        (show G'.attach (Φ (y.1, !y.2)) = ⟨w, l⟩ by rw [hΦfar y, ← h, attach_endEquiv])⟩
  refine ⟨A, hA, ⟨(j₀, (G.nodeEnd hv j₀).2), hnodeAt j₀⟩, hAnode, ?_⟩
  -- surgery on the part gives the manifold back
  obtain ⟨τ, hτ⟩ := (G'.restrict hA).exists_isSurgeryLink
  have hex : ∀ x, ∃ y, Φ y = G'.restrictEnd A x := fun x => by
    obtain ⟨y, hy⟩ := hAends (G'.attach (G'.restrictEnd A x)) (attach_restrictEnd_mem hA x)
    exact ⟨y, hy.trans endEquiv_attach⟩
  choose g hg using hex
  have hgb : Bijective g := by
    refine ⟨fun a b h => restrictEnd_injective (by rw [← hg a, ← hg b, h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA (i := Φ y) ⟨y, rfl⟩
    exact ⟨x, hΦinj ((hg x).trans hx)⟩
  let ε : Fin 3 × Bool ≃ Fin (G'.restrict hA).numEdges × Bool := (Equiv.ofBijective g hgb).symm
  have hε : ∀ y, G'.restrictEnd A (ε y) = Φ y := fun y => by
    rw [← hg (ε y)]
    exact congrArg Φ ((Equiv.ofBijective g hgb).apply_symm_apply y)
  obtain ⟨ψ, τQ, σQ, hτQ, hgl, -⟩ := exists_isTamingMap_of_isAdmissible
    (G := Q) (splitPiece_isTree hK hv hk)
    (splitPiece_isAdmissible hK hv hk (j := j₀) (by simp [k]))
  have hhalf : ∀ y S, Q.halfEdgeImage y S = (G'.restrict hA).halfEdgeImage (ε y) S := fun y S => by
    refine (hΦimage y S).trans (Eq.trans ?_ (halfEdgeImage_restrict hA (ε y) S).symm)
    exact congrArg (fun i => G'.halfEdgeImage i S) (hε y).symm
  have hτε : IsFramedSurgery o o (τ ∘ ε) :=
    (hτQ.isFramedSurgery_iff_of_plane
      ⟨fun y => hτ.1.tube _, fun a b hab => hτ.1.disjoint (ε.injective.ne hab),
        inferInstanceAs (Finite (Fin 3 × Bool))⟩
      (fun y => (hτ.2 (ε y)).2.1.trans (hhalf y hairpin).symm) fun y z => by
        filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
        exact (hhalf y framingPlane).symm ▸ (hτ.2 (ε y)).2.2 z t ht).1 ⟨σQ, ψ, hgl⟩
  refine ⟨τ, hτ, ?_⟩
  simpa [Function.comp_assoc] using hτε.reindex ε.symm

omit hK e in
/-- A tree with two nodes or more has the surgery of a connected allowable clasper with one node
fewer: its end node, with the cut edge made a disk-leaf, is tame. -/
theorem exists_isSurgery_pred_numNodes (htree : G.IsTree) (ha : G.IsAllowable)
    (hn : 2 ≤ G.numNodes) (hs : G.IsSurgery o') :
    ∃ T : GraphClasper o,
      T.IsConnected ∧ T.IsAllowable ∧ T.numNodes + 1 = G.numNodes ∧ T.IsSurgery o' := by
  classical
  obtain ⟨v, hv, j₀, hcut, hfar, hother⟩ := htree.exists_endNode ha hn
  obtain ⟨K, hK, hiff⟩ := G.exists_cutEdge_isSurgery_iff (G.nodeEnd hv j₀).1
  set i₀ := G.nodeEnd hv j₀ with hi₀
  set G' := G.cutEdge i₀.1 hK with hG'
  obtain ⟨A, hA, hvA, hAnode, hself⟩ :
      ∃ (A : Set (Fin G'.numConstituents)) (hA : G'.IsUnionOfComponents A),
        G.cutConstituent (.inl v) ∈ A ∧
        (∀ x ∈ A, G'.kind x = .node → x = G.cutConstituent (.inl v)) ∧
        (G'.restrict hA).IsSurgery o :=
    exists_tame_endPart hK ha hv hcut hfar hother
  obtain ⟨U, f, hf, hU, hsT⟩ := exists_isSurgery_transport_compl hA ((hiff o').2 hs) hself
  set R := G'.restrict hA.compl with hR
  -- the rest is connected, through the other end of the cut edge
  set p := G.cutConstituent (.inl (G.attach (G.farEnd i₀)).1) with hp
  have hvp : ∀ x, x ∉ A → G'.InSameComponent p x := fun x hx => by
    obtain ⟨b, hb⟩ := htree.1.inSameComponent_cutEdge hK i₀.1 x
    rcases Bool.eq_or_eq_not b i₀.2 with rfl | rfl
    · rw [Prod.mk.eta, hi₀, attach_nodeEnd] at hb
      exact absurd ((hA.mem_iff hb).1 hvA) hx
    · exact hb
  have hpA : p ∉ A := fun h => hfar (Sum.inl_injective
    (G.cutConstituent.injective (hAnode p h ((G.cutKind_apply _).trans hcut))))
  let q : Fin R.numConstituents := (G'.restrictConstituent Aᶜ).symm ⟨p, hpA⟩
  have hcon : R.IsConnected := by
    refine ⟨Fin.pos q, fun a b => hA.compl.inSameComponent_restrict ?_⟩
    exact (inSameComponent_symm (hvp _ (G'.restrictConstituent Aᶜ a).2)).trans
      (hvp _ (G'.restrictConstituent Aᶜ b).2)
  have hallow : R.IsAllowable :=
    ⟨fun a => ha.ne_diskLeaf_cutEdge hK i₀.1 _, fun a => ⟨q, hcon.2 a q, by
      show G'.kind (G'.restrictConstituent Aᶜ ((G'.restrictConstituent Aᶜ).symm ⟨p, hpA⟩)) = _
      rw [Equiv.apply_symm_apply]
      exact (G.cutKind_apply _).trans hcut⟩⟩
  refine ⟨R.transport hf hU, R.isConnected_transport hf hU hcon,
    R.isAllowable_transport hf hU hallow, ?_, hsT⟩
  show R.numNodes + 1 = G.numNodes
  rw [← numNodes_cutEdge hK i₀.1]
  let P : Set (Fin G'.numConstituents) := {x | G'.kind x = .node}
  have hv' : G.cutConstituent (.inl v) ∈ P := (G.cutKind_apply (.inl v)).trans hv
  have hPd : P \ {G.cutConstituent (.inl v)} = P ∩ Aᶜ := by
    ext x
    exact ⟨fun h => ⟨h.1, fun hx => h.2 (hAnode x hx h.1)⟩,
      fun h => ⟨h.1, fun hx => h.2 (by rw [show x = G.cutConstituent (.inl v) from hx]; exact hvA)⟩⟩
  have hcard : R.numNodes = (P ∩ Aᶜ).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Equiv.subtypeEquiv (G'.restrictConstituent Aᶜ)
      (p := fun a => R.kind a = .node)
      (q := fun x : (Aᶜ : Set _) => G'.kind x.1 = .node) fun _ => Iff.rfl).trans
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [hcard, ← hPd]
  exact (Set.ncard_sdiff_singleton_add_one hv' P.toFinite).trans (Nat.card_coe_set_eq P).symm

end GraphClasper

end Canon
