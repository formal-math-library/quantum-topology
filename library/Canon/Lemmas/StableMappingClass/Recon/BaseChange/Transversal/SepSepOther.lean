/-
A separating gluing against a split of another type.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Smooth
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.SplitPieces
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Separating
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Strata
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree

/-!
# A separating gluing against a split of another type

The gluing of two blocks and the gluing of a split which is neither that of the blocks nor its
exchange meet along the refinements of either block at whose further node the split appears, once
for each order of its sides.  Off the curves with three or more nodes these pieces are embedded and
disjoint, so with a test germ on each the pull-back of the push-forward is the sum of theirs.

## Main definitions

* `StableMappingClass.Recon.SepPiece h₁ h₂ s`: the pieces; `sepPieceSpace`, `sepPieceGlue`.
* `StableMappingClass.Recon.IsSepPieceMap`: their maps to the space of the split.

## Main results

* `hasSepSepPieces_of_tests`: the pieces of such a split, from test germs.
* `hasSepSepPieces_of_point`: such a split over a block of points.
* `hasSepSepPieces_of_familyAtlases`: both, in atlases of all the spaces.
-/

open Function Set Topology DirectSum AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g₁ n₁ g₂ n₂ : ℕ}

/-- The refinements of either block with an order of the sides of `s` at the further node. -/
abbrev SepPiece (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (s : Split (g₁ + g₂) (n₁ + n₂)) : Type :=
  {i : LegSplit g₁ n₁ 0 1 × Bool // i.1.extendLeft h₂ = if i.2 then s.swap else s} ⊕
    {i : LegSplit g₂ n₂ 0 1 × Bool // i.1.extendRight h₁ = if i.2 then s.swap else s}

variable {h₁ : 2 < 2 * g₁ + (n₁ + 1)} {h₂ : 2 < 2 * g₂ + (n₂ + 1)}
  {s : Split (g₁ + g₂) (n₁ + n₂)}

variable (M) in
/-- The space of a piece. -/
def sepPieceSpace : SepPiece h₁ h₂ s → Type 1
  | .inl i => (M.space i.1.1.genusFst (i.1.1.legs.card + 1) ×
      M.space i.1.1.genusSnd (i.1.1.legsᶜ.card + 1 + 1)) × M.space g₂ (n₂ + 1)
  | .inr i => M.space g₁ (n₁ + 1) × (M.space i.1.1.genusFst (i.1.1.legs.card + 1) ×
      M.space i.1.1.genusSnd (i.1.1.legsᶜ.card + 1 + 1))

instance : ∀ i : SepPiece h₁ h₂ s, TopologicalSpace (sepPieceSpace M i)
  | .inl _ => inferInstanceAs (TopologicalSpace (_ × _))
  | .inr _ => inferInstanceAs (TopologicalSpace (_ × _))

instance [∀ g n, T2Space (M.space g n)] : ∀ i : SepPiece h₁ h₂ s, T2Space (sepPieceSpace M i)
  | .inl _ => inferInstanceAs (T2Space (_ × _))
  | .inr _ => inferInstanceAs (T2Space (_ × _))

instance [∀ g n, CompactSpace (M.space g n)] :
    ∀ i : SepPiece h₁ h₂ s, CompactSpace (sepPieceSpace M i)
  | .inl _ => inferInstanceAs (CompactSpace (_ × _))
  | .inr _ => inferInstanceAs (CompactSpace (_ × _))

variable (M) in
/-- The gluing of a piece to a point of the blocks. -/
def sepPieceGlue : ∀ i : SepPiece h₁ h₂ s,
    C(sepPieceSpace M i, M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))
  | .inl i => (labelGlue M i.1.1.genus_eq (addPoint i.1.1.label)).prodMap (ContinuousMap.id _)
  | .inr i => (ContinuousMap.id _).prodMap (labelGlue M i.1.1.genus_eq (addPoint i.1.1.label))

variable (M) in
/-- The integral over a piece. -/
def sepPieceIntegral : ∀ i : SepPiece h₁ h₂ s, ComplexCohomology (sepPieceSpace M i) →ₗ[ℂ] ℂ
  | .inl i => leftTripleIntegral M i.1.1.genusFst (i.1.1.legs.card + 1) i.1.1.genusSnd
      (i.1.1.legsᶜ.card + 1 + 1) g₂ (n₂ + 1)
  | .inr i => rightTripleIntegral M g₁ (n₁ + 1) i.1.1.genusFst (i.1.1.legs.card + 1)
      i.1.1.genusSnd (i.1.1.legsᶜ.card + 1 + 1)

/-- A point of a refinement of the first block as the two sides of its further node. -/
def leftNode (t : LegSplit g₁ n₁ 0 1)
    (z : (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) ×
      M.space g₂ (n₂ + 1)) : NodeSplit M (g₁ + g₂) (n₁ + n₂) :=
  ⟨t.genusFst, t.legs.card, t.genusSnd + g₂, t.legsᶜ.card + n₂,
    by rw [← Nat.add_assoc, t.genus_eq], blockLeft t.label n₂, z.1.1,
    glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂) rfl rfl (z.1.2, z.2)⟩

/-- A point of a refinement of the second block as the two sides of its further node. -/
def rightNode (t : LegSplit g₂ n₂ 0 1)
    (z : M.space g₁ (n₁ + 1) ×
      (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))) :
    NodeSplit M (g₁ + g₂) (n₁ + n₂) :=
  ⟨t.genusFst, t.legs.card, g₁ + t.genusSnd, n₁ + t.legsᶜ.card,
    by rw [Nat.add_left_comm, t.genus_eq], blockRight n₁ t.label, z.2.1,
    glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card) rfl rfl (z.1, z.2.2)⟩

variable (M) in
/-- The sides of the further node, in the order of the piece. -/
def sepPieceNode : ∀ i : SepPiece h₁ h₂ s, sepPieceSpace M i → NodeSplit M (g₁ + g₂) (n₁ + n₂)
  | .inl i => fun z => (if i.1.2 then NodeSplit.swap else id) (leftNode i.1.1 z)
  | .inr i => fun z => (if i.1.2 then NodeSplit.swap else id) (rightNode i.1.1 z)

variable (M) in
/-- The maps of the pieces into the space of the split: the point of the split with the sides of
the further node. -/
def IsSepPieceMap (η : ∀ i : SepPiece h₁ h₂ s, C(sepPieceSpace M i,
    M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1))) : Prop :=
  ∀ i z, ∃ σ₁ σ₂, NodeSplit.ofSplit s (η i z) = (sepPieceNode M i z).relabel σ₁ σ₂

/-- A point of the blocks as the two sides of their node. -/
private def blockNode (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    NodeSplit M (g₁ + g₂) (n₁ + n₂) :=
  ⟨g₁, n₁, g₂, n₂, rfl, blockLabel rfl, x.1, x.2⟩

private theorem point_blockNode (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    (blockNode x).point = M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) x :=
  DFunLike.congr_fun (labelGlue_blockLabel M (rfl : g₁ + g₂ = g₁ + g₂) rfl) x

private theorem point_ite (b : Bool) {g n : ℕ} (r : NodeSplit M g n) :
    ((if b then NodeSplit.swap else id) r).point = r.point := by
  cases b
  exacts [rfl, NodeSplit.point_swap r]

private theorem leftPiece_blockNode (t : LegSplit g₁ n₁ 0 1)
    (z : (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) ×
      M.space g₂ (n₂ + 1)) (x₁ : M.space g₁ (n₁ + 1)) :
    (blockNode (x₁, z.2)).leftPiece t z.1.1 z.1.2 = leftNode t z :=
  congrArg (fun l => (⟨t.genusFst, t.legs.card, t.genusSnd + g₂, t.legsᶜ.card + n₂,
      by rw [← Nat.add_assoc, t.genus_eq], l, z.1.1,
      glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂) rfl rfl (z.1.2, z.2)⟩ :
        NodeSplit M (g₁ + g₂) (n₁ + n₂)))
    (Equiv.ext fun j => by simp [blockNode, blockLabel]; rfl)

private theorem rightPiece_blockNode (t : LegSplit g₂ n₂ 0 1)
    (z : M.space g₁ (n₁ + 1) ×
      (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))
    (x₂ : M.space g₂ (n₂ + 1)) :
    (blockNode (z.1, x₂)).rightPiece t z.2.1 z.2.2 = rightNode t z :=
  congrArg (fun l => (⟨t.genusFst, t.legs.card, g₁ + t.genusSnd, n₁ + t.legsᶜ.card,
      by rw [Nat.add_left_comm, t.genus_eq], l, z.2.1,
      glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card) rfl rfl (z.1, z.2.2)⟩ :
        NodeSplit M (g₁ + g₂) (n₁ + n₂)))
    (Equiv.ext fun j => by simp [blockNode, blockLabel]; rfl)

private theorem legs_leftNode (t : LegSplit g₁ n₁ 0 1)
    (z : (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) ×
      M.space g₂ (n₂ + 1)) : (leftNode t z).legs = (t.extendLeft h₂).legs :=
  rfl

private theorem legs_rightNode (t : LegSplit g₂ n₂ 0 1)
    (z : M.space g₁ (n₁ + 1) ×
      (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))) :
    (rightNode t z).legs = (t.extendRight h₁).legs :=
  rfl

/-- A split is that of the sides of a point of it. -/
private theorem eq_of_relabel {g n : ℕ} {s s' : Split g n}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} {σ₁ : Equiv.Perm (Fin r.sizeFst)} {σ₂ : Equiv.Perm (Fin r.sizeSnd)}
    (h : NodeSplit.ofSplit s p = r.relabel σ₁ σ₂) (hf : r.genusFst = s'.genusFst)
    (hl : r.legs = s'.legs) : s = s' := by
  have hfst : s.genusFst = s'.genusFst := (congrArg NodeSplit.genusFst h).trans hf
  refine Split.ext hfst ?_ ?_
  · have := s.genus_eq
    have := s'.genus_eq
    omega
  · rw [← hl, ← r.legs_relabel σ₁ σ₂, ← h, NodeSplit.legs_ofSplit]

/-- The same, the sides exchanged. -/
private theorem swap_eq_of_relabel {g n : ℕ} {s s' : Split g n}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} {σ₁ : Equiv.Perm (Fin r.sizeFst)} {σ₂ : Equiv.Perm (Fin r.sizeSnd)}
    (h : NodeSplit.ofSplit s p = r.swap.relabel σ₂ σ₁) (hf : r.genusFst = s'.genusFst)
    (hl : r.legs = s'.legs) : s.swap = s' := by
  have hsnd : s.genusSnd = s'.genusFst := (congrArg NodeSplit.genusSnd h).trans hf
  refine Split.ext hsnd ?_ ?_
  · have := s.genus_eq
    have := s'.genus_eq
    change s.genusFst = s'.genusSnd
    omega
  · change s.legsᶜ = s'.legs
    have := (congrArg NodeSplit.legs h).trans (r.swap.legs_relabel σ₂ σ₁)
    rw [NodeSplit.legs_ofSplit, NodeSplit.legs_swap] at this
    rw [this, compl_compl, hl]

private theorem relabel_swap_of_eq {g n : ℕ} {s : Split g n}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} {σ₁ : Equiv.Perm (Fin r.sizeFst)} {σ₂ : Equiv.Perm (Fin r.sizeSnd)}
    (h : (NodeSplit.ofSplit s p).swap = r.relabel σ₁ σ₂) :
    NodeSplit.ofSplit s p = r.swap.relabel σ₂ σ₁ := by
  rw [← NodeSplit.swap_relabel, ← h, NodeSplit.swap_swap]

variable {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n} (he : IsGluingHomeomorph M e)
include he

/-- The sides of the further node glue to the gluing of the blocks. -/
private theorem point_sepPieceNode (i : SepPiece h₁ h₂ s) (z : sepPieceSpace M i) :
    (sepPieceNode M i z).point =
      M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M i z) := by
  rw [← point_blockNode]
  match i, z with
  | .inl i, z =>
    refine (point_ite _ _).trans ?_
    rw [← leftPiece_blockNode i.1.1 z (labelGlue M i.1.1.genus_eq (addPoint i.1.1.label) z.1)]
    exact he.point_leftPiece _ _ rfl
  | .inr i, z =>
    refine (point_ite _ _).trans ?_
    rw [← rightPiece_blockNode i.1.1 z (labelGlue M i.1.1.genus_eq (addPoint i.1.1.label) z.2)]
    exact he.point_rightPiece _ _ rfl

variable {η : ∀ i : SepPiece h₁ h₂ s, C(sepPieceSpace M i,
    M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1))}

/-- The two ways round a piece. -/
theorem glueSep_sepPieceGlue (hη : IsSepPieceMap M η) (i : SepPiece h₁ h₂ s)
    (z : sepPieceSpace M i) :
    M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) (sepPieceGlue M i z) =
      splitGlue M s (η i z) := by
  obtain ⟨σ₁, σ₂, hσ⟩ := hη i z
  rw [← point_sepPieceNode he, ← NodeSplit.point_relabel _ σ₁ σ₂, ← hσ]
  rfl

/-- **The pieces cover the fibre product**, when the split is not that of the blocks. -/
theorem exists_sepPiece_of_eq (hη : IsSepPieceMap M η)
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    {x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    (hx : M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) x = splitGlue M s p) :
    ∃ i z, η i z = p ∧ sepPieceGlue M i z = x := by
  have hleg : (blockNode x).legs = (Split.ofLabel rfl (blockLabel rfl) h₁ h₂).legs := rfl
  have hfind : ∀ (i : SepPiece h₁ h₂ s) (z : sepPieceSpace M i),
      (∃ σ₁ σ₂, NodeSplit.ofSplit s p = (sepPieceNode M i z).relabel σ₁ σ₂) →
      sepPieceGlue M i z = x → ∃ i z, η i z = p ∧ sepPieceGlue M i z = x := fun i z h hz => by
    obtain ⟨τ₁, τ₂, hτ⟩ := h
    obtain ⟨σ₁, σ₂, hσ⟩ := hη i z
    exact ⟨i, z, NodeSplit.ofSplit_inj_of_relabel hσ hτ, hz⟩
  obtain ⟨x₁, x₂⟩ := x
  rcases he.exists_of_point_eq (s := blockNode (x₁, x₂)) (s' := NodeSplit.ofSplit s p)
      ((point_blockNode (x₁, x₂)).trans hx) with
    ⟨σ₁, σ₂, hσ | hσ⟩ | ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩ | ⟨t, w₁, w₂, hw, σ₁, σ₂, hσ⟩
  · exact absurd (eq_of_relabel hσ rfl hleg) hsB
  · exact absurd (swap_eq_of_relabel (relabel_swap_of_eq hσ) rfl hleg) hsB'
  · have hr : ∀ r, r = leftNode t ((w₁, w₂), x₂) →
        (∃ τ₁ τ₂, NodeSplit.ofSplit s p = r.relabel τ₁ τ₂ ∨
          (NodeSplit.ofSplit s p).swap = r.relabel τ₁ τ₂) →
        ∃ τ₁ τ₂, NodeSplit.ofSplit s p = (leftNode t ((w₁, w₂), x₂)).relabel τ₁ τ₂ ∨
          (NodeSplit.ofSplit s p).swap = (leftNode t ((w₁, w₂), x₂)).relabel τ₁ τ₂ := by
      rintro r rfl h
      exact h
    obtain ⟨σ₁, σ₂, hσ | hσ⟩ := hr _ (leftPiece_blockNode t ((w₁, w₂), x₂) x₁) ⟨σ₁, σ₂, hσ⟩
    · exact hfind (.inl ⟨(t, false), (eq_of_relabel hσ rfl (legs_leftNode t _)).symm⟩)
        ((w₁, w₂), x₂) ⟨σ₁, σ₂, hσ⟩ (Prod.ext hw rfl)
    · exact hfind (.inl ⟨(t, true),
        (swap_eq_of_relabel (relabel_swap_of_eq hσ) rfl (legs_leftNode t _)).symm⟩)
        ((w₁, w₂), x₂) ⟨σ₂, σ₁, relabel_swap_of_eq hσ⟩ (Prod.ext hw rfl)
  · have hr : ∀ r, r = rightNode t (x₁, (w₁, w₂)) →
        (∃ τ₁ τ₂, NodeSplit.ofSplit s p = r.relabel τ₁ τ₂ ∨
          (NodeSplit.ofSplit s p).swap = r.relabel τ₁ τ₂) →
        ∃ τ₁ τ₂, NodeSplit.ofSplit s p = (rightNode t (x₁, (w₁, w₂))).relabel τ₁ τ₂ ∨
          (NodeSplit.ofSplit s p).swap = (rightNode t (x₁, (w₁, w₂))).relabel τ₁ τ₂ := by
      rintro r rfl h
      exact h
    obtain ⟨σ₁, σ₂, hσ | hσ⟩ := hr _ (rightPiece_blockNode t (x₁, (w₁, w₂)) x₂) ⟨σ₁, σ₂, hσ⟩
    · exact hfind (.inr ⟨(t, false), (eq_of_relabel hσ rfl (legs_rightNode t _)).symm⟩)
        (x₁, (w₁, w₂)) ⟨σ₁, σ₂, hσ⟩ (Prod.ext rfl hw)
    · exact hfind (.inr ⟨(t, true),
        (swap_eq_of_relabel (relabel_swap_of_eq hσ) rfl (legs_rightNode t _)).symm⟩)
        (x₁, (w₁, w₂)) ⟨σ₂, σ₁, relabel_swap_of_eq hσ⟩ (Prod.ext rfl hw)

/-- Two refinements of a block with one glued curve of smooth sides are one. -/
private theorem eq_of_labelGlue_addPoint {g n : ℕ} {t t' : LegSplit g n 0 1}
    {w : M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)}
    {w' : M.space t'.genusFst (t'.legs.card + 1) × M.space t'.genusSnd (t'.legsᶜ.card + 1 + 1)}
    (hw₁ : moduliNodes (e _ _ w.1) = 0) (hw₂ : moduliNodes (e _ _ w.2) = 0)
    (heq : labelGlue M t.genus_eq (addPoint t.label) w =
      labelGlue M t'.genus_eq (addPoint t'.label) w') : t = t' := by
  let r : NodeSplit M g (n + 1) :=
    ⟨_, _, _, _, t.genus_eq, addPoint t.label, w.1, w.2⟩
  let r' : NodeSplit M g (n + 1) :=
    ⟨_, _, _, _, t'.genus_eq, addPoint t'.label, w'.1, w'.2⟩
  have hlegs : ∀ u : LegSplit g n 0 1, ∀ j : Fin (n + 1),
      (∃ i, addPoint u.label (Sum.inl i) = j) ↔ ∃ k ∈ u.legs, k.castSucc = j := fun u j => by
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨u.label (Sum.inl i), Finset.orderEmbOfFin_mem _ rfl i, (addPoint_inl_apply _ i).symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i | i, rfl⟩ := u.label.surjective k
      · exact ⟨i, addPoint_inl_apply _ i⟩
      · exact absurd hk (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ rfl i))
  have hlast : ∀ u : LegSplit g n 0 1, ¬ ∃ i, addPoint u.label (Sum.inl i) = Fin.last n :=
    fun u ⟨i, hi⟩ => by
      rw [addPoint_inl_apply] at hi
      exact (Fin.castSucc_lt_last _).ne hi
  have hmem : ∀ (v : NodeSplit M g (n + 1)) j, j ∈ v.legs ↔ ∃ i, v.label (Sum.inl i) = j :=
    fun v j => by simp [NodeSplit.legs]
  rcases he.exists_of_point_eq (s := r) (s' := r') heq with
    ⟨σ₁, σ₂, hσ | hσ⟩ | ⟨u, v₁, v₂, hv, -⟩ | ⟨u, v₁, v₂, hv, -⟩
  · have hf : t'.genusFst = t.genusFst := congrArg NodeSplit.genusFst hσ
    have hl : r'.legs = r.legs := (congrArg NodeSplit.legs hσ).trans (r.legs_relabel _ _)
    refine LegSplit.ext hf.symm ?_ (Finset.ext fun k => ?_)
    · have := t.genus_eq
      have := t'.genus_eq
      omega
    · have h := ((hmem r' k.castSucc).symm.trans (hl ▸ Iff.rfl)).trans (hmem r k.castSucc)
      rw [show r'.label = addPoint t'.label from rfl, show r.label = addPoint t.label from rfl,
        hlegs, hlegs] at h
      simpa using h.symm
  · have hl : r'.legsᶜ = r.legs := by
      rw [← NodeSplit.legs_swap]
      exact (congrArg NodeSplit.legs hσ).trans (r.legs_relabel _ _)
    exact absurd ((hmem r (Fin.last n)).1 (hl ▸ Finset.mem_compl.2
      fun h => hlast t' ((hmem r' _).1 h))) (hlast t)
  · exact absurd hw₁ (by
      rw [show w.1 = labelGlue M u.genus_eq (addPoint u.label) (v₁, v₂) from hv.symm,
        he.moduliNodes_labelGlue]
      omega)
  · exact absurd hw₂ (by
      rw [show w.2 = labelGlue M u.genus_eq (addPoint u.label) (v₁, v₂) from hv.symm,
        he.moduliNodes_labelGlue]
      omega)

/-- Off three or more nodes the sides of a piece of the first block are smooth. -/
private theorem smooth_left (t : LegSplit g₁ n₁ 0 1)
    (z : (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) ×
      M.space g₂ (n₂ + 1))
    (h : moduliNodes (e _ _ (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)
      (labelGlue M t.genus_eq (addPoint t.label) z.1, z.2))) < 3) :
    moduliNodes (e _ _ z.1.1) = 0 ∧ moduliNodes (e _ _ z.1.2) = 0 ∧
      moduliNodes (e _ _ z.2) = 0 := by
  rw [he.moduliNodes_glueSep, he.moduliNodes_labelGlue] at h
  dsimp only at h
  exact ⟨by omega, by omega, by omega⟩

/-- Off three or more nodes the sides of a piece of the second block are smooth. -/
private theorem smooth_right (t : LegSplit g₂ n₂ 0 1)
    (z : M.space g₁ (n₁ + 1) ×
      (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))
    (h : moduliNodes (e _ _ (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)
      (z.1, labelGlue M t.genus_eq (addPoint t.label) z.2))) < 3) :
    moduliNodes (e _ _ z.1) = 0 ∧ moduliNodes (e _ _ z.2.1) = 0 ∧
      moduliNodes (e _ _ z.2.2) = 0 := by
  rw [he.moduliNodes_glueSep, he.moduliNodes_labelGlue] at h
  dsimp only at h
  exact ⟨by omega, by omega, by omega⟩

/-- The side with the node of the blocks has a node. -/
private theorem moduliNodes_snd_leftNode (t : LegSplit g₁ n₁ 0 1)
    (z : (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) ×
      M.space g₂ (n₂ + 1)) : moduliNodes (e _ _ (leftNode t z).snd) ≠ 0 := fun h =>
  Nat.succ_ne_zero _
    (((he.moduliNodes_relabel _ _).trans (he.moduliNodes_glueSep _ _ _)).symm.trans h)

/-- The same for a refinement of the second block. -/
private theorem moduliNodes_snd_rightNode (t : LegSplit g₂ n₂ 0 1)
    (z : M.space g₁ (n₁ + 1) ×
      (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))) :
    moduliNodes (e _ _ (rightNode t z).snd) ≠ 0 := fun h =>
  Nat.succ_ne_zero _ ((he.moduliNodes_glueSep _ _ _).symm.trans h)

/-- The first side has the nodes of the sides it comes from. -/
private theorem moduliNodes_fst_of_relabel {g n : ℕ} {s : Split g n}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} {σ₁ : Equiv.Perm (Fin r.sizeFst)} {σ₂ : Equiv.Perm (Fin r.sizeSnd)}
    (h : NodeSplit.ofSplit s p = r.relabel σ₁ σ₂) :
    moduliNodes (e _ _ p.1) = moduliNodes (e _ _ r.fst) :=
  (congrArg (fun v : NodeSplit M g n => moduliNodes (e _ _ v.fst)) h).trans
    (he.moduliNodes_relabel _ _)

/-- The order of the sides can be seen from the nodes of the first side. -/
private theorem bool_eq_of_relabel {g n : ℕ} {s : Split g n}
    {p : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)}
    {r : NodeSplit M g n} (hfst : moduliNodes (e _ _ r.fst) = 0)
    (hsnd : moduliNodes (e _ _ r.snd) ≠ 0) {b b' : Bool}
    (h : ∃ σ₁ σ₂, NodeSplit.ofSplit s p = ((if b then NodeSplit.swap else id) r).relabel σ₁ σ₂)
    (h' : ∃ σ₁ σ₂, NodeSplit.ofSplit s p = ((if b' then NodeSplit.swap else id) r).relabel σ₁ σ₂) :
    b = b' := by
  have key : ∀ c : Bool,
      (∃ σ₁ σ₂, NodeSplit.ofSplit s p = ((if c then NodeSplit.swap else id) r).relabel σ₁ σ₂) →
      (moduliNodes (e _ _ p.1) = 0 ↔ c = false) := by
    rintro c ⟨σ₁, σ₂, hc⟩
    rw [moduliNodes_fst_of_relabel he hc]
    cases c
    · exact iff_of_true hfst rfl
    · exact iff_of_false hsnd (by decide)
  have := (key b h).symm.trans (key b' h')
  cases b <;> cases b' <;> simp_all

/-- **The pieces are embedded and disjoint** off the curves with three or more nodes. -/
theorem sepPiece_eq_of_eq (hη : IsSepPieceMap M η) (i j : SepPiece h₁ h₂ s)
    (z : sepPieceSpace M i) (z' : sepPieceSpace M j)
    (h : moduliNodes (e _ _ (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)
      (sepPieceGlue M i z))) < 3)
    (hηz : η j z' = η i z) (hqz : sepPieceGlue M j z' = sepPieceGlue M i z) :
    (⟨j, z'⟩ : Σ i, sepPieceSpace M i) = ⟨i, z⟩ := by
  obtain ⟨⟨t, b⟩, ht⟩ | ⟨⟨t, b⟩, ht⟩ := i <;> obtain ⟨⟨t', b'⟩, ht'⟩ | ⟨⟨t', b'⟩, ht'⟩ := j
  · obtain ⟨hn₁, hn₂, -⟩ := smooth_left he t z h
    have hw : labelGlue M t.genus_eq (addPoint t.label) z.1 =
        labelGlue M t'.genus_eq (addPoint t'.label) z'.1 := (congrArg Prod.fst hqz).symm
    obtain rfl : t = t' := eq_of_labelGlue_addPoint he hn₁ hn₂ hw
    obtain rfl : z' = z := Prod.ext
      (he.labelGlue_eq_of_notMem_boundary (Or.inl (Nat.succ_ne_zero _))
      (he.moduliNodes_eq_zero_iff.1 hn₁) (he.moduliNodes_eq_zero_iff.1 hn₂) hw)
      (congrArg Prod.snd hqz :)
    obtain rfl : b = b' := bool_eq_of_relabel he (r := leftNode t z') hn₁
        (moduliNodes_snd_leftNode he t z')
      (hη (.inl ⟨(t, b), ht⟩) z') (hηz ▸ hη (.inl ⟨(t, b'), ht'⟩) z')
    rfl
  · rw [← hqz] at h
    obtain ⟨hn₁, -⟩ := smooth_right he t' z' h
    have hw : moduliNodes (e _ _ z'.1) =
        moduliNodes (e _ _ (labelGlue M t.genus_eq (addPoint t.label) z.1)) :=
      congrArg (fun w => moduliNodes (e _ _ w)) (congrArg Prod.fst hqz)
    exact absurd ((he.moduliNodes_labelGlue _ _ _).symm.trans (hw.symm.trans hn₁))
      (Nat.succ_ne_zero _)
  · obtain ⟨hn₁, -⟩ := smooth_right he t z h
    have hw : moduliNodes (e _ _ (labelGlue M t'.genus_eq (addPoint t'.label) z'.1)) =
        moduliNodes (e _ _ z.1) :=
      congrArg (fun w => moduliNodes (e _ _ w)) (congrArg Prod.fst hqz)
    exact absurd ((he.moduliNodes_labelGlue _ _ _).symm.trans (hw.trans hn₁))
      (Nat.succ_ne_zero _)
  · obtain ⟨-, hn₁, hn₂⟩ := smooth_right he t z h
    have hw : labelGlue M t.genus_eq (addPoint t.label) z.2 =
        labelGlue M t'.genus_eq (addPoint t'.label) z'.2 := (congrArg Prod.snd hqz).symm
    obtain rfl : t = t' := eq_of_labelGlue_addPoint he hn₁ hn₂ hw
    obtain rfl : z' = z := Prod.ext (congrArg Prod.fst hqz :)
      (he.labelGlue_eq_of_notMem_boundary (Or.inl (Nat.succ_ne_zero _))
      (he.moduliNodes_eq_zero_iff.1 hn₁) (he.moduliNodes_eq_zero_iff.1 hn₂) hw)
    obtain rfl : b = b' := bool_eq_of_relabel he (r := rightNode t z') hn₁
        (moduliNodes_snd_rightNode he t z')
      (hη (.inr ⟨(t, b), ht⟩) z') (hηz ▸ hη (.inr ⟨(t, b'), ht'⟩) z')
    rfl

omit he in
/-- **Maps of the pieces exist**, and pull a pair family back to its classes of the pieces. -/
theorem exists_isSepPieceMap (Y : ∀ a k b l, a + b = g₁ + g₂ → (Fin k ⊕ Fin l ≃ Fin (n₁ + n₂)) →
      ComplexCohomology (M.space a (k + 1) × M.space b (l + 1)))
    (hY : IsPairFamily M Y) :
    ∃ η : ∀ i : SepPiece h₁ h₂ s, C(sepPieceSpace M i,
        M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)),
      IsSepPieceMap M η ∧
      (∀ i : {i : LegSplit g₁ n₁ 0 1 × Bool // i.1.extendLeft h₂ = if i.2 then s.swap else s},
        ComplexCohomology.pullback (η (.inl i))
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
        ComplexCohomology.pullback
          (((ContinuousMap.id _).prodMap
              (glueSepLeft M (n₁ := i.1.1.legsᶜ.card) (n₂ := n₂)
                (rfl : i.1.1.genusSnd + g₂ = i.1.1.genusSnd + g₂) rfl)).comp
            ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
          (Y i.1.1.genusFst i.1.1.legs.card (i.1.1.genusSnd + g₂) (i.1.1.legsᶜ.card + n₂)
            (by rw [← Nat.add_assoc, i.1.1.genus_eq]) (blockLeft i.1.1.label n₂))) ∧
      ∀ i : {i : LegSplit g₂ n₂ 0 1 × Bool // i.1.extendRight h₁ = if i.2 then s.swap else s},
        ComplexCohomology.pullback (η (.inr i))
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)) =
        ComplexCohomology.pullback
          ((((ContinuousMap.id _).prodMap
              (glueSepRight M (n₁ := n₁) (n₂ := i.1.1.legsᶜ.card)
                (rfl : g₁ + i.1.1.genusSnd = g₁ + i.1.1.genusSnd) rfl))).comp
            ⟨fun x : M.space g₁ (n₁ + 1) × (M.space i.1.1.genusFst (i.1.1.legs.card + 1) ×
                M.space i.1.1.genusSnd (i.1.1.legsᶜ.card + 2)) => (x.2.1, x.1, x.2.2),
              (continuous_fst.comp continuous_snd).prodMk
                (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
          (Y i.1.1.genusFst i.1.1.legs.card (g₁ + i.1.1.genusSnd) (n₁ + i.1.1.legsᶜ.card)
            (by rw [Nat.add_left_comm, i.1.1.genus_eq]) (blockRight n₁ i.1.1.label)) := by
  choose TL hTL hTL' using fun i : {i : LegSplit g₁ n₁ 0 1 × Bool //
      i.1.extendLeft h₂ = if i.2 then s.swap else s} => exists_splitMap (M := M)
    (show i.1.1.genusFst + (i.1.1.genusSnd + g₂) = g₁ + g₂ by
      rw [← Nat.add_assoc, i.1.1.genus_eq])
    (blockLeft i.1.1.label n₂) i.1.1.stable_fst (by have := i.1.1.stable_snd; omega) s i.1.2 i.2
  choose TR hTR hTR' using fun i : {i : LegSplit g₂ n₂ 0 1 × Bool //
      i.1.extendRight h₁ = if i.2 then s.swap else s} => exists_splitMap (M := M)
    (show i.1.1.genusFst + (g₁ + i.1.1.genusSnd) = g₁ + g₂ by
      rw [Nat.add_left_comm, i.1.1.genus_eq])
    (blockRight n₁ i.1.1.label) i.1.1.stable_fst (by have := i.1.1.stable_snd; omega) s i.1.2 i.2
  refine ⟨fun i => match i with
    | .inl i => (TL i).comp (((ContinuousMap.id _).prodMap (glueSepLeft M rfl rfl)).comp
        ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
    | .inr i => (TR i).comp (((ContinuousMap.id _).prodMap (glueSepRight M rfl rfl)).comp
        ⟨fun x => (x.2.1, x.1, x.2.2), (continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩), ?_, fun i => ?_,
    fun i => ?_⟩
  · rintro (i | i) z
    · exact hTL' i (z.1.1, glueSepLeft M rfl rfl (z.1.2, z.2))
    · exact hTR' i (z.2.1, glueSepRight M rfl rfl (z.1, z.2.2))
  · rw [← hTL i Y hY]
    exact (singularCohomologyRingMap_map ℂ (TL i) _ _).symm
  · rw [← hTR i Y hY]
    exact (singularCohomologyRingMap_map ℂ (TR i) _ _).symm

omit he in
open scoped Classical in
/-- The sum over the orders of the sides. -/
private theorem sum_bool {T : Type} [Fintype T] {A : Type*} [AddCommGroup A] [Module ℂ A]
    (x : T → Split (g₁ + g₂) (n₁ + n₂)) (f : T → A) :
    ∑ i : {i : T × Bool // x i.1 = if i.2 then s.swap else s}, f i.1.1 =
      ∑ t, ((if x t = s then 1 else 0) + (if x t = s.swap then 1 else 0) : ℂ) • f t := by
  rw [← Finset.sum_subtype (Finset.univ.filter
    fun i : T × Bool => x i.1 = if i.2 then s.swap else s) (fun i => by simp) fun i => f i.1,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, add_smul, add_comm]
  simp [ite_smul]

open scoped Classical in
/-- **A separating gluing against a split of another type**, from test germs on the pieces. -/
theorem hasSepSepPieces_of_tests (hM : M.IsDeligneMumford) [∀ g n, T2Space (M.space g n)]
    [∀ g n, CompactSpace (M.space g n)]
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂) {dX dY dP m : ℕ}
    (hdY : dY = 3 * (g₁ + g₂) + (n₁ + n₂) - 3) (hdX : dX + 1 = dY) (hdP : dP + 1 = dY)
    (hm : m + 2 = dY) {wY : M.space (g₁ + g₂) (n₁ + n₂) → ℕ}
    {cY : M.space (g₁ + g₂) (n₁ + n₂) → OrbifoldChart dY (M.space (g₁ + g₂) (n₁ + n₂))}
    (hY : IsOrbifoldAtlas wY cY) (hYI : hY.integral = M.integral (g₁ + g₂) (n₁ + n₂))
    {wX : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) → ℕ}
    {cX : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) →
      OrbifoldChart dX (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hX : IsOrbifoldAtlas wX cX) (hXI : hX.integral = pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    {wP : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1) → ℕ}
    {cP : M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1) →
      OrbifoldChart dP
        (M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1))}
    (hP : IsOrbifoldAtlas wP cP)
    (hPI : hP.integral =
      pairIntegral M s.genusFst (s.legs.card + 1) s.genusSnd (s.legsᶜ.card + 1))
    {wZ : ∀ i : SepPiece h₁ h₂ s, sepPieceSpace M i → ℕ}
    {cZ : ∀ i : SepPiece h₁ h₂ s, sepPieceSpace M i → OrbifoldChart m (sepPieceSpace M i)}
    (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)) (hZI : ∀ i, (hZ i).integral = sepPieceIntegral M i)
    (htest : ∀ η, IsSepPieceMap M η → ∀ i, HasUnitTest hX hY hP hZ
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom (splitGlue M s)
      (fun i => (η i).prodMk (sepPieceGlue M i))
      (threeNodeSet (e (g₁ + g₂) (n₁ + n₂))
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom) i) :
    HasSepSepPieces M h₁ h₂ s := by
  intro Y hYf γ₁ γ₂ hγ₁ hγ₂
  have hgn : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
  obtain ⟨η, hη, hηL, hηR⟩ := exists_isSepPieceMap (h₁ := h₁) (h₂ := h₂) (s := s) Y hYf
  have := connectedSpace_space hM hgn
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have hconn : ∀ i : SepPiece h₁ h₂ s, ConnectedSpace (sepPieceSpace M i) := by
    rintro (⟨⟨t, b⟩, ht⟩ | ⟨⟨t, b⟩, ht⟩) <;>
    · have := connectedSpace_space hM (g := t.genusFst) (n := t.legs.card + 1)
        (by have := t.stable_fst; omega)
      have := connectedSpace_space hM (g := t.genusSnd) (n := t.legsᶜ.card + 1 + 1)
        (by have := t.stable_snd; omega)
      exact inferInstanceAs (ConnectedSpace (_ × _))
  have hβ : IsPushforward (splitGlue M s) hP.integral hY.integral
      (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))
      (splitPush M s (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq
        (splitLabel s))) := by
    rw [hPI, hYI]
    exact isPushforward_pushMap (exists_labelPush_space hM _ _ _ _ _ _ s.genus_eq (splitLabel s)
      s.stable_fst s.stable_snd) _
  have hγ : ∀ i, IsPushforward (sepPieceGlue M i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (η i)
        (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s)))
      (Sum.elim (fun j => γ₁ j.1.1) (fun j => γ₂ j.1.1) i) := by
    rintro (i | i) <;> rw [hZI, hXI]
    · rw [hηL i]
      exact hγ₁ i.1.1
    · rw [hηR i]
      exact hγ₂ i.1.1
  rw [if_neg hsB, if_neg hsB', add_zero, neg_zero, zero_smul, zero_add]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (sum_bool (s := s) (fun t : LegSplit g₁ n₁ 0 1 => t.extendLeft h₂) γ₁)
    (sum_bool (s := s) (fun t : LegSplit g₂ n₂ 0 1 => t.extendRight h₁) γ₂))
  refine Eq.trans ?_ ((finsum_eq_sum_of_fintype
    (Sum.elim (fun j => γ₁ j.1.1) (fun j => γ₂ j.1.1) : SepPiece h₁ h₂ s → _)).trans
      (Fintype.sum_sum_type _))
  have hcov : ∀ x p, M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂) x =
      splitGlue M s p → ∃ i z, η i z = p ∧ sepPieceGlue M i z = x := fun _ _ =>
    exists_sepPiece_of_eq he hη hsB hsB'
  have hκ := hY.integral_prod hX
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · have : ∀ i, Subsingleton (sepPieceSpace M i) := fun i => by
      subst hm0
      exact (hZ i).subsingleton_of_dim_zero
    exact pullback_eq_sum_of_tests_points hX hY hP hZ (fun i => (hconn i).toNonempty.some)
      (by omega) (by omega) hm0 hκ (by omega) hcov
      (fun i T hT => by
        obtain ⟨c, v, hc, ⟨N, hN, -, hk⟩, h⟩ := htest η hη i T hT
        exact ⟨c, v, hc, ⟨N, hN, fun z hz => hz.2.elim, hk⟩, h⟩) hβ hγ
  · have hfinξ := fun y => he.finite_fibre_glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂)
      (rfl : g₁ + g₂ = g₁ + g₂) (rfl : n₁ + n₂ = n₁ + n₂) y
    refine pullback_eq_sum_of_tests hX hY hP hZ (by omega) (by omega) (by omega) hκ (by omega)
      (fun i z => glueSep_sepPieceGlue he hη i z) hcov (isClosed_threeNodeSet _ _ hgn)
      (fun i j z z' hz h₁' h₂' => sepPiece_eq_of_eq he hη i j z z' (not_le.1 hz) h₁' h₂')
      (exists_cover_fibreSet_threeNodeSet hgn (by omega) (by omega) hfinξ
        fun y => he.finite_fibre_labelGlue s.genus_eq (splitLabel s) y)
      (fun i => exists_cover_preimage_threeNodeSet hgn (by omega) (by omega) hfinξ ?_)
      (htest η hη) hβ hγ
    match i with
    | .inl i => exact finite_fibre_prodMap_id fun y => he.finite_fibre_labelGlue _ _ y
    | .inr i => exact finite_fibre_id_prodMap fun y => he.finite_fibre_labelGlue _ _ y

omit he in
open scoped Classical in
/-- **A split over a block of points**: there are no pieces and the pull-back vanishes. -/
theorem hasSepSepPieces_of_point (hM : M.IsDeligneMumford)
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hd : 3 * (g₁ + g₂) + (n₁ + n₂) ≤ 4) : HasSepSepPieces M h₁ h₂ s := by
  intro Y _ γ₁ γ₂ _ _
  obtain ⟨e₁, e₂, e₃, e₄⟩ : g₁ = 0 ∧ g₂ = 0 ∧ n₁ = 2 ∧ n₂ = 2 := by omega
  have hcount : ∀ {g n : ℕ}, g = 0 → n = 2 → IsEmpty (LegSplit g n 0 1) := fun hg hn => ⟨fun t => by
    have := t.stable_fst
    have := t.stable_snd
    have := t.genus_eq
    have := Finset.card_add_card_compl t.legs
    simp only [Fintype.card_fin] at this
    omega⟩
  have := hcount e₁ e₃
  have := hcount e₂ e₄
  rw [if_neg hsB, if_neg hsB', add_zero, neg_zero, zero_smul, zero_add, Fintype.sum_empty,
    Fintype.sum_empty, add_zero]
  subst e₁ e₂ e₃ e₄
  have := subsingleton_space_zero_three hM
  have hsum := s.card_add_card_compl
  have hs₁ := s.stable_fst
  have hs₂ := s.stable_snd
  have hs₀ := s.genus_eq
  generalize Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s) = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | of k a =>
    have h : IsPureDegree (k + 2) (splitPush M s (DirectSum.of _ k a)) :=
      isPureDegree_of_isPushforward (dX := 0) (dY := 2) (by omega)
        (fun l x hl => pairIntegral_of_ne hM hs₁ hs₂ (by omega) ⟨x, rfl⟩)
        (fun l x hl => integral_eq_zero_of_ne hM (by omega) l (by omega) _ ⟨x, rfl⟩)
        (fun _ => eq_zero_of_integral_mul hM (by omega)) ⟨a, rfl⟩
        (isPushforward_pushMap (exists_labelPush_space hM _ _ _ _ _ _ s.genus_eq (splitLabel s)
          hs₁ hs₂) _)
    obtain ⟨b, hb⟩ := h.pullback
      (M.glueSep (g₁ := 0) (g₂ := 0) rfl (rfl : 2 + 2 = 2 + 2)).hom
    have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ)
      (X := M.space 0 (2 + 1) × M.space 0 (2 + 1)) (show k + 2 ≠ 0 by omega)
    rw [hb, Subsingleton.elim b 0, map_zero]

section FamilyAtlases

variable [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]
  (A : FamilyAtlases M e)

omit he in
/-- The dimension of a piece. -/
theorem sepPiece_dim (i : SepPiece h₁ h₂ s) {m : ℕ}
    (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3) :
    match i with
    | .inl i => 3 * i.1.1.genusFst + (i.1.1.legs.card + 1) - 3 +
        (3 * i.1.1.genusSnd + (i.1.1.legsᶜ.card + 1 + 1) - 3) + (3 * g₂ + (n₂ + 1) - 3) = m
    | .inr i => 3 * g₁ + (n₁ + 1) - 3 + (3 * i.1.1.genusFst + (i.1.1.legs.card + 1) - 3 +
        (3 * i.1.1.genusSnd + (i.1.1.legsᶜ.card + 1 + 1) - 3)) = m := by
  obtain ⟨⟨t, b⟩, _⟩ | ⟨⟨t, b⟩, _⟩ := i <;>
  · have := t.genus_eq
    have := t.stable_fst
    have := t.stable_snd
    have := Finset.card_add_card_compl t.legs
    simp only [Fintype.card_fin] at this ⊢
    omega

/-- The weights of the pieces. -/
def sepPieceWeight : ∀ i : SepPiece h₁ h₂ s, sepPieceSpace M i → ℕ
  | .inl _ => fun z => A.pairWeight _ _ _ _ z.1 * A.weight _ _ z.2
  | .inr _ => fun z => A.weight _ _ z.1 * A.pairWeight _ _ _ _ z.2

/-- The charts of the pieces, in their common dimension. -/
def sepPieceChart {m : ℕ} (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3) :
    ∀ i : SepPiece h₁ h₂ s, sepPieceSpace M i → OrbifoldChart m (sepPieceSpace M i)
  | .inl i => fun z => sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inl i) hm ▸
      (A.pairChart rfl z.1).prod (A.chart _ _ z.2)
  | .inr i => fun z => sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inr i) hm ▸
      (A.chart _ _ z.1).prod (A.pairChart rfl z.2)

omit he in
/-- They are atlases. -/
theorem isAtlas_sepPieceChart {m : ℕ} (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3)
    (i : SepPiece h₁ h₂ s) : IsOrbifoldAtlas (sepPieceWeight A i) (sepPieceChart A hm i) := by
  match i with
  | .inl i =>
    have hdim := sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inl i) hm
    subst hdim
    exact (A.isAtlas_pairChart rfl).prod (A.isAtlas _ _)
  | .inr i =>
    have hdim := sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inr i) hm
    subst hdim
    exact (A.isAtlas _ _).prod (A.isAtlas_pairChart rfl)

omit he in
/-- Their integrals are those over the triples. -/
theorem integral_sepPieceChart (hM : M.IsDeligneMumford) {m : ℕ}
    (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3) (i : SepPiece h₁ h₂ s) :
    (isAtlas_sepPieceChart A hm i).integral = sepPieceIntegral M i := by
  match i with
  | .inl i =>
    have hdim := sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inl i) hm
    subst hdim
    have hs₁ : 2 < 2 * i.1.1.genusFst + (i.1.1.legs.card + 1) := i.1.1.stable_fst
    have hs₂ : 2 < 2 * i.1.1.genusSnd + (i.1.1.legsᶜ.card + 1 + 1) := i.1.1.stable_snd
    have := connectedSpace_space hM hs₁
    have := connectedSpace_space hM hs₂
    have := connectedSpace_space hM h₂
    exact integral_prod_eq_leftTripleIntegral hM hs₁ hs₂ (A.integral_eq _ _ hs₁)
      (A.integral_eq _ _ hs₂) (A.integral_eq _ _ h₂)
  | .inr i =>
    have hdim := sepPiece_dim (h₁ := h₁) (h₂ := h₂) (s := s) (.inr i) hm
    subst hdim
    have hs₁ : 2 < 2 * i.1.1.genusFst + (i.1.1.legs.card + 1) := i.1.1.stable_fst
    have hs₂ : 2 < 2 * i.1.1.genusSnd + (i.1.1.legsᶜ.card + 1 + 1) := i.1.1.stable_snd
    have := connectedSpace_space hM hs₁
    have := connectedSpace_space hM hs₂
    have := connectedSpace_space hM h₁
    exact integral_prod_eq_rightTripleIntegral hM h₁ hs₁ (A.integral_eq _ _ h₁)
      (A.integral_eq _ _ hs₁) (A.integral_eq _ _ hs₂)

/-- **A separating gluing against a split of another type**, in atlases of all the spaces. -/
theorem hasSepSepPieces_of_familyAtlases (hM : M.IsDeligneMumford)
    (hsB : s ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (hsB' : s.swap ≠ Split.ofLabel rfl (blockLabel rfl) h₁ h₂)
    (htest : ∀ m (hm : m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3)
      (η : ∀ i : SepPiece h₁ h₂ s, C(sepPieceSpace M i,
        M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1))),
      IsSepPieceMap M η → ∀ i, HasUnitTest
        (A.isAtlas_pairChart (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂ + 1) rfl)
        (A.isAtlas (g₁ + g₂) (n₁ + n₂))
        (A.isAtlas_pairChart (g₁ := s.genusFst) (n₁ := s.legs.card + 1) (g₂ := s.genusSnd)
          (n₂ := s.legsᶜ.card + 1) rfl)
        (fun j => isAtlas_sepPieceChart A hm j)
        (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom (splitGlue M s)
        (fun j => (η j).prodMk (sepPieceGlue M j))
        (threeNodeSet (e (g₁ + g₂) (n₁ + n₂))
          (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom) i) :
    HasSepSepPieces M h₁ h₂ s := by
  by_cases hd : 3 * (g₁ + g₂) + (n₁ + n₂) ≤ 4
  · exact hasSepSepPieces_of_point hM hsB hsB' hd
  have := s.genus_eq
  have := s.stable_fst
  have := s.stable_snd
  have := s.card_add_card_compl
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = 3 * (g₁ + g₂) + (n₁ + n₂) - 3 :=
    ⟨3 * (g₁ + g₂) + (n₁ + n₂) - 3 - 2, by omega⟩
  exact hasSepSepPieces_of_tests he hM hsB hsB' rfl (by omega) (by omega) hm
    (A.isAtlas _ _) (A.integral_eq _ _ (by omega))
    (A.isAtlas_pairChart rfl) (A.integral_pairChart rfl hM h₁ h₂)
    (A.isAtlas_pairChart rfl) (A.integral_pairChart rfl hM s.stable_fst s.stable_snd)
    (fun i => isAtlas_sepPieceChart A hm i) (fun i => integral_sepPieceChart A hM hm i)
    (htest m hm)

end FamilyAtlases

end StableMappingClass.Recon
