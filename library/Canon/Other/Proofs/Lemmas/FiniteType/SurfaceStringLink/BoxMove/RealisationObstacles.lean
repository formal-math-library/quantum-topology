import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.LeafSubstitution
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingUnique
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle

/-!
# Realised braids and obstacles

A word is realised when surgery on a strict tree in the box, with a disk-leaf at each slot, turns
the slots into the strands of the word moved by a diffeomorphism fixed outside the box. Reading
the disk-leaves at the obstacles as leaves gives a tree off the obstacles whose surgery makes an
insertion of the braid with these obstacles.

## Main definitions

* `Canon.SlabTangle.IsRealised`

## Main results

* `Canon.SlabTangle.IsRealised.exists_insertion`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SlabTangle

open Clasper

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

theorem isClosed_slot (p : Fin N) : IsClosed (slot p) := by
  refine (isCompact_Icc.image ?_).isClosed
  exact ((BraidWord.contDiff_strand ([] : BraidWord N) p).continuous)

/-- Surgery on a strict tree with at least `k` nodes in the box, simple for the slots with one
disk-leaf at each, crossed within the hole of a leaf, turns the slots into the strands of `w`
moved by a diffeomorphism fixed outside the box. -/
def IsRealised (k : ℕ) (w : BraidWord N) : Prop :=
  ∃ (T : GraphClasper (standardOrientation 3)) (leaf : Fin N → Fin T.numConstituents)
    (ψ : V → V) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V),
    T.IsTree ∧ T.IsStrict ∧ k ≤ T.numNodes ∧ T.region ⊆ interior (slotBox N) ∧
    T.IsSimpleFor (⋃ p : Fin N, slot p) ∧ (∀ p, T.kind (leaf p) = .diskLeaf) ∧
    (∀ v, T.kind v = .diskLeaf → ∃ p, leaf p = v) ∧
    (∀ p, (∃ x ∈ Clasper.slab, T.constituentChart (leaf p) x ∈ slot p) ∧
      ∀ q, ∀ x ∈ Clasper.slab, T.constituentChart (leaf p) x ∈ slot q →
        q = p ∧ x 0 ^ 2 + x 1 ^ 2 < 1 / 4) ∧
    T.IsTamingMap ψ ∧ (∀ x ∉ slotBox N, Φ x = x) ∧
    ∀ p, ψ '' slot p = Φ '' (BraidWord.strand w p '' Icc (-1) 2)

/-- A realised word is inserted, with any obstacles but all slots, by surgery on a tree clasper
off the obstacles, of A-degree at least the nodes and the other slots. -/
theorem IsRealised.exists_insertion {k : ℕ} {w : BraidWord N} (h : IsRealised k w)
    {obst : Finset (Fin N)} (hobst : obst ≠ Finset.univ) :
    ∃ (X : Fin N → Set V) (G : GraphClasper (standardOrientation 3)) (ψ : V → V),
      IsInsertion obst (BraidGroup.ofWord w) X ∧ G.IsAdmissible ∧
      G.region ⊆ interior (slotBox N) \ ⋃ p ∈ obst, slot p ∧
      G.IsFor (⋃ p ∉ obst, slot p) ∧ k + (N - obst.card) ≤ G.aDegree ∧
      G.IsTamingMap ψ ∧ (∀ p ∈ obst, EqOn ψ id (slot p)) ∧ ∀ p, ψ '' slot p = X p := by
  classical
  obtain ⟨T, leaf, φ, Φ, htree, hstrict, hk, hreg, ⟨hfor, -⟩, hleaf, hsurj, hmeet, hφ, hΦ,
    hstr⟩ := h
  have hinj : Function.Injective leaf := fun p q e => by
    obtain ⟨x, hx, hxq⟩ := (hmeet q).1
    exact ((hmeet p).2 q x hx (e ▸ hxq)).1.symm
  set s := obst.image leaf with hs'
  have hs : ∀ v ∈ s, T.kind v = .diskLeaf := by
    simp only [hs', Finset.mem_image]
    rintro _ ⟨p, -, rfl⟩
    exact hleaf p
  set G := T.asLeaves hs with hG
  obtain ⟨q₀, hq₀⟩ : ∃ q, q ∉ obst := by
    by_contra hne
    push Not at hne
    exact hobst (Finset.eq_univ_of_forall hne)
  have hadm : G.IsAdmissible := htree.isAdmissible_asLeaves T hs (hleaf q₀) fun hm => by
    simp only [hs', Finset.mem_image] at hm
    obtain ⟨p, hp, e⟩ := hm
    exact hq₀ (hinj e ▸ hp)
  obtain ⟨ψ, hψ⟩ := GraphClasper.exists_isTamingMap_of_isAdmissible (htree.asLeaves T hs) hadm
  -- on the part of the obstacles the new map is the identity
  have hring : ∀ v ∈ s, Disjoint (T.constituentChart v '' Constituent.leaf.region)
      (⋃ p : Fin N, slot p) := by
    intro v hv
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨q, hq⟩ := mem_iUnion.1 hm
    linarith [((hmeet p).2 q x hx.1 hq).2, hx.2.out]
  have hcases : ∀ v ∉ s, T.kind v = .diskLeaf →
      ∀ x ∈ Clasper.slab, ∀ q, T.constituentChart v x ∈ slot q → q ∉ obst := by
    intro v hv hk x hx q hq hmem
    obtain ⟨p, rfl⟩ := hsurj v hk
    obtain rfl := ((hmeet p).2 q x hx hq).1
    exact hv (Finset.mem_image_of_mem _ hmem)
  have hoff : Disjoint G.region (⋃ p ∈ obst, slot p) := by
    refine disjoint_left.2 fun y hy hm => ?_
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hm
    rcases hy with hy | hy
    · obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hy
      change x ∈ (T.asLeavesKind s v).region at hx
      by_cases hv : v ∈ s
      · rw [show T.asLeavesKind s v = .leaf from if_pos hv] at hx
        exact disjoint_left.1 (hring v hv) (mem_image_of_mem _ hx) (mem_iUnion.2 ⟨q, hyq⟩)
      rw [show T.asLeavesKind s v = T.kind v from if_neg hv] at hx
      by_cases hk : T.kind v = .diskLeaf
      · exact hcases v hv hk x (by rwa [hk] at hx) q hyq hq
      · exact disjoint_left.1 ((hfor.2 v).2 hk) (mem_image_of_mem _ hx) (mem_iUnion.2 ⟨q, hyq⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hy
      exact disjoint_left.1 (hfor.1 e) he (mem_iUnion.2 ⟨q, hyq⟩)
  have hfix : ∀ p ∈ obst, EqOn ψ id (slot p) := by
    obtain ⟨-, -, -, -, hout⟩ := hψ
    exact fun p hp y hy => hout y fun hm =>
      disjoint_left.1 hoff hm (mem_iUnion₂.2 ⟨p, hp, hy⟩)
  -- the two maps differ by a diffeomorphism fixed outside the box
  have hcl : IsClosed ((⋃ p : Fin N, slot p) ∪ (interior (slotBox N))ᶜ) :=
    (isClosed_iUnion_of_finite isClosed_slot).union isOpen_interior.isClosed_compl
  obtain ⟨D, -, hD⟩ := hφ.exists_diffeomorph (GraphClasper.IsTamingMap.of_asLeaves T hs hψ) hcl
    fun i => by
      refine disjoint_union_right.2 ⟨disjoint_left.2 fun y hy =>
        GraphClasper.notMem_halfEdgeImage_hairpin hfor i hy,
        (subset_compl_iff_disjoint_right.1 ?_)⟩
      obtain ⟨τ, σ, ⟨-, hτ⟩, -, -⟩ := hφ
      rw [compl_compl, ← (hτ i).2.1]
      exact (coreCircle_subset_range _).trans ((hτ i).1.trans (interior_subset.trans hreg))
  have houtside : ∀ y ∉ slotBox N, D y = y := fun y hy => by
    obtain ⟨-, -, -, -, h₁⟩ := hφ
    obtain ⟨-, -, -, -, h₂⟩ := hψ
    have hyT : y ∉ T.region := fun hm => hy (interior_subset (hreg hm))
    have := hD y (.inr fun hm => hy (interior_subset hm))
    rwa [h₁ y hyT, h₂ y fun hm => hyT (T.region_asLeaves_subset hs hm)] at this
  refine ⟨fun p => ψ '' slot p, G, ψ, ⟨w, Φ.trans D, rfl, fun x hx => ?_, fun p => ?_,
    fun p hp => (hfix p hp).image_eq.trans (image_id _)⟩, hadm, fun y hy => ⟨hreg
      (T.region_asLeaves_subset hs hy), fun hm => disjoint_left.1 hoff hy hm⟩, ?_, ?_, hψ, hfix,
    fun p => rfl⟩
  · show D (Φ x) = x
    rw [hΦ x hx, houtside x hx]
  · have e : ψ '' slot p = D '' (φ '' slot p) := by
      rw [image_image]
      exact image_congr fun y hy => (hD y (.inl (mem_iUnion.2 ⟨p, hy⟩))).symm
    show ψ '' slot p = (fun x => D (Φ x)) '' _
    rw [e, hstr p, image_image]
  · have hsub : (⋃ p ∉ obst, slot p) ⊆ ⋃ p : Fin N, slot p :=
      iUnion₂_subset fun p _ => subset_iUnion (fun p : Fin N => slot p) p
    refine T.isFor_asLeaves hs (fun e => (hfor.1 e).mono_right hsub) (fun v hv hk => ?_)
      (fun v hk => ((hfor.2 v).2 hk).mono_right hsub) fun v hv => (hring v hv).mono_right hsub
    obtain ⟨P, hP, hmem⟩ := (hfor.2 v).1 hk
    refine ⟨P, hP, fun x hx => ?_⟩
    rw [← hmem x hx]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q, -, hq⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨q, hq⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact mem_iUnion₂.2 ⟨q, hcases v hv hk x hx q hq, hq⟩
  · have hdeg := htree.asLeaves_aDegree T hs hstrict
    have hcard : s.card = obst.card := Finset.card_image_of_injective _ hinj
    have hdisk : (Finset.univ.filter fun v => T.kind v = .diskLeaf) =
        Finset.univ.image leaf := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hsurj v, fun ⟨p, hp⟩ => hp ▸ hleaf p⟩
    have hsum := GraphClasper.IsStrict.card_filter_eq T hstrict
    rw [hdisk, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hsum
    rw [GraphClasper.numNodes, Nat.card_eq_fintype_card, Fintype.card_subtype] at hk
    have := obst.card_le_univ
    rw [Fintype.card_fin] at this
    show k + (N - obst.card) ≤ (T.asLeaves hs).aDegree
    omega

end Canon.SlabTangle
