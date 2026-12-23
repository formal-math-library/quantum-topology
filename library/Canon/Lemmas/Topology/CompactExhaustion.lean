import Canon.Lemmas.Topology.SequentialColimitProd
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Spaces exhausted by compact sets

A space has a compact exhaustion here when it is the union of an increasing sequence of compact
sets and a set is open as soon as its trace on each of them is open. For two such Hausdorff spaces
the product has the same property, so a map out of the product is continuous when it is continuous
on each product of two of the compact sets.
-/

open Set Topology

/-- An increasing sequence of compact sets covering `X`, whose traces detect open sets. -/
structure IsCompactColimit {X : Type*} [TopologicalSpace X] (K : ℕ → Set X) : Prop where
  mono : Monotone K
  isCompact : ∀ i, IsCompact (K i)
  exists_mem : ∀ x, ∃ i, x ∈ K i
  isOpen_of : ∀ U : Set X, (∀ i, IsOpen ((Subtype.val : K i → X) ⁻¹' U)) → IsOpen U

namespace IsCompactColimit

/-- A compact space is exhausted by itself. -/
theorem univ (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsCompactColimit fun _ : ℕ => (Set.univ : Set X) where
  mono := fun _ _ _ => le_rfl
  isCompact _ := isCompact_univ
  exists_mem x := ⟨0, mem_univ x⟩
  isOpen_of U h := by
    have := isOpen_univ.isOpenMap_subtype_val _ (h 0)
    rwa [Set.image_preimage_eq_of_subset (by simp)] at this

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : ℕ → Set X} {L : ℕ → Set Y}

/-- A map that is continuous on each of the compact sets is continuous. -/
theorem continuous (hK : IsCompactColimit K) {Z : Type*} [TopologicalSpace Z] {f : X → Z}
    (hf : ∀ i, ContinuousOn f (K i)) : Continuous f :=
  continuous_def.2 fun U hU => hK.isOpen_of _ fun i =>
    (continuousOn_iff_continuous_domRestrict.1 (hf i)).isOpen_preimage U hU

/-- A map out of the product of two exhausted Hausdorff spaces is continuous when it is
continuous on each product of compact sets. -/
theorem continuous_prod [T2Space X] [T2Space Y] (hK : IsCompactColimit K)
    (hL : IsCompactColimit L) {Z : Type*} [TopologicalSpace Z] {f : X × Y → Z}
    (hf : ∀ i, ContinuousOn f (K i ×ˢ L i)) : Continuous f := by
  refine continuous_def.2 fun U hU => ?_
  set g : ∀ i, K i ⊕ L i → X ⊕ Y := fun i => Sum.map Subtype.val Subtype.val
  have hopen : IsOpen {q : (X ⊕ Y) × (X ⊕ Y) | ∃ x y, q = (Sum.inl x, Sum.inr y) ∧ f (x, y) ∈ U} := by
    have hcK : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.1 (hK.isCompact i)
    have hcL : ∀ i, CompactSpace (L i) := fun i => isCompact_iff_compactSpace.1 (hL.isCompact i)
    refine Topology.SequentialColimit.isOpen_prod_of_forall_isOpen_preimage
      (Y := fun i => K i ⊕ L i) (f := g)
      (j := fun i => Sum.map (Set.inclusion (hK.mono i.le_succ))
        (Set.inclusion (hL.mono i.le_succ)))
      (fun i => (continuous_inclusion _).sumMap (continuous_inclusion _))
      (fun i => Subtype.val_injective.sumMap Subtype.val_injective) (fun i y => ?_) (fun V hV => ?_)
      (fun x x' => ?_) (fun i => ?_)
    · cases y <;> rfl
    · exact isOpen_sum_iff.2 ⟨hK.isOpen_of _ fun i => (hV i).preimage continuous_inl,
        hL.isOpen_of _ fun i => (hV i).preimage continuous_inr⟩
    · have hm : ∀ z : X ⊕ Y, ∃ i, ∀ j, i ≤ j → ∃ y : K j ⊕ L j, g j y = z := by
        rintro (x | y)
        · obtain ⟨i, hi⟩ := hK.exists_mem x
          exact ⟨i, fun j hj => ⟨Sum.inl ⟨x, hK.mono hj hi⟩, rfl⟩⟩
        · obtain ⟨i, hi⟩ := hL.exists_mem y
          exact ⟨i, fun j hj => ⟨Sum.inr ⟨y, hL.mono hj hi⟩, rfl⟩⟩
      obtain ⟨i, hi⟩ := hm x
      obtain ⟨i', hi'⟩ := hm x'
      obtain ⟨y, hy⟩ := hi (max i i') (le_max_left _ _)
      obtain ⟨y', hy'⟩ := hi' (max i i') (le_max_right _ _)
      exact ⟨_, y, y', hy, hy'⟩
    · have hO : IsOpen ((fun p : K i × L i => f (p.1, p.2)) ⁻¹' U) :=
        (((hf i).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
          fun p => mk_mem_prod p.1.2 p.2.2)).isOpen_preimage U hU
      have hemb : IsOpenMap (Prod.map Sum.inl Sum.inr : K i × L i → (K i ⊕ L i) × (K i ⊕ L i)) :=
        isOpenMap_inl.prodMap isOpenMap_inr
      convert hemb _ hO using 1
      ext ⟨a, b⟩
      constructor
      · rintro ⟨x, y, hq, hxy⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj hq
        rcases a with a | a <;> rcases b with b | b <;> try simp [g] at h1 h2
        subst h1 h2
        exact ⟨(a, b), hxy, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, hq⟩
        exact ⟨x, y, by rw [← hq]; rfl, hxy⟩
  convert hopen.preimage (continuous_inl.prodMap continuous_inr :
    Continuous (Prod.map Sum.inl Sum.inr : X × Y → (X ⊕ Y) × (X ⊕ Y))) using 1
  ext ⟨x, y⟩
  constructor
  · exact fun h => ⟨x, y, rfl, h⟩
  · rintro ⟨x', y', hq, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq
    rw [mem_preimage, Sum.inl_injective h1, Sum.inr_injective h2]
    exact h

end IsCompactColimit
