/-
Product discs through given ones that span a union of blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Separate
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Spans

/-!
# Spanning families through given discs

Blocks with kept pairs are balanced by merging.  While a block has two pairs that are not kept,
marked angles are made to separate them and one more pair is kept.  When each block has one pair
left, glued in itself, the kept rectangles span and the blocks are solid tori.

## Main results

* `SkeinStructure.Guts.Blocks.exists_spans`: the spanning family.
-/

open Set Topology Metric TopManifold Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X}

/-- In balanced blocks the pairs that are not kept are at least as many as the blocks. -/
theorem Balanced.card_add_le {b k : ℕ} {B : Blocks P W b k} {keep : Finset (Fin k)}
    (hB : B.Balanced keep) : keep.card + b ≤ k := by
  classical
  choose f hf hfo using hB.hasSelf
  have h : b ≤ (Finset.univ \ keep).card := by
    simpa using Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin b)))
      (t := Finset.univ \ keep) (fun r _ => by simp [hf r])
      (fun r _ r' _ he => (hfo r).symm.trans (by rw [he, hfo r']))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h
  have := Finset.card_le_univ keep
  rw [Fintype.card_fin] at this
  omega

/-- Balanced blocks with as many pairs that are not kept as blocks have one in each. -/
theorem Balanced.existsUnique {b k : ℕ} {B : Blocks P W b k} {keep : Finset (Fin k)}
    (hB : B.Balanced keep) (h : keep.card + b = k) (r : Fin b) :
    ∃! i, i ∉ keep ∧ B.owner (i, false) = r := by
  classical
  let f : {i : Fin k // i ∉ keep} → Fin b := fun i => B.owner (i.1, false)
  have hs : Function.Surjective f := fun r => by
    obtain ⟨i, hi, ho⟩ := hB.hasSelf r
    exact ⟨⟨i, hi⟩, ho⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    omega⟩
  obtain ⟨i, hi, ho⟩ := hB.hasSelf r
  refine ⟨i, ⟨hi, ho⟩, fun q hq => ?_⟩
  exact congrArg Subtype.val (hbij.1 (a₁ := ⟨q, hq.1⟩) (a₂ := ⟨i, hi⟩) (hq.2.trans ho.symm))

/-- Balanced blocks grow kept pairs until one other pair is left in each block. -/
theorem exists_one_each [T2Space X] (hX : IsTopologicalManifold 3 X) (hP : P ⊆ boundary 3 X)
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w)) :
    ∀ (m : ℕ) {b k : ℕ} (B : Blocks P W b k) (keep : Finset (Fin k)), B.Balanced keep →
      k ≤ keep.card + b + m →
      ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep' : Finset (Fin k')), B'.Balanced keep' ∧
        B.rectangle '' (keep : Set (Fin k)) ⊆ B'.rectangle '' (keep' : Set (Fin k')) ∧
        (k' : ℤ) - b' = k - b ∧ keep'.card + b' = k' := by
  intro m
  induction m with
  | zero =>
    exact fun B keep hB hk => ⟨_, _, B, keep, hB, subset_rfl, rfl,
      le_antisymm hB.card_add_le (by simpa using hk)⟩
  | succ m ih =>
    intro b k B keep hB hk
    rcases hB.card_add_le.eq_or_lt with h | h
    · exact ⟨b, k, B, keep, hB, subset_rfl, rfl, h⟩
    · classical
      obtain ⟨i, hi, i', hi', hii, howner⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ \ keep)
          (t := (Finset.univ : Finset (Fin b))) (f := fun i => B.owner (i, false)) (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
            omega) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      obtain ⟨G, keepG, y, φ, ψ, hG, hGi, hGc, hS⟩ := exists_separates hB
        (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hi').2 hii howner
      obtain ⟨b₁, k₁, B₁, keep₁, h₁, h₁i, h₁k, h₁c⟩ := exists_step hX hP hinj hG hS
      obtain ⟨b', k', B', keep', h', h'i, h'k, h'c⟩ := ih B₁ keep₁ h₁ (by omega)
      exact ⟨b', k', B', keep', h', hGi.symm.subset.trans (h₁i.trans h'i), h'k.trans h₁k, h'c⟩

/-- **Spanning through given discs.**  Blocks glued along rectangles, whose union is connected and
carries no loop that contracts in the manifold alone and has a marked point, are spanned by as
many essential product discs as there are pairs more than blocks, the given kept rectangles among
them, when the kept rectangles do not separate the manifold. -/
theorem exists_spans [T2Space X] {b k : ℕ} (hX : IsTopologicalManifold 3 X)
    (hP : P ⊆ boundary 3 X) (B : Blocks P W b k) (hW : IsPreconnected W)
    (hinj : ∀ γ : C(Circle, ↥W),
      (∃ x, ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X)).comp γ).Homotopic
        (ContinuousMap.const Circle x)) → ∃ w, γ.Homotopic (ContinuousMap.const Circle w))
    (hm : ∃ r, (B.marked r).Nonempty) (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    (hess : ∀ e ∈ keep, IsEssentialProductDisc P (B.rectangle e))
    (hsep : IsPreconnected (⋃ e ∈ keep, B.rectangle e)ᶜ)
    (hne : W ≠ univ ∨ (k : ℤ) - b ≠ keep.card - 1) :
    ∃ E : Finset (Set X), Spans P W E ∧ (∀ e ∈ keep, B.rectangle e ∈ E) ∧
      (E.card : ℤ) = k - b := by
  classical
  have hK : ⋃₀ (B.rectangle '' (keep : Set (Fin k))) = ⋃ e ∈ keep, B.rectangle e := by
    simp [sUnion_image]
  obtain ⟨b₁, k₁, B₁, keep₁, h₁, h₁i, h₁k⟩ :=
    exists_balanced hW B keep ⟨hend, hess⟩ hm (by rwa [hK]) hne
  obtain ⟨b', k', B', keep', h', h'i, h'k, h'c⟩ :=
    exists_one_each hX hP hinj k₁ B₁ keep₁ h₁ (Nat.le_add_left _ _)
  refine ⟨keep'.image B'.rectangle,
    B'.spans_image_rectangle keep' h'.ends h'.essential h'.self (h'.existsUnique h'c),
    fun e he => ?_, ?_⟩
  · obtain ⟨e', he', hee⟩ := h'i (h₁i.symm.subset ⟨e, he, rfl⟩)
    exact Finset.mem_image.2 ⟨e', he', hee⟩
  · rw [Finset.card_image_of_injective _ B'.rectangle_injective]
    omega

end Blocks

end SkeinStructure.Guts

end
