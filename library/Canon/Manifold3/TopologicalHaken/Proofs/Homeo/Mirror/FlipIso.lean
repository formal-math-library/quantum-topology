/-
The mirror group of a space is the group of its double extended by the flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Unflip

/-!
# The mirror group and the double

The mirror group of the components of a seam maps onto the group of the double extended by the
flip, each mirror to its crossing times the flip.  Van Kampen's theorem for the two copies, each
with the collar, gives the inverse, so the two groups are isomorphic and the elements of even
parity form the group of the double.

## Main results

* `LowDimensionalTopology.Doubling.IsFlipCut.exists_mulEquiv_flipGroup`: the isomorphism.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M} (hC : D.IsFlipCut a₀ C) {ι : Type*} (a : ι → D.seam)
  (γ : ∀ j, Path (a j : X) (a₀ : X)) [T2Space M] [PathConnectedSpace X]

include hC

/-- **The mirror group is the group of the double extended by the flip**: the elements of `G` go
to their copies, each mirror to its crossing times the flip, and the parity is the projection. -/
theorem IsFlipCut.exists_mulEquiv_flipGroup (ha : ∀ s : D.seam, ∃! j, Joined (a j) s) :
    ∃ Φ : MirrorGroup (D.seamGroups a γ) ≃* D.FlipGroup a₀,
      (∀ g, Φ (MirrorGroup.incl _ g) =
        SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X) g)) ∧
      (∀ j, Φ (MirrorGroup.mirror _ j) = D.reflectionElem a γ j) ∧
      ∀ x, SemidirectProduct.rightHom (Φ x) = MirrorGroup.parity _ x := by
  obtain ⟨F, r, hr, hF, hFflip, hFc, hinv⟩ := hC.exists_unflip a γ ha
  let t := Multiplicative.ofAdd (1 : ZMod 2)
  -- the inverse as a function
  let back : D.FlipGroup a₀ → MirrorGroup (D.seamGroups a γ) := fun y =>
    F y.left * if y.right = 1 then 1 else r
  have hcases : ∀ s : Multiplicative (ZMod 2), s = 1 ∨ s = t := by decide
  have ht : t ≠ 1 := by decide
  have htt : t * t = 1 := by decide
  have hflipc : ∀ c : FundamentalGroup M (D.base a₀), D.flipAction a₀ t c = D.flipHom a₀ c :=
    fun c => by simp [flipAction, flipAut, t]
  have hleft : ∀ x, back (D.flipMap a γ x) = x := by
    intro x
    have hx : x ∈ Subgroup.closure (range (MirrorGroup.incl (D.seamGroups a γ)) ∪
        range (MirrorGroup.mirror (D.seamGroups a γ))) :=
      (MirrorGroup.closure_range_union (D.seamGroups a γ)).symm ▸ Subgroup.mem_top x
    have hincl : ∀ g x, back (D.flipMap a γ x) = x →
        back (D.flipMap a γ (x * MirrorGroup.incl _ g)) = x * MirrorGroup.incl _ g := by
      intro g x ih
      rw [map_mul, flipMap_incl]
      conv_rhs => rw [← ih]
      simp only [back, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one, map_mul]
      rcases hcases (D.flipMap a γ x).right with h | h
      · simp only [h, if_true, map_one, MulAut.one_apply, hF, mul_one]
      · simp only [h, ht, if_false, hflipc, hFflip, mul_assoc, hr, mul_one]
    have hmirror : ∀ j x, back (D.flipMap a γ x) = x →
        back (D.flipMap a γ (x * MirrorGroup.mirror _ j)) = x * MirrorGroup.mirror _ j := by
      intro j x ih
      rw [map_mul, flipMap_mirror]
      conv_rhs => rw [← ih]
      simp only [back, reflectionElem, flipElem, SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, map_mul, map_one,
        mul_one]
      rcases hcases (D.flipMap a γ x).right with h | h
      · simp only [h, if_true, one_mul, mul_one, map_one, MulAut.one_apply]
        rw [if_neg (by decide), mul_assoc, hFc]
      · simp only [h, ht, if_false, hflipc, mul_assoc]
        rw [if_pos htt, mul_one,
          show D.flipHom a₀ _ = (_ : FundamentalGroup M (D.base a₀))⁻¹ from
            eq_inv_of_mul_eq_one_right (D.crossing_mul_flipHom a₀ _), map_inv]
        congr 1
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← mul_assoc, hFc, MirrorGroup.mirror_mul_self]
    induction hx using Subgroup.closure_induction_right with
    | one =>
      simp [back]
      exact map_one F
    | mul_right x _ s hs ih =>
      rcases hs with ⟨g, rfl⟩ | ⟨j, rfl⟩
      exacts [hincl g x ih, hmirror j x ih]
    | mul_inv_cancel x _ s hs ih =>
      rcases hs with ⟨g, rfl⟩ | ⟨j, rfl⟩
      · rw [← map_inv]
        exact hincl g⁻¹ x ih
      · rw [MirrorGroup.inv_mirror]
        exact hmirror j x ih
  have hsurj : Surjective (D.flipMap a γ) := by
    have hinl : ∀ c, SemidirectProduct.inl c ∈ (D.flipMap a γ).range := fun c => ⟨F c, hinv c⟩
    obtain ⟨j, -⟩ := ha a₀
    have hflip : D.flipElem a₀ ∈ (D.flipMap a γ).range := by
      have h := mul_mem (inv_mem (hinl (D.crossing a₀ (a := a j)
        ((qmk (γ j)).symm.map (D.copy false))))) ⟨MirrorGroup.mirror _ j, D.flipMap_mirror a γ j⟩
      simpa [reflectionElem] using h
    intro y
    rw [← MonoidHom.mem_range, ← SemidirectProduct.inl_left_mul_inr_right y]
    refine mul_mem (hinl _) ?_
    rcases hcases y.right with h | h
    · simp [h]
    · rw [h]
      exact hflip
  exact ⟨MulEquiv.ofBijective (D.flipMap a γ) ⟨LeftInverse.injective hleft, hsurj⟩,
    D.flipMap_incl a γ, D.flipMap_mirror a γ, D.rightHom_flipMap a γ⟩

end LowDimensionalTopology.Doubling

end
