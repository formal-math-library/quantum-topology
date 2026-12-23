import Canon.Other.Proofs.Lemmas.Knot.Flyping.ColourCount
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipBottomBound
import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipTopBound
import Canon.Other.Proofs.Lemmas.Knot.Flyping.RunClasses

/-!
# A flip does not lower the excess

The colours of a flip split into their switches, the jumps of those without switches and those of
components of the old state, so the gains in curves of the two spheres pay for the components
that are cut off.

## Main results

* `Canon.Flyping.Leaf.excess_le_excess_pushed`
-/

namespace Canon.Flyping

variable {C : Type} {F : Frame C} [Fintype C] {S : State F} {L : Leaf S}

open Module in
/-- **A flip does not lower the excess.** -/
theorem Leaf.excess_le_excess_pushed (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode} (hL : ∀ g, L.Region g ↔ S.regionAt g = T)
    (hγ : S.IsBoundary T γ) :
    S.excess ≤ L.pushed.excess := by
  have h1 := two_mul_numTop_add_le (L := L) hF hS hL hγ
  have h2 := numBottom_add_le (L := L) hF hS hL hγ
  have h3 := L.finrank_ker_add_one_le hF
  have h4 := L.classCount_add_circles_le
  have h5 := L.card_holeItem_pushed hF hS hL hγ
  let d := L.colourJump ∘ₗ (LinearMap.ker L.switch).subtype
  have hker : finrank (ZMod 2) (LinearMap.ker d) =
      finrank (ZMod 2) ↥(LinearMap.ker L.switch ⊓ LinearMap.ker L.colourJump) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker L.switch) (LinearMap.ker d)]
    rw [show LinearMap.ker d = (LinearMap.ker L.colourJump).comap
      (LinearMap.ker L.switch).subtype from LinearMap.ker_comp _ _, Submodule.map_comap_subtype]
  have h6 := LinearMap.finrank_range_add_finrank_ker L.switch
  have h7 := LinearMap.finrank_range_add_finrank_ker d
  have even : ∀ {S' : State F}, Even (Nat.card S'.HoleItem) := fun {S'} => by
    classical
    obtain ⟨half, -, hcard⟩ := exists_half S'.holeMate S'.holeMate_mate S'.holeMate_ne
    exact ⟨half.card, by rw [Nat.card_eq_fintype_card]; omega⟩
  obtain ⟨u, hu⟩ := @even S
  obtain ⟨v, hv⟩ := @even L.pushed
  have hpos : 1 ≤ classCount fun a b =>
      L.pushed.AnyStep a b ∨ L.pushed.ReachesLink a ∧ L.pushed.ReachesLink b := by
    obtain ⟨k⟩ := hF.nonempty
    exact Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (L.pushed.firstPoint k)⟩, Quotient.finite _⟩
  simp only [State.excess, State.numComponents]
  simp only [hu, hv, d] at h5 h7 hker ⊢
  omega

end Canon.Flyping
