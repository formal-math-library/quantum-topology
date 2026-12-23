/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.CutComplement

/-!
# The complement of a pushed Seifert surface

A two-sided smooth surface of space has the collar that the computation of the group of the
complement of its push into the four-ball needs.

## Main results

* `TopologicalFour.InfiniteCyclic.fundamentalGroup_cutComplement_of_normal`: the group, from a
  unit normal field.
* `TopologicalFour.InfiniteCyclic.fundamentalGroup_compl_pushedSurface`: the group of the closed
  ball less the pushed surface.
-/

open Set Metric Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The group of a cut complement of a two-sided smooth surface. -/
theorem fundamentalGroup_cutComplement_of_normal {J : Set ℝ}
    {Z W : Set (EuclideanSpace ℝ (Fin 3))} (hJ : ∀ r ∈ J, ∀ r', 0 ≤ r' → r' ≤ r → r' ∈ J)
    {R : ℝ} (hR : R ∈ J) (hR2 : 1 / 2 < R) (hF : IsCompact F) (hC : IsCompact C)
    (hZ : IsCompact Z) (hW : IsOpen W) (hWZ : W ⊆ Z)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hB : IsPathConnected (F \ (C ∪ Z))) :
    IsPathConnected (cutComplement J F C Z W) ∧
      ∀ x : ↥(cutComplement J F C Z W),
        Nonempty (FundamentalGroup ↥(cutComplement J F C Z W) x ≃* Multiplicative ℤ) := by
  obtain ⟨Φ, hΦ, hΦ0, -⟩ := exists_bicollar_real (hC.union hZ).isClosed
    (fun p hp => hint p ⟨hp.1, fun h => hp.2 (Or.inl h)⟩) hν hunit ho one_pos
  exact fundamentalGroup_cutComplement hJ hR hR2 hF hC hZ hW hWZ Φ hΦ hΦ0 hB

/-- The closed ball less the pushed surface is a cut complement. -/
theorem cutComplement_Iic_one :
    cutComplement (Iic 1) F C ∅ ∅ = closedBall 0 1 \ pushedSurface F C := by
  ext y
  simp only [cutComplement, union_empty, empty_prod, image_empty, sdiff_empty, mem_sdiff,
    mem_Iic, mem_closedBall_zero_iff]
  refine and_congr_right fun hy => not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨v, r⟩, ⟨hv, hr : 1 / 2 ≤ r⟩ | h, rfl⟩
    · refine ⟨(v, r), Or.inl ⟨hv, hr, ?_⟩, rfl⟩
      rwa [mem_ofPred_eq, norm_radialChart v (by linarith)] at hy
    · exact ⟨(v, r), Or.inr h, rfl⟩
  · exact fun ⟨q, hq, he⟩ => ⟨q, hq.imp (fun h => ⟨h.1, h.2.1⟩) id, he⟩

/-- **The group of the closed ball less a pushed Seifert surface is infinite cyclic.** -/
theorem fundamentalGroup_compl_pushedSurface (hF : IsCompact F) (hC : IsCompact C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hB : IsPathConnected (F \ C)) :
    PathConnectedSpace
        ↥(Subtype.val ⁻¹' pushedSurface F C :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∧
      ∀ x : ↥(Subtype.val ⁻¹' pushedSurface F C :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ,
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ) := by
  obtain ⟨hc, hg⟩ := fundamentalGroup_cutComplement_of_normal (J := Iic (1 : ℝ))
    (fun r hr r' _ h => le_trans h hr) (mem_Iic.2 le_rfl) (by norm_num) hF hC isCompact_empty
    isOpen_empty (subset_refl ∅) hint hν hunit ho (by rwa [union_empty])
  rw [cutComplement_Iic_one] at hc hg
  let e : ↥(Subtype.val ⁻¹' pushedSurface F C :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ pushedSurface F C) :=
    { toFun := fun u => ⟨u.1, u.1.2, u.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  exact ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous,
    fun x => ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans
      (hg (e x)).some⟩⟩

end TopologicalFour.InfiniteCyclic
