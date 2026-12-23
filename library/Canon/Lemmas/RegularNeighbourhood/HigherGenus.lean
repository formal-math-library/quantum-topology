/-
Closed surfaces of positive genus.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.RegularNeighbourhood.EqualSurfaces

/-!
# Closed surfaces of positive genus

The fundamental group of a closed orientable surface has a power of four as its number of
homomorphisms to the group of order two.  So it is not of order two, and it is trivial for the
sphere alone.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isEmpty_mulEquiv_zmod_two`
* `ComparisonTheorems.RegularNeighbourhood.isEmpty_homeomorph_sphere`
-/

open Metric Surface

namespace ComparisonTheorems.RegularNeighbourhood

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- The homomorphisms of the group of a closed surface to the group of order two. -/
theorem card_fundamentalGroup_monoidHom (hS : IsOfType S g 0 0) (x : S) :
    Nat.card (FundamentalGroup S x →* Multiplicative (ZMod 2)) = 4 ^ g := by
  obtain ⟨a⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  rw [Nat.card_congr (a.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2))),
    card_surfaceGroup_monoidHom]

/-- The group of a closed orientable surface is not of order two. -/
theorem isEmpty_mulEquiv_zmod_two (hS : IsOfType S g 0 0) (x : S) :
    IsEmpty (FundamentalGroup S x ≃* Multiplicative (ZMod 2)) := by
  refine ⟨fun e => ?_⟩
  have h := card_fundamentalGroup_monoidHom hS x
  rw [Nat.card_congr (e.monoidHomCongrLeftEquiv (N := Multiplicative (ZMod 2)))] at h
  have h1 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = .ofAdd 1 := by decide
  have h2 := Nat.card_le_card_of_injective
    (fun f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) => f (.ofAdd 1))
    fun f f' hf => MonoidHom.ext fun x => by
      rcases h1 x with rfl | rfl
      exacts [(map_one f).trans (map_one f').symm, hf]
  rw [h, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h2
  obtain rfl : g = 0 := by
    by_contra hg
    have := Nat.pow_le_pow_right (n := 4) (by norm_num) (Nat.one_le_iff_ne_zero.2 hg)
    omega
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact absurd (DFunLike.congr_fun (Subsingleton.elim (MonoidHom.id (Multiplicative (ZMod 2))) 1)
    (.ofAdd 1)) (by decide)

/-- A closed orientable surface of positive genus is not a sphere. -/
theorem isEmpty_homeomorph_sphere (hS : IsOfType S g 0 0) (hg : g ≠ 0) :
    IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  have h := card_fundamentalGroup_monoidHom hS x
  rw [Nat.card_unique] at h
  exact (Nat.one_lt_pow hg (by norm_num)).ne h

end ComparisonTheorems.RegularNeighbourhood
