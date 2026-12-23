/-
The gauge of the tower passes to larger groups.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Step
import Mathlib.GroupTheory.Coset.Basic

/-!
# The gauge passes to larger groups

The frame of the tower may live in a group that contains the one in which the product of the
strands was studied, such as its amalgam with a capped side.  Cocycles with prescribed sums over
the orbits of that product then exist there too: a function on the larger group is a family of
functions on the smaller one, one for each of its right cosets.  The sums may be invariant under
another element of the smaller group than the product, such as a root of it.

## Main results

* `Manifold3.CyclicSurgery.Tower.exists_cosetCoord`, `exists_gauge_of_injective`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Finset

variable {G P V : Type*} [Group G] [Group P] [AddCommGroup V]

/-- The sum along strands of a family of functions on a subgroup, read on the larger group. -/
theorem strandSum_restrict {ι : G →* P} {R : Type*} (coord : P → G × R)
    (hcoord : ∀ g x, coord ((ι g)⁻¹ * x) = (g⁻¹ * (coord x).1, (coord x).2)) (a b : ℕ → G)
    (f : R → ℕ → G → V) (n : ℕ) (x : P) :
    strandSum (fun j => ι (a j)) (fun j => ι (b j))
        (fun j x => f (coord x).2 j (coord x).1) (fun _ _ => 0) n x =
      strandSum a b (f (coord x).2) (fun _ _ => 0) n (coord x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [strandSum]
    rw [← map_mul, ih, hcoord, hcoord]

/-- Coordinates of a group over a subgroup: the right translations by the subgroup move the first
coordinate only. -/
theorem exists_cosetCoord {G P : Type*} [Group G] [Group P] {ι : G →* P}
    (hι : Function.Injective ι) :
    ∃ e : P ≃ G × Quotient (QuotientGroup.rightRel ι.range),
      ∀ g x, e ((ι g)⁻¹ * x) = (g⁻¹ * (e x).1, (e x).2) := by
  let R := Quotient (QuotientGroup.rightRel ι.range)
  have hex : ∀ x : P, ∃ g, ι g * (Quotient.mk _ x : R).out = x := fun x => by
    obtain ⟨g, hg⟩ := QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq _) :
      (QuotientGroup.rightRel ι.range) (Quotient.mk _ x : R).out x)
    exact ⟨g, by rw [hg, inv_mul_cancel_right]⟩
  choose y hy using hex
  have hmk : ∀ g x, (Quotient.mk _ (ι g * x) : R) = Quotient.mk _ x := fun g x =>
    Quotient.sound (QuotientGroup.rightRel_apply.2 ⟨g⁻¹, by simp⟩)
  have hy' : ∀ g x, y (ι g * x) = g * y x := fun g x => by
    refine hι (mul_right_cancel (b := (Quotient.mk _ x : R).out) ?_)
    rw [map_mul ι, mul_assoc, hy]
    conv_lhs => rw [← hmk g x]
    rw [hy]
  refine ⟨⟨fun x => (y x, Quotient.mk _ x), fun q => ι q.1 * q.2.out, hy, fun q => ?_⟩,
    fun g x => ?_⟩
  · obtain ⟨g, r⟩ := q
    have hr : (Quotient.mk _ r.out : R) = r := r.out_eq
    have h1 : y r.out = 1 := by
      refine hι (mul_right_cancel (b := r.out) ?_)
      rw [map_one, one_mul]
      conv_lhs => arg 2; rw [← hr]
      exact hy _
    exact Prod.ext (by simp [hy', h1]) (by simp [hmk, hr])
  · show (y _, (Quotient.mk _ _ : R)) = (g⁻¹ * y x, _)
    rw [← map_inv, hy', hmk]
    rfl

/-- **The gauge in a larger group.** -/
theorem exists_gauge_of_injective {I : Type*} [Group I] {ι : G →* P} (hι : Function.Injective ι)
    (q : I →* G) (Z : Set I) (c : ℕ → I) (b : ℕ → G) (n dist : ℕ) {w z : G}
    (h : ∀ σ : G → V, (∀ x, σ (z⁻¹ * x) = σ x) →
      ∃ δ : I → G → V, IsCocycle q δ ∧ (∀ z ∈ Z, ∀ x, δ z x = 0) ∧ ∀ x,
        ∑ i ∈ range dist, strandSum (fun j => q (c j)) b (fun j => δ (c j)) (fun _ _ => 0) n
          ((w ^ i)⁻¹ * x) = σ x)
    (σ : P → V) (hσ : ∀ x, σ ((ι z)⁻¹ * x) = σ x) :
    ∃ δ : I → P → V, IsCocycle (ι.comp q) δ ∧ (∀ z ∈ Z, ∀ x, δ z x = 0) ∧ ∀ x,
      ∑ i ∈ range dist, strandSum (fun j => ι (q (c j))) (fun j => ι (b j)) (fun j => δ (c j))
        (fun _ _ => 0) n ((ι w ^ i)⁻¹ * x) = σ x := by
  obtain ⟨coord, hcoord⟩ := exists_cosetCoord hι
  have hin : ∀ r u, σ (coord.symm (z⁻¹ * u, r)) = σ (coord.symm (u, r)) := fun r u => by
    rw [← hσ (coord.symm (u, r))]
    congr 1
    rw [coord.symm_apply_eq, hcoord, coord.apply_symm_apply]
  choose δ hδ hZ hsum using fun r => h (fun u => σ (coord.symm (u, r))) (hin r)
  refine ⟨fun i x => δ (coord x).2 i (coord x).1, fun i i' x => ?_, fun z hz x => hZ _ z hz _,
    fun x => ?_⟩
  · show δ _ _ _ = _ + δ _ _ _
    rw [MonoidHom.comp_apply, hcoord, hδ]
  · simp only [← map_pow, strandSum_restrict coord hcoord (fun j => q (c j)) b
      (fun r j => δ r (c j)), hcoord]
    exact (hsum _ _).trans (congrArg σ (coord.symm_apply_apply x))

end Manifold3.CyclicSurgery.Tower
