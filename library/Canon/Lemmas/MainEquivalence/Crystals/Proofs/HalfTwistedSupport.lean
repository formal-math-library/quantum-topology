import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted

/-!
# Maps from half-twisted crystals to crystals that vanish on an open part

Every crystal on a gerbe of square roots has a half-twisted summand, through which the maps from
half-twisted crystals factor.  So a half-twisted crystal without maps to the half-twisted crystals
that vanish on an open part has no maps to any crystals that vanish there.

## Main results

* `SatakeTheory.MainEquivalence.leftOrthogonal_kernel_ofHalfTwisted`
-/

universe u

open CategoryTheory Limits SSet Triangulated DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- **Truncations of half-twisted crystals to an open part** have no maps to any crystals on the
gerbe that vanish there. -/
theorem leftOrthogonal_kernel_ofHalfTwisted {U : ObjectProperty (squareRootGerbe L).obj}
    (hU : ∀ {a b : (squareRootGerbe L).obj}, (a ⟶ b) → U a → U b)
    {τ : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
    (hτ : ∀ n F, τ.ge n F ↔ ZeroOver {a | U a} ((ofHalfTwisted L).obj F))
    {A : StableHomotopy (isStableCategory_halfTwisted L)} (hA : τ.le 0 A) :
    (restrictCrystals U hU).kernel.leftOrthogonal ((ofHalfTwisted L).obj A) := fun W φ hW => by
  obtain ⟨G, r, hG, hr⟩ := exists_halfTwisted_summand L W.as.as
  let B : StableHomotopy (isStableCategory_halfTwisted L) := hoObj ⟨G, hG⟩
  let i : (ofHalfTwisted L).obj B ⟶ W := r.i
  let p : W ⟶ (ofHalfTwisted L).obj B := r.r
  have hip : i ≫ p = 𝟙 _ := r.retract
  have h₀ : IsZero ((restrictCrystals U hU).obj ((ofHalfTwisted L).obj B)) :=
    (IsZero.iff_id_eq_zero _).2 (by
      rw [← (restrictCrystals U hU).map_id, ← hip, Functor.map_comp]
      exact (congrArg (· ≫ _) (hW.eq_of_tgt _ 0)).trans zero_comp)
  have hB : τ.ge 1 B := (hτ 1 B).2 fun y hy =>
    (isZero_pullback_iff (restrictPointsι _ U hU) _).1 h₀ y ⟨⟨_, hy⟩, rfl⟩
  have h₁ : φ ≫ p = 0 := by
    obtain ⟨ψ, hψ⟩ := (ofHalfTwisted L).map_surjective (φ ≫ p)
    rw [← hψ, τ.zero' ψ hA hB, Functor.map_zero]
  have h₂ : (φ ≫ p) ≫ i = φ := (hr A.as.as.1 A.as.as.2).1 φ
  rw [← h₂, h₁, zero_comp]

end SatakeTheory.MainEquivalence
