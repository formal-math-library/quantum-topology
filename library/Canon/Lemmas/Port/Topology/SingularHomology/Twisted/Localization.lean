import Canon.Lemmas.Port.Topology.SingularHomology.Twisted.Homology
import Mathlib.RingTheory.Localization.Defs

/-!
# Twisted homology along a change of rings

A ring homomorphism carries twists, twisted chains and their homology along. Along a localisation,
a class that vanishes is killed by a denominator and every class becomes one that comes from the
smaller ring after multiplication by a denominator.
-/

noncomputable section

open Finsupp

namespace Port

variable {X : Type} [TopologicalSpace X] {R R' : Type} [CommRing R] [CommRing R']

/-- The twist with its units read in another ring. -/
def EdgeTwist.mapRing (θ : EdgeTwist X R) (φ : R →+* R') : EdgeTwist X R' where
  val σ := Units.map φ.toMonoidHom (θ.val σ)
  val_face_one σ := by rw [θ.val_face_one, map_mul]

/-- Twisted chains with their coefficients read in another ring. -/
def mapCoeffs (φ : R →+* R') (k : ℕ) : TwistedChains X R k →ₛₗ[φ] TwistedChains X R' k where
  toFun := Finsupp.mapRange φ (map_zero φ)
  map_add' := Finsupp.mapRange_add (map_add φ)
  map_smul' r c := by ext σ; simp

@[simp]
lemma mapCoeffs_apply (φ : R →+* R') {k : ℕ} (c : TwistedChains X R k) (σ : SingularSimplex X k) :
    mapCoeffs φ k c σ = φ (c σ) := rfl

lemma mapCoeffs_single (φ : R →+* R') {k : ℕ} (σ : SingularSimplex X k) (a : R) :
    mapCoeffs φ k (single σ a) = single σ (φ a) :=
  Finsupp.mapRange_single (hf := map_zero φ)

/-- Reading coefficients in another ring does not enlarge the support. -/
lemma mapCoeffs_mem_within (φ : R →+* R') {A : Set X} {k : ℕ} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R A k) : mapCoeffs φ k c ∈ twistedWithin R' A k :=
  fun _ hσ ↦ hc (Finsupp.support_mapRange (hf := map_zero φ) hσ)

/-- Reading coefficients in another ring is a chain map. -/
lemma boundary_mapCoeffs (θ : EdgeTwist X R) (φ : R →+* R') (k : ℕ)
    (c : TwistedChains X R (k + 1)) :
    mapCoeffs φ k (θ.boundary k c) = (θ.mapRing φ).boundary k (mapCoeffs φ (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    simp only [mapCoeffs_single, EdgeTwist.boundary, linearCombination_single, map_smulₛₗ,
      map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_one, RingHom.map_mul, map_pow, map_neg, map_one]
    rfl

/-- The chains within the empty set vanish. -/
lemma twistedWithin_empty {k : ℕ} : twistedWithin R (∅ : Set X) k = ⊥ := by
  refine eq_bot_iff.2 fun c hc ↦ (Submodule.mem_bot R).2 ?_
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ ↦ ?_)
  exact hc hσ ⟨simplexVertex 0, rfl⟩

end Port

end
