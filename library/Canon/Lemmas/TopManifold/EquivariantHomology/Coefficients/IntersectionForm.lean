/-
The equivariant intersection form with coefficients in a ring over the group algebra.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Coefficients.Symmetry
import Canon.Lemmas.TopManifold.EquivariantHomology.IntersectionForm
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# The equivariant intersection form with coefficients

Let `V` be a compact oriented 4-manifold with a cocycle in a group `Γ` and let `S` be a ring with
involution over the group algebra.  By Poincaré duality a cycle with coefficients in `S` is the cap
product of a relative cocycle, whose value on another cycle is the equivariant intersection number.
This is a hermitian form on `H₂(V; S)`, and it extends the form on `H₂(V; ℤ[Γ])`.

## Main definitions

* `TopManifold.EquivariantHomology.IsExtendIntersectionNumber ι a z x y r`: `λ(x, y) = r`.
* `TopManifold.EquivariantHomology.IsExtendGenerating ι a x`: the cycles `x i` generate the homology
  up to factors that are no divisors of zero.

## Main results

* `TopManifold.EquivariantHomology.exists_extendForm`: the form.
* `TopManifold.EquivariantHomology.IsIntersectionNumber.extend`: integral classes.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank FarTopology.Rho
open scoped nonZeroDivisors

noncomputable section

namespace TopManifold.EquivariantHomology

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {S : Type} [Ring S]
  (ι : MonoidAlgebra ℂ Γ →+* S)

/-- The chains `x i` with coefficients in the ring `S` are cycles, and they generate the homology up
to factors that are no divisors of zero: such a multiple of every cycle is a combination of them up
to a boundary. -/
def IsExtendGenerating (a : singularCochain V Γ 1) {n k : ℕ}
    (x : Fin k → ((TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌ →₀ S)) : Prop :=
  (∀ i, extendBoundary ι a n (x i) = 0) ∧ ∀ y, extendBoundary ι a n y = 0 →
    ∃ u ∈ S⁰, ∃ d : Fin k → S, ∃ w, u • y - ∑ i, d i • x i = extendBoundary ι a (n + 1) w

variable {ι} in
/-- For forms that vanish on boundaries a generating family spans a multiple of every cycle. -/
theorem IsExtendGenerating.exists_smul {a : singularCochain V Γ 1} {n k : ℕ}
    {Λ : (extendBoundary ι a n).ker → (extendBoundary ι a n).ker →ₗ[S] S}
    (hΛ : ∀ x y, x.1 ∈ (extendBoundary ι a (n + 1)).range → Λ y x = 0)
    {x : Fin k → (extendBoundary ι a n).ker} (hx : IsExtendGenerating ι a fun i => (x i).1)
    (y : (extendBoundary ι a n).ker) :
    ∃ u ∈ S⁰, ∃ d : Fin k → S, ∀ w, Λ w (u • y) = Λ w (∑ i, d i • x i) := by
  obtain ⟨u, hu, d, v, hv⟩ := hx.2 y.1 y.2
  refine ⟨u, hu, d, fun w => sub_eq_zero.1 ((map_sub (Λ w) _ _).symm.trans (hΛ _ _ ⟨v, ?_⟩))⟩
  rw [← hv]
  simp

variable [StarRing S]

/-- The element `r` of the ring `S` is the **equivariant intersection number** `λ(x, y)` of two
`2`-cycles with coefficients in `S`: it is the value on `x` of a relative cocycle `φ` which is
Poincaré dual to `y`, that is whose cap product with the relative fundamental cycle `z` is
homologous to `y`. -/
def IsExtendIntersectionNumber (a : singularCochain V Γ 1) (z : singularChain V 4)
    (x y : (TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌ →₀ S) (r : S) : Prop :=
  ∃ φ ∈ extendCocycles ι a (boundary 4 V),
    (∃ w, extendCap ι a 2 2 4 z φ - y = extendBoundary ι a 2 w) ∧
      r = Finsupp.linearCombination S φ x

variable {ι} {a : singularCochain V Γ 1} {z : singularChain V 4}

/-- The equivariant intersection number of two integral cycles, read in the ring. -/
theorem IsIntersectionNumber.extend (hι : ∀ r, ι (adjointElement r) = star (ι r))
    {x y : CoverChain ℤ V Γ 2} {r : MonoidAlgebra ℂ Γ} (h : IsIntersectionNumber a z x y r) :
    IsExtendIntersectionNumber ι a z (extendChain ι (complexChain x))
      (extendChain ι (complexChain y)) (ι r) := by
  obtain ⟨φ, hφ, ⟨w, hw⟩, rfl⟩ := h
  refine ⟨fun σ => ι (φ σ), ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, fun c => ?_⟩,
    ⟨extendChain ι w, ?_⟩, (linearCombination_extendChain ι φ _).symm⟩
  · rw [mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, map_zero]
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h h' => rw [map_add, map_add, h, h', add_zero]
    | single σ s =>
      have h1 : extendBoundary ι a 2 (Finsupp.single σ s) =
          s • extendChain ι (coverBoundary ℂ a 2 (Finsupp.single σ 1)) := by
        rw [← extendBoundary_extendChain, extendChain_single, map_one, ← map_smul,
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, linearCombination_extendChain, linearCombination_coverBoundary_eq_zero hφ.2,
        map_zero, smul_zero]
  · have h1 := extendCap_sum hι (a := a) (q := 2) (T := Unit) (f := fun _ => φ) (u := fun _ => 1) z
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, star_one, one_smul] at h1
    rw [h1, extendBoundary_extendChain, ← hw, map_sub]
    rfl

/-- **The intersection form** on `H₂(V; S)`: it is defined on all pairs of cycles, it is linear in
the first variable and hermitian, and it vanishes on boundaries. -/
theorem exists_extendForm (hι : ∀ r, ι (adjointElement r) = star (ι r)) [CompactSpace V]
    (hV : IsTopologicalManifold 4 V) (ha : IsGroupCocycle a) (hz : IsRelativeFundamentalCycle z) :
    ∃ Λ : (extendBoundary ι a 1).ker → (extendBoundary ι a 1).ker →ₗ[S] S,
      (∀ x y, Λ y x = star (Λ x y)) ∧ (∀ x y, x.1 ∈ (extendBoundary ι a 2).range → Λ y x = 0) ∧
        ∀ x y r, IsExtendIntersectionNumber ι a z x.1 y.1 r ↔ r = Λ y x := by
  choose φ hφ w hw using fun y : (extendBoundary ι a 1).ker =>
    exists_extendCap_sub_eq hι hV ha hz (LinearMap.mem_ker.1 y.2)
  have hval : ∀ {ψ θ : singularCochain V S 2} {y : (TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌ →₀ S}
      {w : (TopCat.toSSet.obj (TopCat.of V)) _⦋3⦌ →₀ S}, ψ ∈ extendCocycles ι a (boundary 4 V) →
        extendCap ι a 2 2 4 z θ - y = extendBoundary ι a 2 w →
        Finsupp.linearCombination S ψ y =
          Finsupp.linearCombination S ψ (extendCap ι a 2 2 4 z θ) := fun {ψ θ y w} hψ h => by
    have h1 := congrArg (Finsupp.linearCombination S ψ) h
    rw [map_sub, hψ.2, sub_eq_zero] at h1
    exact h1.symm
  have hsymm : ∀ {ψ : singularCochain V S 2} {y : (TopCat.toSSet.obj (TopCat.of V)) _⦋2⦌ →₀ S}
      {w : (TopCat.toSSet.obj (TopCat.of V)) _⦋3⦌ →₀ S} (x : (extendBoundary ι a 1).ker),
      ψ ∈ extendCocycles ι a (boundary 4 V) →
        extendCap ι a 2 2 4 z ψ - y = extendBoundary ι a 2 w →
        Finsupp.linearCombination S ψ x.1 = star (Finsupp.linearCombination S (φ x) y) :=
    fun {ψ y w} x hψ h => by
      rw [hval hψ (hw x), hval (hφ x) h,
        linearCombination_extendCap_symm hι ha hz.1 (hφ x) hψ]
  refine ⟨fun y => (Finsupp.linearCombination S (φ y)).comp (extendBoundary ι a 1).ker.subtype,
    fun x y => hsymm x (hφ y) (hw y), ?_, fun x y r => ⟨?_, fun h => ⟨φ y, hφ y, ⟨w y, hw y⟩, h⟩⟩⟩
  · rintro ⟨_, hx⟩ y ⟨v, rfl⟩
    exact (hφ y).2 v
  · rintro ⟨ψ, hψ, ⟨v, hv⟩, rfl⟩
    exact (hsymm x hψ hv).trans (hsymm x (hφ y) (hw y)).symm

end TopManifold.EquivariantHomology

end
