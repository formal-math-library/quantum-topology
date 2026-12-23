import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The dimensions of the boxes and of their centres are invariants

An isomorphism of λ-lattices of commuting squares carries each box isomorphically onto the box
with the same indices, and a duality onto the box one step up. So the dimensions of the boxes and
of their centres separate standard invariants, and a subfactor with a box and the box one step up
of different centres is not isomorphic to its dual.

## Main results

* `SmallIndexSubfactors.finrank_center_congr`
* `SmallIndexSubfactors.boxEquiv_of_isomorphic`, `SmallIndexSubfactors.boxEquiv_of_isDual`
* `SmallIndexSubfactors.not_haveIsomorphic_dual_of_finrank_center_ne`
-/

open Module Subfactor

universe x y z w

namespace SmallIndexSubfactors

/-- Isomorphic algebras have centres of the same dimension. -/
theorem finrank_center_congr {A : Type x} {B : Type y} [Ring A] [Algebra ℂ A] [Ring B]
    [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    finrank ℂ (Subalgebra.center ℂ A) = finrank ℂ (Subalgebra.center ℂ B) := by
  have hmem : ∀ {C : Type _} {D : Type _} [Ring C] [Algebra ℂ C] [Ring D] [Algebra ℂ D]
      (f : C ≃ₐ[ℂ] D) (c : C), c ∈ Subalgebra.center ℂ C → f c ∈ Subalgebra.center ℂ D := by
    intro C D _ _ _ _ f c hc
    refine Subalgebra.mem_center_iff.2 fun d => f.symm.injective ?_
    simp [Subalgebra.mem_center_iff.1 hc]
  refine LinearEquiv.finrank_eq
    { toFun := fun c => ⟨e c, hmem e c c.2⟩
      invFun := fun c => ⟨e.symm c, ?_⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun c d => Subtype.ext (map_add e _ _)
      map_smul' := fun r c => Subtype.ext (map_smul e r _) }
  refine Subalgebra.mem_center_iff.2 fun a => e.injective ?_
  simp [Subalgebra.mem_center_iff.1 c.2 (e a)]

variable {𝔄 : Type x} {𝔅 : Type y} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {G : CommutingSquareLattice 𝔄}
  {G' : CommutingSquareLattice 𝔅}

/-- Isomorphic lattices have isomorphic boxes. -/
theorem boxEquiv_of_isomorphic (h : G.Isomorphic G') (i j : ℕ) :
    Nonempty (G.alg i j ≃ₐ[ℂ] G'.alg i j) := by
  obtain ⟨φ, hφ, -⟩ := h
  let f : G.alg i j →ₐ[ℂ] G'.alg i j :=
    { toFun := fun x => ⟨φ x, (hφ i j x).1 x.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ _ _)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ _ _)
      commutes' := fun r => Subtype.ext (by
        change φ (algebraMap ℂ 𝔄 r) = algebraMap ℂ 𝔅 r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one]) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun x y hxy =>
    Subtype.ext (φ.injective (congrArg Subtype.val hxy)), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := φ.surjective (y : 𝔅)
  exact ⟨⟨x, (hφ i j x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩

/-- The boxes of a dual lattice are those of the lattice one step up. -/
theorem boxEquiv_of_isDual (h : G.IsDual G') (i j : ℕ) :
    Nonempty (G'.alg i j ≃ₐ[ℂ] G.alg (i + 1) (j + 1)) := by
  obtain ⟨ψ, hψ, hmem, hsurj, -⟩ := h
  let f : G'.alg i j →ₐ[ℂ] G.alg (i + 1) (j + 1) :=
    { toFun := fun x => ⟨ψ x, (hmem i j x).1 x.2⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ _ _)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun x y => Subtype.ext (map_add ψ _ _)
      commutes' := fun r => Subtype.ext (ψ.toAlgHom.commutes r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun x y hxy =>
    Subtype.ext (hψ (congrArg Subtype.val hxy)), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := hsurj i j y y.2
  exact ⟨⟨x, (hmem i j x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩

variable {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- Subfactors with isomorphic standard invariants have, in any two standard invariants, boxes
with the same dimensions and centres of the same dimensions. -/
theorem finrank_box_congr (h : HaveIsomorphicStandardInvariants N M P Q)
    (hG : IsStandardInvariant N M G) (hG' : IsStandardInvariant P Q G') (i j : ℕ) :
    finrank ℂ (G.alg i j) = finrank ℂ (G'.alg i j) ∧
      finrank ℂ (Subalgebra.center ℂ (G.alg i j)) =
        finrank ℂ (Subalgebra.center ℂ (G'.alg i j)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, e⟩ := h
  obtain ⟨f⟩ := boxEquiv_of_isomorphic
    (((standardInvariant_isomorphic hG h₁).trans e).trans (standardInvariant_isomorphic h₂ hG')) i j
  exact ⟨f.toLinearEquiv.finrank_eq, finrank_center_congr f⟩

/-- A subfactor with a box and the box one step up of different centres does not have the
standard invariant of a subfactor with the dual one. -/
theorem not_haveIsomorphic_dual_of_finrank_center_ne (hG : IsStandardInvariant N M G)
    (hd : HaveDualStandardInvariants N M P Q) {i j : ℕ}
    (hne : finrank ℂ (Subalgebra.center ℂ (G.alg i j)) ≠
      finrank ℂ (Subalgebra.center ℂ (G.alg (i + 1) (j + 1)))) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := fun h => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, d⟩ := hd
  obtain ⟨f⟩ := boxEquiv_of_isDual d i j
  obtain ⟨g⟩ := boxEquiv_of_isomorphic (standardInvariant_isomorphic hG h₁) (i + 1) (j + 1)
  exact hne ((finrank_box_congr h hG h₂ i j).2.trans
    ((finrank_center_congr f).trans (finrank_center_congr g).symm))

end SmallIndexSubfactors
