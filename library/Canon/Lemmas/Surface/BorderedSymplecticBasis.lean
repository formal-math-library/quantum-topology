/-
A surface with one boundary circle has a symplectic basis.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.SymplecticForm
import Canon.Surface.SymplecticBasis

/-!
# Symplectic bases of bordered surfaces

The classes of free generators in which the boundary circle is the surface relator generate the
first homology, which is free of that rank, and the intersection form is a sign times the
symplectic form on them; exchanging the two halves where the sign is `-1` gives a symplectic
basis.

## Main results

* `Surface.IsOfType.exists_isSymplecticBasis`: a symplectic basis exists.
-/

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- **A symplectic basis exists** on an oriented surface of genus `g` with one boundary circle. -/
theorem IsOfType.exists_isSymplecticBasis {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}
    (hS : IsOfType S g 1 0) (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), IsSymplecticBasis o b := by
  classical
  have := hS.pathConnectedSpace
  obtain ⟨γ, hγx, E, hγi, hrange, hE⟩ := hS.exists_boundaryFrame hx₀
  obtain ⟨Q, hQ, -, k, hk, hQv⟩ :=
    hS.exists_symplectic_isHomologyIntersectionForm o γ hγi hrange hγx E hE
  obtain ⟨eab⟩ := (hS : IsOfType S g (0 + 1) 0).nonempty_addEquiv_abelianization x₀
  let L : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) ≃ₗ[ℤ] (Fin (2 * g + 0) → ℤ) :=
    ((Hurewicz.hurewiczAddEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀).symm.trans
      eab).toIntLinearEquiv
  have := Module.Finite.equiv L.symm
  have := Module.Free.of_equiv L.symm
  let v : Fin g ⊕ Fin g → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S) := fun x =>
    Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
      (Additive.ofMul (E.symm (FreeGroup.of x)))
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := fun a _ => by
    obtain ⟨c, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
    obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
    obtain ⟨c, rfl⟩ := E.symm.surjective c
    induction c using FreeGroup.induction_on with
    | C1 => rw [map_one, ofMul_one, map_zero]; exact zero_mem _
    | of x => exact Submodule.subset_span ⟨x, rfl⟩
    | inv_of x hx => rw [map_inv, ofMul_inv, map_neg]; exact neg_mem (hx trivial)
    | mul p q hp hq => rw [map_mul, ofMul_mul, map_add]; exact add_mem (hp trivial) (hq trivial)
  have hcard : Fintype.card (Fin g ⊕ Fin g) = Module.finrank ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := by
    rw [L.finrank_eq, Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin]
    omega
  let c := basisOfTopLeSpanOfCardEqFinrank v hspan hcard
  have hc : ∀ x, c x = v x := fun x => by simp [c]
  have hJ : ∀ x y : Fin g ⊕ Fin g, symplecticSum (Pi.single x 1) (Pi.single y 1) =
      -Matrix.J (Fin g) ℤ x y := by
    intro x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [symplecticSum, Matrix.J, Matrix.one_apply, Pi.single_apply, eq_comm]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with rfl | rfl
  · exact ⟨c, Q, hQ, fun x y => by rw [hc, hc, hQv, hJ, one_mul]⟩
  · refine ⟨c.reindex (Equiv.sumComm _ _), Q, hQ, fun x y => ?_⟩
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, hc, hc, hQv, hJ]
    rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp

end Surface

end
