import Canon.Lemmas.QuantumGroup.RealizationStandard
import Canon.Published3.QuantumGroup.MinimalRealization

/-!
# The realization of the affine Cartan matrix `A₁⁽¹⁾` in coordinates

The realization of the affine Cartan matrix `A₁⁽¹⁾` on `ℂ³` is the minimal realization in which the
further vector `d` has the values `α₀ (d) = 1` and `α₁ (d) = 0`.

## Main definitions and results

* `Published3.Links.AffineRealization.minimal`: this minimal realization.
* `Published3.Links.AffineRealization.coordinates`: the isomorphism of the two spaces.
* `Published3.Links.AffineRealization.exists_equiv_minimalRealization`: it respects the coroots and
  the roots.
-/

noncomputable section

namespace Published3.Links.AffineRealization

open _root_.QuantumGroup

/-- The simple roots of `A₁⁽¹⁾` with the values `1` and `0` at the further vector are linearly
independent. -/
theorem linearIndependent_rootValues :
    LinearIndependent ℂ (rootValues CartanDatum.affineA1 fun _ : Fin 1 => {0}) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h0 : g 0 = 0 := by simpa [rootValues] using congrFun hg (Sum.inr 0)
  have h1 : g 1 = 0 := by
    simpa [rootValues, CartanDatum.affineA1, CartanDatum.ofSymm, h0] using congrFun hg (Sum.inl 0)
  exact Fin.forall_fin_two.2 ⟨h0, h1⟩

/-- The minimal realization of `A₁⁽¹⁾` in which the simple roots have the values `1` and `0` at the
further vector. -/
def minimal : Realization CartanDatum.affineA1 (Fin 2 ⊕ Fin 1 → ℂ) :=
  minimalRealization CartanDatum.affineA1 (fun _ : Fin 1 => {0})
    (by rw [CartanDatum.rank_affineA1]; rfl) linearIndependent_rootValues

/-- The isomorphism that numbers the coordinates for the two coroots and for the further vector. -/
def coordinates : (Fin 2 ⊕ Fin 1 → ℂ) ≃ₗ[ℂ] Fin 3 → ℂ :=
  LinearEquiv.funCongrLeft ℂ ℂ (finSumFinEquiv (m := 2) (n := 1)).symm

/-- The isomorphism in coordinates. -/
theorem coordinates_apply (v : Fin 2 ⊕ Fin 1 → ℂ) :
    coordinates v = ![v (Sum.inl 0), v (Sum.inl 1), v (Sum.inr 0)] := by
  funext x
  fin_cases x <;> rfl

/-- **The simple coroots agree** under the isomorphism of the two spaces. -/
theorem coordinates_coroot (i : Fin 2) :
    coordinates (minimal.coroot i) = Realization.affineSpace.coroot i := by
  have h : minimal.coroot i = Pi.single (Sum.inl i) 1 := rfl
  rw [coordinates_apply, h]
  funext x
  fin_cases i <;> fin_cases x <;> simp [Realization.affineSpace]

/-- **The simple roots agree** under the isomorphism of the two spaces. -/
theorem root_coordinates (j : Fin 2) (v : Fin 2 ⊕ Fin 1 → ℂ) :
    Realization.affineSpace.root j (coordinates v) = minimal.root j v := by
  have h : minimal.root j v = ∑ x, v x * rootValues CartanDatum.affineA1 (fun _ => {0}) j x :=
    Fintype.linearCombination_apply ..
  rw [coordinates_apply, h]
  fin_cases j <;>
    simp [Realization.affineSpace, rootValues, CartanDatum.affineA1, CartanDatum.ofSymm] <;> ring

/-- **The realization on `ℂ³`** is isomorphic to the minimal realization in which the simple roots
have the values `1` and `0` at the further vector. -/
theorem exists_equiv_minimalRealization :
    ∃ (hS : _) (he : _) (e : (Fin 2 ⊕ Fin 1 → ℂ) ≃ₗ[ℂ] Fin 3 → ℂ),
      let R := minimalRealization CartanDatum.affineA1 (fun _ : Fin 1 => {0}) hS he
      (∀ i, e (R.coroot i) = Realization.affineSpace.coroot i) ∧
        ∀ j v, Realization.affineSpace.root j (e v) = R.root j v :=
  ⟨_, linearIndependent_rootValues, coordinates, coordinates_coroot, root_coordinates⟩

end Published3.Links.AffineRealization
