/-
The monopole Floer complex modulo two, and the independence of its groups from the data.
-/
import Canon.Lemmas.Supplements.Monopole.FieldTwo
import Canon.Lemmas.MonopoleFloer.ModTwo.Cohomology

/-!
# Uniqueness of the monopole Floer groups modulo two

The numbers of trajectories modulo two define a complex.  The groups that the data of a spin-c
structure give over the field with two elements are isomorphic for all data, and so are the modules
over the polynomials in `U`.

## Main results

* `Supplements.Monopole.isComplex_checkMatrix_modTwo`: **the “to” complex** modulo two.
* `Supplements.Monopole.nonempty_linearEquiv_of_isCheckHomologyModTwo`: the “to” homology.
* `Supplements.Monopole.nonempty_linearEquiv_of_isHatCohomologyModTwo`: the “from” cohomology.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer

noncomputable section

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The “to” complex modulo two** is a complex: the square of its differential is zero. -/
theorem isComplex_checkMatrix_modTwo [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : IsFloerDatum o s he u q) :
    let δ := checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
      (fun a b => parity (rigidReducibleTrajectories he u q a b))
    (∀ x, {y | δ x y ≠ 0}.Finite) ∧ matrixEndomorphism δ ∘ₗ matrixEndomorphism δ = 0 := by
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨h1, h2, h3⟩ := isComplex_checkMatrix h d
  obtain ⟨-, -, -, hq, ha⟩ := h
  rw [checkMatrix_modTwo hq ha d h2]
  exact ⟨fun x => (h1 x).subset fun y hy h0 => hy (by simp [h0]),
    matrixEndomorphism_comp_self_modTwo h1 (LinearMap.ext h3)⟩

/-- **The “to” homology modulo two** does not depend on the data, as a module. -/
theorem nonempty_linearEquiv_of_isCheckHomologyModTwo {V V' : ModuleCat.{0} (ZMod 2)[X]}
    (h : IsCheckHomologyModTwo o s V) (h' : IsCheckHomologyModTwo o s V') :
    Nonempty (V ≃ₗ[(ZMod 2)[X]] V') :=
  nonempty_linearEquiv_of_isCheckHomology (isCheckHomology_zmodTwo_iff.2 h)
    (isCheckHomology_zmodTwo_iff.2 h')

/-- **The “to” homology modulo two** does not depend on the data, as a group. -/
theorem nonempty_addEquiv_of_isCheckHomologyModTwo {V V' : ModuleCat.{0} (ZMod 2)[X]}
    (h : IsCheckHomologyModTwo o s V) (h' : IsCheckHomologyModTwo o s V') : Nonempty (V ≃+ V') :=
  (nonempty_linearEquiv_of_isCheckHomologyModTwo h h').map LinearEquiv.toAddEquiv

/-- **The “from” cohomology modulo two** does not depend on the data. -/
theorem nonempty_linearEquiv_of_isHatCohomologyModTwo {V V' : ModuleCat.{0} (ZMod 2)}
    (h : IsHatCohomologyModTwo o s V) (h' : IsHatCohomologyModTwo o s V') :
    Nonempty (V ≃ₗ[ZMod 2] V') := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨W, hW, ⟨f⟩⟩ := exists_isCheckHomologyModTwo_of_isHatCohomologyModTwo h
  obtain ⟨W', hW', ⟨f'⟩⟩ := exists_isCheckHomologyModTwo_of_isHatCohomologyModTwo h'
  obtain ⟨g⟩ := nonempty_addEquiv_of_isCheckHomologyModTwo hW hW'
  let k := f.trans (g.trans f'.symm)
  exact ⟨k.toLinearEquiv (ZMod.map_smul k.toAddMonoidHom)⟩

end Supplements.Monopole
