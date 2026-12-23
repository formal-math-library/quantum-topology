/-
The group beneath the “to” monopole Floer homology modulo two.
-/
import Canon.Lemmas.Supplements.Monopole.UniqueModTwo

/-!
# The group beneath the “to” homology modulo two

The variable `U` acts on the “to” monopole Floer homology through a section of a line bundle.  The
group on which it acts is the homology of the “to” complex, where no section enters.

## Main result

* `MonopoleFloer.IsCheckHomologyModTwo.nonempty_addEquiv_matrixHomology`: the group.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **As a group the “to” homology modulo two is the homology of the “to” complex** of any data,
whatever basepoint and section define the action of `U`. -/
theorem IsCheckHomologyModTwo.nonempty_addEquiv_matrixHomology {B : ModuleCat.{0} (ZMod 2)[X]}
    (hB : IsCheckHomologyModTwo o s B) (h : IsFloerDatum o s he u q) :
    Nonempty (B ≃+ matrixHomology (checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
      fun a b => parity (rigidReducibleTrajectories he u q a b))) := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  obtain ⟨p⟩ := (inferInstance : Nonempty Y)
  obtain ⟨σ, hσ⟩ := exists_isGenericSection h.2.2.1 h.2.1.1.2.1 h.2.2.2.1 h.2.2.2.2 p
  obtain ⟨f⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv
    (hasChainAction o s e he u q h p σ hσ)
  obtain ⟨g⟩ := Supplements.Monopole.nonempty_addEquiv_of_isCheckHomologyModTwo hB
    ⟨‹_›, e, he, u, q, h, p, σ, hσ, ⟨LinearEquiv.refl _ _⟩⟩
  exact ⟨g.trans f.symm⟩

end MonopoleFloer
