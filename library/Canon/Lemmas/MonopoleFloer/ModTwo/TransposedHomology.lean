/-
The homology of the “from” complex of monopole Floer theory modulo two, and of its dual.
-/
import Canon.Lemmas.Supplements.Monopole.UniqueModTwo
import Canon.Lemmas.MonopoleFloer.DualComplex
import Canon.Lemmas.MonopoleFloer.TransposedMatrix

/-!
# The “from” complex modulo two and its dual

The “from” complex of a Floer datum has finitely many generators in each degree, and its
differential lowers the degree by one. So over the field with two elements it has the same homology
as its dual, and the “from” cohomology is the homology of the “from” complex of every datum.

## Main results

* `MonopoleFloer.IsFloerDatum.nonempty_matrixHomology_transpose_equiv`: **the dual complex**.
* `MonopoleFloer.IsFloerDatum.isHatCohomologyModTwo_iff`: **the “from” cohomology** is the homology
  of the “from” complex.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer.IsFloerDatum

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The “from” complex modulo two** has the same homology as the transpose of its matrix on the
finitely supported cochains. -/
theorem nonempty_matrixHomology_transpose_equiv (h : IsFloerDatum o s he u q) :
    let k := hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
      (fun a b => parity (rigidReducibleTrajectories he u q a b))
    Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[ZMod 2] matrixHomology k) := by
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨N, deg, -, hk, hf, -⟩ := exists_degree_equiv_dualCohomology h d (ZMod 2)
  obtain ⟨-, -, -, hq, ha⟩ := h
  simp only [intCast_integralRigid hq ha, intCast_integralRigidReducible hq ha] at hk
  exact MonopoleFloer.nonempty_matrixHomology_transpose_equiv hf (Equiv.subRight 1) hk

/-- **The “from” cohomology modulo two** is the homology of the “from” complex of any datum. -/
theorem isHatCohomologyModTwo_iff (h : IsFloerDatum o s he u q) {V : ModuleCat.{0} (ZMod 2)} :
    IsHatCohomologyModTwo o s V ↔
      Nonempty (matrixHomology (hatMatrix (irreducibleClasses he u q) (stableClasses he u q)
        (unstableClasses he u q) (fun a b => parity (rigidTrajectories he u q a b))
        (fun a b => parity (rigidReducibleTrajectories he u q a b))) ≃ₗ[ZMod 2] V) := by
  borelize Y
  obtain ⟨f⟩ := h.nonempty_matrixHomology_transpose_equiv
  constructor
  · rintro ⟨hY, e', he', u', q', h', ⟨g⟩⟩
    obtain ⟨k⟩ := Supplements.Monopole.nonempty_linearEquiv_of_isHatCohomologyModTwo
      (V := matrixHomology _) (V' := matrixHomology _) ⟨hY, e, he, u, q, h, ⟨.refl _ _⟩⟩
      ⟨hY, e', he', u', q', h', ⟨.refl _ _⟩⟩
    exact ⟨f.symm.trans (k.trans g)⟩
  · rintro ⟨g⟩
    exact ⟨‹_›, e, he, u, q, h, ⟨f.trans g⟩⟩

end MonopoleFloer.IsFloerDatum
