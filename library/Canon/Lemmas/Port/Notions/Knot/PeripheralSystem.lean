import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient

/-!
# The peripheral system of a knot

The group of a knot complement, based at a point of the boundary torus of a tube, with the
classes of the curves `a μ + b λ` on that torus, and the pair of the meridian and the preferred
longitude of a knot in the 3-sphere.
-/

noncomputable section

namespace Port

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- A point of the boundary torus of a tube, given by its coordinates, as a base point for the
fundamental group of the complement of the core.

-/
def IsTube.torusBasePoint (hτ : IsTube τ) (p : Torus) : ↥(tubeCore τ)ᶜ :=
  ⟨τ (SolidTorus.boundaryMap p), hτ.boundaryMap_notMem_tubeCore p⟩

/-- The class, in the fundamental group of the complement of the core based at the point `p` of
the boundary torus, of the loop on that torus which winds `a` times round the meridian and `b`
times along the tube. The meridian is the case `(1, 0)` and the push-off with framing `k` is
`(k, 1)`; which of these is the preferred longitude is decided in `IsTube.IsPeripheralPair`. -/
def IsTube.peripheralClass (hτ : IsTube τ) (p : Torus) (a b : ℤ) :
    FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p) :=
  FundamentalGroup.mapOfEq
    (((ContinuousMap.mk hτ.torusBasePoint hτ.torusToCompl.continuous).comp
      (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp (torusCurve a b))
    (by simp [torusCurve, ← Prod.one_eq_mk]; rfl) (FundamentalGroup.fromPath ⟦circlePath⟧)

/-- `μ` and `ℓ` are the meridian and the preferred longitude, based at a point of the boundary
torus, of the knot at the core of a tube in the 3-sphere: the tube preserves orientation, `μ` runs
once positively round the meridian, and `ℓ` is the push-off, running once along the core, which is
null-homologous in the complement of the knot.

-/
def IsTube.IsPeripheralPair {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (p : Torus)
    (μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)) : Prop :=
  IsOrientationPreservingTube τ ∧ μ = hτ.peripheralClass p 1 0 ∧
    ∃ k, ℓ = hτ.peripheralClass p k 1 ∧ IsNullHomologous ℓ

end Port
