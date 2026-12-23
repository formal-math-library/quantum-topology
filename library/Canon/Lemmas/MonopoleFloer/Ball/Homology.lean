/-
The “to” monopole Floer homology with the map `U` of a section over a ball in the cylinder.
-/
import Canon.Lemmas.Supplements.Monopole.UniqueModTwo
import Canon.Lemmas.MonopoleFloer.Ball.Counts

/-!
# Monopole Floer homology with a section over a ball

The map `U` of the “to” monopole Floer homology counts the trajectories at which a section of the
line bundle of a basepoint vanishes.  A section over the blown-up configurations on a ball around a
point of the cylinder gives the same homology, as a module over the polynomials in `U`, as one over
those on the slice at time zero.

## Main result

* `MonopoleFloer.IsFloerDatum.isCheckHomologyModTwo_iff_of_isGenericOver`
-/

open scoped Manifold ContDiff Quaternion Polynomial
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {o : Manifold.Orientation (𝓡 3) Y} {c : Manifold.VectorFieldClass (𝓡 3) Y}
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : Option (Fin 3) → (x : X) → TangentSpace I x} {j : X → ℝ × Y}
  {x : X} {s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ}

/-- **The “to” homology with a section over a ball.**  Let `m` and `mb` be the numbers modulo two of
the trajectories in the moduli spaces of dimension two, and of the reducible ones in theirs, at
whose restriction to the ball the generic section `s` vanishes.  The map `U` made of these numbers
gives the same module over `F₂[U]` as sections over the slice at time zero. -/
theorem IsFloerDatum.isCheckHomologyModTwo_iff_of_isGenericOver (h : IsFloerDatum o c he u q)
    (hj : IsPiece e f j)
    (hX : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ pathsOver j)
    (hs : IsGenericOver he u q f j x s)
    {m mb : CriticalClass he u q → CriticalClass he u q → ZMod 2}
    (hm : ∀ a b, m a b = parity {P | ∃ γ, IsTrajectory he u q a b γ ∧ HasDimension he u q γ 2 ∧
      s ((pathField he u q γ).restrict f j) = 0 ∧ P = gaugeOrbit he u γ})
    (hmb : ∀ a b, mb a b = parity {P | ∃ γ, IsTrajectory he u q a b γ ∧
      (∀ t, (γ t).radius = 0) ∧ HasReducibleDimension he u q γ 2 ∧
        s ((pathField he u q γ).restrict f j) = 0 ∧ P = gaugeOrbit he u γ})
    {V : ModuleCat.{0} (ZMod 2)[X]} :
    IsCheckHomologyModTwo o c V ↔ Nonempty (matrixModuleHomology
      (checkMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
        (fun a b => parity (rigidTrajectories he u q a b))
        fun a b => parity (rigidReducibleTrajectories he u q a b))
      (checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q) (unstableClasses he u q)
        (fun a b => parity (rigidTrajectories he u q a b))
        (fun a b => parity (rigidReducibleTrajectories he u q a b)) m mb) ≃ₗ[(ZMod 2)[X]] V) := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  have ⟨_, ⟨hu', _⟩, hu, hq, ha⟩ := h
  obtain ⟨σ, hσ, h1, h2⟩ := hs.exists_isGenericSection hu hu'.2.1 hq ha hj hX
  obtain rfl : m = fun a b => parity (cutTrajectories he u q σ a b) :=
    funext₂ fun a b => (hm a b).trans (congrArg parity (h1 a b).symm)
  obtain rfl : mb = fun a b => parity (cutReducibleTrajectories he u q σ a b) :=
    funext₂ fun a b => (hmb a b).trans (congrArg parity (h2 a b).symm)
  have key {W : ModuleCat.{0} (ZMod 2)[X]} (hW) : IsCheckHomologyModTwo o c W :=
    ⟨‹_›, e, he, u, q, h, (j x).2, σ, hσ, hW⟩
  exact ⟨fun hV => Supplements.Monopole.nonempty_linearEquiv_of_isCheckHomologyModTwo
    (key (W := .of _ _) ⟨.refl _ _⟩) hV, key⟩

end MonopoleFloer
