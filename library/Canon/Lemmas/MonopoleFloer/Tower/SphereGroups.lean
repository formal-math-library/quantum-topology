/-
The monopole Floer groups of the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.MonopoleFloer.Reversal.Duality
import Canon.Lemmas.MonopoleFloer.Tower.IntegralGroups
import Canon.Lemmas.MonopoleFloer.Tower.SphereDatum

/-!
# The groups of the three-sphere

A perturbation with a single reducible zero also gives one for the opposite orientation.  So the
groups of the three-sphere are known for both orientations: the “to” homology is a tower, and so is
the “from” cohomology.

## Main results

* `MonopoleFloer.HasOneZero.reverse`: the opposite orientation.
* `MonopoleFloer.exists_isFloerDatum_sphere`: data with a single reducible zero on the three-sphere.
* `MonopoleFloer.isCheckHomologyModTwo_sphere`, `MonopoleFloer.isHatCohomologyModTwo_sphere`: the
  groups modulo two.
* `MonopoleFloer.isCheckHomology_sphere`, `MonopoleFloer.isHatCohomology_sphere`: the groups over
  any commutative ring.
-/

open scoped Manifold ContDiff Polynomial Quaternion
open Set Metric Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The Dirac operator of the opposite orientation. -/
theorem reducibleDirac_reverse (φ : Y → ℍ[ℝ]) :
    reducibleDirac he.neg (-u) (reverse q) (-a) φ = -reducibleDirac he u q a φ := by
  funext y
  have h (s : ℝ) : (reverse q (-a, s • φ)).2 y = -(q (a, s • φ)).2 y := by
    simp [reverse, mirror]
  simp only [reducibleDirac, h, deriv.fun_neg, diracOperator_neg he, Pi.neg_apply, neg_add]

/-- **The opposite orientation** has a perturbation with a single zero when the given one has. -/
theorem HasOneZero.reverse (h : HasOneZero he u q a) :
    HasOneZero he.neg (-u) (MonopoleFloer.reverse q) (-a) where
  contMDiff_field := h.contMDiff_field.neg_section
  field_ne_zero x := neg_ne_zero.2 (h.field_ne_zero x)
  isTame := h.isTame.reverse
  map_reducible b hb := by
    have h1 : q (mirror (b, 0)) = 0 := h.map_reducible _ hb.neg
    rw [MonopoleFloer.reverse, h1]
    simp [mirror]
  contMDiff := h.contMDiff.neg
  starCurvature_eq_zero := by rw [starCurvature_neg he, h.starCurvature_eq_zero]
  exists_eq_sub b hb hb0 := by
    obtain ⟨f, hf, hfb⟩ := h.exists_eq_sub (-b) hb.neg
      (by simpa using (starCurvature_neg he u (-b)).symm.trans (by rw [neg_neg, hb0]))
    refine ⟨f, hf, funext fun y => funext fun k => ?_⟩
    have := congrFun (congrFun hfb y) k
    simp only [Pi.neg_apply, frameDeriv_neg] at this ⊢
    linarith
  hasSimpleSpectrum μ φ η hφ hη hφ0 hμφ hμη := by
    rw [reducibleDirac_reverse (he := he), neg_eq_iff_eq_neg, ← neg_smul] at hμφ hμη
    obtain ⟨h0, hz⟩ := h.hasSimpleSpectrum (-μ) φ η hφ hη hφ0 hμφ hμη
    exact ⟨neg_ne_zero.1 h0, by rwa [direction_neg he]⟩
  spinor_eq_zero x hx h0 := by
    refine h.spinor_eq_zero (mirror x) ((isSmoothField_mirror x).2 hx) ?_
    have h1 := gradient_mirror he u q (mirror x)
    rw [mirror_mirror, h0, eq_comm, neg_eq_zero] at h1
    rw [← mirror_mirror (gradient he u q (mirror x)), h1]
    simp [mirror]

/-- The data with a single reducible zero are data for the groups of some orientation and some
spin-c structure. -/
theorem HasOneZero.exists_isFloerDatum [ConnectedSpace Y] (h : HasOneZero he u q a) :
    ∃ o s, IsFloerDatum o s he u q := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
    ⟨h.contMDiff_field.continuous, h.field_ne_zero, fun x hx => by
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩
  exact ⟨o, .mk u hu, e.positive, ⟨hu, rfl⟩, h.contMDiff_field, h.isTame,
    h.isAdmissiblePerturbation⟩

private theorem connectedSpace_sphere : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)

variable (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- **Data on the three-sphere** with a single reducible zero. -/
theorem exists_isFloerDatum_sphere :
    ∃ (e : Fin 3 → (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → TangentSpace (𝓡 3) x)
      (q : Field _ → Field _) (a : _ → Fin 3 → ℝ),
      HasOneZero he u q a ∧ IsFloerDatum o s he u q := by
  have := connectedSpace_sphere
  obtain ⟨q, a, h⟩ := exists_hasOneZero_sphere
  obtain ⟨o', s', hd⟩ := h.exists_isFloerDatum
  have := FloerAnalysis.SphereVectorField.subsingleton_vectorFieldClass
  obtain rfl := Subsingleton.elim s s'
  obtain ho | ho := Manifold.eq_or_eq_neg_of_eventually_map_tangentCoordChange (𝓡 3) o.toFun
    o'.toFun o.locally_const o'.locally_const
  · obtain rfl : o = o' := Manifold.Orientation.ext ho
    exact ⟨_, _, _, q, a, h, hd⟩
  · obtain rfl : o = -o' := Manifold.Orientation.ext ho
    obtain ⟨hu, rfl⟩ := hd.2.1
    exact ⟨_, _, _, _, _, h.reverse, by convert isFloerDatum_reverse hd⟩

/-- **The “to” homology of the three-sphere** modulo two is a tower. -/
theorem isCheckHomologyModTwo_sphere :
    IsCheckHomologyModTwo o s (.of _ (Module.AEval' (lower (ZMod 2)))) := by
  have := connectedSpace_sphere
  obtain ⟨_, _, _, _, _, h, hd⟩ := exists_isFloerDatum_sphere o s
  exact h.isCheckHomologyModTwo hd

/-- **The “from” cohomology of the three-sphere** modulo two has infinite dimension. -/
theorem isHatCohomologyModTwo_sphere : IsHatCohomologyModTwo o s (.of _ (ℕ →₀ ZMod 2)) := by
  have := connectedSpace_sphere
  obtain ⟨_, _, _, _, _, h, hd⟩ := exists_isFloerDatum_sphere o s
  exact h.isHatCohomologyModTwo hd

/-- **The “to” homology of the three-sphere** is a tower. -/
theorem isCheckHomology_sphere (R : Type) [CommRing R] :
    IsCheckHomology o s (.of R[X] (Module.AEval' (lower R))) := by
  have := connectedSpace_sphere
  obtain ⟨_, _, _, _, _, h, hd⟩ := exists_isFloerDatum_sphere o s
  exact h.isCheckHomology hd R

/-- **The “from” cohomology of the three-sphere** is free with infinitely many generators. -/
theorem isHatCohomology_sphere (R : Type) [CommRing R] : IsHatCohomology o s (.of R (ℕ →₀ R)) := by
  have := connectedSpace_sphere
  obtain ⟨_, _, _, _, _, h, hd⟩ := exists_isFloerDatum_sphere o s
  exact h.isHatCohomology hd R

end MonopoleFloer
