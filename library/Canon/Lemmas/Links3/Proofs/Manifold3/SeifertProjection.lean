import Canon.Lemmas.Manifold3.LensSpace.TrefoilCover
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Charts
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Published3.Manifold3.TrefoilCover
import Canon.Published3.Seifert.MultiplicityAt
import Canon.Published3.Seifert.SphereOrbitMap

/-!
# Seifert projections and the trefoil cover

The proofs on Seifert fibrations and on the lens space `L(3, 1)` use three notions of their own.
This file links them to the official ones.

## Main results

* `Published3.Links.SeifertProjection.isProjChart_iff`: at a point over which there is a fibre, a
  chart of multiplicity `n` of a map is the official multiplicity `n`.
* `Published3.Links.SeifertProjection.orbitMap_eq`: the orbit map of a weighted circle action on the
  three-sphere.
* `Published3.Links.SeifertProjection.lensTrefoilMap_eq`: the double covering of the three-sphere
  branched along the trefoil.
-/

namespace Published3.Links.SeifertProjection

/-- **The multiplicity of a fibre.** At a point in the image of the map `Ψ`, there is a chart of
multiplicity `n` exactly when `Ψ` has the multiplicity `n`. In the official notion `n` is positive;
for `n = 0` the model `u ^ (-k)` never vanishes, so that the fibre over `b` would be empty. -/
theorem isProjChart_iff {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] {Ψ : M → B} {b : B}
    (hb : b ∈ Set.range Ψ) {n : ℕ} :
    Manifold3.IsProjChart Ψ b n ↔ Seifert.HasMultiplicityAt Ψ b n := by
  refine ⟨fun h => ⟨Nat.pos_of_ne_zero ?_, h⟩, fun h => h.2⟩
  rintro rfl
  obtain ⟨x, rfl⟩ := hb
  obtain ⟨U, -, hb, k, -, φ, ψ, h0, h⟩ := h
  have := (h ⟨x, hb⟩).symm.trans h0
  rw [SeifertFibration.localModel, pow_zero, one_mul] at this
  exact Circle.coe_ne_zero _ this

/-- **The orbit map** of the circle action with the weights `a` and `b` on the three-sphere. -/
theorem orbitMap_eq (a b : ℤ) :
    Manifold3.WeightedAction.orbitMap a b = Seifert.sphereOrbitMap a b := by
  have h (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      Manifold3.WeightedAction.phase a b x =
        Seifert.orbitPhase a b ⟨x.1 0, x.1 1⟩ ⟨x.1 2, x.1 3⟩ := by
    simp only [Manifold3.WeightedAction.phase, Manifold3.WeightedAction.dir, Seifert.orbitPhase,
      mul_assoc]
    rfl
  ext x i
  fin_cases i
  · exact congrArg Complex.re (h x)
  · exact congrArg Complex.im (h x)
  · rfl

/-- **The double covering of the three-sphere branched along the trefoil.** -/
theorem lensTrefoilMap_eq : Manifold3.TrefoilCover.lensTrefoilMap = lensTrefoilMap := by
  ext e i
  obtain ⟨x, rfl⟩ := Quotient.exists_rep e
  have h (r s t : ℝ) : r / s * t = s⁻¹ * (r * t) := by rw [div_eq_inv_mul, mul_assoc]
  change Knot.OpenBook.pt (Manifold3.TrefoilCover.nu _ _) (Manifold3.TrefoilCover.nv _ _) i =
    _ * (!₂[_, _, _, _] : EuclideanSpace ℝ (Fin 4)) i
  fin_cases i
  · exact (Complex.re_ofReal_mul _ _).trans (h _ _ _)
  · exact (Complex.im_ofReal_mul _ _).trans (h _ _ _)
  · exact Complex.re_ofReal_mul _ _
  · exact Complex.im_ofReal_mul _ _

end Published3.Links.SeifertProjection
