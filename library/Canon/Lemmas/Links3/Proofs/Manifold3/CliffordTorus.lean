/-
The Clifford torus and its two solid tori: the version of the proofs and the official one.
-/
import Canon.Lemmas.Manifold3.CliffordTorusChart
import Canon.Published3.Topology.CliffordTorus

/-!
# The Clifford torus of the proofs is the official one

The proofs describe the two solid tori of the 3-sphere by comparing the two pairs of coordinates,
`x₀² + x₁² ≤ x₂² + x₃²`, the official notion by the bound `x₀² + x₁² ≤ 1/2`.  On the unit sphere
these are the same sets.  The parametrisation of the Clifford torus and the homeomorphism of the
first solid torus with `S¹ × D²` are the same maps.

## Main results

* `Published3.Links.cliffordLowerSide_eq`, `Published3.Links.cliffordUpperSide_eq`,
  `Published3.Links.cliffordSides_inter_eq`: the two solid tori and the torus.
* `Published3.Links.cliffordTorusMap_eq`, `Published3.Links.cliffordTorusHomeomorph_eq`,
  `Published3.Links.cliffordLowerHomeomorph_eq`: the maps.
-/

namespace Published3.Links

open Metric

/-- The first solid torus of the proofs is the official one. -/
theorem cliffordLowerSide_eq : Manifold3.cliffordLowerSide = cliffordLower := by
  ext x
  have h := Manifold3.cliffordNorm_add x
  simp only [Manifold3.cliffordNormFst, Manifold3.cliffordNormSnd] at h
  simp only [Manifold3.cliffordLowerSide, cliffordLower, Set.mem_ofPred_eq]
  constructor <;> intro h1 <;> linarith

/-- The second solid torus of the proofs is the official one. -/
theorem cliffordUpperSide_eq : Manifold3.cliffordUpperSide = cliffordUpper := by
  ext x
  have h := Manifold3.cliffordNorm_add x
  simp only [Manifold3.cliffordNormFst, Manifold3.cliffordNormSnd] at h
  simp only [Manifold3.cliffordUpperSide, cliffordUpper, Set.mem_ofPred_eq]
  constructor <;> intro h1 <;> linarith

/-- The intersection of the two solid tori of the proofs is the official Clifford torus. -/
theorem cliffordSides_inter_eq :
    Manifold3.cliffordLowerSide ∩ Manifold3.cliffordUpperSide = cliffordTorus := by
  ext x
  have h := Manifold3.cliffordNorm_add x
  simp only [Manifold3.cliffordNormFst, Manifold3.cliffordNormSnd] at h
  simp only [Manifold3.cliffordLowerSide, Manifold3.cliffordUpperSide, cliffordTorus,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The parametrisation of the Clifford torus in the proofs is the official one. -/
theorem cliffordTorusMap_eq : Manifold3.cliffordTorusMap = cliffordTorusMap := by
  refine ContinuousMap.ext fun p => Subtype.ext (PiLp.ext fun i => ?_)
  rw [Manifold3.coe_cliffordTorusMap]
  fin_cases i <;> simp [cliffordTorusMap, div_eq_inv_mul]

/-- The homeomorphism between the product of two circles and the Clifford torus in the proofs is
the official one, followed by the identity of the torus. -/
theorem cliffordTorusHomeomorph_eq :
    Manifold3.cliffordTorusHomeomorph =
      cliffordTorusHomeomorph.trans (Homeomorph.setCongr cliffordSides_inter_eq.symm) :=
  Homeomorph.ext fun p => Subtype.ext (DFunLike.congr_fun cliffordTorusMap_eq p)

/-- The homeomorphism between the first solid torus and `S¹ × D²` in the proofs is the identity of
the solid torus, followed by the official one. -/
theorem cliffordLowerHomeomorph_eq :
    Manifold3.cliffordLowerHomeomorph =
      (Homeomorph.setCongr cliffordLowerSide_eq).trans cliffordLowerHomeomorph := by
  refine Homeomorph.ext fun x => Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
  · change Manifold3.cliffordLowerPair x / (‖Manifold3.cliffordLowerPair x‖ : ℂ) = _
    simp only [Manifold3.cliffordLowerPair, Complex.mk_eq_add_mul_I]
    rfl
  · change (⟨_, _⟩ : ℂ) / (‖Manifold3.cliffordLowerPair x‖ : ℂ) = _
    simp only [Manifold3.cliffordLowerPair, Complex.mk_eq_add_mul_I]
    rfl

end Published3.Links
