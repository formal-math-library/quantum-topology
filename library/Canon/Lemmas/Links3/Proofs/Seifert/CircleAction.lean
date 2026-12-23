/-
Circle actions with Seifert fibres for orbits: the versions of the proofs are the official ones.
-/
import Canon.Published3.Seifert.CircleAction
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel

/-!
# Circle actions on the solid torus and on the 3-sphere

The circle action on the solid torus and the Seifert fibrations of the 3-sphere that the proofs use
are the official ones.  The 3-sphere of the proofs lies in `ℂ × ℂ`, the official one in `ℝ⁴`.

## Main results

* `Published3.Links.SeifertAction.solidTorusAct_eq`
* `Published3.Links.SeifertAction.sphereFibres_eq_comap`
* `Published3.Links.SeifertAction.sphereFibration_eq_map`
-/

open Manifold3 Metric

noncomputable section

namespace Published3.Links.SeifertAction

/-- **The circle action on the solid torus.** -/
theorem solidTorusAct_eq (p q : ℤ) (θ : Circle) (x : closedBall (0 : ℂ) 1 × Circle) :
    solidTorusAct p q θ x = (letI := Seifert.solidTorusAction p q; θ • x) :=
  rfl

/-- The unit sphere of `ℝ⁴` as the unit sphere of `ℂ × ℂ`. -/
def toComplexSphere : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ complexUnitSphere :=
  exists_homeomorph_sphere_complexSphere.choose

/-- The complex coordinates of a point of the 3-sphere. -/
theorem coe_toComplexSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (toComplexSphere x : ℂ × ℂ) = (⟨x.1 0, x.1 1⟩, ⟨x.1 2, x.1 3⟩) :=
  exists_homeomorph_sphere_complexSphere.choose_spec x

/-- **The fibres of type `(a, b)` of the 3-sphere.** -/
theorem sphereFibres_eq_comap (a b : ℤ) :
    Seifert.sphereFibres a b = Setoid.comap toComplexSphere (Manifold3.sphereFibres a b) := by
  ext x y
  change _ ↔ ∃ θ : Circle, (toComplexSphere y : ℂ × ℂ).1 = (θ ^ a : Circle) *
    (toComplexSphere x : ℂ × ℂ).1 ∧ (toComplexSphere y : ℂ × ℂ).2 = (θ ^ b : Circle) *
      (toComplexSphere x : ℂ × ℂ).2
  rw [coe_toComplexSphere, coe_toComplexSphere]
  rfl

/-- **The Seifert fibration of type `(a, b)` of the 3-sphere.** -/
theorem sphereFibration_eq_map (a b : ℤ) (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    Seifert.sphereFibration a b hab ha hb =
      (sphereSeifert a b hab ha hb).map toComplexSphere.symm := by
  have key {M : Type} [TopologicalSpace M] {S T : SeifertFibration M} (h : S.fibres = T.fibres) :
      S = T := by
    cases S
    cases h
    rfl
  exact key (sphereFibres_eq_comap a b)

end Published3.Links.SeifertAction
