/-
Every knot of the 3-sphere has an operator that adds a meridian on the skein module of its
complement.
-/
import Canon.Skein.LocalizedSkein
import Canon.Skein.TorusThreaded
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BoundaryLinkOperator
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.TorusAnnulus
import Canon.Lemmas.Skein.MeridianOperator.AnnulusOperator
import Canon.Lemmas.Skein.MeridianOperator.CollarLevel
import Canon.Lemmas.Skein.MeridianOperator.Orientation
import Canon.Lemmas.Skein.MeridianOperator.TubeChange
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar

/-!
# The meridian operator as an action of the torus

Along the end collar of the complement of a knot given by a tube, the threaded element `(1, 0)_T`
of the skein algebra of the torus acts by the operator of the meridian annulus, hence adds a
meridian of the knot.

## Main results

* `Skein.isMeridianOperator_collarAction`: the action of `(1, 0)_T` adds a meridian.
* `Skein.isMeridianOperator_iff`: the operator that adds a meridian is `Skein.meridianOperator`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The meridian operator is the action of `(1, 0)_T`.**  Along the end collar of the
complement of a knot given by a tube, the threaded element `(1, 0)_T` of the skein algebra of
the torus acts on the skein module of the complement by an operator that adds a meridian. -/
theorem isMeridianOperator_collarAction {T₀ : Knot.Tube K}
    {o : Manifold.Orientation (𝓡 3) K.complement}
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T₀)) (R : Type*) [CommRing R]
    (A : Rˣ) : IsMeridianOperator K o A (collarAction h R A (torusThreaded R A (1, 0))) := by
  obtain ⟨Φ, hΦ⟩ := exists_framedLink_torus_annulus
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  have h1 := isMeridianOperator_boundaryLinkOperator h R A hΦ
  rw [h.boundaryLinkOperator_eq_collarAction R A Φ hΦ₀,
    mk_torus_annulus_prod_zero R A (by rw [hΦ₀, hΦ])] at h1
  exact h1

/-- The action of the meridian of the boundary torus adds a meridian. -/
theorem isMeridianOperator_meridianOperator (o : Manifold.Orientation (𝓡 3) K.complement)
    (R : Type*) [CommRing R] (A : Rˣ) :
    IsMeridianOperator K o A (meridianOperator K o R A) :=
  isMeridianOperator_collarAction (exists_isCollarOfEnd_tubeCollar K o).choose_spec R A

/-- **Characterisation of the action of the meridian**: it is the only endomorphism of the skein
module of the complement that adds a meridian. -/
theorem isMeridianOperator_iff {o : Manifold.Orientation (𝓡 3) K.complement} {R : Type*}
    [CommRing R] {A : Rˣ} {μ : Module.End R (SkeinModule o R A)} :
    IsMeridianOperator K o A μ ↔ μ = meridianOperator K o R A :=
  ⟨fun h => LinearMap.ext fun z =>
    h.map_apply (isMeridianOperator_meridianOperator o R A) LinearMap.id (fun _ => rfl) z,
    fun h => h ▸ isMeridianOperator_meridianOperator o R A⟩

end Skein
