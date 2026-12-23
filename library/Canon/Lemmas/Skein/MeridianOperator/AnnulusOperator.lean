/-
The operator of the annulus around a meridian circle adds a meridian of a knot of the 3-sphere.
-/
import Canon.Skein.LocalizedSkein
import Canon.Skein.TorusThreaded
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BoundaryLinkOperator
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.TorusAnnulusBand
import Canon.Lemmas.Skein.MeridianOperator.CollarLevel
import Canon.Lemmas.Skein.MeridianOperator.Orientation
import Canon.Lemmas.Skein.MeridianOperator.TubeChange
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar

/-!
# The annulus operator of a knot

The annulus around the curve of slope `(1, 0)` of the boundary torus, pushed into the complement
along the end collar of a tube of a knot, gives an operator on the skein module of the complement
that adds a meridian: it may be computed at any high level of the collar, where it is a band
around a meridian circle of the tube, and the meridian bands of two tubes give the same class.

## Main results

* `Skein.isMeridianOperator_boundaryLinkOperator`: the operator of the annulus adds a meridian.
* `Skein.exists_isMeridianOperator`: for every orientation of the complement, every ring and
  every unit there is an operator that adds a meridian.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The operator of the meridian annulus adds a meridian.**  Along the end collar of the
complement of a knot given by a tube `T₀`, the operator of the annulus around the curve of slope
`(1, 0)` of the torus adds a meridian of the knot: this holds for every tube, every width and
every framed link outside the closed tube. -/
theorem isMeridianOperator_boundaryLinkOperator {T₀ : Knot.Tube K}
    {o : Manifold.Orientation (𝓡 3) K.complement}
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T₀)) (R : Type*) [CommRing R]
    (A : Rˣ) {Φ : FramedLink ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (hΦ : (Φ : Set (Circle × Circle)) =
      range fun x : Circle × Icc (-1 : ℝ) 1 => (x.1, Circle.exp x.2)) :
    IsMeridianOperator K o A (boundaryLinkOperator h R A Φ) := by
  intro T δ L L' hδ hδπ hL hL'
  obtain ⟨ρ₀, hρ₀, hchange⟩ := exists_pos_mk_union_band_eq T₀ T o R A hL
  obtain ⟨b, hb⟩ := Collar.exists_height_bound h.isOpenEmbedding.isOpenMap h.2.1 h.2.2.2
    L.isCompact_coe
  have hLc : Disjoint (tubeCollar T₀ '' {p | max 1 b ≤ p.2}) (L : Set K.complement) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hx
    have h1 := hb p hx
    have h2 : max 1 b ≤ p.2 := hp
    linarith [le_max_right 1 b]
  obtain ⟨Kℓ, hKℓ, hop⟩ := h.exists_boundaryLinkOperator_mk_level R A Φ
    (ℓ := max (max 1 b + 1) (-Real.log ρ₀)) (le_max_left 1 b) (le_max_left _ _) hLc
  rw [hop]
  refine hchange (Real.exp (-max (max 1 b + 1) (-Real.log ρ₀))) (Real.exp_pos _) ?_ δ hδ hδπ
    Kℓ L' ?_ hL'
  · calc Real.exp (-max (max 1 b + 1) (-Real.log ρ₀)) ≤ Real.exp (Real.log ρ₀) :=
          Real.exp_le_exp.2 (by linarith [le_max_right (max 1 b + 1) (-Real.log ρ₀)])
      _ = ρ₀ := Real.exp_log hρ₀
  · rw [hKℓ, image_union, hΦ, val_image_tubeCollar_annulus, union_comm]

variable (K)

/-- **Existence of the meridian operator.**  For every knot of the 3-sphere, every orientation of
its complement, every commutative ring and every unit `A`, there is an endomorphism of the skein
module of the complement that adds a meridian of the knot. -/
theorem exists_isMeridianOperator (o : Manifold.Orientation (𝓡 3) K.complement)
    {R : Type*} [CommRing R] (A : Rˣ) : ∃ μ, IsMeridianOperator K o A μ := by
  obtain ⟨T₀, -⟩ := Knot.Tube.exists_closedTube_subset_sphere K isOpen_univ (subset_univ _)
  obtain ⟨Φ, hΦ⟩ := exists_framedLink_torus_annulus
  rcases isCollarOfEnd_tubeCollar_or_neg T₀ o with h | h
  · exact ⟨_, isMeridianOperator_boundaryLinkOperator h R A hΦ⟩
  · have h' := exists_isMeridianOperator_neg K (A := A)
      ⟨_, isMeridianOperator_boundaryLinkOperator h R A⁻¹ hΦ⟩
    rwa [Manifold.Orientation.neg_neg] at h'

end Skein
