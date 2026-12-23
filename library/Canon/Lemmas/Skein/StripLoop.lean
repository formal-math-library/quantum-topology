/-
A round loop in a small cube beside a strip.
-/
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.SurfaceChart

/-!
# A round loop beside a strip

The picture at the end of the removal of a trivial component by strip surgery: a strip of the
standard ball of `ℝ³` together with the standard flat annulus of a small cube beside it.  The
cube is the image of the standard ball under the homothety `Skein.StripSurgery.loopChart a l`,
of centre `a` and ratio `l`, and the annulus is swept out by the round band
`Skein.StripSurgery.roundLoop a l`.

## Main results

* `Skein.StripSurgery.isOrientedBall_loopChart`, `Skein.StripSurgery.loopChart_image_subset`:
  the small cube is an oriented coordinate ball inside the standard ball.
* `Skein.StripSurgery.image_roundLoop`: the round loop sweeps out the standard flat annulus of
  the small cube.
* `Skein.StripSurgery.stripSet_roundLoop`: a strip and the round loop sweep out the strip
  together with the standard flat annulus of the small cube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

/-- The homothety of `ℝ³` of ratio `l` followed by the translation by `a`; it maps the standard
ball onto the cube of centre `a` and half-side `3 l`. -/
def loopChart (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  a + l • p

/-- The round band about the circle of centre `a` and radius `3 l / 2` in the horizontal plane
through `a`, of half-width `l / 2`: the image of the standard round band, which sweeps out the
standard flat annulus, under `loopChart a l`. -/
def roundLoop (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  loopChart a l !₂[(3 / 2 + q.2 / 2) * Real.cos (2 * Real.pi * q.1),
    (3 / 2 + q.2 / 2) * Real.sin (2 * Real.pi * q.1), 0]

variable {a : EuclideanSpace ℝ (Fin 3)} {l : ℝ}

/-- The round loop is the image of the flat tilted band. -/
theorem roundLoop_eq (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (q : ℝ × ℝ) :
    roundLoop a l q = loopChart a l (tiltedBand 0 q) := by
  simp [roundLoop, tiltedBand]

/-- The coordinates of a point of the small cube. -/
theorem loopChart_apply (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (k : Fin 3) : loopChart a l p k = a k + l * p k := by
  simp [loopChart]

/-- The homothety of positive ratio is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_loopChart (a : EuclideanSpace ℝ (Fin 3)) (hl : 0 < l) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (loopChart a l) :=
  isOrientedBall_id.comp_affine a hl Function.injective_id.injOn

/-- A coordinate of a point of the small cube differs from that of its centre by at most
`3 l`. -/
theorem abs_loopChart_sub_le (a : EuclideanSpace ℝ (Fin 3)) (hl : 0 < l)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) (k : Fin 3) :
    |loopChart a l p k - a k| ≤ 3 * l := by
  rw [loopChart_apply, add_sub_cancel_left, abs_mul, abs_of_pos hl]
  nlinarith [hp k]

/-- The small cube lies in the standard ball. -/
theorem loopChart_image_subset (hl : 0 < l) (h0 : |a 0| + 3 * l ≤ 3) (h1' : |a 1| + 3 * l ≤ 3)
    (h2 : |a 2| + 3 * l ≤ 3) : loopChart a l '' standardBall ⊆ standardBall := by
  rintro _ ⟨p, hp, rfl⟩ k
  have h := abs_loopChart_sub_le a hl hp k
  have h' := abs_add_le (loopChart a l p k - a k) (a k)
  rw [sub_add_cancel] at h'
  have hk : |a k| + 3 * l ≤ 3 := by
    fin_cases k
    exacts [h0, h1', h2]
  exact h'.trans (by linarith)

/-! ### The round loop -/

/-- The round loop sweeps out a subset of the standard flat annulus of the small cube. -/
theorem roundLoop_mem_annulus (a : EuclideanSpace ℝ (Fin 3)) (l τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    roundLoop a l (τ, s) ∈ loopChart a l '' standardAnnulus := by
  rw [roundLoop_eq, ← bandSet_tiltedBand_zero]
  exact mem_image_of_mem _ ⟨0, τ, s, hs, rfl⟩

/-- The round band sweeps out the standard flat annulus of the small cube. -/
theorem image_roundLoop (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) :
    roundLoop a l '' {q : ℝ × ℝ | |q.2| ≤ 1} = loopChart a l '' standardAnnulus := by
  rw [← bandSet_tiltedBand_zero]
  ext x
  constructor
  · rintro ⟨⟨τ, s⟩, hs, rfl⟩
    rw [bandSet_tiltedBand_zero]
    exact roundLoop_mem_annulus a l τ hs
  · rintro ⟨_, ⟨-, τ, s, hs, rfl⟩, rfl⟩
    exact ⟨(τ, s), hs, roundLoop_eq a l (τ, s)⟩

/-- A strip and the round loop sweep out the strip together with the standard flat annulus of
the small cube. -/
theorem stripSet_roundLoop (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3)) (l : ℝ) :
    stripSet S (fun _ : Fin 1 => roundLoop a l) =
      stripSet S ℓ ∪ loopChart a l '' standardAnnulus := by
  rw [stripSet_loop S ℓ, image_roundLoop]

end Skein.StripSurgery
