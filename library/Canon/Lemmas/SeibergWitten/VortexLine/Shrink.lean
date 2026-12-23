/-
Smaller tubes about the same closed orbits, and tubes for other frames.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Smaller tubes

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.shrink`: the part of smaller radius of a tube.
* `SeibergWitten.VortexLine.LinearTube.congr`: the tube for a frame that is the same there.

## Main results

* `SeibergWitten.VortexSurface.IsFlatBelow.shrink`: a metric that is flat near the closed orbits is
  so in smaller tubes.
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

open VortexLine VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {r : ℝ}

/-- The part of radius `r` of a linear tube. -/
def VortexLine.LinearTube.shrink (T : LinearTube e) (h0 : 0 < r) (hr : r ≤ T.radius) :
    LinearTube e :=
  { T with
    radius := r
    radius_pos := h0
    contMDiffOn := T.contMDiffOn.mono fun _ hp => lt_of_lt_of_le hp hr
    eq_iff := fun p p' hp hp' => T.eq_iff p p' (hp.trans_le hr) (hp'.trans_le hr)
    mfderiv_line := fun p hp => T.mfderiv_line p (hp.trans_le hr)
    mfderiv_one := fun p hp => T.mfderiv_one p (hp.trans_le hr)
    mfderiv_I := fun p hp => T.mfderiv_I p (hp.trans_le hr) }

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The same tube for a frame that agrees with the first one there. -/
def VortexLine.LinearTube.congr {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
    (h : ∀ y ∈ T.image T.radius, ∀ k, e' k y = e k y) : LinearTube e' :=
  { T with
    mfderiv_line := fun p hp => (T.mfderiv_line p hp).trans (h _ ⟨p, hp, rfl⟩ 0).symm
    mfderiv_one := fun p hp => (T.mfderiv_one p hp).trans (h _ ⟨p, hp, rfl⟩ 1).symm
    mfderiv_I := fun p hp => (T.mfderiv_I p hp).trans (h _ ⟨p, hp, rfl⟩ 2).symm }

/-- Spinors of constant type in a tube are so in a smaller one. -/
theorem VortexLine.LinearTube.IsAdapted.shrink {T : LinearTube e} (h : T.IsAdapted he u v b)
    (h0 : 0 < r) (hr : r ≤ T.radius) : (T.shrink h0 hr).IsAdapted he u v b where
  direction_eq p hp := h.direction_eq p (hp.trans_le hr)
  field_eq p hp := h.field_eq p (hp.trans_le hr)
  perturbation_eq p hp := h.perturbation_eq p (hp.trans_le hr)

variable {ι : Type*} {T : ι → LinearTube e}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A metric that is flat near the closed orbits is so in smaller tubes. -/
theorem VortexSurface.IsFlatBelow.shrink {L : ℝ} (h : IsFlatBelow v L T) (h0 : 0 < r)
    (hr : ∀ i, r ≤ (T i).radius) : IsFlatBelow v L fun i => (T i).shrink h0 (hr i) where
  field_eq i p hp := h.field_eq i p (hp.trans_le (hr i))
  disjoint i j hij := (h.disjoint hij).mono (image_mono fun _ hp => lt_of_lt_of_le hp (hr i))
    (image_mono fun _ hp => lt_of_lt_of_le hp (hr j))
  isNondegenerate := h.isNondegenerate
  normalForm := h.normalForm
  exists_eq := h.exists_eq

end SeibergWitten
