import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# A surface as a half plane with bands

A plane embedded in the interior of a surface, with chosen points on the first axis, and finitely
many embedded bands, each starting and ending straight on the line at height one and meeting the
half plane below that line nowhere else. The feet may lie in any order on the line and different
bands may meet. When every compact set without inner points can be moved into the half plane and
the middles of the bands, the thickened surface is modelled by the slab off one vertical line for
each band.

## Main definitions

* `Canon.BandSurface`: the half plane and the bands;
* `Canon.BandSurface.core`: the half plane and the middles of the bands;
* `Canon.BandSurface.IsCompressible`: compact sets without inner points move into the core.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

namespace Canon

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The domain of a band: the rectangle of length one with some room at both ends. -/
def bandStrip : Set ℂ := Ioo (-(1 / 4) : ℝ) (5 / 4) ×ℂ Ioo (-1 : ℝ) 1

/-- A plane in the interior of a surface with the points `x i` at `i + 1`, and bands attached
straight to the line at height one at their two feet. -/
structure BandSurface (x : Fin n → S) where
  /-- The number of bands. -/
  numBands : ℕ
  /-- The plane. -/
  disc : ℂ → S
  /-- The bands. -/
  band : Fin numBands → ℂ → S
  /-- The positions of the feet, `false` for the start. -/
  foot : Fin numBands → Bool → ℝ
  /-- Half the width of the feet. -/
  width : ℝ
  disc_smooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ disc
  disc_injective : Function.Injective disc
  disc_differential : ∀ z, Function.Injective (differential 𝓘(ℝ, ℂ) I disc z)
  disc_interior : ∀ z, I.IsInteriorPoint (disc z)
  disc_point : ∀ i : Fin n, disc ((i : ℂ) + 1) = x i
  width_pos : 0 < width
  foot_lt : ∀ q, foot q false < foot q true
  foot_separated : Pairwise fun a b : Fin numBands × Bool =>
    2 * width < |foot a.1 a.2 - foot b.1 b.2|
  band_smooth : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (band q) bandStrip
  band_injOn : ∀ q, InjOn (band q) bandStrip
  band_differential : ∀ q, ∀ z ∈ bandStrip,
    Function.Injective (differential 𝓘(ℝ, ℂ) I (band q) z)
  band_interior : ∀ q, ∀ z ∈ bandStrip, I.IsInteriorPoint (band q z)
  band_start : ∀ q, ∀ z ∈ bandStrip, z.re < 1 / 4 →
    band q z = disc ⟨foot q false - width * z.im, 1 + z.re⟩
  band_end : ∀ q, ∀ z ∈ bandStrip, 3 / 4 < z.re →
    band q z = disc ⟨foot q true + width * z.im, 2 - z.re⟩
  band_disc : ∀ q, ∀ z ∈ bandStrip, z.re ∈ Ioo (0 : ℝ) 1 → ∀ w : ℂ, w.im ≤ 1 →
    band q z ≠ disc w

namespace BandSurface

variable {I} {x : Fin n → S} (B : BandSurface I x)

/-- A point of the line is near at most one foot. -/
lemma eq_of_abs_sub_foot_lt {a b : Fin B.numBands × Bool} {y : ℝ}
    (ha : |y - B.foot a.1 a.2| < B.width) (hb : |y - B.foot b.1 b.2| < B.width) : a = b := by
  by_contra hne
  have := B.foot_separated hne
  have h2 := abs_sub_le (B.foot a.1 a.2) y (B.foot b.1 b.2)
  rw [abs_sub_comm (B.foot a.1 a.2) y] at h2
  simp only at this
  linarith

/-- The open half plane and the middle halves of the bands. -/
def core : Set S :=
  B.disc '' {z | z.im < 1} ∪ ⋃ q, B.band q '' (bandStrip ∩ {z | |z.im| < 1 / 2})

/-- Every compact set of interior points without inner points is carried into the core by an
isotopy of the interior that is the identity near the chosen points. -/
def IsCompressible : Prop :=
  ∀ K : Set S, IsCompact K → (∀ z ∈ K, I.IsInteriorPoint z) → interior K = ∅ →
    ∃ φ : ℝ × S → S, ContMDiffOn (𝓘(ℝ).prod I) I ∞ φ (univ ×ˢ I.interior S) ∧
      (∀ z ∈ I.interior S, φ (0, z) = z) ∧
      (∀ u : ℝ, MapsTo (fun z => φ (u, z)) (I.interior S) (I.interior S) ∧
        InjOn (fun z => φ (u, z)) (I.interior S) ∧
        ∀ z ∈ I.interior S, Function.Injective (differential I I (fun w => φ (u, w)) z)) ∧
      (∀ i, ∀ᶠ z in 𝓝 (x i), ∀ u : ℝ, φ (u, z) = z) ∧
      (fun z => φ (1, z)) '' K ⊆ B.core

end BandSurface

end Canon
