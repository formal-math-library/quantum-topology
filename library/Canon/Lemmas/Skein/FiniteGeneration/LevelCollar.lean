/-
Bicollared levels of a function on an oriented surface.
-/
import Canon.Bordism.Basic

/-!
# Bicollared levels of a function on a surface

Let `f` be a real function on an oriented surface `F` and `c` a real number.  A *bicollar* of the
level `f = c` presents the level set as a closed oriented one-manifold `L` together with a map
`β : ℝ × L → F` which, for `|s| < δ`, is an injective local diffeomorphism with
`f (β (s, y)) = c + s` and covers the region `|f - c| < δ`.  The orientation of `L` is the one
for which the half collar `[0, δ) × L → F` preserves orientation; the reflected half collar
`(t, y) ↦ β (-t, y)` then reverses it.

This is the form in which a regular level of a proper function is used to cut a compact piece
out of an open surface: the hypotheses on `β` are those of `BordismB.BicollarCut`.

## Main definitions

* `Surface.LevelCollar o f c`: a bicollar of the level `f = c`.

## Main results

* `Surface.LevelCollar.continuousAt_β`, `Surface.LevelCollar.image_mem_nhds`: the bicollar is
  continuous and open where `|s| < δ`.
* `Surface.LevelCollar.eq_iff_mem_image`: the level set is the image of the zero section.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A bicollar of the level `f = c` of a function `f` on the oriented surface `F`: a closed
oriented one-manifold `L` and a map `β : ℝ × L → F` which, where `|s| < δ`, is an injective local
diffeomorphism with `f (β (s, y)) = c + s`, and which covers the region `|f - c| < δ`.  The half
collar `(t, y) ↦ β (t, y)`, `0 ≤ t < δ`, preserves orientation, and the reflected half collar
`(t, y) ↦ β (-t, y)` reverses it. -/
structure LevelCollar (o : Manifold.Orientation (𝓡∂ 2) F) (f : F → ℝ) (c : ℝ) where
  /-- The level set, as a closed oriented one-manifold. -/
  L : BordismB.ClosedOrientedManifold 1
  /-- The bicollar of the level set. -/
  β : ℝ × L.carrier → F
  /-- The half width of the bicollar. -/
  δ : ℝ
  δ_pos : 0 < δ
  isLocalDiffeomorphAt_β : ∀ p : ℝ × L.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β p
  injOn_β : InjOn β {p | |p.1| < δ}
  f_β : ∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1
  cover : ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ}
  preservesAt_β : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    (BordismB.halfLine.prod L.orientation).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p
  preservesAt_β_neg : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
    (BordismB.halfLine.prod L.orientation).PreservesAt (-o)
      (fun q : EuclideanHalfSpace 1 × L.carrier => β (-(q.1.1 0), q.2)) p

namespace LevelCollar

variable {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ} (D : LevelCollar o f c)

/-- The bicollar is continuous where `|s| < δ`. -/
theorem continuousAt_β {p : ℝ × D.L.carrier} (hp : |p.1| < D.δ) : ContinuousAt D.β p :=
  (D.isLocalDiffeomorphAt_β p hp).contMDiffAt.continuousAt

/-- The bicollar is open where `|s| < δ`: it maps neighbourhoods to neighbourhoods. -/
theorem image_mem_nhds {p : ℝ × D.L.carrier} (hp : |p.1| < D.δ) {N : Set (ℝ × D.L.carrier)}
    (hN : N ∈ 𝓝 p) : D.β '' N ∈ 𝓝 (D.β p) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := D.isLocalDiffeomorphAt_β p hp
  have h1 : Φ '' (N ∩ Φ.source) ∈ 𝓝 (Φ p) :=
    Φ.toOpenPartialHomeomorph.image_mem_nhds hpΦ
      (Filter.inter_mem hN (Φ.open_source.mem_nhds hpΦ))
  have h2 : Φ '' (N ∩ Φ.source) ⊆ D.β '' N := by
    rintro _ ⟨q, ⟨hqN, hqΦ⟩, rfl⟩
    exact ⟨q, hqN, hΦ hqΦ⟩
  rw [hΦ hpΦ]
  exact Filter.mem_of_superset h1 h2

/-- The level set `f = c` is the image of the zero section of the bicollar. -/
theorem eq_iff_mem_image {x : F} : f x = c ↔ x ∈ D.β '' {p | p.1 = 0} := by
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := D.cover x (by rw [hx, sub_self, abs_zero]; exact D.δ_pos)
    refine ⟨p, ?_, rfl⟩
    have := D.f_β p hp
    rw [hx] at this
    show p.1 = 0
    linarith
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p.1 = 0 := hp
    rw [D.f_β p (by rw [hp0, abs_zero]; exact D.δ_pos), hp0, add_zero]

end LevelCollar

end Surface
