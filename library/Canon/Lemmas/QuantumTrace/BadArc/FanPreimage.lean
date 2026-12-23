/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Surface.IdealTriangulation.FaceMapFamily

/-!
# The pieces of the half-circle band around a cusp on the boundary in the triangles

In a glued space of ideal triangles, the half-circle of radius `ρ` around the centre of a cusp
on the boundary is made of the arcs of the circles around the vertices of the `n` corners at
the cusp.  So the preimage, in a triangle `g`, of the vertical band over the half-circle with
the height `t` at the time `t` is the union of the vertical bands over the arcs of the circles
around the vertices of the corners of the fan that lie in `g`, the arc of the corner `j` being
run through with the heights from `j / n` to `(j + 1) / n`.

## Main statements

* `Surface.IdealRealization.IsBoundaryFan.preimage_band_eq`: the preimage of the band in a
  triangle, read on the model triangle.
-/

open scoped ContDiff Manifold
open Complex Function Topology Set

noncomputable section

namespace Surface

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

namespace IsBoundaryFan

variable {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

/-- **The pieces of the half-circle band in a triangle.**  Let `γ` run, in the chart around the
cusps, through the half-circle of radius `ρ` around the centre of the cusp of a fan with `n`
corners at constant speed, and let the corners `e i` be the corners of the fan in the triangle
`g`.  Then the preimage in `g`, read on the model triangle, of the vertical band over `γ` with
the height `t` at the time `t` and the half-width `w` is the set of the vertical bands over the
arcs of the circles of radius `ρ` around the vertices of the corners `e i`, with the heights
`(e i + s) / n` and the half-width `w`. -/
theorem preimage_band_eq (h : IsBoundaryFan hs.out c₀ n a k)
    {hsurj : ∀ e : E, ∃ f k, side f k = e} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out c₀ + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I)) (w : ℝ)
    {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) {g : F} {m : ℕ} {e : Fin m → ℕ} (hen : ∀ i, e i < n)
    (hea : ∀ i, a (e i) = g) (hsur : ∀ j < n, a j = g → ∃ i, e i = j) :
    Prod.map (χ g) id ⁻¹' (Skein.verticalBand γ (fun t => t) w '' Skein.bandRect) =
      Skein.bandSystemSet (fun i : Fin 0 => i.elim0) (fun i : Fin m =>
        Skein.verticalBand (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (e i)))
          (fun s => ((e i : ℝ) + s) / n) w) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hmk : ∀ y : idealTriangle, χ g (IdealRealization.mk modelTriangleSide.{u} PUnit.unit y) =
      IdealRealization.mk side g y :=
    fun y => hχ g y
  ext ⟨z, x⟩
  rw [Skein.bandSystemSet, Skein.bandSet_fin_zero, empty_union, Skein.arcBandSet, mem_iUnion]
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs'⟩, hp⟩
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    obtain ⟨⟨⟩, y, rfl⟩ := exists_rep z
    have hy : IdealRealization.mk side g y = γ t := by
      rw [← hmk y]
      exact hp1.symm
    obtain ⟨j, hj, hja, s', hs'', hys, hjt⟩ := h.exists_eq_fanPoint hρ hρ' hγ ht hy
    obtain ⟨i, rfl⟩ := hsur j hj hja
    refine ⟨i, (s', s), ⟨hs'', hs'⟩, Prod.ext ?_ ?_⟩
    · change fanArc modelTriangleSide.{u} PUnit.unit ρ (k (e i)) s' = _
      rw [fanArc_apply PUnit.unit hρ hρ' _ hs'']
      exact congrArg (IdealRealization.mk modelTriangleSide.{u} PUnit.unit) (Subtype.ext hys.symm)
    · change ((e i : ℝ) + s') / n + w * s = x
      rw [hjt]
      exact hp2
  · rintro ⟨i, ⟨s', s⟩, ⟨hs'', hs'⟩, hp⟩
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    have hjn : ((e i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hen i
    have ht : ((e i : ℝ) + s') / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hs''.1) hn.le,
        (div_le_one hn).2 (by linarith [hs''.2])⟩
    refine ⟨(((e i : ℝ) + s') / n, s), ⟨ht, hs'⟩, Prod.ext ?_ hp2⟩
    change γ (((e i : ℝ) + s') / n) = χ g z
    have hz : z = fanArc modelTriangleSide.{u} PUnit.unit ρ (k (e i)) s' := hp1.symm
    rw [h.eq_fanArc hρ hρ' hγ (hen i) hs'', hz, fanArc_apply PUnit.unit hρ hρ' _ hs'', hmk,
      fanArc_apply _ hρ hρ' _ hs'', hea i]

end IsBoundaryFan

end IdealRealization

end Surface
