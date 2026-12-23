/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArc
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.IdealRealization.Boundary

/-!
# The arcs of a cut curve: where they lie

The arc `Surface.cutArc t y j` of the model triangle is the piece `j` of a closed curve with a
cut structure (`Surface.IdealTriangulation.IsCutStructure`).  This file records where it lies:
the characteristic map of the face of the piece sends it to the piece of the curve, it starts
and ends on the sides of the piece, and it meets the boundary of the model triangle at its two
ends only.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.map_cutArc`: the characteristic map sends the arc
  to the piece of the curve.
* `Surface.IdealTriangulation.IsCutStructure.cutArc_zero_mem_edgeSet`,
  `Surface.IdealTriangulation.IsCutStructure.cutArc_one_mem_edgeSet`: the sides of the two ends.
* `Surface.IdealTriangulation.IsCutStructure.cutArc_mem_boundary_iff`: the arc meets the
  boundary at its two ends only.
-/

open scoped Manifold
open Set

universe u

namespace Surface

namespace IdealTriangulation

namespace IsCutStructure

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The parameter `τ ∈ [0, 1]` of the arc of the piece `j` is a time of the piece. -/
theorem param_mem (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : t j + τ * (t (j + 1) - t j) ∈ Icc (t j) (t (j + 1)) := by
  have hlt : t j < t (j + 1) := hc.strictMono (by omega)
  constructor
  · nlinarith [hτ.1]
  · nlinarith [hτ.2]

/-- An inner parameter `τ ∈ (0, 1)` of the arc of the piece `j` is an inner time of the
piece. -/
theorem param_mem_Ioo (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) : t j + τ * (t (j + 1) - t j) ∈ Ioo (t j) (t (j + 1)) := by
  have hlt : t j < t (j + 1) := hc.strictMono (by omega)
  constructor
  · nlinarith [hτ.1]
  · nlinarith [hτ.2]

/-- On `[0, 1]` the arc of the piece `j` is the point of the model triangle with the barycentric
coordinates of the lifted piece, which the characteristic map of the face of the piece sends to
the curve. -/
theorem cutArc_eq (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ h : y j (t j + τ * (t (j + 1) - t j)) ∈ idealTriangle,
      cutArc.{u} t y j τ = ModelTriangle.triangulation.{u}.faceMap () ⟨_, h⟩ ∧
      lam.faceMap (f j) ⟨_, h⟩ = γ (t j + τ * (t (j + 1) - t j)) := by
  obtain ⟨h, he⟩ := hc.lift j _ (hc.param_mem j hτ)
  exact ⟨h, IdealRealization.mkOfPlane_of_mem _ h, he⟩

/-- The characteristic map of the face of the piece `j` sends the arc of the piece to the piece
of the curve. -/
theorem map_cutArc {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    χ (f j) (cutArc.{u} t y j τ) = γ (t j + τ * (t (j + 1) - t j)) := by
  obtain ⟨h, h1, h2⟩ := hc.cutArc_eq j hτ
  rw [h1, hχ (f j), h2]

/-- The arc of the piece `j` starts on the side `a j` of the model triangle. -/
theorem cutArc_zero_mem_edgeSet (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    cutArc.{u} t y j 0 ∈ ModelTriangle.triangulation.{u}.edgeSet (a j) := by
  obtain ⟨h, h1, -⟩ := hc.cutArc_eq (j := j) (τ := 0) ⟨le_rfl, zero_le_one⟩
  exact ⟨(), a j, ⟨_, h⟩, rfl, by simpa using hc.start j, h1.symm⟩

/-- The arc of the piece `j` ends on the side `b j` of the model triangle. -/
theorem cutArc_one_mem_edgeSet (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    cutArc.{u} t y j 1 ∈ ModelTriangle.triangulation.{u}.edgeSet (b j) := by
  obtain ⟨h, h1, -⟩ := hc.cutArc_eq (j := j) (τ := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨(), b j, ⟨_, h⟩, rfl, by simpa using hc.stop j, h1.symm⟩

/-- The arc of a piece meets the boundary of the model triangle at its two ends only. -/
theorem cutArc_mem_boundary_iff (hc : lam.IsCutStructure γ m t f a b y) (j : ℤ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cutArc.{u} t y j τ ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ↔ τ = 0 ∨ τ = 1 := by
  obtain ⟨h, h1, -⟩ := hc.cutArc_eq (j := j) hτ
  rw [h1, ModelTriangle.triangulation_faceMap, IdealRealization.mk_mem_boundary_iff]
  have hbd : ∀ k, IdealRealization.IsBoundarySide modelTriangleSide.{u} PUnit.unit k :=
    fun k p hp => Prod.ext (Subsingleton.elim _ _) hp
  constructor
  · rintro ⟨k, hk, -⟩
    by_contra hne
    push Not at hne
    exact (hc.pos_of_mem_Ioo j _ (hc.param_mem_Ioo j
      ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne.1), lt_of_le_of_ne hτ.2 hne.2⟩) (k + 2)).ne' hk
  · rintro (rfl | rfl)
    · exact ⟨a j, by simpa using hc.start j, hbd _⟩
    · exact ⟨b j, by simpa using hc.stop j, hbd _⟩

end IsCutStructure

end IdealTriangulation

end Surface
