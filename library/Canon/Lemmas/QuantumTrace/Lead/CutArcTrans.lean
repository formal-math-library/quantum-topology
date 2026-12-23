/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.CutArcMap
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse

/-!
# The arcs of a cut curve: transversality at the two ends

The arc `Surface.cutArc t y j` of the model triangle is the piece `j` of a closed curve with a
cut structure (`Surface.IdealTriangulation.IsCutStructure`).  This file shows that it meets the
boundary of the model triangle transversally at its two ends, in the sense of
`Skein.IsTransverseEnd`: the barycentric coordinate which vanishes on the side of the end is a
defining function of the boundary near the end, and its derivative along the arc is the
derivative of the lifted piece, which does not vanish.

## Main statements

* `Surface.ModelTriangle.exists_contMDiff_barycentric`: the barycentric coordinates of the model
  triangle are smooth functions.
* `Surface.ModelTriangle.isTransverseEnd_of_barycentric`: an arc of the model triangle which
  reaches a side with non-vanishing derivative of the barycentric coordinate of the side meets
  the boundary transversally.
* `Surface.IdealTriangulation.IsCutStructure.isTransverseEnd_cutArc_zero`,
  `Surface.IdealTriangulation.IsCutStructure.isTransverseEnd_cutArc_one`: the arc of a piece
  meets the boundary transversally at its two ends.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v w

noncomputable section

namespace Surface

namespace ModelTriangle

/-- The barycentric coordinates of the model triangle are smooth: there are three smooth
functions on the model triangle whose values at a point of the triangle are its barycentric
coordinates. -/
theorem exists_contMDiff_barycentric :
    ∃ β : ModelTriangle.{u} → Fin 3 → ℝ,
      (∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun z => β z k) ∧
        ∀ x : idealTriangle, β (triangulation.{u}.faceMap () x) = x := by
  obtain ⟨pl, hpl, hx⟩ := isSmooth_triangulation.{u}.exists_contMDiff_planeChart ()
    (fun _ _ h => h)
  refine ⟨fun z => planeToTriangle (pl z), fun k => ?_, fun x => ?_⟩
  · have hk : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => planeToTriangle p k := by
      fin_cases k
      · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1
        fun_prop
      · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 0
        fun_prop
      · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p 1
        fun_prop
    exact hk.contMDiff.comp hpl
  · change planeToTriangle (pl (triangulation.{u}.faceMap () x)) = x
    rw [hx, planeToTriangle_triangleToPlane x.2]

/-- An arc of the model triangle, given on `[0, 1]` by barycentric coordinates, which reaches
the side `k` at the time `τ₀` with non-vanishing derivative of the barycentric coordinate
`k + 2` of that side, meets the boundary of the model triangle transversally at `τ₀`. -/
theorem isTransverseEnd_of_barycentric {c : ℝ → ModelTriangle.{u}} {x : ℝ → Fin 3 → ℝ}
    {k : Fin 3} {τ₀ d : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hx : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ h : x τ ∈ idealTriangle,
      c τ = triangulation.{u}.faceMap () ⟨x τ, h⟩)
    (h0 : x τ₀ (k + 2) = 0) (hd : d ≠ 0)
    (hder : HasDerivWithinAt (fun τ => x τ (k + 2)) d (Icc 0 1) τ₀) :
    Skein.IsTransverseEnd c τ₀ := by
  obtain ⟨β, hβ, hβx⟩ := exists_contMDiff_barycentric.{u}
  have hc : ∀ τ ∈ Icc (0 : ℝ) 1, β (c τ) = x τ := by
    intro τ hτ
    obtain ⟨h, he⟩ := hx τ hτ
    rw [he, hβx]
  obtain ⟨h, -⟩ := hx τ₀ hτ₀
  have hpos := idealTriangle_pos_of_side h h0
  refine ⟨{z | 0 < β z k ∧ 0 < β z (k + 1)}, ?_, fun z => β z (k + 2),
    (hβ (k + 2)).contMDiffOn, ?_, d, hd, ?_⟩
  · refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt continuous_const (hβ k).continuous).inter
        (isOpen_lt continuous_const (hβ (k + 1)).continuous)
    · change 0 < β (c τ₀) k ∧ 0 < β (c τ₀) (k + 1)
      rw [hc τ₀ hτ₀]
      exact hpos
  · ext z
    obtain ⟨g, p, rfl⟩ := IdealRealization.exists_rep z
    have hz : β (IdealRealization.mk modelTriangleSide.{u} g p) = p := hβx p
    have hbd : ∀ i, IdealRealization.IsBoundarySide modelTriangleSide.{u} g i :=
      fun i q hq => Prod.ext (Subsingleton.elim _ _) hq
    simp only [mem_inter_iff, mem_ofPred_eq, IdealRealization.mk_mem_boundary_iff, hz]
    constructor
    · rintro ⟨⟨i, hi, -⟩, h1, h2⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      fin_cases k <;> fin_cases i <;> simp_all
    · rintro ⟨h12, h3⟩
      exact ⟨⟨k, h3, hbd k⟩, h12⟩
  · refine hder.congr (fun τ hτ => ?_) ?_
    · change β (c τ) (k + 2) = x τ (k + 2)
      rw [hc τ hτ]
    · change β (c τ₀) (k + 2) = x τ₀ (k + 2)
      rw [hc τ₀ hτ₀]

end ModelTriangle

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The derivative of a barycentric coordinate of the arc of a piece, at a parameter
`τ₀ ∈ [0, 1]` at whose time the coordinate of the lifted piece has the non-zero derivative
`d`. -/
theorem IsCutStructure.hasDerivWithinAt_cutArc_coord (hc : lam.IsCutStructure γ m t f a b y)
    (j : ℤ) (k : Fin 3) {τ₀ : ℝ}
    (hd : derivWithin (fun s => y j s k) (Icc (t j) (t (j + 1)))
      (t j + τ₀ * (t (j + 1) - t j)) ≠ 0) :
    ∃ d : ℝ, d ≠ 0 ∧
      HasDerivWithinAt (fun τ => y j (t j + τ * (t (j + 1) - t j)) k) d (Icc 0 1) τ₀ := by
  have hlt : t j < t (j + 1) := hc.strictMono (by omega)
  have h1 : HasDerivWithinAt (fun τ : ℝ => t j + τ * (t (j + 1) - t j)) (t (j + 1) - t j)
      (Icc 0 1) τ₀ := by
    simpa using
      (((hasDerivAt_id τ₀).mul_const (t (j + 1) - t j)).const_add (t j)).hasDerivWithinAt
  have h2 := (differentiableWithinAt_of_derivWithin_ne_zero hd).hasDerivWithinAt
  have h3 := h2.comp τ₀ h1 fun τ hτ => hc.param_mem j hτ
  exact ⟨_, mul_ne_zero hd (sub_ne_zero.2 hlt.ne'), h3⟩

/-- The arc of a piece leaves its first side transversally. -/
theorem IsCutStructure.isTransverseEnd_cutArc_zero (hc : lam.IsCutStructure γ m t f a b y)
    (j : ℤ) : Skein.IsTransverseEnd (cutArc.{u} t y j) 0 := by
  have h0 : t j + (0 : ℝ) * (t (j + 1) - t j) = t j := by ring
  obtain ⟨d, hd, hder⟩ := hc.hasDerivWithinAt_cutArc_coord j (a j + 2) (τ₀ := 0)
    (by rw [h0]; exact hc.deriv_start j)
  refine ModelTriangle.isTransverseEnd_of_barycentric (k := a j) ⟨le_rfl, zero_le_one⟩
    (fun τ hτ => ?_) ?_ hd hder
  · obtain ⟨h, h1, -⟩ := hc.cutArc_eq j hτ
    exact ⟨h, h1⟩
  · rw [h0]
    exact hc.start j

/-- The arc of a piece arrives on its last side transversally. -/
theorem IsCutStructure.isTransverseEnd_cutArc_one (hc : lam.IsCutStructure γ m t f a b y)
    (j : ℤ) : Skein.IsTransverseEnd (cutArc.{u} t y j) 1 := by
  have h1 : t j + (1 : ℝ) * (t (j + 1) - t j) = t (j + 1) := by ring
  obtain ⟨d, hd, hder⟩ := hc.hasDerivWithinAt_cutArc_coord j (b j + 2) (τ₀ := 1)
    (by rw [h1]; exact hc.deriv_stop j)
  refine ModelTriangle.isTransverseEnd_of_barycentric (k := b j) ⟨zero_le_one, le_rfl⟩
    (fun τ hτ => ?_) ?_ hd hder
  · obtain ⟨h, h2, -⟩ := hc.cutArc_eq j hτ
    exact ⟨h, h2⟩
  · rw [h1]
    exact hc.stop j

end IdealTriangulation

end Surface
