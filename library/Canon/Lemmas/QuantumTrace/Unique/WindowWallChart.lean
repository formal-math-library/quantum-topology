/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBand
import Canon.Lemmas.QuantumTrace.Unique.ChartFace
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.DiagramSplice
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# The wall chart of a window of a diagram

A chart along a window of a curve of a diagram over a triangulated surface
(`Skein.IsWindowChart`) is a chart of the plane of barycentric coordinates of a face.  This file
thickens it to a fibre chart of the thickened surface in which the heights are the third
coordinate (`Skein.KRel.IsWallChart`): the two variables of the window chart are first clamped
into the rectangle of the chart, so that the chart of the surface is defined on the whole
plane.

## Main results

* `Skein.exists_openPartialHomeomorph_symm_eq`: an injective smooth map of the plane to a
  surface with bijective differentials is the inverse of a chart of the surface onto the plane,
  smooth in both directions.
* `Skein.IsWindowChart.exists_isWallChart`: the wall chart of a window chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A parametrisation by the plane is the inverse of a chart.**  An injective smooth map of
the plane to a surface, possibly with boundary, whose differentials are bijective is the
inverse of a chart of the surface onto the whole plane, whose domain is the image of the map
and which is smooth on its domain. -/
theorem exists_openPartialHomeomorph_symm_eq {G : EuclideanSpace ℝ (Fin 2) → S}
    (hG : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ G) (hinj : Function.Injective G)
    (hbij : ∀ p, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) G p)) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), e.target = univ ∧
      e.source = range G ∧ (∀ p, e.symm p = G p) ∧ ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source := by
  have hloc : ∀ p, IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ G p := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hG y) (hbij p)
  have hopen : IsOpenMap G := IsLocalDiffeomorph.isOpenMap (I := 𝓡 2) (J := 𝓡∂ 2) (n := ∞) hloc
  have hemb : Topology.IsOpenEmbedding G :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hG.continuous hinj hopen
  refine ⟨(hemb.toOpenPartialHomeomorph G).symm, rfl, hemb.toOpenPartialHomeomorph_target G,
    fun p => rfl, ?_⟩
  rintro y ⟨p, -, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (hloc p).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hloc p).localInverse.open_source.mem_nhds (hloc p).localInverse_mem_source]
    with z hz
  have hz' : G ((hloc p).localInverse z) = z := (hloc p).localInverse_right_inv hz
  change (hemb.toOpenPartialHomeomorph G).symm z = (hloc p).localInverse z
  conv_lhs => rw [← hz']
  exact (hemb.toOpenPartialHomeomorph G).left_inv (mem_univ _)

open Surface Surface.IdealTriangulation

variable {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- **The wall chart of a window chart.**  A chart along a window of a curve of a diagram gives
a fibre chart of the thickened surface with true heights, whose wall is the line of the chart
through the curve, and which on the cylinder over the rectangle `[-3, 3] × [-2, 2]` is the
window chart on the first two coordinates, in the face of the curve, and the height on the
third; and the diagram meets the rectangle `[-3, 3] × [-2, 2]` of the chart in the window
only. -/
theorem IsWindowChart.exists_isWallChart [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ) :
    ∃ (W : Set S) (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ), KRel.IsWallChart o W e ψ ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
        ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z)) ∧
      ∀ (k : Fin n ⊕ Fin m) (τ : ℝ) (q : EuclideanSpace ℝ (Fin 3)),
        τ ∈ KRel.coreDom (n := n) (m := m) k → q 0 ∈ Icc (-3 : ℝ) 3 → |q 1| ≤ 2 →
        lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ = (ψ q).1 →
        q 1 = 0 ∧ KRel.SameParam k k₀ τ (s₀ + ℓ * q 0) := by
  set f₀ := diagramFace g f k₀ with hf₀
  have hf : Function.Injective (lam.side f₀) := fun i j hij =>
    (Prod.mk.inj (hside (a₁ := (f₀, i)) (a₂ := (f₀, j)) hij)).2
  -- the clamps of the two variables of the chart
  set β₁ : ℝ → ℝ := compressLine 1 with hβ₁def
  set β₂ : ℝ → ℝ := fun t => 2 / 3 * compressLine 1 (3 / 2 * t) with hβ₂def
  have hβ₁ : ContDiff ℝ ∞ β₁ := contDiff_compressLine 1
  have hβ₂ : ContDiff ℝ ∞ β₂ :=
    contDiff_const.mul ((contDiff_compressLine 1).comp (contDiff_const.mul contDiff_id))
  have hd₁ : ∀ t, 0 < deriv β₁ t := deriv_compressLine_pos one_pos
  have hd₂ : ∀ t, 0 < deriv β₂ t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 3 / 2 * t) (3 / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    have h2 : HasDerivAt β₂ (2 / 3 * (deriv (compressLine 1) (3 / 2 * t) * (3 / 2))) t :=
      ((((contDiff_compressLine 1).differentiable (by simp) (3 / 2 * t)).hasDerivAt).comp t
        h1).const_mul (2 / 3 : ℝ)
    rw [h2.deriv]
    have := deriv_compressLine_pos one_pos (3 / 2 * t)
    linarith
  have hid₁ : ∀ t ∈ Icc (-3 : ℝ) 3, β₁ t = t := fun t ht =>
    compressLine_of_abs_le one_pos (abs_le.2 ht)
  have hid₂ : ∀ t ∈ Icc (-2 : ℝ) 2, β₂ t = t := fun t ht => by
    have h1 : |3 / 2 * t| ≤ 3 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change 2 / 3 * compressLine 1 (3 / 2 * t) = t
    rw [compressLine_of_abs_le one_pos h1]
    ring
  have hI₁ : ∀ t, β₁ t ∈ Icc (-4 : ℝ) 4 := fun t =>
    abs_le.1 ((abs_compressLine_lt one_pos t).le.trans (by norm_num))
  have hI₂ : ∀ t, β₂ t ∈ Icc (-3 : ℝ) 3 := fun t => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_compressLine_lt one_pos (3 / 2 * t))
    change 2 / 3 * compressLine 1 (3 / 2 * t) ∈ Icc (-3 : ℝ) 3
    constructor <;> linarith
  have hmemκ : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3, κ (u, v) ∈ idealTriangle :=
    fun u hu v hv => mem_idealTriangle_of_pos (hκ.sum_eq u hu v hv) (hκ.pos u hu v hv)
  -- the chart of the surface along the window, defined on the whole plane
  obtain ⟨hGs, hGi, hGp⟩ := faceChart_of_clamp h hf hκ.contDiff hκ.injOn hκ.pos hκ.sum_eq
    hκ.jac_pos hβ₁ hβ₂ hd₁ hd₂ hI₁ hI₂
  obtain ⟨e, het, -, hesymm, -⟩ := exists_openPartialHomeomorph_symm_eq hGs hGi
    fun p => (hGp p).bijective_mfderiv
  have hint : ∀ p : EuclideanSpace ℝ (Fin 2), (𝓡∂ 2).IsInteriorPoint (e.symm p) := by
    intro p
    have hmem := hmemκ _ (hI₁ (p 0)) _ (hI₂ (p 1))
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hesymm]
    change lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0 ∉ (𝓡∂ 2).boundary S
    rw [lam.arcCurve_of_mem f₀ (x := fun _ => κ (β₁ (p 0), β₂ (p 1))) (τ := 0) hmem,
      mem_boundary_iff (T := lam)]
    rintro ⟨e', -, he'⟩
    exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨_, hmem⟩)
      (fun i => hκ.pos _ (hI₁ (p 0)) _ (hI₂ (p 1)) i) e' he'
  have hsymmfun : (e.symm : EuclideanSpace ℝ (Fin 2) → S) =
      fun p => lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0 := funext hesymm
  have hesm : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ e.symm := by
    rw [hsymmfun]
    exact hGs
  have hrect : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2,
      e.symm !₂[u, v] = lam.arcCurve f₀ (fun _ => κ (u, v)) 0 := by
    intro u hu v hv
    rw [hesymm]
    change lam.arcCurve f₀ (fun _ => κ (β₁ u, β₂ v)) 0 = _
    rw [hid₁ u hu, hid₂ v hv]
  -- the fibre chart
  have hfib : Fibred.IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e
      (fun q => (e.symm !₂[q 0, q 1], q 2)) := by
    refine ⟨het, ?_, ?_, ?_, ?_, fun q => rfl, ?_⟩
    · exact (hesm.comp planeCoordinates.contDiff.contMDiff).prodMk
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
    · refine preserves_surfaceChart (hesm.mdifferentiable (by simp)) ?_
      rw [hsymmfun]
      exact hGp
    · intro q q' hqq
      have h1 : e.symm !₂[q 0, q 1] = e.symm !₂[q' 0, q' 1] := congrArg Prod.fst hqq
      rw [hesymm, hesymm] at h1
      have h2 := hGi h1
      have h3 : q 2 = q' 2 := congrArg Prod.snd hqq
      ext k
      fin_cases k
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2
      · exact h3
    · intro q
      have h1 : ((e.symm !₂[q 0, q 1], q 2) : S × ℝ) ∈
          ((𝓡∂ 2).interior S) ×ˢ (𝓘(ℝ, ℝ).interior ℝ) :=
        ⟨hint _, BoundarylessManifold.isInteriorPoint⟩
      rw [← ModelWithCorners.interior_prod] at h1
      exact h1
    · intro p _ hp
      refine ⟨!₂[e p.1 0, e p.1 1, p.2], ?_⟩
      change (e.symm !₂[(!₂[e p.1 0, e p.1 1, p.2] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[e p.1 0, e p.1 1, p.2] : EuclideanSpace ℝ (Fin 3)) 1],
        (!₂[e p.1 0, e p.1 1, p.2] : EuclideanSpace ℝ (Fin 3)) 2) = p
      have h2 : (!₂[e p.1 0, e p.1 1] : EuclideanSpace ℝ (Fin 2)) = e p.1 := by
        ext i
        fin_cases i <;> simp
      refine Prod.ext ?_ (by simp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h2, e.left_inv hp]
  refine ⟨{p | p ∈ e.source ∧ e p 0 = 0}, e, fun q => (e.symm !₂[q 0, q 1], q 2),
    ⟨hfib, fun q => rfl, fun p hp => ⟨fun hW => hW.2, fun h0 => ⟨hp, h0⟩⟩⟩, ?_, ?_⟩
  · intro u hu v hv z
    change (e.symm !₂[(!₂[u, v, z] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[u, v, z] : EuclideanSpace ℝ (Fin 3)) 1], (!₂[u, v, z] : EuclideanSpace ℝ (Fin 3)) 2) = _
    refine Prod.ext ?_ (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hrect u hu v hv
  · intro k τ q hτ hq0 hq1 heq
    have hq1' : q 1 ∈ Icc (-2 : ℝ) 2 := abs_le.1 hq1
    have hq04 : q 0 ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hq0.1], by linarith [hq0.2]⟩
    have hq13 : q 1 ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hq1'.1], by linarith [hq1'.2]⟩
    have hmemk : diagramCurve y x k τ ∈ idealTriangle := by
      rcases k with i | j
      · exact (hd.isFaceLoop i).mem τ
      · exact (hd.isFaceStrand j).mem τ hτ
    have heq' : lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ =
        lam.arcCurve f₀ (fun _ => κ (q 0, q 1)) 0 := by
      rw [heq]
      exact hrect _ hq0 _ hq1'
    have hcurve : diagramCurve y x k τ = κ (q 0, q 1) :=
      ((lam.arcCurve_eq_arcCurve_iff_of_injective hside hmemk
        (x' := fun _ => κ (q 0, q 1)) (τ' := 0) (hmemκ _ hq04 _ hq13)).1 heq').2
    rcases k with i | j
    · -- a closed curve: reduce the time to its period
      have hfr : Int.fract τ ∈ diagramDom n m (Sum.inl i) :=
        ⟨Int.fract_nonneg τ, Int.fract_lt_one τ⟩
      have hc' : diagramCurve y x (Sum.inl i) (Int.fract τ) = κ (q 0, q 1) := by
        rw [← hcurve]
        exact (hd.isFaceLoop i).apply_fract τ
      obtain ⟨h1, h2, h3⟩ := hκ.column (Sum.inl i) (Int.fract τ) hfr (q 0) hq04 (q 1) hq13 hc'
      refine ⟨h1, h2, Or.inr ⟨rfl, ?_⟩⟩
      rcases h3 with h3 | ⟨-, z, hz⟩
      · refine ⟨-⌊τ⌋, ?_⟩
        rw [← h3, ← Int.self_sub_floor]
        push_cast
        ring
      · refine ⟨z - ⌊τ⌋, ?_⟩
        rw [hz, ← Int.self_sub_floor]
        push_cast
        ring
    · exact hκ.column (Sum.inr j) τ hτ (q 0) hq04 (q 1) hq13 hcurve

end Skein
