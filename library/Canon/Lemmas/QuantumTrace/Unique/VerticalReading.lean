/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.BaryGermBasic
import Canon.Lemmas.QuantumTrace.Unique.TrianglePlane
import Canon.Lemmas.Skein.PlaneStrip

/-!
# Reading the cores of vertical bands in barycentric coordinates

Let the bands of a tangle of a smooth triangulated surface with one face be *vertical*: every
transversal is the vertical segment of half-width `r ≠ 0` about the point of the core.  Then the
shadows of the cores are regular curves of the face: an immersed band whose transversals are
vertical has a core whose shadow has a nonzero velocity.  This file reads the shadows in the
barycentric coordinates of the face.

## Main statements

* `Skein.deriv_core_ne_zero_of_vertical`: a map of the plane into a product `V × ℝ` whose
  differential at a point of the first axis has no kernel, and whose transversal there is
  vertical, moves along the first axis with a nonzero velocity in `V`.
* `Skein.exists_baryCore_of_vertical`: the cores of the vertical bands of a tangle lie over
  curves of barycentric coordinates which are smooth and regular, in the open triangle for the
  annuli, and on the sides exactly at the two ends for the rectangles; the heights of the cores
  are smooth.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Skein

open Surface KRel

/-! ### Calculus in the plane -/

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The core of a vertical band is regular.**  Let the differentials at `(s, 0)` of a map `g`
of the plane into a normed space and of a function `z` have no common kernel, and let the
transversal at `s` be vertical: along it `g` is constant and `z` increases at the rate `r ≠ 0`.
Then `g` has a nonzero velocity along the first axis at `s`. -/
theorem deriv_core_ne_zero_of_vertical {g : ℝ × ℝ → V} {z : ℝ × ℝ → ℝ} {s r : ℝ}
    (hg : DifferentiableAt ℝ g (s, 0)) (hz : DifferentiableAt ℝ z (s, 0)) (hr : r ≠ 0)
    (hgv : ∀ᶠ t in 𝓝 (0 : ℝ), g (s, t) = g (s, 0))
    (hzv : ∀ᶠ t in 𝓝 (0 : ℝ), z (s, t) = z (s, 0) + r * t)
    (hinj : ∀ v : ℝ × ℝ, fderiv ℝ g (s, 0) v = 0 → fderiv ℝ z (s, 0) v = 0 → v = 0) :
    deriv (fun t => g (t, 0)) s ≠ 0 := by
  intro h0
  have d1 : deriv (fun t => g (s, t)) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hgv]
    exact deriv_const _ _
  have d2 : deriv (fun t => z (s, t)) 0 = r := by
    rw [Filter.EventuallyEq.deriv_eq hzv]
    have h : HasDerivAt (fun t => z (s, 0) + r * t) (r * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add (z (s, 0))
    rw [h.deriv, mul_one]
  have k1 : fderiv ℝ g (s, 0) (r, -deriv (fun t => z (t, 0)) s) = 0 := by
    rw [fderiv_prod_apply hg]
    change r • deriv (fun t => g (t, 0)) s +
      (-deriv (fun t => z (t, 0)) s) • deriv (fun t => g (s, t)) 0 = 0
    rw [h0, d1, smul_zero, smul_zero, add_zero]
  have k2 : fderiv ℝ z (s, 0) (r, -deriv (fun t => z (t, 0)) s) = 0 := by
    rw [fderiv_prod_apply hz]
    change r • deriv (fun t => z (t, 0)) s +
      (-deriv (fun t => z (t, 0)) s) • deriv (fun t => z (s, t)) 0 = 0
    rw [d2, smul_eq_mul, smul_eq_mul]
    ring
  exact hr (Prod.mk.inj (hinj _ k1 k2)).1

/-- A curve of the plane with a nonzero velocity has a coordinate with a nonzero derivative. -/
theorem exists_deriv_apply_ne_zero {c : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (h : deriv c t ≠ 0) : ∃ i, deriv (fun s => c s i) t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  ext i
  have h1 : HasDerivAt (fun s => c s i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (deriv c t)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  have h2 := h1.deriv
  rw [hcon i] at h2
  exact h2.symm

/-- The barycentric coordinates of a smooth curve of the plane are smooth. -/
theorem contDiffOn_planeToTriangle_apply {c : ℝ → EuclideanSpace ℝ (Fin 2)} {T : Set ℝ}
    (hc : ContDiffOn ℝ ∞ c T) (l : Fin 3) :
    ContDiffOn ℝ ∞ (fun s => planeToTriangle (c s) l) T := by
  have h0 : ContDiffOn ℝ ∞ (fun s => c s 0) T :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hc
  have h1 : ContDiffOn ℝ ∞ (fun s => c s 1) T :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hc
  fin_cases l
  · exact (contDiffOn_const.sub h0).sub h1
  · exact h0
  · exact h1

end Calculus

/-! ### The cores of vertical bands -/

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {r : ℝ}

/-- **Reading vertical bands.**  In a smooth triangulated surface with one face and three
boundary sides, the cores of the bands of a tangle which are vertical of half-width `r ≠ 0`
lie over curves `P k` of barycentric coordinates of the face `f₀`: the curves of the annuli are
smooth, regular and in the open triangle; the curves of the rectangles are smooth on `[0, 1]`,
regular on `(0, 1)`, and on a side of the triangle exactly at the times `0` and `1`; and the
heights of the cores are smooth. -/
theorem exists_baryCore_of_vertical [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f₀ : F) {n' m' : ℕ}
    {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (hr : r ≠ 0)
    (hv : ∀ k, ∀ s ∈ KRel.coreDom (n := n') (m := m') k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' k (s, t) = ((KRel.core c' a' k s).1, (KRel.core c' a' k s).2 + r * t)) :
    ∃ P : Fin n' ⊕ Fin m' → ℝ → Fin 3 → ℝ,
      (∀ k, ∀ s ∈ KRel.coreDom (n := n') (m := m') k, P k s ∈ Surface.idealTriangle ∧
        (KRel.core c' a' k s).1 = lam.arcCurve f₀ (P k) s) ∧
      (∀ i l, ContDiff ℝ ∞ fun s => P (Sum.inl i) s l) ∧
      (∀ i s l, 0 < P (Sum.inl i) s l) ∧
      (∀ i s, ∃ l, deriv (fun s => P (Sum.inl i) s l) s ≠ 0) ∧
      (∀ i, ContDiff ℝ ∞ fun s => (c' i (s, 0)).2) ∧
      (∀ j l, ContDiffOn ℝ ∞ (fun s => P (Sum.inr j) s l) (Icc 0 1)) ∧
      (∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ l, deriv (fun s => P (Sum.inr j) s l) s ≠ 0) ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (∃ l, P (Sum.inr j) s l = 0) ↔ s = 0 ∨ s = 1) ∧
      ∀ j, ContDiffOn ℝ ∞ (fun s => (a' j (s, 0)).2) (Icc 0 1) := by
  have hf : Function.Injective (lam.side f₀) := fun k k' hk =>
    (Prod.mk.inj (hside (a₁ := (f₀, k)) (a₂ := (f₀, k')) hk)).2
  obtain ⟨par, pl, hP, hpar⟩ := h.exists_isTrianglePlane f₀ hf
  have hc := hP.coords
  obtain ⟨⟨hB, hA, hAinj, -, hAbd, -⟩, -, -, -⟩ := hp'
  obtain ⟨hBs, -, hBinj, -, hBint⟩ := hB
  -- the plane coordinates and the heights of the bands
  have hgl : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => pl (c' i p).1 := fun i =>
    contMDiff_iff_contDiff.1 (hc.contMDiff_pl.comp (contMDiff_fst.comp (hBs i)))
  have hzl : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (c' i p).2 := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hBs i))
  have hga : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => pl (a' j p).1) bandRect := fun j =>
    contMDiffOn_iff_contDiffOn.1
      ((hc.contMDiff_pl.comp contMDiff_fst).comp_contMDiffOn (hA j))
  have hza : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (a' j p).2) bandRect := fun j =>
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hA j))
  have hax : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ bandRect := fun s hs =>
    ⟨hs, by norm_num, by norm_num⟩
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  refine ⟨fun k s => planeToTriangle (pl (core c' a' k s).1), fun k s _ => ⟨hc.pl_mem _, ?_⟩,
    fun i l => ?_, fun i s l => ?_, fun i s => ?_, fun i => (hzl i).comp hax,
    fun j l => ?_, fun j s hs => ?_, fun j s hs => ?_, fun j => ?_⟩
  · -- the cores lie over the curves
    have hmem : planeToTriangle (pl (core c' a' k s).1) ∈ idealTriangle := hc.pl_mem _
    rw [lam.arcCurve_of_mem f₀ hmem, ← hpar _ hmem, triangleToPlane_planeToTriangle, hc.par_pl]
  · -- the curves of the annuli are smooth
    exact contDiffOn_univ.1 (contDiffOn_planeToTriangle_apply ((hgl i).comp hax).contDiffOn l)
  · -- the curves of the annuli lie in the open triangle
    have hint : pl (c' i (s, 0)).1 ∈ openPlaneTriangle := by
      by_contra hK
      have hb : (c' i (s, 0)).1 ∈ (𝓡∂ 2).boundary S := (hc.mem_boundary_iff _).2 hK
      have hb' : c' i (s, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hb, mem_univ _⟩
      exact (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).disjoint_interior_boundary (M := S × ℝ)).le_bot
        ⟨hBint i s 0 (by simp), hb'⟩
    exact hint l
  · -- the curves of the annuli are regular
    have hvert : ∀ t ∈ Icc (-1 : ℝ) 1, c' i (s, t) = ((c' i (s, 0)).1, (c' i (s, 0)).2 + r * t) :=
      fun t ht => hv (Sum.inl i) s (mem_univ s) t ht
    have hinj : ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => pl (c' i p).1) (s, 0) v = 0 →
        fderiv ℝ (fun p : ℝ × ℝ => (c' i p).2) (s, 0) v = 0 → v = 0 := by
      intro v h1 h2
      refine hc.eq_zero_of_fderivWithin_pl_eq_zero (T := univ)
        ((hBs i (s, 0)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
        uniqueDiffWithinAt_univ ?_ v ?_ ?_
      · rw [mfderivWithin_univ]
        exact hBinj i s 0 (by simp)
      · rw [fderivWithin_univ]
        exact h1
      · rw [fderivWithin_univ]
        exact h2
    have hne := deriv_core_ne_zero_of_vertical
      ((hgl i).differentiable (by simp) _) ((hzl i).differentiable (by simp) _) hr
      (by filter_upwards [hnhds] with t ht; rw [hvert t ht])
      (by filter_upwards [hnhds] with t ht; rw [hvert t ht]) hinj
    obtain ⟨i₂, hi₂⟩ := exists_deriv_apply_ne_zero
      (((hgl i).comp hax).differentiable (by simp) s) hne
    fin_cases i₂
    · exact ⟨1, hi₂⟩
    · exact ⟨2, hi₂⟩
  · -- the curves of the rectangles are smooth
    exact contDiffOn_planeToTriangle_apply
      ((hga j).comp hax.contDiffOn fun s hs => hmaps s hs) l
  · -- the curves of the rectangles are regular
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hR : bandRect ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) hnhds
    have hvert : ∀ t ∈ Icc (-1 : ℝ) 1, a' j (s, t) = ((a' j (s, 0)).1, (a' j (s, 0)).2 + r * t) :=
      fun t ht => hv (Sum.inr j) s hs' t ht
    have hdg : DifferentiableAt ℝ (fun p : ℝ × ℝ => pl (a' j p).1) (s, 0) :=
      ((hga j).differentiableOn (by simp) _ (hmaps s hs')).differentiableAt hR
    have hdz : DifferentiableAt ℝ (fun p : ℝ × ℝ => (a' j p).2) (s, 0) :=
      ((hza j).differentiableOn (by simp) _ (hmaps s hs')).differentiableAt hR
    have hinj : ∀ v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => pl (a' j p).1) (s, 0) v = 0 →
        fderiv ℝ (fun p : ℝ × ℝ => (a' j p).2) (s, 0) v = 0 → v = 0 := by
      intro v h1 h2
      refine hc.eq_zero_of_fderivWithin_pl_eq_zero (T := bandRect)
        ((hA j _ (hmaps s hs')).mdifferentiableWithinAt (by simp))
        (uniqueDiffWithinAt_of_mem_nhds hR) (hAinj j _ (hmaps s hs')) v ?_ ?_
      · rw [fderivWithin_of_mem_nhds hR]
        exact h1
      · rw [fderivWithin_of_mem_nhds hR]
        exact h2
    have hne := deriv_core_ne_zero_of_vertical hdg hdz hr
      (by filter_upwards [hnhds] with t ht; rw [hvert t ht])
      (by filter_upwards [hnhds] with t ht; rw [hvert t ht]) hinj
    have hdc : DifferentiableAt ℝ (fun t : ℝ => pl (a' j (t, 0)).1) s :=
      DifferentiableAt.comp (𝕜 := ℝ) s (g := fun p : ℝ × ℝ => pl (a' j p).1) hdg
        (hax.differentiable (by simp) s)
    obtain ⟨i₂, hi₂⟩ := exists_deriv_apply_ne_zero hdc hne
    fin_cases i₂
    · exact ⟨1, hi₂⟩
    · exact ⟨2, hi₂⟩
  · -- the curves of the rectangles meet the sides at their two ends
    have hmem : planeToTriangle (pl (a' j (s, 0)).1) ∈ idealTriangle := hc.pl_mem _
    have hbd := hAbd j (s, 0) (hmaps s hs)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hbd
    have hiff : (a' j (s, 0)).1 ∈ (𝓡∂ 2).boundary S ↔ s = 0 ∨ s = 1 :=
      ⟨fun hb => hbd.1 ⟨hb, mem_univ _⟩, fun hs01 => (hbd.2 hs01).1⟩
    rw [← hiff, hc.mem_boundary_iff]
    constructor
    · rintro ⟨l, hl⟩ hK
      exact (hK l).ne' hl
    · intro hK
      by_contra hcon
      push Not at hcon
      exact hK fun l => lt_of_le_of_ne (idealTriangle_nonneg hmem l) (hcon l).symm
  · -- the heights of the rectangles are smooth
    exact (hza j).comp hax.contDiffOn fun s hs => hmaps s hs

end Skein
