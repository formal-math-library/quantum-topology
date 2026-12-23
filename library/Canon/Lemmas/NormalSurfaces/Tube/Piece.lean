/-
The strip of a tubed piece in the tetrahedron.
-/
import Canon.Lemmas.NormalSurface.PieceCuts
import Canon.Lemmas.NormalSurface.Skeleton.Face
import Canon.Lemmas.NormalSurfaces.Tube.Model
import Mathlib.Analysis.Convex.Topology

/-!
# Tubed pieces as images of a strip

The model of a tubed piece is the image of the strip `[0, 1] × [0, 3]` under polar coordinates.
So it is connected, and it meets the boundary of the tetrahedron where its two flat discs do.

## Main results

* `NormalSurfaces.image_tubeStrip`: the model is the image of the strip.
* `NormalSurfaces.tubedModel_inter_simplexBoundary`: its trace on the boundary.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface

namespace NormalSurfaces

/-- The strip that covers a tubed piece. -/
def tubeStrip : Set ℂ :=
  Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 3

/-- The point of the tetrahedron at a point of the strip. -/
noncomputable def tubePoint {π : Equiv.Perm (Fin 4)} {C D : Fin 4 → ℝ} {r : ℝ}
    (h : IsTube C D r) (z : ℂ) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => tubeCoords C D r z.re (projIcc (0 : ℝ) 3 (by norm_num) z.im) (π.symm i),
    fun _ => h.tubeCoords_nonneg _ (Subtype.coe_prop _) _,
    (Equiv.sum_comp π.symm _).trans (sum_tubeCoords C D r _ _)⟩

/-- The coordinates of a point given by its coordinates. -/
theorem stdSimplex_mk_apply (f : Fin 4 → ℝ) (hf : f ∈ stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (⟨f, hf⟩ : stdSimplex ℝ (Fin 4)) i = f i :=
  rfl

variable {π : Equiv.Perm (Fin 4)} {c d : Fin 4 → ℝ} {r : ℝ}

/-- An affine function that crosses the edge of the tube, in the coordinates of a flat disc. -/
theorem affineValue_eq_mul (π : Equiv.Perm (Fin 4)) (c : Fin 4 → ℝ) (hd : c (π 1) - c (π 0) ≠ 0)
    (x : stdSimplex ℝ (Fin 4)) :
    affineValue c x = (c (π 1) - c (π 0)) * ((x : Fin 4 → ℝ) (π 1) -
      flatSol (c ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3))) := by
  have hs := coord_sum x
  rw [← Equiv.sum_comp π, Fin.sum_univ_four] at hs
  rw [affineValue, ← Equiv.sum_comp π, Fin.sum_univ_four, mul_sub, flatSol]
  simp only [Function.comp_apply]
  rw [mul_div_cancel₀ _ hd]
  linear_combination c (π 0) * hs

/-- The point on the flat disc is told by the last two coordinates. -/
theorem coords_eq_flatCoords (π : Equiv.Perm (Fin 4)) {c : Fin 4 → ℝ}
    (hd : c (π 1) - c (π 0) ≠ 0) {x : stdSimplex ℝ (Fin 4)} (hx : affineValue c x = 0) :
    (fun k => (x : Fin 4 → ℝ) (π k)) =
      flatCoords (c ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3)) := by
  rw [affineValue_eq_mul π c hd, mul_eq_zero, or_iff_right hd, sub_eq_zero] at hx
  have hs := coord_sum x
  rw [← Equiv.sum_comp π, Fin.sum_univ_four] at hs
  funext k
  fin_cases k <;> simp [flatCoords, ← hx]
  linarith

/-- Over the small disc the flat disc of a tube stays inside. -/
theorem isTubeSide_of_inside (hr : 0 < r) (hr6 : 6 * r < 1) (h0 : c (π 0) < 0) (h1 : 0 < c (π 1))
    (hends : ∀ x : stdSimplex ℝ (Fin 4), tubeRadiusSq π r x ≤ r ^ 2 →
      ((x : Fin 4 → ℝ) (π 0) = 0 → 0 < affineValue c x) ∧
        ((x : Fin 4 → ℝ) (π 1) = 0 → affineValue c x < 0)) :
    IsTubeSide (c ∘ π) r := by
  refine ⟨h0, h1, hr, fun a b hab k => ?_⟩
  have ha : r ≤ a ∧ a ≤ 3 * r := by constructor <;> nlinarith [sq_nonneg (b - 2 * r)]
  have hb : r ≤ b ∧ b ≤ 3 * r := by constructor <;> nlinarith [sq_nonneg (a - 2 * r)]
  have hd : 0 < c (π 1) - c (π 0) := by linarith
  let p : ℝ → Fin 4 → ℝ := fun t => ![1 - a - b - t, t, a, b]
  have hp : ∀ t, 0 ≤ t → t ≤ 1 - a - b → (fun i => p t (π.symm i)) ∈ stdSimplex ℝ (Fin 4) :=
    fun t h0' h1' => ⟨fun i => by
      obtain ⟨j, rfl⟩ := π.surjective i
      fin_cases j <;> simp [p] <;> linarith, by
      rw [Equiv.sum_comp π.symm (p t)]
      simp [p, Fin.sum_univ_four]
      ring⟩
  have hρ : ∀ t h', tubeRadiusSq π r (⟨_, h'⟩ : stdSimplex ℝ (Fin 4)) ≤ r ^ 2 ↔
      ((p t 2 - 2 * r) ^ 2 + (p t 3 - 2 * r) ^ 2 ≤ r ^ 2) := fun t (h' :
        (fun i => p t (π.symm i)) ∈ stdSimplex ℝ (Fin 4)) => by
    simp [tubeRadiusSq, stdSimplex_mk_apply]
  have hlow := (hends ⟨_, hp 0 le_rfl (by linarith [ha.2, hb.2])⟩
    ((hρ 0 _).2 (by simpa [p] using hab))).2 (by simp [p, stdSimplex_mk_apply])
  have hhigh := (hends ⟨_, hp (1 - a - b) (by linarith [ha.2, hb.2]) le_rfl⟩
    ((hρ _ _).2 (by simpa [p] using hab))).1 (by simp [p, stdSimplex_mk_apply])
  rw [affineValue_eq_mul π c hd.ne'] at hlow hhigh
  simp [p, stdSimplex_mk_apply] at hlow hhigh
  have e1 : 0 < flatSol (c ∘ π) a b := by
    by_contra hn
    push Not at hn
    nlinarith
  have e0 : flatSol (c ∘ π) a b < 1 - a - b := by
    by_contra hn
    push Not at hn
    nlinarith
  fin_cases k <;> simp [flatCoords] <;> linarith

/-- The data of a tube, in the positions of the ordering. -/
theorem isTube_of_isTubeData (h : IsTubeData π c d r) : IsTube (c ∘ π) (d ∘ π) r := by
  obtain ⟨-, hc0, hc1, hd0, hd1, hap, hr, hr6, hends⟩ := h
  refine ⟨isTubeSide_of_inside hr hr6 hc0 hc1 fun x hx =>
      ⟨fun e => ((hends x hx).1 e).1, fun e => ((hends x hx).2 e).1⟩,
    isTubeSide_of_inside hr hr6 hd0 hd1 fun x hx =>
      ⟨fun e => ((hends x hx).1 e).2, fun e => ((hends x hx).2 e).2⟩,
    fun a b hk e => ?_⟩
  have hmem : (fun i => flatCoords (c ∘ π) a b (π.symm i)) ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => hk _, (Equiv.sum_comp π.symm _).trans (sum_flatCoords _ a b)⟩
  refine hap ⟨_, hmem⟩ ?_ ?_
  · rw [affineValue_eq_mul π c (by linarith)]
    simp [flatCoords, stdSimplex_mk_apply]
  · rw [affineValue_eq_mul π d (by linarith)]
    simp [flatCoords, e, stdSimplex_mk_apply]

variable (h : IsTubeData π c d r)
include h

omit h in
/-- The coordinates of a point of the strip. -/
theorem tubePoint_apply {C D : Fin 4 → ℝ} (hT : IsTube C D r) {z : ℂ} (hz : z.im ∈ Icc (0 : ℝ) 3)
    (k : Fin 4) :
    (tubePoint (π := π) hT z : Fin 4 → ℝ) (π k) = tubeCoords C D r z.re z.im k := by
  simp [tubePoint, stdSimplex_mk_apply, projIcc_of_mem _ hz]

omit h in
/-- The strip goes continuously to the tetrahedron. -/
theorem continuous_tubePoint {C D : Fin 4 → ℝ} (hT : IsTube C D r) :
    Continuous (tubePoint (π := π) hT) :=
  Continuous.subtype_mk (continuous_pi fun i => (hT.continuous_tubeCoords (π.symm i)).comp
    (Complex.continuous_re.prodMk (continuous_subtype_val.comp
      ((continuous_projIcc (h := (by norm_num : (0 : ℝ) ≤ 3))).comp Complex.continuous_im)))) _

omit h in
/-- A point of the strip is on the boundary exactly at the two ends. -/
theorem tubePoint_mem_simplexBoundary_iff {C D : Fin 4 → ℝ} (hT : IsTube C D r) {z : ℂ}
    (hz : z.im ∈ Icc (0 : ℝ) 3) :
    tubePoint (π := π) hT z ∈ simplexBoundary ↔ z.im = 0 ∨ z.im = 3 := by
  constructor
  · rintro ⟨i, (hi : (tubePoint (π := π) hT z : Fin 4 → ℝ) i = 0)⟩
    obtain ⟨k, rfl⟩ := π.surjective i
    by_contra hne
    push Not at hne
    rw [tubePoint_apply hT hz] at hi
    exact (hT.tubeCoords_pos z.re ⟨hz.1.lt_of_ne' hne.1, hz.2.lt_of_ne hne.2⟩ k).ne' hi
  · rintro (e | e)
    · obtain ⟨k, hk⟩ := hT.exists_zero_start z.re
      exact ⟨π k, by rw [tubePoint_apply hT hz, e]; exact hk⟩
    · obtain ⟨k, hk⟩ := hT.exists_zero_finish z.re
      exact ⟨π k, by rw [tubePoint_apply hT hz, e]; exact hk⟩

/-- **The model is the image of the strip.** -/
theorem image_tubeStrip :
    tubePoint (π := π) (isTube_of_isTubeData h) '' tubeStrip = tubedModel π c d r := by
  have hT := isTube_of_isTubeData h
  obtain ⟨-, hc0, hc1, hd0, hd1, -, hr, -, -⟩ := h
  have hc : c (π 1) - c (π 0) ≠ 0 := by linarith
  have hd : d (π 1) - d (π 0) ≠ 0 := by linarith
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, ⟨-, hu⟩, rfl⟩
    set x := tubePoint (π := π) hT z
    have hρ := hT.le_tubeDist z.re hu
    obtain ⟨h1, h2, h3⟩ := hT.tubeDist_cases z.re hu
    have hsq : tubeRadiusSq π r x = tubeDist (c ∘ π) (d ∘ π) r z.re z.im ^ 2 := by
      obtain ⟨e2, e3⟩ := IsTube.tubeCoords_two_three (c ∘ π) (d ∘ π) r z.re z.im
      simp only [tubeRadiusSq, x, tubePoint_apply hT hu, e2, e3, add_sub_cancel_left, mul_pow,
        ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have h1c : (x : Fin 4 → ℝ) (π 1) - flatSol (c ∘ π) ((x : Fin 4 → ℝ) (π 2))
        ((x : Fin 4 → ℝ) (π 3)) = tubeShare z.im *
          (flatSol (d ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3)) -
            flatSol (c ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3))) := by
      simp only [x, tubePoint_apply hT hu]
      simp only [(IsTube.tubeCoords_two_three (c ∘ π) (d ∘ π) r z.re z.im)]
      simp [tubeCoords, flatCoords]
      ring
    rcases tubeShare_cases z.im with ⟨-, e⟩ | ⟨u1, u2, e⟩ | ⟨-, e⟩
    · refine Or.inl ⟨Or.inl ?_, hsq ▸ pow_le_pow_left₀ hr.le hρ 2⟩
      rw [affineValue_eq_mul π c hc, h1c, e, zero_mul, mul_zero]
    · refine Or.inr ⟨by rw [hsq, h2 u1 u2], ?_⟩
      rw [affineValue_eq_mul π c hc, affineValue_eq_mul π d hd]
      set p := flatSol (c ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3))
      set q := flatSol (d ∘ π) ((x : Fin 4 → ℝ) (π 2)) ((x : Fin 4 → ℝ) (π 3))
      rw [show (x : Fin 4 → ℝ) (π 1) - q = (z.im - 1 - 1) * (q - p) by rw [e] at h1c; linarith,
        h1c, e]
      have hA : 0 < c (π 1) - c (π 0) := by linarith
      have hB : 0 < d (π 1) - d (π 0) := by linarith
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 u2))
        (mul_nonneg (mul_nonneg hA.le hB.le) (sq_nonneg (q - p)))]
    · refine Or.inl ⟨Or.inr ?_, hsq ▸ pow_le_pow_left₀ hr.le hρ 2⟩
      rw [e] at h1c
      rw [affineValue_eq_mul π d hd]
      rw [mul_eq_zero]
      exact Or.inr (by linarith)
  · let v : Fin 4 → ℝ := fun k => (x : Fin 4 → ℝ) (π k)
    have hv : ∀ k, 0 ≤ v k := fun k => coord_nonneg x _
    have hvs : ∑ k, v k = 1 := (Equiv.sum_comp π _).trans (coord_sum x)
    suffices ∃ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 3, tubeCoords (c ∘ π) (d ∘ π) r s u = v by
      obtain ⟨s, hs, u, hu, e⟩ := this
      refine ⟨⟨s, u⟩, ⟨hs, hu⟩, stdSimplex.ext (funext fun i => ?_)⟩
      obtain ⟨k, rfl⟩ := π.surjective i
      rw [tubePoint_apply hT hu]
      exact congrFun e k
    rcases hx with ⟨hx | hx, hout⟩ | ⟨hon, hbetween⟩
    · obtain ⟨s, hs, u, hu, e⟩ := hT.exists_param_fst hv (coords_eq_flatCoords π hc hx) hout
      exact ⟨s, Ico_subset_Icc_self hs, u, ⟨hu.1, by linarith [hu.2]⟩, e⟩
    · obtain ⟨s, hs, u, hu, e⟩ := hT.symm.exists_param_fst hv (coords_eq_flatCoords π hd hx) hout
      refine ⟨s, Ico_subset_Icc_self hs, 3 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      rw [← IsTube.tubeCoords_swap, sub_sub_cancel]
      exact e
    · rw [affineValue_eq_mul π c hc, affineValue_eq_mul π d hd] at hbetween
      obtain ⟨s, hs, u, hu, e⟩ := hT.exists_param_mid hvs hon (by
        refine nonpos_of_mul_nonpos_right ?_
          (mul_pos (show 0 < c (π 1) - c (π 0) by linarith)
            (show 0 < d (π 1) - d (π 0) by linarith))
        calc (c (π 1) - c (π 0)) * (d (π 1) - d (π 0)) * _ = _ := by simp only [v]; ring
          _ ≤ 0 := hbetween)
      exact ⟨s, Ico_subset_Icc_self hs, u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, e⟩

/-- The model of a tubed piece is connected. -/
theorem isPreconnected_tubedModel : IsPreconnected (tubedModel π c d r) := by
  have hc : Convex ℝ tubeStrip := fun z hz w hw a b ha hb hab =>
    ⟨by simpa using convex_Icc (0 : ℝ) 1 hz.1 hw.1 ha hb hab,
      by simpa using convex_Icc (0 : ℝ) 3 hz.2 hw.2 ha hb hab⟩
  exact image_tubeStrip h ▸ hc.isPreconnected.image _ (continuous_tubePoint _).continuousOn

/-- **The tube does not reach the boundary**: there the model is its two flat discs. -/
theorem tubedModel_inter_simplexBoundary :
    tubedModel π c d r ∩ simplexBoundary =
      {x | affineValue c x = 0 ∨ affineValue d x = 0} ∩ simplexBoundary := by
  obtain ⟨-, hc0, hc1, hd0, hd1, -, hr, hr6, hends⟩ := h
  ext x
  -- a boundary point over the small disc lies strictly on one side of both discs
  have hside : x ∈ simplexBoundary → tubeRadiusSq π r x ≤ r ^ 2 →
      0 < affineValue c x * affineValue d x := by
    rintro ⟨i, (hi : (x : Fin 4 → ℝ) i = 0)⟩ hρ
    obtain ⟨k, rfl⟩ := π.surjective i
    simp only [tubeRadiusSq] at hρ
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact mul_pos ((hends x hρ).1 hi).1 ((hends x hρ).1 hi).2
    · exact mul_pos_of_neg_of_neg ((hends x hρ).2 hi).1 ((hends x hρ).2 hi).2
    · rw [hi] at hρ
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 3) - 2 * r)]
    · rw [hi] at hρ
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 2) - 2 * r)]
  constructor
  · rintro ⟨⟨hx, -⟩ | ⟨hx, hle⟩, hb⟩
    · exact ⟨hx, hb⟩
    · exact absurd (hside hb hx.le) hle.not_gt
  · rintro ⟨hx, hb⟩
    refine ⟨Or.inl ⟨hx, le_of_not_gt fun hlt => ?_⟩, hb⟩
    have := hside hb hlt.le
    rcases hx with e | e <;> simp [e] at this

end NormalSurfaces
