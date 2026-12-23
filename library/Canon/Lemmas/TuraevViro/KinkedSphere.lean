/-
A triangulation of the sphere with a kink in one triangle.
-/
import Canon.Lemmas.TuraevViro.SphereTriangulation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A triangulated sphere that is not smooth on an open triangle

The boundary of the tetrahedron is bent inside the triangle `0, 1, 2`: a point with barycentric
coordinates `y` goes to `(y + m) / (1 + 3 m)` in the first three coordinates, where `m` is the
least of them.  The triangulation of `S²` obtained so has no positive ordering of that triangle,
while the increasing orderings of all triangles are positive as before.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace TuraevViro.SphereTriangulation

open Manifold TriangulationB BordismB

/-- The least of the first three coordinates. -/
def lowest (y : Fin 4 → ℝ) : ℝ :=
  min (y 0) (min (y 1) (y 2))

/-- The first three coordinates raised by the least one, and normalised. -/
def bend (y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i =>
  (y i + if i = 3 then 0 else lowest y) / (1 + 3 * lowest y)

/-- The inverse of `bend`. -/
def unbend (y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i =>
  y i * (1 + 3 * (lowest y / (2 - 3 * lowest y))) -
    if i = 3 then 0 else lowest y / (2 - 3 * lowest y)

/-- The realisation of the boundary of the tetrahedron. -/
abbrev Realisation : Type :=
  (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization

theorem nonneg (y : Realisation) (i : Fin 4) : 0 ≤ y.1 i :=
  (mem_realization_simplexBoundary_iff.1 y.2).1.1 i

theorem sum_eq_one (y : Realisation) : y.1 0 + y.1 1 + y.1 2 + y.1 3 = 1 := by
  have h := (mem_realization_simplexBoundary_iff.1 y.2).1.2
  simpa [Fin.sum_univ_four] using h

theorem lowest_bounds (y : Realisation) : 0 ≤ lowest y.1 ∧ 3 * lowest y.1 ≤ 1 := by
  have h0 := nonneg y 0
  have h1 := nonneg y 1
  have h2 := nonneg y 2
  have h3 := nonneg y 3
  have hs := sum_eq_one y
  refine ⟨le_min h0 (le_min h1 h2), ?_⟩
  have a : lowest y.1 ≤ y.1 0 := min_le_left _ _
  have b : lowest y.1 ≤ y.1 1 := (min_le_right _ _).trans (min_le_left _ _)
  have c : lowest y.1 ≤ y.1 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- A point with a vanishing one of the first three coordinates has least coordinate zero. -/
theorem lowest_eq_zero (y : Realisation) (h : y.1 3 ≠ 0) : lowest y.1 = 0 := by
  obtain ⟨-, i, hi⟩ := mem_realization_simplexBoundary_iff.1 y.2
  refine le_antisymm ?_ (lowest_bounds y).1
  fin_cases i
  · exact hi ▸ min_le_left _ _
  · exact hi ▸ (min_le_right _ _).trans (min_le_left _ _)
  · exact hi ▸ (min_le_right _ _).trans (min_le_right _ _)
  · exact absurd hi h

theorem lowest_bend (y : Realisation) :
    lowest (bend y.1) = 2 * lowest y.1 / (1 + 3 * lowest y.1) := by
  have hm := lowest_bounds y
  have h : (0 : ℝ) < 1 + 3 * lowest y.1 := by linarith
  have hb : lowest (bend y.1) =
      min ((y.1 0 + lowest y.1) / (1 + 3 * lowest y.1))
        (min ((y.1 1 + lowest y.1) / (1 + 3 * lowest y.1))
          ((y.1 2 + lowest y.1) / (1 + 3 * lowest y.1))) := by
    simp [lowest, bend, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide]
  rw [hb, min_div_div_right h.le, min_div_div_right h.le, min_add_add_right,
    min_add_add_right, two_mul]
  rfl

theorem bend_mem (y : Realisation) :
    bend y.1 ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization := by
  have hm := lowest_bounds y
  have h : (0 : ℝ) < 1 + 3 * lowest y.1 := by linarith
  refine mem_realization_simplexBoundary_iff.2 ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · refine div_nonneg ?_ h.le
    have := nonneg y i
    split_ifs <;> linarith
  · have hs := sum_eq_one y
    show ∑ i : Fin 4, bend y.1 i = 1
    simp only [bend, Fin.sum_univ_four, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, if_false, if_true]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq h.ne']
    linarith
  · by_cases h3 : y.1 3 = 0
    · exact ⟨3, by simp [bend, h3]⟩
    · obtain ⟨-, i, hi⟩ := mem_realization_simplexBoundary_iff.1 y.2
      exact ⟨i, by simp [bend, hi, lowest_eq_zero y h3]⟩

theorem unbend_bend (y : Realisation) : unbend (bend y.1) = y.1 := by
  have hm := lowest_bounds y
  have h : (1 : ℝ) + 3 * lowest y.1 ≠ 0 := by linarith
  have key : lowest (bend y.1) / (2 - 3 * lowest (bend y.1)) = lowest y.1 := by
    have h2 : 2 - 3 * (2 * lowest y.1 / (1 + 3 * lowest y.1)) = 2 / (1 + 3 * lowest y.1) := by
      field_simp
      ring
    rw [lowest_bend, h2, div_div_div_cancel_right₀ h]
    ring
  funext i
  rw [unbend, key, bend]
  by_cases hi : i = 3
  · rw [if_pos hi, div_mul_cancel₀ _ h]
    ring
  · rw [if_neg hi, div_mul_cancel₀ _ h]
    ring

theorem unbend_lowest {m : ℝ} (h : 2 - 3 * m ≠ 0) :
    m * (1 + 3 * (m / (2 - 3 * m))) - m / (2 - 3 * m) = m / (2 - 3 * m) := by
  linear_combination -(div_mul_cancel₀ m h)

theorem lowest_unbend (y : Realisation) :
    lowest (unbend y.1) = lowest y.1 / (2 - 3 * lowest y.1) := by
  have hm := lowest_bounds y
  have h : (0 : ℝ) < 2 - 3 * lowest y.1 := by linarith
  have hc : (0 : ℝ) ≤ 1 + 3 * (lowest y.1 / (2 - 3 * lowest y.1)) := by
    have : 0 ≤ lowest y.1 / (2 - 3 * lowest y.1) := div_nonneg hm.1 h.le
    linarith
  have hb : lowest (unbend y.1) = lowest y.1 * (1 + 3 * (lowest y.1 / (2 - 3 * lowest y.1))) -
      lowest y.1 / (2 - 3 * lowest y.1) := by
    show min (unbend y.1 0) (min (unbend y.1 1) (unbend y.1 2)) = _
    simp only [unbend, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, if_false]
    rw [min_sub_sub_right, min_sub_sub_right, ← min_mul_of_nonneg _ _ hc,
      ← min_mul_of_nonneg _ _ hc]
    rfl
  rw [hb, unbend_lowest h.ne']

theorem unbend_mem (y : Realisation) :
    unbend y.1 ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization := by
  have hm := lowest_bounds y
  have h : (0 : ℝ) < 2 - 3 * lowest y.1 := by linarith
  have hd : 0 ≤ lowest y.1 / (2 - 3 * lowest y.1) := div_nonneg hm.1 h.le
  refine mem_realization_simplexBoundary_iff.2 ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have h' := nonneg y i
    rw [unbend]
    split_ifs with hi
    · rw [sub_zero]
      exact mul_nonneg h' (by linarith)
    · have hle : lowest y.1 ≤ y.1 i := by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
        · exact absurd rfl hi
      have h2 : lowest y.1 * (1 + 3 * (lowest y.1 / (2 - 3 * lowest y.1))) -
          lowest y.1 / (2 - 3 * lowest y.1) = lowest y.1 / (2 - 3 * lowest y.1) :=
        unbend_lowest h.ne'
      nlinarith
  · have hs := sum_eq_one y
    show ∑ i : Fin 4, unbend y.1 i = 1
    simp only [unbend, Fin.sum_univ_four, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide, if_false, if_true]
    linear_combination (1 + 3 * (lowest y.1 / (2 - 3 * lowest y.1))) * hs
  · by_cases h3 : y.1 3 = 0
    · exact ⟨3, by simp [unbend, h3]⟩
    · obtain ⟨-, i, hi⟩ := mem_realization_simplexBoundary_iff.1 y.2
      exact ⟨i, by simp [unbend, hi, lowest_eq_zero y h3]⟩

theorem continuous_bend : Continuous fun y : Realisation => (⟨bend y.1, bend_mem y⟩ : Realisation) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hc : ∀ i, Continuous fun y : Realisation => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hl : Continuous fun y : Realisation => lowest y.1 := by
    exact (hc 0).min ((hc 1).min (hc 2))
  refine Continuous.div ?_ (continuous_const.add (continuous_const.mul hl)) fun y => ?_
  · by_cases hi : i = 3
    · simp only [hi, if_true]
      exact (hc 3).add continuous_const
    · simp only [hi, if_false]
      exact (hc i).add hl
  · have := lowest_bounds y
    linarith

/-- The bent self-homeomorphism of the boundary of the tetrahedron. -/
def kink : Realisation ≃ₜ Realisation :=
  haveI : CompactSpace Realisation :=
    (simplexBoundaryHomeomorphSphere 2).symm.compactSpace
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := fun y => ⟨bend y.1, bend_mem y⟩
        invFun := fun y => ⟨unbend y.1, unbend_mem y⟩
        left_inv := fun y => Subtype.ext (unbend_bend y)
        right_inv := fun y => Subtype.ext (by
          have hm := lowest_bounds y
          have h : (2 : ℝ) - 3 * lowest y.1 ≠ 0 := by linarith
          have hl := lowest_unbend y
          funext i
          show bend (unbend y.1) i = y.1 i
          rw [bend, hl, unbend]
          have h' : (1 : ℝ) + 3 * (lowest y.1 / (2 - 3 * lowest y.1)) ≠ 0 := by
            have : 0 ≤ lowest y.1 / (2 - 3 * lowest y.1) := div_nonneg hm.1 (by linarith)
            linarith
          by_cases hi : i = 3
          · rw [if_pos hi, sub_zero, add_zero, mul_div_cancel_right₀ _ h']
          · rw [if_neg hi, sub_add_cancel, mul_div_cancel_right₀ _ h']) })
    continuous_bend

theorem kink_of_lowest (y : Realisation) (h : lowest y.1 = 0) : kink y = y :=
  Subtype.ext (funext fun i => by
    show bend y.1 i = y.1 i
    simp [bend, h])

/-- The bent triangulation of the sphere bordism. -/
def kinked : TriangulationB (BordismB.sphere 1).carrier :=
  TriangulationB.ofHomeomorph (AbstractSimplicialComplex.simplexBoundaryB 2)
    (kink.trans ((simplexBoundaryHomeomorphSphere 2).trans
      (ModelChange.homeomorph (EuclideanHalfSpace.expChart 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (chartAt_mem_source_expChart 2 _))))

/-- Away from the triangle `0, 1, 2` the bent triangulation is the straight one. -/
theorem isPositiveOrdering_kinked_iff {v : Fin 3 → Fin 4} {j : Fin 4} (hj : j ≠ 3)
    (hv : ∀ a, v a ≠ j) :
    kinked.IsPositiveOrdering (BordismB.sphere 1).orientation v ↔ v ∈ positiveFacets 2 := by
  rw [← setOf_isPositiveOrdering_sphere]
  have key : ∀ (t : openSimplex 2) (hm : (stdSimplex.map v (barycentric t) : Fin 4 → ℝ) ∈
      (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization),
      kinked.toHomeomorph ⟨_, hm⟩ = (BordismB.sphere.triangulation 1).toHomeomorph ⟨_, hm⟩ := by
    intro t hm
    have h0 : (stdSimplex.map v (barycentric t) : Fin 4 → ℝ) j = 0 := by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.1 ha).2 (hv a)
    have hl : lowest (stdSimplex.map v (barycentric t) : Fin 4 → ℝ) = 0 := by
      refine le_antisymm ?_ (lowest_bounds ⟨_, hm⟩).1
      fin_cases j
      · exact h0 ▸ min_le_left _ _
      · exact h0 ▸ (min_le_right _ _).trans (min_le_left _ _)
      · exact h0 ▸ (min_le_right _ _).trans (min_le_right _ _)
      · exact absurd rfl hj
    show (ModelChange.homeomorph (EuclideanHalfSpace.expChart 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) (chartAt_mem_source_expChart 2 _))
        (simplexBoundaryHomeomorphSphere 2 (kink ⟨_, hm⟩)) = _
    rw [kink_of_lowest _ hl]
    rfl
  constructor <;> rintro ⟨hinj, hmem, F, hF, hpres⟩
  · exact ⟨hinj, hmem, F, fun t => (hF t).trans (key t _), hpres⟩
  · exact ⟨hinj, hmem, F, fun t => (hF t).trans (key t _).symm, hpres⟩

/-- A point near `(1/5, 1/5, 3/5)` in the triangle `0, 1, 2`. -/
def line (σ : ℝ) : Fin 4 → ℝ := ![1 / 5 + σ, 1 / 5 - σ, 3 / 5, 0]

/-- Inside the triangle `0, 1, 2` the bent triangulation has no positive ordering. -/
theorem not_isPositiveOrdering_kinked {v : Fin 3 → Fin 4} (hv : ∀ a, v a ≠ 3) :
    ¬ kinked.IsPositiveOrdering (BordismB.sphere 1).orientation v := by
  rintro ⟨hinj, hmem, F, hF, hpres⟩
  have himg : Finset.univ.image v = {0, 1, 2} :=
    Finset.eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
      have hna := hv a
      revert hna
      generalize v a = i
      revert i
      decide)
      (le_of_le_of_eq (by decide) (Finset.card_image_of_injective _ hinj).symm)
  let τ : ℝ → EuclideanSpace ℝ (Fin 2) := fun σ => WithLp.toLp 2 fun i => line σ (v i.succ)
  have hsum : ∀ σ, line σ (v 0) + ∑ i : Fin 2, line σ (v i.succ) = 1 := fun σ => by
    rw [← Fin.sum_univ_succ (fun a => line σ (v a)),
      ← Finset.sum_image (f := line σ) fun a _ b _ h => hinj h, himg]
    simp [line]
    ring
  have hmemτ : ∀ σ : ℝ, |σ| < 1 / 5 → τ σ ∈ openSimplex 2 := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := abs_lt.1 hσ
    have hpos : ∀ a, 0 < line σ (v a) := fun a => by
      have hna := hv a
      revert hna
      generalize v a = i
      intro hna
      fin_cases i
      · show 0 < 1 / 5 + σ
        linarith
      · show 0 < 1 / 5 - σ
        linarith
      · show (0 : ℝ) < 3 / 5
        norm_num
      · exact absurd rfl hna
    refine ⟨fun i => hpos i.succ, ?_⟩
    show ∑ i : Fin 2, line σ (v i.succ) < 1
    have := hsum σ
    have := hpos 0
    linarith
  have hbary : ∀ (σ : ℝ) (h : τ σ ∈ openSimplex 2),
      (stdSimplex.map v (barycentric ⟨τ σ, h⟩) : Fin 4 → ℝ) = line σ := by
    intro σ h
    have hb : ∀ a, barycentric ⟨τ σ, h⟩ a = line σ (v a) := fun a => by
      refine Fin.cases ?_ (fun i => ?_) a
      · show 1 - ∑ i : Fin 2, line σ (v i.succ) = _
        linarith [hsum σ]
      · rfl
    funext i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hi : ∃ a, v a = i
    · obtain ⟨a, rfl⟩ := hi
      refine (Finset.sum_eq_single a ?_ ?_).trans (hb a)
      · intro b hb' hne
        exact absurd (hinj (Finset.mem_filter.1 hb').2) hne
      · intro h'
        simp at h'
    · rw [Finset.sum_eq_zero fun b hb' => absurd ⟨b, (Finset.mem_filter.1 hb').2⟩ hi]
      have hi' : i ∉ ({0, 1, 2} : Finset (Fin 4)) := himg ▸ fun h' =>
        hi (by simpa using h')
      revert hi'
      fin_cases i <;> simp [line]
  let t₀ : openSimplex 2 := ⟨τ 0, hmemτ 0 (by simp)⟩
  have hFd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) F t₀ := by
    by_contra hnd
    obtain ⟨A, hA, -⟩ := hpres t₀
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    refine hw (A.injective ((hA w).trans (Eq.trans ?_ (map_zero A).symm)))
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd]
    rfl
  let e : OpenPartialHomeomorph (openSimplex 2) (EuclideanSpace ℝ (Fin 2)) :=
    chartAt (EuclideanSpace ℝ (Fin 2)) t₀
  have he : ∀ p ∈ openSimplex 2, p ∈ e.target ∧ ((e.symm p : openSimplex 2) : EuclideanSpace ℝ
      (Fin 2)) = p := by
    intro p hp
    have ht : p ∈ e.target := by
      have := e.map_source (show (⟨p, hp⟩ : openSimplex 2) ∈ e.source by
        simp [e, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq])
      simpa [e, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using this
    exact ⟨ht, by
      have := e.right_inv ht
      simpa [e, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using this⟩
  let R : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ =>
    (((ModelChange.equiv (EuclideanHalfSpace.expChart 2)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
      (chartAt_mem_source_expChart 2 _)).symm (F (e.symm (τ σ))) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) : EuclideanSpace ℝ (Fin 3))
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hRd : DifferentiableAt ℝ R 0 := by
    have hτ : DifferentiableAt ℝ τ 0 := by
      refine differentiableAt_euclidean.2 fun i => ?_
      show DifferentiableAt ℝ (fun σ => line σ (v i.succ)) 0
      have hna := hv i.succ
      generalize v i.succ = j at hna ⊢
      fin_cases j <;> simp [line] <;> fun_prop
    have hsymm : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (τ 0) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ t₀) (he _ t₀.2).1
    have hFd' : MDifferentiableAt (𝓡 2) (𝓡∂ 2) F (e.symm (τ 0)) := by
      rwa [show e.symm (τ 0) = t₀ from Subtype.ext (he _ t₀.2).2]
    have hΦ := (ModelChange.diffeomorph (𝓡 2) (𝓡∂ 2) (contMDiffOn_expChart 2 1)
      (contMDiffOn_expChart_symm 2 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
      (chartAt_mem_source_expChart 2 _)).symm.mdifferentiable one_ne_zero (F (e.symm (τ 0)))
    have h1 := ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero _).comp _
      (hΦ.comp (τ 0) (hFd'.comp (τ 0) hsymm))
    exact h1.differentiableAt.comp 0 hτ
  have hR : ∀ σ : ℝ, |σ| < 1 / 5 →
      R σ = ‖∑ i, bend (line σ) i • simplexVertex 2 i‖⁻¹ •
        ∑ i, bend (line σ) i • simplexVertex 2 i := by
    intro σ hσ
    have hp := hmemτ σ hσ
    have hsymm : e.symm (τ σ) = ⟨τ σ, hp⟩ := Subtype.ext (he _ hp).2
    have hF' := hF ⟨τ σ, hp⟩
    simp only [R, hsymm]
    change F ⟨τ σ, hp⟩ = kinked.toHomeomorph _ at hF'
    rw [hF']
    refine (coe_simplexBoundaryHomeomorphSphere 2 _).trans ?_
    show ‖∑ i, bend _ i • simplexVertex 2 i‖⁻¹ • ∑ i, bend _ i • simplexVertex 2 i = _
    exact congrArg (fun L : Fin 4 → ℝ => ‖∑ i, bend L i • simplexVertex 2 i‖⁻¹ •
      ∑ i, bend L i • simplexVertex 2 i) (hbary σ hp)
  have hlow : ∀ σ : ℝ, |σ| < 1 / 5 → lowest (line σ) = 1 / 5 - |σ| := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := abs_lt.1 hσ
    show min (1 / 5 + σ) (min (1 / 5 - σ) (3 / 5)) = _
    rcases le_total 0 σ with h | h
    · rw [abs_of_nonneg h, min_eq_left (a := 1 / 5 - σ) (by linarith),
        min_eq_right (by linarith)]
    · rw [abs_of_nonpos h, min_eq_left (by
        rw [le_min_iff]
        constructor <;> linarith), sub_neg_eq_add]
  have hq : ∀ σ : ℝ, |σ| < 1 / 5 → ∃ c : ℝ, c ≠ 0 ∧ R σ 1 = c * (2 / 5 - σ) ∧
      R σ 2 = c * -(2 / 5 + σ - |σ|) := by
    intro σ hσ
    have hp := hmemτ σ hσ
    have hmem' : line σ ∈ (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization := by
      rw [← hbary σ hp]
      exact AbstractSimplicialComplex.map_mem_realization _ v
        (image_mem_simplexBoundary hinj) (fun a => Finset.mem_image_of_mem v (Finset.mem_univ a)) _
    set L := ∑ i, bend (line σ) i • simplexVertex 2 i
    have hL : L ≠ 0 := sum_smul_simplexVertex_ne_zero (bend_mem ⟨_, hmem'⟩)
    have hden : (1 : ℝ) + 3 * (1 / 5 - |σ|) ≠ 0 := by linarith
    refine ⟨‖L‖⁻¹ / (1 + 3 * (1 / 5 - |σ|)), div_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hL))
      hden, ?_, ?_⟩
    · rw [hR σ hσ, PiLp.smul_apply, sum_smul_simplexVertex_apply, bend, bend, hlow σ hσ]
      show ‖L‖⁻¹ • ((3 / 5 + if (2 : Fin 4) = 3 then 0 else 1 / 5 - |σ|) / _ -
        (1 / 5 + σ + if (0 : Fin 4) = 3 then 0 else 1 / 5 - |σ|) / _) = _
      rw [if_neg (by decide), if_neg (by decide), smul_eq_mul]
      field_simp
      ring
    · rw [hR σ hσ, PiLp.smul_apply, sum_smul_simplexVertex_apply, bend, bend, hlow σ hσ]
      show ‖L‖⁻¹ • ((0 + if (3 : Fin 4) = 3 then 0 else 1 / 5 - |σ|) / _ -
        (1 / 5 + σ + if (0 : Fin 4) = 3 then 0 else 1 / 5 - |σ|) / _) = _
      rw [if_pos rfl, if_neg (by decide), smul_eq_mul]
      field_simp
      ring
  have hR1 : DifferentiableAt ℝ (fun σ => R σ 1) 0 := differentiableAt_euclidean.1 hRd 1
  have hR2 : DifferentiableAt ℝ (fun σ => R σ 2) 0 := differentiableAt_euclidean.1 hRd 2
  obtain ⟨c, hc, h1, h2⟩ := hq 0 (by simp)
  have hR10 : R 0 1 ≠ 0 := by rw [h1]; exact mul_ne_zero hc (by norm_num)
  have hd : DifferentiableAt ℝ
      (fun σ : ℝ => 2 / 5 + σ + R σ 2 / R σ 1 * (2 / 5 - σ)) 0 :=
    ((differentiableAt_const _).add differentiableAt_id).add
      ((hR2.div hR1 hR10).mul ((differentiableAt_const _).sub differentiableAt_id))
  refine not_differentiableAt_abs_zero (hd.congr_of_eventuallyEq ?_)
  filter_upwards [(Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 5 by norm_num))] with σ hσ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hσ
  obtain ⟨c, hc, h1, h2⟩ := hq σ hσ
  have : 2 / 5 - σ ≠ 0 := by
    have := (abs_lt.1 hσ).2
    linarith
  rw [h1, h2, mul_div_mul_left _ _ hc, div_mul_cancel₀ _ this]
  ring

/-- The positive increasing triangles of the bent and of the straight triangulation agree. -/
theorem increasing_mem_kinked_iff (x y z : Fin 4) (hxy : x < y) (hyz : y < z) :
    kinked.IsPositiveOrdering (BordismB.sphere 1).orientation ![x, y, z] ↔
      ![x, y, z] ∈ positiveFacets 2 := by
  by_cases h : ∀ a, ![x, y, z] a ≠ (3 : Fin 4)
  · refine iff_of_false (not_isPositiveOrdering_kinked h) fun hm => ?_
    have hd : ∀ x y z : Fin 4, x < y → y < z → (∀ a, ![x, y, z] a ≠ (3 : Fin 4)) →
        third x y ≠ z := by
      decide +kernel
    exact hd x y z hxy hyz h ((mem_positiveFacets_two_iff x y z hxy hyz).1 hm)
  · have hd : ∀ x y z : Fin 4, x < y → y < z → ¬ (∀ a, ![x, y, z] a ≠ (3 : Fin 4)) →
        ∃ j : Fin 4, j ≠ 3 ∧ ∀ a, ![x, y, z] a ≠ j := by
      decide +kernel
    obtain ⟨j, hj, hv⟩ := hd x y z hxy hyz h
    exact isPositiveOrdering_kinked_iff hj hv

/-- The cell decomposition of the sphere with the positive orderings of the bent triangulation. -/
def kinkedClosure :
    DiscClosure sphereComplex {s | kinked.IsPositiveOrdering (BordismB.sphere 1).orientation s}
      (Fin.elim0 : Fin 0 → Fin 4) :=
  { sphereClosure with
    face_side := fun t => by
      convert sphereClosure.face_side t using 4
      exact (increasing_mem_kinked_iff _ _ _ t.2.1 t.2.2.1)
    next_side := fun t i => by
      have h := increasing_mem_kinked_iff _ _ _ t.2.1 t.2.2.1
      refine Eq.trans ?_ ((sphereClosure.next_side t i).trans ?_)
      · exact congrArg (fun b => (sphereClosure.rot⁻¹ *
          PreAbstractSimplicialComplex.Dart.flip sphereComplex) (t.side b i)) (decide_eq_decide.2 h)
      · exact congrArg (fun b => t.side b (i + 1)) (decide_eq_decide.2 h.symm) }

end TuraevViro.SphereTriangulation
