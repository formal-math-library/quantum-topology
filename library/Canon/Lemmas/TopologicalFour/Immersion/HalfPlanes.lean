/-
Affine half-planes in the half-space of dimension four.
-/
import Canon.Lemmas.TopologicalFour.Immersion.HalfSpaceModels
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Half-planes in the half-space of dimension four

* `TopologicalFour.HalfSpaceModels.plane`: affine half-planes with their edge in the boundary.
* `TopologicalFour.HalfSpaceModels.tangentPlane`: a half-plane tangent to the boundary.
* Half-planes that are generic immersions but for one condition: `liftedPlane`, `tangentPlane`,
  `singularPlane`, `tangentPair`, `boundaryPair`, `triplePlanes`.
* `TopologicalFour.HalfSpaceModels.expPlane`: a plane whose immersion is not proper.
* Maps of disjoint unions: boundary points and differentials.
* `TopologicalFour.HalfSpaceModels.crossingPlanes`: two half-planes meeting in one interior point.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace TopologicalFour.HalfSpaceModels

/-- The differential of a map of the half-plane given by a map of the plane. -/
theorem hasMFDerivAt_of_hasFDerivAt {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 4}
    {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)} {p : EuclideanHalfSpace 2}
    (hf : ∀ q, (f q).1 = G q.1) (hG : HasFDerivAt G L p.1) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) f p L := by
  refine hasMFDerivAt_of_val ?_
  rw [show (fun x => (f x).1) = G ∘ (𝓡∂ 2) from funext hf]
  exact hG.hasMFDerivAt.comp p ((𝓡∂ 2).hasMFDerivAt (x := p))

/-- An affine map of the plane into four-space whose coordinate `0` is the coordinate `0` of the
point, as a map of the half-plane into the half-space. -/
def halfPlaneMap (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : EuclideanSpace ℝ (Fin 4)) (hc : 0 ≤ c 0) (hL : ∀ p, L p 0 = p 0)
    (p : EuclideanHalfSpace 2) : EuclideanHalfSpace 4 :=
  ⟨c + L p.1, by simpa [hL] using add_nonneg hc p.2⟩

theorem hasMFDerivAt_halfPlaneMap (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : EuclideanSpace ℝ (Fin 4)) (hc : 0 ≤ c 0) (hL : ∀ p, L p 0 = p 0)
    (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) (halfPlaneMap L c hc hL) p L :=
  hasMFDerivAt_of_val (((L.hasFDerivAt).const_add c).hasMFDerivAt.comp p
    ((𝓡∂ 2).hasMFDerivAt (x := p)))

theorem contMDiff_halfPlaneMap (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : EuclideanSpace ℝ (Fin 4)) (hc : 0 ≤ c 0) (hL : ∀ p, L p 0 = p 0) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (halfPlaneMap L c hc hL) :=
  contMDiff_of_val ((contDiff_const.add L.contDiff).comp_contMDiff (𝓡∂ 2).contMDiff)

theorem isClosedEmbedding_halfPlaneMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : EuclideanSpace ℝ (Fin 4)) (hc : 0 ≤ c 0) (hL : ∀ p, L p 0 = p 0) (hi : Injective L) :
    Topology.IsClosedEmbedding (halfPlaneMap L c hc hL) := by
  have h1 : Topology.IsClosedEmbedding
      fun p : EuclideanHalfSpace 2 => c + L.toLinearMap p.1 :=
    (Homeomorph.addLeft c).isClosedEmbedding.comp
      ((L.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hi)).comp
        (𝓡∂ 2).isClosedEmbedding)
  exact (Topology.IsClosedEmbedding.of_comp_iff (𝓡∂ 4).isClosedEmbedding).1 h1

/-- Coordinates `(u, v) ↦ (u, a u + b v, c u + d v, e u + g v)`. -/
def planeCLM (a b c d e g : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, a * p 0 + b * p 1, c * p 0 + d * p 1, e * p 0 + g * p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp <;> ring }

theorem planeCLM_apply (a b c d e g : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeCLM a b c d e g p =
      !₂[p 0, a * p 0 + b * p 1, c * p 0 + d * p 1, e * p 0 + g * p 1] := rfl

theorem planeCLM_apply_zero (a b c d e g : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planeCLM a b c d e g p 0 = p 0 := by simp [planeCLM_apply]

theorem injective_planeCLM {a b c d e g : ℝ} (h : b ≠ 0 ∨ d ≠ 0 ∨ g ≠ 0) :
    Injective (planeCLM a b c d e g) := by
  intro p q hpq
  have h0 := congrArg (fun v => v 0) hpq
  have h1 := congrArg (fun v => v 1) hpq
  have h2 := congrArg (fun v => v 2) hpq
  have h3 := congrArg (fun v => v 3) hpq
  simp [planeCLM_apply] at h0 h1 h2 h3
  have h4 : p 1 = q 1 := by
    rcases h with hb | hd | hg
    · exact mul_left_cancel₀ hb (by linear_combination h1 - a * h0)
    · exact mul_left_cancel₀ hd (by linear_combination h2 - c * h0)
    · exact mul_left_cancel₀ hg (by linear_combination h3 - e * h0)
  ext i
  fin_cases i
  · exact h0
  · exact h4

/-- The half-plane `(u, v) ↦ (u, a u + b v, k + c u + d v, l + e u + g v)`. -/
def plane (a b c d e g k l : ℝ) : EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  halfPlaneMap (planeCLM a b c d e g) !₂[0, 0, k, l] (by simp) (planeCLM_apply_zero a b c d e g)

theorem plane_val (a b c d e g k l : ℝ) (p : EuclideanHalfSpace 2) :
    (plane a b c d e g k l p).1 =
      !₂[p.1 0, a * p.1 0 + b * p.1 1, k + (c * p.1 0 + d * p.1 1),
        l + (e * p.1 0 + g * p.1 1)] := by
  ext i
  fin_cases i <;> simp [plane, halfPlaneMap, planeCLM_apply]

theorem hasMFDerivAt_plane (a b c d e g k l : ℝ) (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) (plane a b c d e g k l) p (planeCLM a b c d e g) :=
  hasMFDerivAt_halfPlaneMap _ _ _ _ p

theorem isBoundaryPoint_plane_iff (a b c d e g k l : ℝ) (p : EuclideanHalfSpace 2) :
    (𝓡∂ 4).IsBoundaryPoint (plane a b c d e g k l p) ↔ (𝓡∂ 2).IsBoundaryPoint p := by
  rw [isBoundaryPoint_iff, isBoundaryPoint_iff, plane_val]
  simp

/-- The half-plane `(u, v) ↦ (u², v, u, 0)`, tangent to the boundary along its edge. -/
def tangentPlane (p : EuclideanHalfSpace 2) : EuclideanHalfSpace 4 :=
  ⟨!₂[p.1 0 ^ 2, p.1 1, p.1 0, 0], by simp; positivity⟩

/-- The differential of `tangentPlane` at a point. -/
def tangentPlaneDeriv (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[2 * p 0 * u 0, u 1, u 0, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }

theorem hasMFDerivAt_tangentPlane (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) tangentPlane p (tangentPlaneDeriv p.1) := by
  refine hasMFDerivAt_of_hasFDerivAt (G := fun u : EuclideanSpace ℝ (Fin 2) =>
    !₂[u 0 ^ 2, u 1, u 0, 0]) (fun _ => rfl) ?_
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h : ∀ j : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => u j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  fin_cases i
  · exact ((h 0).pow 2).congr_fderiv (by ext u; simp [tangentPlaneDeriv])
  · exact (h 1).congr_fderiv (by ext u; simp [tangentPlaneDeriv])
  · exact (h 0).congr_fderiv (by ext u; simp [tangentPlaneDeriv])
  · exact (hasFDerivAt_const _ _).congr_fderiv (by ext u; simp [tangentPlaneDeriv])

section Sum

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A B : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]

theorem isBoundaryPoint_inl_iff (a : A) :
    I.IsBoundaryPoint (Sum.inl a : A ⊕ B) ↔ I.IsBoundaryPoint a := by
  simp [ModelWithCorners.isBoundaryPoint_iff, extChartAt, ChartedSpace.sum_chartAt_inl,
    Sum.inl_injective.extend_apply]

theorem isBoundaryPoint_inr_iff (b : B) :
    I.IsBoundaryPoint (Sum.inr b : A ⊕ B) ↔ I.IsBoundaryPoint b := by
  simp [ModelWithCorners.isBoundaryPoint_iff, extChartAt, ChartedSpace.sum_chartAt_inr,
    Sum.inr_injective.extend_apply]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem hasMFDerivAt_sumElim_inl {f : A → N} {g : B → N} {a : A}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E'} (hf : HasMFDerivAt I J f a L) :
    HasMFDerivAt I J (Sum.elim f g) (Sum.inl a) L := by
  have h : Filter.map Sum.inl (nhds a) = nhds (Sum.inl a : A ⊕ B) :=
    Topology.IsOpenEmbedding.inl.map_nhds_eq a
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, ← h, Filter.tendsto_map'_iff]
    exact hf.1
  · have hc : extChartAt I (Sum.inl a : A ⊕ B) (Sum.inl a) = extChartAt I a a := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inl, Sum.inl_injective.extend_apply]
    have hw : writtenInExtChartAt I J (Sum.inl a : A ⊕ B) (Sum.elim f g) =
        writtenInExtChartAt I J a f := by
      funext x
      simp [writtenInExtChartAt, extChartAt, ChartedSpace.sum_chartAt_inl]
    rw [hw, hc]
    exact hf.2

theorem hasMFDerivAt_sumElim_inr {f : A → N} {g : B → N} {b : B}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E'} (hg : HasMFDerivAt I J g b L) :
    HasMFDerivAt I J (Sum.elim f g) (Sum.inr b) L := by
  have h : Filter.map Sum.inr (nhds b) = nhds (Sum.inr b : A ⊕ B) :=
    Topology.IsOpenEmbedding.inr.map_nhds_eq b
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, ← h, Filter.tendsto_map'_iff]
    exact hg.1
  · have hc : extChartAt I (Sum.inr b : A ⊕ B) (Sum.inr b) = extChartAt I b b := by
      simp [extChartAt, ChartedSpace.sum_chartAt_inr, Sum.inr_injective.extend_apply]
    have hw : writtenInExtChartAt I J (Sum.inr b : A ⊕ B) (Sum.elim f g) =
        writtenInExtChartAt I J b g := by
      funext x
      simp [writtenInExtChartAt, extChartAt, ChartedSpace.sum_chartAt_inr]
    rw [hw, hc]
    exact hg.2

end Sum

theorem ext_halfPlane {p q : EuclideanHalfSpace 2} (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) :
    p = q := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Two half-planes `(u, v, 0, 0)` and `(u, 0, u - 1, v)`, meeting only at `(1, 0, 0, 0)`. -/
def crossingPlanes : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  Sum.elim (plane 0 1 0 0 0 0 0 0) (plane 0 0 1 0 0 1 (-1) 0)

theorem hasMFDerivAt_crossingPlanes_inl (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) crossingPlanes (Sum.inl p) (planeCLM 0 1 0 0 0 0) :=
  hasMFDerivAt_sumElim_inl (hasMFDerivAt_plane _ _ _ _ _ _ _ _ p)

theorem hasMFDerivAt_crossingPlanes_inr (p : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 4) crossingPlanes (Sum.inr p) (planeCLM 0 0 1 0 0 1) :=
  hasMFDerivAt_sumElim_inr (hasMFDerivAt_plane _ _ _ _ _ _ _ _ p)

theorem crossingPlanes_eq_iff (p q : EuclideanHalfSpace 2) :
    plane 0 1 0 0 0 0 0 0 p = plane 0 0 1 0 0 1 (-1) 0 q ↔
      (p.1 0 = 1 ∧ p.1 1 = 0) ∧ (q.1 0 = 1 ∧ q.1 1 = 0) := by
  rw [Subtype.ext_iff, plane_val, plane_val]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simp at h0 h1 h2 h3
    exact ⟨⟨by linarith, h1⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]


/-- The half-plane lifted off the boundary, `(u, v) ↦ (1 + u, v, 0, 0)`. -/
def liftedPlane : EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  halfPlaneMap (planeCLM 0 1 0 0 0 0) !₂[1, 0, 0, 0] (by simp) (planeCLM_apply_zero 0 1 0 0 0 0)

/-- The smooth injection `(u, v) ↦ (u, v³, 0, 0)`, singular where `v = 0`. -/
def singularPlane (p : EuclideanHalfSpace 2) : EuclideanHalfSpace 4 :=
  ⟨!₂[p.1 0, p.1 1 ^ 3, 0, 0], by simpa using p.2⟩

/-- Two half-planes `(u, v, 0, 0)` and `(u, v, u - 1, 0)`, meeting along the line `u = 1`. -/
def tangentPair : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  Sum.elim (plane 0 1 0 0 0 0 0 0) (plane 0 1 1 0 0 0 (-1) 0)

/-- Two half-planes `(u, v, 0, 0)` and `(u, 0, u, v)`, meeting only at the origin of the edge. -/
def boundaryPair : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  Sum.elim (plane 0 1 0 0 0 0 0 0) (plane 0 0 1 0 0 1 0 0)

/-- Three half-planes through `(1, 0, 0, 0)`, any two of them transverse. -/
def triplePlanes :
    (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) ⊕ EuclideanHalfSpace 2 → EuclideanHalfSpace 4 :=
  Sum.elim crossingPlanes fun p =>
    ⟨!₂[p.1 0, p.1 0 - 1, p.1 1, 2 * p.1 0 - 2], by simpa using p.2⟩

/-- A map of a disjoint union that is proper on each of the two pieces is proper. -/
theorem isProperMap_sumElim {A B N : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace N] {f : A → N} {g : B → N} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap (Sum.elim f g) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers] at hf hg ⊢
  refine ⟨hf.1.sumElim hg.1, isClosedMap_sum.2 ⟨hf.2.1, hg.2.1⟩, fun y => ?_⟩
  have h : Sum.elim f g ⁻¹' {y} = Sum.inl '' (f ⁻¹' {y}) ∪ Sum.inr '' (g ⁻¹' {y}) := by
    ext (p | p) <;> simp
  rw [h]
  exact ((hf.2.2 y).image continuous_inl).union ((hg.2.2 y).image continuous_inr)

/-- The plane `(u, v) ↦ (eᵘ, v, 0, 0)` in the interior, whose closure reaches the boundary. -/
def expPlane (p : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 4 :=
  ⟨!₂[Real.exp (p 0), p 1, 0, 0], by simp [Real.exp_nonneg]⟩

/-- The plane reaching towards the boundary is not a proper map: its image is not closed. -/
theorem not_isProperMap_expPlane : ¬ IsProperMap expPlane := by
  intro h
  have hc := h.isClosedMap.isClosed_range
  have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 4) ∈ Set.range expPlane := by
    refine hc.mem_of_tendsto (f := fun t : ℝ =>
      expPlane !₂[t, 0]) (b := Filter.atBot) ?_ (Filter.Eventually.of_forall fun t => ⟨_, rfl⟩)
    rw [tendsto_subtype_rng]
    have hcont : Continuous fun x : ℝ => (!₂[x, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp Real.tendsto_exp_atBot
    have h2 : ((!₂[0, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h2] at h1
    refine h1.congr fun t => ?_
    ext i
    fin_cases i <;> simp [expPlane]
  obtain ⟨p, hp⟩ := h0
  exact (Real.exp_ne_zero (p 0)) (congrArg (fun y : EuclideanHalfSpace 4 => y.1 0) hp)

end TopologicalFour.HalfSpaceModels
