/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.Manifold.HalfSpaceStructure
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Skein.Relative.Surface

/-!
# Surfaces with corners and surfaces with boundary

A `FactorizationHomology.Surface` is a surface with a framing or an orientation whose charts take
values in the plane, a half-plane or a quadrant.  `FurtherTheory.IsSurface` is about surfaces with
charts in the half-plane and without further structure.  An oriented surface of the second kind is
one of the first, and a surface of the first kind has an atlas of the second kind exactly when it is
second countable and has no corner.

## Main results

* `SharedLemmasB.SmoothSurfaces.exists_halfSpaceStructure`: a manifold whose model domain is a half
  space in smooth coordinates about each point has an atlas with values in the half space.
* `SharedLemmasB.SmoothSurfaces.exists_surface`: the oriented surfaces of the second kind.
* `SharedLemmasB.SmoothSurfaces.exists_isSurface_iff`: the surfaces of the first kind.
-/

open Set
open scoped Manifold ContDiff Topology

universe u

namespace SharedLemmasB.SmoothSurfaces

section Structure

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- **The half-space structure of a manifold without corners**: if about each point the model
domain is a half space in smooth coordinates, then the manifold has a smooth structure modelled on
the half space for which the identity is smooth both ways. -/
theorem exists_halfSpaceStructure
    (h : ∀ p : Y, ∃ Φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin (m + 1))),
      extChartAt I p p ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        ∀ y ∈ Φ.source, (y ∈ range I ↔ 0 ≤ Φ y 0)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace (m + 1)) Y,
      letI := cs
      IsManifold (𝓡∂ (m + 1)) ∞ Y ∧ ContMDiff (𝓡∂ (m + 1)) I ∞ (id : Y → Y) ∧
        ContMDiff I (𝓡∂ (m + 1)) ∞ (id : Y → Y) := by
  have hex : ∀ p : Y, ∃ c : OpenPartialHomeomorph Y (EuclideanHalfSpace (m + 1)), p ∈ c.source ∧
      ContMDiffOn I (𝓡∂ (m + 1)) ∞ c c.source ∧
      ContMDiffOn (𝓡∂ (m + 1)) I ∞ c.symm c.target := fun p => by
    obtain ⟨Φ, h1, h2, h3, h4⟩ := h p
    exact Manifold.exists_halfSpace_chart h1 h2 h3 h4
  choose c hpc hc hc' using hex
  let cs : ChartedSpace (EuclideanHalfSpace (m + 1)) Y :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hpc
      chart_mem_atlas := fun p => mem_range_self p }
  refine ⟨cs, ?_⟩
  let _ := cs
  set J := 𝓡∂ (m + 1)
  have hman : IsManifold J ∞ Y := by
    refine isManifold_of_contDiffOn J ∞ Y ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ContMDiffOn.contDiffOn (J.contMDiff.comp_contMDiffOn ?_)
    exact ((hc b).comp ((hc' a).mono inter_subset_left) fun w hw => hw.2).comp
      (J.contMDiffOn_symm.mono inter_subset_right) fun z hz => hz.1
  refine ⟨hman, fun p => ?_, fun p => ?_⟩
  · have h : ContMDiffAt J I ∞ ((c p).symm ∘ c p) p :=
      ((hc' p).contMDiffAt ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
        ((contMDiffOn_chart (I := J) (x := p)).contMDiffAt ((c p).open_source.mem_nhds (hpc p)))
    exact h.congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)
  · have h : ContMDiffAt I J ∞ ((c p).symm ∘ c p) p :=
      ((contMDiffOn_chart_symm (I := J) (x := p)).contMDiffAt
        ((c p).open_target.mem_nhds ((c p).map_source (hpc p)))).comp p
        ((hc p).contMDiffAt ((c p).open_source.mem_nhds (hpc p)))
    exact h.congr_of_eventuallyEq
      (((c p).eventually_left_inverse (hpc p)).mono fun q hq => hq.symm)

end Structure

open FactorizationHomology FurtherTheory

/-- **An oriented surface with boundary is a surface with corners**: it is one, with the same
points, by an orientation-preserving diffeomorphism. -/
theorem exists_surface (F : Type u) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsSurface F] (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ (M : Surface.{u} false) (Φ : F ≃ₘ⟮𝓡∂ 2, M.corners⟯ M), o.Preserves M.orientation Φ := by
  have := (𝓡∂ 2).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) F
  exact ⟨{
    carrier := F
    model := EuclideanHalfSpace 2
    corners := 𝓡∂ 2
    range_corners := ⟨{0}, (range_modelWithCornersEuclideanHalfSpace 2).trans (by simp)⟩
    tangential := o }, Diffeomorph.refl (𝓡∂ 2) F ∞, o.preserves_diffeomorph_refl⟩

/-- The point `p` of the surface `M` is a *corner*: the charts of `M` take values in the quadrant,
and the chart at `p` sends `p` to the origin. -/
def IsCorner {s : Bool} (M : Surface.{u} s) (p : M) : Prop :=
  range M.corners = {y | 0 ≤ y 0 ∧ 0 ≤ y 1} ∧ extChartAt M.corners p p = 0

/-- About a point of the plane, the half-plane or the quadrant which is not a corner, this set is a
half-plane in smooth coordinates. -/
theorem exists_coordinates {σ : Finset (Fin 2)} {a : EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ i ∈ σ, 0 ≤ a i) (hc : ∀ i ∈ σ, ∀ j ∈ σ, a i = 0 → a j = 0 → i = j) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin (1 + 1))),
      a ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
        ∀ y ∈ Φ.source, (y ∈ {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} ↔ 0 ≤ Φ y 0) := by
  have hopen : ∀ τ : Finset (Fin 2), IsOpen {y : EuclideanSpace ℝ (Fin 2) | ∀ j ∈ τ, 0 < y j} :=
    fun τ => by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (by fun_prop)
  by_cases h : ∃ i ∈ σ, a i = 0
  · obtain ⟨i, hi, hai⟩ := h
    let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i (0 : Fin 2))
    have hL : ∀ y, L y 0 = y i := fun y => by simp [L, LinearIsometryEquiv.piLpCongrLeft_apply]
    refine ⟨L.toHomeomorph.toOpenPartialHomeomorph.restrOpen _ (hopen (σ.erase i)),
      ⟨trivial, fun j hj => ?_⟩, L.contDiff.contDiffOn, L.symm.contDiff.contDiffOn,
      fun y hy => ?_⟩
    · rw [Finset.mem_erase] at hj
      exact (ha j hj.2).lt_of_ne fun h0 => hj.1 (hc j hj.2 i hi h0.symm hai)
    · refine ⟨fun h => (h i hi).trans_eq (hL y).symm, fun h j hj => ?_⟩
      rcases eq_or_ne j i with rfl | hji
      · exact (show 0 ≤ L y 0 from h).trans_eq (hL y)
      · exact (hy.2 j (Finset.mem_erase.2 ⟨hji, hj⟩)).le
  · push Not at h
    exact exists_openPartialHomeomorph_halfSpace_of_interior (by simp) (mem_interior.2
      ⟨{y | ∀ j ∈ σ, 0 < y j}, fun y hy i hi => (hy i hi).le, hopen σ,
        fun i hi => (ha i hi).lt_of_ne' (h i hi)⟩)

/-- A map from the half-plane to the quadrant which sends a point of the edge to the corner and is
differentiable there kills the direction of the edge. -/
theorem apply_eq_zero {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {a : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 ≤ a 0) (hF : HasFDerivWithinAt F B (range (𝓡∂ 2)) a) (h0 : F a = 0)
    (hpos : ∀ z j, 0 ≤ F z j) : B (EuclideanSpace.single 1 1) = 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
  have hline : ∀ t : ℝ, a + t • e ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [he] using ha
  have hγ : HasDerivWithinAt (fun t : ℝ => a + t • e) e univ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add a).hasDerivWithinAt (s := univ)
  have hg : HasDerivAt (fun t : ℝ => F (a + t • e)) (B e) 0 := by
    rw [← hasDerivWithinAt_univ]
    refine HasFDerivWithinAt.comp_hasDerivWithinAt (t := range (𝓡∂ 2)) 0 ?_ hγ fun t _ => hline t
    simpa using hF
  refine PiLp.ext fun j => ?_
  have hmin : IsLocalMin (fun t : ℝ => F (a + t • e) j) 0 := .of_forall fun t => by
    simpa [h0] using hpos (a + t • e) j
  exact hmin.hasDerivAt_eq_zero ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 hg)

/-- **A surface with corners is a surface with boundary exactly when it is second countable and has
no corner**: then, and only then, has it an atlas with values in the half-plane for which the
identity is smooth both ways. -/
theorem exists_isSurface_iff {s : Bool} (M : Surface.{u} s) :
    (∃ cs : ChartedSpace (EuclideanHalfSpace 2) M,
      letI := cs
      IsSurface M ∧ ContMDiff (𝓡∂ 2) M.corners ∞ (id : M → M) ∧
        ContMDiff M.corners (𝓡∂ 2) ∞ (id : M → M)) ↔
      SecondCountableTopology M ∧ ∀ p : M, ¬ IsCorner M p := by
  constructor
  · rintro ⟨cs, hM, h1, h2⟩
    refine ⟨hM.toSecondCountableTopology, fun p ⟨hr, h0⟩ => ?_⟩
    set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he
    have hd := (h1 p).mdifferentiableAt (by simp)
    have hd' := (h2 p).mdifferentiableAt (by simp)
    set B := mfderiv (𝓡∂ 2) M.corners (id : M → M) p with hB
    have hBe : B e = 0 := apply_eq_zero (chartAt (EuclideanHalfSpace 2) p p).2 hd.hasMFDerivAt.2
      ((congrArg (extChartAt M.corners p) (extChartAt_to_inv (I := 𝓡∂ 2) p)).trans h0)
      fun z j => by
        have hz : writtenInExtChartAt (𝓡∂ 2) M.corners p (id : M → M) z ∈ range M.corners :=
          mem_range_self _
        rw [hr] at hz
        fin_cases j
        exacts [hz.1, hz.2]
    have hcomp := mfderiv_comp p (g := (id : M → M)) (f := (id : M → M)) hd' hd
    rw [Function.comp_id, mfderiv_id] at hcomp
    have hee : e = 0 := (DFunLike.congr_fun hcomp e).trans
      ((congrArg (mfderiv M.corners (𝓡∂ 2) (id : M → M) p) hBe).trans (map_zero _))
    simpa [he] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hee
  · rintro ⟨hs, hp⟩
    obtain ⟨σ, hσ⟩ := M.range_corners
    obtain ⟨cs, hm, h1, h2⟩ := exists_halfSpaceStructure (I := M.corners) (Y := M) (m := 1)
      fun p => by
        have ha : extChartAt M.corners p p ∈ range M.corners := mem_range_self _
        rw [hσ] at ha ⊢
        refine exists_coordinates ha fun i hi j hj hai haj => by_contra fun hij => hp p ?_
        have hall : ∀ k : Fin 2, k = i ∨ k = j := by omega
        refine ⟨hσ.trans (ext fun y => ?_), PiLp.ext fun k => ?_⟩
        · have hσ' : ∀ k, k ∈ σ := fun k => (hall k).elim (· ▸ hi) (· ▸ hj)
          simp [hσ', Fin.forall_fin_two]
        · rcases hall k with rfl | rfl
          exacts [hai, haj]
    exact ⟨cs, { __ := hm }, h1, h2⟩

end SharedLemmasB.SmoothSurfaces
