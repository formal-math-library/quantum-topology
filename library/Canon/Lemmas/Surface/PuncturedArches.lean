/-
Arches of the punctured half-plane: the arch that passes between the boundary line and the
puncture and the arch with the same ends that passes beyond the puncture.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurveExamples
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.PointsInto

/-!
# Arches of the punctured half-plane

The half-plane without the point `(2, 0)` is an annulus with one boundary line.  An arch
`x₀ = h (x₁ - a) (b - x₁)` of the half-plane that misses the puncture is a smooth relative
multicurve of the punctured half-plane.  The arch over `[-1, 1]` of height `h < 2` passes between
the boundary line and the puncture, the arch of height `h' > 2` passes beyond the puncture, and
the two are not smoothly isotopic relative to the boundary, although they have the same ends.

## Main results

* `Surface.PuncturedArches.arc_of_val_eq`, `isSmoothRelMulticurve_preimage_arc`: an arc of a
  surface that lies in an open subset is an arc, and a smooth relative multicurve, of the open
  subset.
* `Surface.PuncturedArches.isSmoothRelMulticurve_preimage_arch`: an arch that misses the
  puncture is a smooth relative multicurve of the punctured half-plane.
* `Surface.PuncturedArches.not_smoothIsotopicRelBoundary_preimage_arch`: the arch below the
  puncture and the arch above it are not smoothly isotopic relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace PuncturedArches

open Skein Skein.SurfaceDiagram HalfPlaneArcs

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-! ### Arcs of an open subset -/

section OpenSubset

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {U : TopologicalSpace.Opens F} {γ : ℝ → U} {g : ℝ → F} {s : Set ℝ}

/-- A curve of an open subset of a surface is smooth on a set of times when the same curve, read
in the surface, is. -/
theorem contMDiffOn_of_val_eq (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g s)
    (hγ : ∀ t ∈ s, (γ t : F) = g t) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ s := fun t ht =>
  (ContMDiffWithinAt.subtypeVal_comp_iff U γ s t).1 ((hg t ht).congr hγ (hγ t ht))

/-- The velocity of a curve of an open subset of a surface is the velocity of the same curve,
read in the surface. -/
theorem mfderivWithin_of_val_eq (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g s)
    (hγ : ∀ t ∈ s, (γ t : F) = g t) {t : ℝ} (ht : t ∈ s)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s t) (v : ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t v : EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g s t v := by
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t :=
    (contMDiffOn_of_val_eq hg hγ t ht).mdifferentiableWithinAt (by simp)
  have hval : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → F) (γ t)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (γ t)) :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g s t
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) Subtype.val (γ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t)) :=
    (HasMFDerivAt.comp_hasMFDerivWithinAt t hval hf.hasMFDerivWithinAt).congr_mono
      (fun q hq => (hγ q hq).symm) (hγ t ht).symm subset_rfl
  rw [h1.mfderivWithin hs, Manifold.mfderiv_opens_subtype_val]
  rfl

/-- At a boundary point of an open subset of a smooth surface, the vectors tangent to the
boundary of the open subset are those tangent to the boundary of the surface. -/
theorem mem_boundaryTangentSpace_opens_iff [IsManifold (𝓡∂ 2) ∞ F] {x : U}
    (hx : (x : F) ∈ (𝓡∂ 2).boundary F) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x ↔
      v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (x : F) := by
  have hx' : x ∈ (𝓡∂ 2).boundary U := by
    rw [ModelWithCorners.boundary_open]
    exact hx
  rw [Manifold.mem_boundaryTangentSpace_iff hx' v, Manifold.mem_boundaryTangentSpace_iff hx v]

/-- **Arcs of an open subset.**  Let `g` be a curve of a smooth surface that is smooth on
`[0, 1]` with nowhere vanishing velocity, is injective there, meets the boundary of the surface
exactly at the parameters `0` and `1`, and is transverse to the boundary there.  Then a curve of
an open subset of the surface which, read in the surface, agrees with `g` on `[0, 1]` has the
same properties in the open subset. -/
theorem arc_of_val_eq [IsManifold (𝓡∂ 2) ∞ F] (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : F) = g t)
    (h : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) t ≠ 0) ∧
      InjOn g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (g e)) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0) ∧
      InjOn γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary U ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (γ e) := by
  obtain ⟨hsm, hne, hinj, hbd, htr⟩ := h
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t := fun t ht =>
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht
  have hbd' : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary U ↔ t = 0 ∨ t = 1 := fun t ht => by
    rw [ModelWithCorners.boundary_open, mem_preimage, hγ t ht]
    exact hbd t ht
  refine ⟨contMDiffOn_of_val_eq hsm hγ, fun t ht hzero => hne t ht ?_, ?_, hbd', ?_⟩
  · refine ContinuousLinearMap.ext_ring ?_
    have h1 := mfderivWithin_of_val_eq hsm hγ ht (hu t ht) 1
    rw [hzero] at h1
    exact h1.symm
  · intro t ht t' ht' htt'
    exact hinj ht ht' (by rw [← hγ t ht, ← hγ t' ht', htt'])
  · intro e he hmem
    have he' : e ∈ Icc (0 : ℝ) 1 := by
      rcases he with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hb : (γ e : F) ∈ (𝓡∂ 2).boundary F := by
      rw [hγ e he']
      exact (hbd e he').2 he
    have h1 := (mem_boundaryTangentSpace_opens_iff hb _).1 hmem
    rw [mfderivWithin_of_val_eq hsm hγ he' (hu e he') 1] at h1
    refine htr e he ?_
    rw [← hγ e he']
    exact h1

end OpenSubset

/-! ### Arches that miss the puncture -/

/-- **An arc in an open subset.**  Let `g` be a curve of a smooth surface that is smooth on
`[0, 1]` with nowhere vanishing velocity, is injective there, meets the boundary of the surface
exactly at the parameters `0` and `1`, and is transverse to the boundary there.  If the arc
`g '' [0, 1]` lies in an open subset of the surface, then it is a smooth relative multicurve of
the open subset, with the end points `g 0` and `g 1`. -/
theorem isSmoothRelMulticurve_preimage_arc {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {U : TopologicalSpace.Opens F} {g : ℝ → F} (hU : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ U)
    (h : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) t ≠ 0) ∧
      InjOn g (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) e (1 : ℝ) ∉
        Manifold.boundaryTangentSpace (𝓡∂ 2) (g e)) :
    IsSmoothRelMulticurve (Subtype.val ⁻¹' {g 0, g 1} : Set U)
      (Subtype.val ⁻¹' (g '' Icc 0 1)) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let γ : ℝ → U := fun t => if ht : g t ∈ U then ⟨g t, ht⟩ else ⟨g 0, hU 0 h0⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : F) = g t := fun t ht => by
    simp only [γ, dif_pos (hU t ht)]
  refine ⟨0, 1, Fin.elim0, fun _ => γ, fun i => i.elim0, fun _ => arc_of_val_eq hγ h,
    fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0,
    ?_, ?_⟩
  · rw [iUnion_of_empty, empty_union, iUnion_const]
    ext x
    constructor
    · rintro ⟨t, ht, htx⟩
      exact ⟨t, ht, Subtype.ext ((hγ t ht).trans htx)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (hγ t ht).symm⟩
  · ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, exists_const]
    rw [← hγ 0 h0, ← hγ 1 h1, Subtype.coe_inj, Subtype.coe_inj, eq_comm, @eq_comm _ x]

/-! ### Arches that miss the puncture -/

/-- **Arches of the punctured half-plane.**  An arch of the half-plane that misses the puncture
`(2, 0)` is a smooth relative multicurve of the punctured half-plane, with one arc, whose end
points are the two ends of the arch. -/
theorem isSmoothRelMulticurve_preimage_arch {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hc : PuncturedPlane.centre ∉ arch a b h) :
    IsSmoothRelMulticurve (Subtype.val ⁻¹' {bpt a, bpt b} : Set PuncturedPlane.surface)
      (Subtype.val ⁻¹' arch a b h) := by
  have hU : ∀ t ∈ Icc (0 : ℝ) 1,
      graphCurve (fun x => h * ((x - a) * (b - x))) a b t ∈ PuncturedPlane.surface := by
    intro t ht
    rw [PuncturedPlane.mem_surface_iff]
    intro heq
    refine hc ?_
    rw [← graphCurve_image_arch hab hh, ← heq]
    exact mem_image_of_mem _ ht
  have key := isSmoothRelMulticurve_preimage_arc hU (arch_spec hab hh)
  rwa [graphCurve_image_arch hab hh, graphCurve_arch_zero, graphCurve_arch_one] at key

/-! ### The arch below the puncture and the arch above it -/

/-- The points `(0, u)` of the boundary line lie in the punctured half-plane. -/
theorem bpt_mem_surface (u : ℝ) : bpt u ∈ PuncturedPlane.surface := by
  rw [PuncturedPlane.mem_surface_iff]
  intro heq
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) heq
  simp [bpt, PuncturedPlane.centre] at h0

/-- The point `(max s 0, u)` of the half-plane: for `0 ≤ s` the point `(s, u)`. -/
def pt (z : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max z.1 0, z.2], by simp⟩

/-- The first coordinate of the point `pt z`. -/
theorem pt_val_zero (z : ℝ × ℝ) : (pt z).1 0 = max z.1 0 :=
  rfl

/-- The second coordinate of the point `pt z`. -/
theorem pt_val_one (z : ℝ × ℝ) : (pt z).1 1 = z.2 :=
  rfl

/-- The point `pt z` depends continuously on `z`. -/
theorem continuous_pt : Continuous pt := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : ℝ × ℝ => (!₂[max z.1 0, z.2] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.max continuous_const
    · exact continuous_snd
  exact h

/-- A point of the half-plane is the point `pt` of its two coordinates. -/
theorem pt_val (x : EuclideanHalfSpace 2) : pt (x.1 0, x.1 1) = x :=
  ext_val (max_eq_left x.2) rfl

/-- The point `(2, 0)` is the puncture. -/
theorem pt_two_zero : pt (2, 0) = PuncturedPlane.centre :=
  ext_val (by simp [pt_val_zero, PuncturedPlane.centre])
    (by simp [pt_val_one, PuncturedPlane.centre])

/-- The point `(0, 0)` is the boundary point `bpt 0`. -/
theorem pt_zero_zero : pt (0, 0) = bpt 0 :=
  ext_val (by simp [pt_val_zero, bpt_val_zero]) (by simp [pt_val_one, bpt_val_one])

/-- The points `pt z` with `z.1 < 2` lie in the punctured half-plane. -/
theorem pt_mem_surface {z : ℝ × ℝ} (hz : z.1 < 2) : pt z ∈ PuncturedPlane.surface := by
  rw [PuncturedPlane.mem_surface_iff]
  intro heq
  have h0 : max z.1 0 = 2 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) heq
  have h1 : max z.1 0 < 2 := max_lt hz (by norm_num)
  linarith

/-- The boundary point `(0, 0)` does not lie on an arch over `[-1, 1]` of positive height. -/
theorem bpt_zero_notMem_arch {h : ℝ} (hh : 0 < h) : bpt 0 ∉ arch (-1) 1 h := by
  intro hmem
  have h0 := (mem_arch_iff.1 hmem).2
  rw [bpt_val_zero, bpt_val_one] at h0
  norm_num at h0
  linarith

/-- The two coordinates of the punctured half-plane are continuous. -/
theorem continuous_coe_val_apply (i : Fin 2) :
    Continuous fun x : PuncturedPlane.surface => x.1.1 i :=
  (continuous_val_apply i).comp continuous_subtype_val

/-- In the complement of the arch over `[-1, 1]` in the punctured half-plane, the connected
component of the boundary point `(0, 0)` lies below the arch. -/
theorem connectedComponentIn_compl_arch_subset {h : ℝ} (hh : 0 < h) :
    connectedComponentIn (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ
        ⟨bpt 0, bpt_mem_surface 0⟩ ⊆
      {x | x.1.1 1 ∈ Ioo (-1 : ℝ) 1 ∧ x.1.1 0 < h * ((x.1.1 1 - -1) * (1 - x.1.1 1))} := by
  set u : Set PuncturedPlane.surface :=
    {x | x.1.1 1 ∈ Ioo (-1 : ℝ) 1 ∧ x.1.1 0 < h * ((x.1.1 1 - -1) * (1 - x.1.1 1))}
  set v : Set PuncturedPlane.surface :=
    {x | x.1.1 1 < -1 ∨ 1 < x.1.1 1 ∨ h * ((x.1.1 1 - -1) * (1 - x.1.1 1)) < x.1.1 0} with hv
  have c0 := continuous_coe_val_apply 0
  have c1 := continuous_coe_val_apply 1
  have cf : Continuous fun x : PuncturedPlane.surface =>
      h * ((x.1.1 1 - -1) * (1 - x.1.1 1)) := by fun_prop
  have hu_open : IsOpen u :=
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)).inter
      (isOpen_lt c0 cf)
  have hv_open : IsOpen v := by
    have hv' : v = {x | x.1.1 1 < -1} ∪ {x | 1 < x.1.1 1} ∪
        {x | h * ((x.1.1 1 - -1) * (1 - x.1.1 1)) < x.1.1 0} := by
      ext x
      simp only [hv, mem_union, mem_ofPred_eq, or_assoc]
    rw [hv']
    exact ((isOpen_lt c1 continuous_const).union (isOpen_lt continuous_const c1)).union
      (isOpen_lt cf c0)
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨h1, h2⟩, h3⟩ (h4 | h4 | h4) <;> linarith
  have hsub : (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ ⊆ u ∪ v := by
    intro x hx
    have hx' : ¬ (x.1.1 1 ∈ Icc (-1 : ℝ) 1 ∧ x.1.1 0 = h * ((x.1.1 1 - -1) * (1 - x.1.1 1))) :=
      fun hmem => hx (mem_arch_iff.2 hmem)
    have h0 : 0 ≤ x.1.1 0 := x.1.2
    by_cases hl : x.1.1 1 < -1
    · exact Or.inr (Or.inl hl)
    by_cases hr : 1 < x.1.1 1
    · exact Or.inr (Or.inr (Or.inl hr))
    push Not at hl hr
    rcases lt_trichotomy (x.1.1 0) (h * ((x.1.1 1 - -1) * (1 - x.1.1 1))) with hlt | heq | hgt
    · refine Or.inl ⟨⟨lt_of_le_of_ne hl ?_, lt_of_le_of_ne hr ?_⟩, hlt⟩
      · intro he
        rw [← he] at hlt
        norm_num at hlt
        linarith
      · intro he
        rw [he] at hlt
        norm_num at hlt
        linarith
    · exact absurd ⟨⟨hl, hr⟩, heq⟩ hx'
    · exact Or.inr (Or.inr (Or.inr hgt))
  have hp₀ : (⟨bpt 0, bpt_mem_surface 0⟩ : PuncturedPlane.surface) ∈ u := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (-1 : ℝ) < (bpt 0).1 1
      rw [bpt_val_one]
      norm_num
    · show (bpt 0).1 1 < 1
      rw [bpt_val_one]
      norm_num
    · show (bpt 0).1 0 < h * (((bpt 0).1 1 - -1) * (1 - (bpt 0).1 1))
      rw [bpt_val_zero, bpt_val_one]
      norm_num
      exact hh
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu_open hv_open huv
    ((connectedComponentIn_subset _ _).trans hsub)
    ⟨_, mem_connectedComponentIn (bpt_zero_notMem_arch hh), hp₀⟩

/-- **The arch below the puncture and the arch above it.**  In the punctured half-plane, the
arch over `[-1, 1]` of height `h < 2`, which passes between the boundary line and the puncture
`(2, 0)`, and the arch over `[-1, 1]` of height `h' > 2`, which passes beyond the puncture, are
not smoothly isotopic relative to the boundary, although they have the same two ends.  Indeed a
homeomorphism that fixes the boundary point `(0, 0)` and carries the first arch onto the second
carries the component of `(0, 0)` in the complement of the first arch, which lies in a compact
subset of the punctured half-plane, onto the component of `(0, 0)` in the complement of the
second, which contains the points `(s, 0)` with `0 ≤ s < 2`, and these approach the puncture. -/
theorem not_smoothIsotopicRelBoundary_preimage_arch {h h' : ℝ} (hh : 0 < h) (h2 : h < 2)
    (h2' : 2 < h') :
    ¬ SmoothIsotopicRelBoundary (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)
      (Subtype.val ⁻¹' arch (-1) 1 h') := by
  intro hiso
  obtain ⟨φ, hφ, hCD⟩ := hiso.exists_diffeomorph
  let p₀ : PuncturedPlane.surface := ⟨bpt 0, bpt_mem_surface 0⟩
  have hp₀b : p₀ ∈ (𝓡∂ 2).boundary PuncturedPlane.surface := by
    rw [ModelWithCorners.boundary_open]
    exact bpt_mem_boundary 0
  have hφp₀ : φ p₀ = p₀ := hφ p₀ hp₀b
  -- the component of `p₀` off the low arch goes onto the component of `p₀` off the high arch
  have hcomp : φ '' connectedComponentIn
        (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ p₀ =
      connectedComponentIn (Subtype.val ⁻¹' arch (-1) 1 h' : Set PuncturedPlane.surface)ᶜ p₀ := by
    have h1 := φ.toHomeomorph.image_connectedComponentIn
      (s := (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ) (x := p₀)
      (bpt_zero_notMem_arch hh)
    have h3 : φ.toHomeomorph '' (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ =
        (Subtype.val ⁻¹' arch (-1) 1 h' : Set PuncturedPlane.surface)ᶜ := by
      rw [image_compl_eq φ.toHomeomorph.bijective]
      exact congrArg compl hCD
    rw [h3] at h1
    have h4 : φ.toHomeomorph p₀ = p₀ := hφp₀
    rw [h4] at h1
    exact h1
  -- the first component lies in a compact subset of the punctured half-plane
  set Q : Set (EuclideanHalfSpace 2) := pt '' (Icc 0 h ×ˢ Icc (-1) 1) with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image continuous_pt
  have hQS : Q ⊆ range (Subtype.val : PuncturedPlane.surface → EuclideanHalfSpace 2) := by
    rintro _ ⟨z, ⟨hz1, -⟩, rfl⟩
    rw [Subtype.range_coe]
    exact pt_mem_surface (lt_of_le_of_lt hz1.2 h2)
  have hK : IsCompact (Subtype.val ⁻¹' Q : Set PuncturedPlane.surface) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hQS).2 hQc
  have hAK : connectedComponentIn
      (Subtype.val ⁻¹' arch (-1) 1 h : Set PuncturedPlane.surface)ᶜ p₀ ⊆ Subtype.val ⁻¹' Q := by
    intro x hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := connectedComponentIn_compl_arch_subset hh hx
    have hx0 : 0 ≤ x.1.1 0 := x.1.2
    refine ⟨(x.1.1 0, x.1.1 1), ⟨⟨hx0, ?_⟩, ⟨hx1.le, hx2.le⟩⟩, pt_val x.1⟩
    have hle : (x.1.1 1 - -1) * (1 - x.1.1 1) ≤ 1 := by nlinarith [sq_nonneg (x.1.1 1)]
    nlinarith
  -- the second component contains the points `(s, 0)` with `0 ≤ s < 2`
  set σ : Set PuncturedPlane.surface :=
    Subtype.val ⁻¹' ((fun s : ℝ => pt (s, 0)) '' Ico 0 2) with hσ
  have hσS : (fun s : ℝ => pt (s, 0)) '' Ico 0 2 ⊆
      range (Subtype.val : PuncturedPlane.surface → EuclideanHalfSpace 2) := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Subtype.range_coe]
    exact pt_mem_surface hs.2
  have hσpre : IsPreconnected σ := by
    have himg : (Subtype.val : PuncturedPlane.surface → EuclideanHalfSpace 2) '' σ =
        (fun s : ℝ => pt (s, 0)) '' Ico 0 2 := image_preimage_eq_of_subset hσS
    have h1 : IsPreconnected
        ((Subtype.val : PuncturedPlane.surface → EuclideanHalfSpace 2) '' σ) := by
      rw [himg]
      exact isPreconnected_Ico.image _ (continuous_pt.comp (by fun_prop)).continuousOn
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 h1
  have hσD : σ ⊆ (Subtype.val ⁻¹' arch (-1) 1 h' : Set PuncturedPlane.surface)ᶜ := by
    rintro x ⟨s, hs, hsx⟩ hmem
    have h0 := (mem_arch_iff.1 hmem).2
    rw [← hsx, pt_val_zero, pt_val_one, max_eq_left hs.1] at h0
    norm_num at h0
    linarith [hs.2]
  have hp₀σ : p₀ ∈ σ := ⟨0, ⟨le_rfl, by norm_num⟩, pt_zero_zero⟩
  have hσB : σ ⊆ φ '' (Subtype.val ⁻¹' Q) := by
    refine (hσpre.subset_connectedComponentIn hp₀σ hσD).trans ?_
    rw [← hcomp]
    exact image_mono hAK
  -- so these points stay in a closed subset of the half-plane that misses the puncture
  have hT : IsClosed (Subtype.val '' (φ '' (Subtype.val ⁻¹' Q)) : Set (EuclideanHalfSpace 2)) :=
    ((hK.image φ.continuous).image continuous_subtype_val).isClosed
  have hpre : Ico (0 : ℝ) 2 ⊆
      (fun s : ℝ => pt (s, 0)) ⁻¹' (Subtype.val '' (φ '' (Subtype.val ⁻¹' Q))) := by
    intro s hs
    exact ⟨⟨pt (s, 0), pt_mem_surface hs.2⟩, hσB ⟨s, hs, rfl⟩, rfl⟩
  have h2mem : (2 : ℝ) ∈
      (fun s : ℝ => pt (s, 0)) ⁻¹' (Subtype.val '' (φ '' (Subtype.val ⁻¹' Q))) := by
    have hcl := closure_minimal hpre (hT.preimage (continuous_pt.comp (by fun_prop)))
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 2)] at hcl
    exact hcl ⟨by norm_num, le_rfl⟩
  obtain ⟨x, -, hx⟩ := h2mem
  exact x.2 (hx.trans pt_two_zero)

end PuncturedArches

end Surface
