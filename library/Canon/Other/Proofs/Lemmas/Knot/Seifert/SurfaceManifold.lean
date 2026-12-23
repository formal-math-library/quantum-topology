import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Manifold.Surface
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A Seifert surface as a topological surface

Around each of its points a Seifert surface is straightened by a smooth chart of space to part of
the half-plane, positively for the given normal. So it is an orientable topological surface whose
boundary is the link; for a knot it is a surface of type `(g, 1)` when it has genus `g`.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix Topology
open Set Filter Topology

namespace Canon.SeifertSurface

/-- The determinant of a linear map of space in the standard coordinates. -/
lemma det_three (A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) :
    A.det = (Matrix.of fun i j : Fin 3 => A (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The determinant of a linear map of the plane in the standard coordinates. -/
lemma det_two (A : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))) :
    A.det = (Matrix.of fun i j : Fin 2 => A (EuclideanSpace.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  congr 1

/-- Rows `p`, `n × w` and `n` of space, for a unit `n` orthogonal to `w`, have determinant
`⟪p, w⟫`. -/
lemma det_frame (p n w : (EuclideanSpace ℝ (Fin 3))) (hn : ⟪n, n⟫ = 1) (hw : ⟪n, w⟫ = 0) :
    Matrix.det !![p 0, p 1, p 2; n 1 * w 2 - n 2 * w 1, n 2 * w 0 - n 0 * w 2,
      n 0 * w 1 - n 1 * w 0; n 0, n 1, n 2] = ⟪p, w⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hn hw ⊢
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  linear_combination (p 0 * w 0 + p 1 * w 1 + p 2 * w 2) * hn -
    (p 0 * n 0 + p 1 * n 1 + p 2 * n 2) * hw

/-- A unit vector of space is orthogonal to some non-zero vector. -/
lemma exists_orthogonal (n : (EuclideanSpace ℝ (Fin 3))) : ∃ w : (EuclideanSpace ℝ (Fin 3)), w ≠ 0
    ∧ ⟪n, w⟫ = 0 := by
  by_cases h : n 0 = 0 ∧ n 1 = 0
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [EuclideanSpace.inner_single_right, h.1]⟩
  · refine ⟨!₂[-(n 1), n 0, 0], fun hw => h ⟨?_, ?_⟩, ?_⟩
    · simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) hw
    · simpa using congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hw
    · simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

variable {L : Link} (F : SeifertSurface L)

/-- A smooth chart of space that flattens the surface to the closed half-plane
`y₂ = 0 ≤ y₀`, preserves orientation, and has `y₂` increasing along the normal. -/
structure IsSliceChart (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3))) : Prop where
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target
  mem_iff : ∀ y ∈ e.source, y ∈ F.carrier ↔ e y 2 = 0 ∧ 0 ≤ e y 0
  det_pos : ∀ y ∈ e.source, 0 < (fderiv ℝ e y).det
  normal_pos : ∀ y ∈ e.source, y ∈ F.carrier → 0 < fderiv ℝ e y (F.normal y) 2

variable {F}

/-- A chart built from two functions that cut out the surface near a point. -/
lemma exists_sliceChart_of {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ F.carrier) {U : Set
    (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hxU : x ∈ U)
    {f h : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hF : F.carrier ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y})
    (hn : 0 < fderiv ℝ f x (F.normal x))
    (hker : ∀ v, ⟪F.normal x, v⟫ = 0 → fderiv ℝ f x v = 0)
    {w : (EuclideanSpace ℝ (Fin 3))} (hw : ⟪F.normal x, w⟫ = 0) (hwh : 0 < fderiv ℝ h x w) :
    ∃ e, F.IsSliceChart e ∧ x ∈ e.source ∧ e x 0 = h x := by
  set n := F.normal x with hn'
  have hnn : ⟪n, n⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, F.norm_normal x hx, one_pow]
  set u : (EuclideanSpace ℝ (Fin 3)) := !₂[n 1 * w 2 - n 2 * w 1, n 2 * w 0 - n 0 * w 2, n 0 * w 1
      - n 1 * w 0]
  set G : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun y => !₂[h y, ⟪u, y⟫, f y]
      with hG
  have hGs : ContDiffOn ℝ ∞ G U := by
    refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i <;> simp [hG]
    · exact hh
    · exact ((innerSL ℝ u).contDiff).contDiffOn
    · exact hf
  have hcomp : ∀ y ∈ U, ∀ v, fderiv ℝ G y v 0 = fderiv ℝ h y v ∧
      fderiv ℝ G y v 1 = ⟪u, v⟫ ∧ fderiv ℝ G y v 2 = fderiv ℝ f y v := fun y hy v => by
    have hd : ∀ i : Fin 3, HasFDerivAt (fun y => G y i)
        ((EuclideanSpace.proj i).comp (fderiv ℝ G y)) y := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
        ((hGs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨?_, ?_, ?_⟩
    · have e : h = fun y => G y 0 := funext fun z => by simp [hG]
      conv_rhs => rw [e, (hd 0).fderiv]
      rfl
    · have e : (fun y => G y 1) = innerSL ℝ u := funext fun z => by simp [hG]
      have := (hd 1).fderiv
      rw [e, (innerSL ℝ u).fderiv] at this
      simpa using (DFunLike.congr_fun this v).symm
    · have e : f = fun y => G y 2 := funext fun z => by simp [hG]
      conv_rhs => rw [e, (hd 2).fderiv]
      rfl
  have hdet : 0 < (fderiv ℝ G x).det := by
    set c := fderiv ℝ f x n
    have hfx : ∀ v, fderiv ℝ f x v = c * ⟪n, v⟫ := fun v => by
      have := hker (v - ⟪n, v⟫ • n) (by rw [inner_sub_right, real_inner_smul_right, hnn]; ring)
      rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm] at this
      exact this
    set p : (EuclideanSpace ℝ (Fin 3)) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin
        3))).symm (fderiv ℝ h x)
    have hp : ∀ v, ⟪p, v⟫ = fderiv ℝ h x v := fun v => InnerProductSpace.toDual_symm_apply
    have hM : (Matrix.of fun i j : Fin 3 => fderiv ℝ G x (EuclideanSpace.single j 1) i) =
        Matrix.of ![![p 0, p 1, p 2], ![u 0, u 1, u 2], c • ![n 0, n 1, n 2]] := by
      ext i j
      obtain ⟨h0, h1, h2⟩ := hcomp x hxU (EuclideanSpace.single j 1)
      rw [← hp, EuclideanSpace.inner_single_right] at h0
      rw [EuclideanSpace.inner_single_right] at h1
      rw [hfx, EuclideanSpace.inner_single_right] at h2
      fin_cases i <;> fin_cases j <;> simp_all
    have h3 := det_frame p n w hnn hw
    rw [hp] at h3
    rw [det_three, hM]
    have : Matrix.det (Matrix.of ![![p 0, p 1, p 2], ![u 0, u 1, u 2], c • ![n 0, n 1, n 2]]) =
        c * fderiv ℝ h x w := by
      rw [← h3]
      simp [u, Matrix.det_fin_three]
      ring
    rw [this]
    exact mul_pos hn hwh
  obtain ⟨δ, hδ, hδP⟩ : ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ U ∧ 0 < (fderiv ℝ G y).det ∧
      (y ∈ F.carrier → 0 < fderiv ℝ f y (F.normal y)) := by
    have h1 : ∀ᶠ y in 𝓝 x, 0 < (fderiv ℝ G y).det :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        (hGs.continuousOn_fderiv_of_isOpen hU (by simp))).continuousAt
          (hU.mem_nhds hxU)).eventually_const_lt hdet
    have h2 : ∀ᶠ y in 𝓝[F.carrier] x, 0 < fderiv ℝ f y (F.normal y) := by
      have hc : ContinuousWithinAt (fun y => fderiv ℝ f y (F.normal y)) F.carrier x :=
        (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
          (hU.mem_nhds hxU)).continuousWithinAt).clm_apply (F.continuousOn_normal x hx)
      exact hc.eventually_const_lt hn
    exact ⟨_, Filter.Eventually.and (hU.mem_nhds hxU)
      (h1.and (eventually_nhdsWithin_iff.1 h2)), fun y hy => hy⟩
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 hδ
  have hGx := hGs.contDiffAt (hU.mem_nhds hxU)
  have equiv : ∀ y, 0 < (fderiv ℝ G y).det → (fderiv ℝ G y).IsInvertible := fun y hy =>
    ⟨(fderiv ℝ G y).toContinuousLinearEquivOfDetNeZero hy.ne', rfl⟩
  obtain ⟨A, hA⟩ := equiv x hdet
  have hGd : HasFDerivAt G (A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) x := by
    rw [hA]; exact (hGx.differentiableAt (by simp)).hasFDerivAt
  set e := (hGx.toOpenPartialHomeomorph G hGd (by simp)).restrOpen V hV with he
  have hcoe : ⇑e = G := rfl
  have hsV : e.source ⊆ V := by rw [he, OpenPartialHomeomorph.restrOpen_source]; exact
      inter_subset_right
  have hsU : ∀ y ∈ e.source, y ∈ U := fun y hy => (hδP y (hVsub (hsV hy))).1
  refine ⟨e, ⟨?_, ?_, fun y hy => ?_, fun y hy => ?_, fun y hy hyF => ?_⟩, ?_, ?_⟩
  · exact (hGs.mono hsU).congr fun y _ => by rw [hcoe]
  · intro z hz
    have hy := e.map_target hz
    obtain ⟨B, hB⟩ := equiv _ (hδP _ (hVsub (hsV hy))).2.1
    refine (e.contDiffAt_symm hz (f₀' := B) ?_ ?_).contDiffWithinAt
    · rw [hcoe, hB]
      exact ((hGs.contDiffAt (hU.mem_nhds (hsU _ hy))).differentiableAt (by simp)).hasFDerivAt
    · rw [hcoe]; exact hGs.contDiffAt (hU.mem_nhds (hsU _ hy))
  · rw [hcoe]
    have := Set.ext_iff.1 hF y
    simp only [mem_inter_iff, hsU y hy, and_true, mem_ofPred_eq, true_and] at this
    simp [hG, this]
  · rw [hcoe]; exact (hδP y (hVsub (hsV hy))).2.1
  · rw [hcoe, (hcomp y (hsU y hy) _).2.2]; exact (hδP y (hVsub (hsV hy))).2.2 hyF
  · rw [he, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hGx.mem_toOpenPartialHomeomorph_source hGd (by simp), hxV⟩
  · rw [hcoe]; simp [hG]

variable (F)

/-- Every point of the surface lies in a chart that flattens it, at height zero for the points of
the link and at positive height for the others. -/
theorem exists_sliceChart {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ F.carrier) :
    ∃ e, F.IsSliceChart e ∧ x ∈ e.source ∧
      (x ∈ L.image → e x 0 = 0) ∧ (x ∉ L.image → 0 < e x 0) := by
  by_cases h : x ∈ L.image
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨U, hU, hxU, f, g, hf, hg, he, hg0, hn, hker, hd⟩ := F.exists_boundary_chart i t
    obtain ⟨e, he', hxe, h0⟩ := exists_sliceChart_of hx hU hxU hf hg he hn hker
      (w := _) (by simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply]; ring) hd
    exact ⟨e, he', hxe, fun _ => h0.trans hg0, fun hne => absurd h hne⟩
  · obtain ⟨U, hU, hxU, f, hf, he, hn, hker⟩ := F.exists_chart x hx h
    obtain ⟨w, hw0, hw⟩ := exists_orthogonal (F.normal x)
    set g : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun y => innerSL ℝ w y + (1 - ⟪w, x⟫)
    have hg : ContDiff ℝ ∞ g := ((innerSL ℝ w).contDiff).add contDiff_const
    have hgd : 0 < fderiv ℝ g x w := by
      rw [((innerSL ℝ w).hasFDerivAt.add_const _).fderiv]
      simpa using real_inner_self_pos.2 hw0
    have hV : IsOpen (U ∩ {y | 0 < g y}) :=
      hU.inter (isOpen_lt continuous_const hg.continuous)
    obtain ⟨e, he', hxe, h0⟩ := exists_sliceChart_of hx hV ⟨hxU, by simp [g]⟩
      (hf.mono inter_subset_left) hg.contDiffOn (by
        ext y
        have := Set.ext_iff.1 he y
        simp only [mem_inter_iff, mem_ofPred_eq] at this ⊢
        constructor
        · rintro ⟨hy, hyU, hyg⟩
          exact ⟨⟨hyU, hyg⟩, (this.1 ⟨hy, hyU⟩).2, hyg.le⟩
        · rintro ⟨⟨hyU, hyg⟩, hy, -⟩
          exact ⟨(this.2 ⟨hyU, hy⟩).1, hyU, hyg⟩) hn hker hw hgd
    exact ⟨e, he', hxe, fun h' => absurd h' h, fun _ => by rw [h0]; simp [g]⟩

/-- The first two coordinates of a point of space. -/
def planeProj (v : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 2)) := !₂[v 0, v 1]

/-- The plane as the coordinate plane `v₂ = 0` of space. -/
def planeIncl (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 3)) := !₂[z 0, z 1, 0]

lemma continuous_planeProj : Continuous planeProj := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma continuous_planeIncl : Continuous planeIncl := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma planeProj_planeIncl (z : (EuclideanSpace ℝ (Fin 2))) : planeProj (planeIncl z) = z := by
  ext i; fin_cases i <;> simp [planeProj, planeIncl]

lemma planeIncl_planeProj {v : (EuclideanSpace ℝ (Fin 3))} (h : v 2 = 0) : planeIncl (planeProj v)
    = v := by
  ext i; fin_cases i <;> simp [planeProj, planeIncl, h]

namespace IsSliceChart

variable {F} {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} (he
    : F.IsSliceChart e)
include he

lemma symm_planeIncl_mem {z : (EuclideanSpace ℝ (Fin 2))} (hz : planeIncl z ∈ e.target) (h0 : 0 ≤
    z 0) :
    e.symm (planeIncl z) ∈ F.carrier := by
  rw [he.mem_iff _ (e.map_target hz), e.right_inv hz]
  simpa [planeIncl] using h0

lemma nonneg {y : F.carrier} (hy : y.1 ∈ e.source) : 0 ≤ e y.1 0 :=
  ((he.mem_iff _ hy).1 y.2).2

lemma planeIncl_proj {y : F.carrier} (hy : y.1 ∈ e.source) :
    planeIncl (planeProj (e y.1)) = e y.1 :=
  planeIncl_planeProj ((he.mem_iff _ hy).1 y.2).1

open Classical in
/-- The chart of the surface into the half-plane that a flattening chart of space gives. -/
def halfChart (x : F.carrier) : OpenPartialHomeomorph F.carrier (EuclideanHalfSpace 2) where
  toFun y := if h : y.1 ∈ e.source then
    ⟨planeProj (e y.1), by simpa [planeProj] using he.nonneg h⟩ else ⟨0, by simp⟩
  invFun z := if h : planeIncl z.1 ∈ e.target then
    ⟨_, he.symm_planeIncl_mem h z.2⟩ else x
  source := {y | y.1 ∈ e.source}
  target := {z | planeIncl z.1 ∈ e.target}
  map_source' y (hy : y.1 ∈ e.source) := by
    simp only [mem_ofPred_eq, dif_pos hy, he.planeIncl_proj hy]
    exact e.map_source hy
  map_target' z (hz : planeIncl z.1 ∈ e.target) := by
    simp only [mem_ofPred_eq, dif_pos hz]
    exact e.map_target hz
  left_inv' y (hy : y.1 ∈ e.source) := by
    simp only [dif_pos hy, he.planeIncl_proj hy, dif_pos (e.map_source hy)]
    exact Subtype.ext (e.left_inv hy)
  right_inv' z (hz : planeIncl z.1 ∈ e.target) := by
    simp only [dif_pos hz, dif_pos (e.map_target hz), e.right_inv hz, planeProj_planeIncl]
    rfl
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_planeIncl.comp continuous_subtype_val)
  continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
    (continuous_planeProj.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)).congr fun y hy => by
        simp only [Function.comp_apply, dif_pos (show y.1 ∈ e.source from hy)]
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
    (e.continuousOn_symm.comp
      (continuous_planeIncl.comp continuous_subtype_val).continuousOn fun z hz => hz).congr
        fun z hz => by
          simp only [Function.comp_apply, dif_pos (show planeIncl z.1 ∈ e.target from hz)]

lemma halfChart_apply_zero (x : F.carrier) {y : F.carrier} (hy : y.1 ∈ e.source) :
    (he.halfChart x y).1 0 = e y.1 0 := by
  simp [halfChart, hy, planeProj]

open Classical in
/-- The chart of the interior of the surface into the plane that a flattening chart gives. -/
def innerChart (x : F.carrier) : OpenPartialHomeomorph F.carrier (EuclideanSpace ℝ (Fin 2)) where
  toFun y := planeProj (e y.1)
  invFun z := if h : planeIncl z ∈ e.target ∧ 0 < z 0 then
    ⟨_, he.symm_planeIncl_mem h.1 h.2.le⟩ else x
  source := {y | y.1 ∈ e.source ∧ 0 < planeProj (e y.1) 0}
  target := {z | planeIncl z ∈ e.target ∧ 0 < z 0}
  map_source' y hy := by
    refine ⟨?_, hy.2⟩
    rw [he.planeIncl_proj hy.1]
    exact e.map_source hy.1
  map_target' z (hz : planeIncl z ∈ e.target ∧ 0 < z 0) := by
    simp only [mem_ofPred_eq, dif_pos hz, e.right_inv hz.1, planeProj_planeIncl]
    exact ⟨e.map_target hz.1, hz.2⟩
  left_inv' y hy := by
    have h : planeIncl (planeProj (e y.1)) ∈ e.target ∧ 0 < planeProj (e y.1) 0 :=
      ⟨by rw [he.planeIncl_proj hy.1]; exact e.map_source hy.1, hy.2⟩
    simp only [dif_pos h]
    exact Subtype.ext (by simp only [he.planeIncl_proj hy.1, e.left_inv hy.1])
  right_inv' z (hz : planeIncl z ∈ e.target ∧ 0 < z 0) := by
    simp only [dif_pos hz, e.right_inv hz.1, planeProj_planeIncl]
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact Filter.Eventually.and
      ((e.open_source.preimage continuous_subtype_val).mem_nhds hy.1)
      (((((PiLp.continuous_apply 2 _ 0).comp continuous_planeProj).continuousAt).comp
        ((e.continuousAt hy.1).comp continuous_subtype_val.continuousAt)).eventually_const_lt hy.2)
  open_target := (e.open_target.preimage continuous_planeIncl).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
  continuousOn_toFun := continuous_planeProj.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy.1)
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
    (e.continuousOn_symm.comp continuous_planeIncl.continuousOn fun z hz => hz.1).congr
      fun z hz => by
        simp only [Function.comp_apply,
          dif_pos (show planeIncl z ∈ e.target ∧ 0 < z 0 from hz)]

lemma innerChart_apply (x y : F.carrier) : he.innerChart x y = planeProj (e y.1) := rfl

lemma innerChart_symm_apply (x : F.carrier) {z : (EuclideanSpace ℝ (Fin 2))}
    (hz : planeIncl z ∈ e.target ∧ 0 < z 0) :
    ((he.innerChart x).symm z).1 = e.symm (planeIncl z) := by
  classical
  change (dite (planeIncl z ∈ e.target ∧ 0 < z 0) _ _ : F.carrier).1 = _
  rw [dif_pos hz]

end IsSliceChart

/-- A Seifert surface is a topological surface with boundary. -/
theorem isTopologicalManifoldWithBoundary_carrier :
    IsTopologicalManifoldWithBoundary 2 F.carrier :=
  ⟨inferInstance, inferInstance, fun x =>
    let ⟨_, he, hx, _⟩ := F.exists_sliceChart x.2
    ⟨he.halfChart x, hx⟩⟩

/-- In a flattening chart the boundary of the surface is at height zero. -/
theorem IsSliceChart.mem_manifoldBoundary_iff {F : SeifertSurface L}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} (he :
        F.IsSliceChart e) {y : F.carrier}
    (hy : y.1 ∈ e.source) : y ∈ manifoldBoundary 2 F.carrier ↔ e y.1 0 = 0 := by
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (he.halfChart y) hy,
    mem_manifoldBoundary_halfSpace_iff, he.halfChart_apply_zero y hy]

/-- The boundary of a Seifert surface as a topological surface is the link. -/
theorem mem_manifoldBoundary_carrier_iff {x : F.carrier} :
    x ∈ manifoldBoundary 2 F.carrier ↔ x.1 ∈ L.image := by
  obtain ⟨e, he, hx, hmem, hnot⟩ := F.exists_sliceChart x.2
  rw [he.mem_manifoldBoundary_iff hx]
  exact ⟨fun h => by_contra fun hn => (hnot hn).ne' h, hmem⟩

/-- In a flattening chart the points of the link are those of the surface at height zero. -/
theorem IsSliceChart.mem_image_iff {F : SeifertSurface L} {e : OpenPartialHomeomorph
    (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (he : F.IsSliceChart e) {y : (EuclideanSpace ℝ (Fin 3))} (hy : y ∈ e.source) (hyF : y ∈
        F.carrier) :
    y ∈ L.image ↔ e y 0 = 0 := by
  rw [← F.mem_manifoldBoundary_carrier_iff (x := ⟨y, hyF⟩), he.mem_manifoldBoundary_iff hy]

/-- The transition between two flattening charts of space is differentiable, with positive
Jacobian. -/
theorem IsSliceChart.hasFDerivAt_transition {F : SeifertSurface L}
    {e e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} (he :
        F.IsSliceChart e) (he' : F.IsSliceChart e')
    {v : (EuclideanSpace ℝ (Fin 3))} (hv : v ∈ e.target) (hv' : e.symm v ∈ e'.source) :
    ∃ M : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)), HasFDerivAt (e' ∘ e.symm) M
        v ∧ 0 < M.det ∧
      M.comp (fderiv ℝ e (e.symm v)) = fderiv ℝ e' (e.symm v) := by
  set y := e.symm v with hy
  have hys : y ∈ e.source := e.map_target hv
  have hd : DifferentiableAt ℝ e y :=
    (he.smooth.contDiffAt (e.open_source.mem_nhds hys)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ e' y :=
    (he'.smooth.contDiffAt (e'.open_source.mem_nhds hv')).differentiableAt (by simp)
  have hds : DifferentiableAt ℝ e.symm v :=
    (he.smooth_symm.contDiffAt (e.open_target.mem_nhds hv)).differentiableAt (by simp)
  have hid : (fderiv ℝ e.symm v).comp (fderiv ℝ e y) = .id ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h1 : HasFDerivAt (e.symm ∘ e) ((fderiv ℝ e.symm v).comp (fderiv ℝ e y)) y := by
      refine HasFDerivAt.comp y ?_ hd.hasFDerivAt
      rw [hy, e.right_inv hv]
      exact hds.hasFDerivAt
    refine h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq ?_)
    filter_upwards [e.open_source.mem_nhds hys] with w hw
    exact e.left_inv hw
  refine ⟨_, hd'.hasFDerivAt.comp v hds.hasFDerivAt, ?_, ?_⟩
  · have h1 : (fderiv ℝ e.symm v).det * (fderiv ℝ e y).det = 1 := by
      have := congrArg (fun A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) =>
          LinearMap.det A.toLinearMap) hid
      simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (he'.det_pos y hv') (pos_of_mul_pos_left (h1 ▸ one_pos) (he.det_pos y hys).le)
  · rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id]

/-- The overlap map of two flattening charts has positive Jacobian on the surface. -/
theorem IsSliceChart.isOrientationPreservingAt_transition {F : SeifertSurface L}
    {e e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} (he :
        F.IsSliceChart e) (he' : F.IsSliceChart e')
    (x : F.carrier) {z : (EuclideanSpace ℝ (Fin 2))} (hz : planeIncl z ∈ e.target) (hz0 : 0 < z 0)
    (hz' : e.symm (planeIncl z) ∈ e'.source) (x' : F.carrier) :
    IsOrientationPreservingAt (he'.innerChart x' ∘ (he.innerChart x).symm) z := by
  set T : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun z => planeProj (e'
      (e.symm (planeIncl z)))
  set y := e.symm (planeIncl z) with hy
  have hyF : y ∈ F.carrier := he.symm_planeIncl_mem hz hz0.le
  have hys : y ∈ e.source := e.map_target hz
  set I : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    ⟨{ toFun := planeIncl
       map_add' := fun a b => by ext i; fin_cases i <;> simp [planeIncl]
       map_smul' := fun c a => by ext i; fin_cases i <;> simp [planeIncl] }, continuous_planeIncl⟩
  set P : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{ toFun := planeProj
       map_add' := fun a b => by ext i; fin_cases i <;> simp [planeProj]
       map_smul' := fun c a => by ext i; fin_cases i <;> simp [planeProj] }, continuous_planeProj⟩
  obtain ⟨M, hMd, hMdet, hMe⟩ := he.hasFDerivAt_transition he' hz hz'
  have hTd : HasFDerivAt T (P.comp (M.comp I)) z :=
    P.hasFDerivAt.comp z (hMd.comp z I.hasFDerivAt)
  have hplane : ∀ a : (EuclideanSpace ℝ (Fin 2)), M (I a) 2 = 0 := by
    intro a
    have h1 : HasFDerivAt (fun u => (e' (e.symm (planeIncl u))) 2)
        ((EuclideanSpace.proj (2 : Fin 3)).comp (M.comp I)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp z (hMd.comp z I.hasFDerivAt)
    have h2 : HasFDerivAt (fun u => (e' (e.symm (planeIncl u))) 2) (0 : (EuclideanSpace ℝ (Fin 2))
        →L[ℝ] ℝ) z := by
      refine (hasFDerivAt_const 0 z).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun u => e.symm (planeIncl u)) z :=
        (e.continuousAt_symm hz).comp continuous_planeIncl.continuousAt
      filter_upwards [continuous_planeIncl.continuousAt.preimage_mem_nhds
          (e.open_target.mem_nhds hz), hc.preimage_mem_nhds (e'.open_source.mem_nhds hz'),
        ((PiLp.continuous_apply 2 _ 0).continuousAt).eventually_const_lt hz0] with u hu hu' hu0
      exact ((he'.mem_iff _ hu').1 (he.symm_planeIncl_mem hu hu0.le)).1
    simpa using DFunLike.congr_fun (h1.unique h2) a
  have hI : ∀ v : (EuclideanSpace ℝ (Fin 3)), v = I (planeProj v) + v 2 • EuclideanSpace.single 2
      1 := fun v => by
    ext i; fin_cases i <;> simp [I, planeIncl, planeProj]
  have h22 : 0 < M (EuclideanSpace.single 2 1) 2 := by
    set v := fderiv ℝ e y (F.normal y)
    have h1 : M v = fderiv ℝ e' y (F.normal y) :=
      DFunLike.congr_fun hMe (F.normal y)
    have h2 := he'.normal_pos y hz' hyF
    rw [← h1, hI v] at h2
    simp only [map_add, map_smul, PiLp.add_apply, hplane, zero_add, PiLp.smul_apply,
      smul_eq_mul] at h2
    exact pos_of_mul_pos_right h2 (he.normal_pos y hys hyF).le
  have hIs : ∀ j : Fin 2, I (EuclideanSpace.single j 1) = EuclideanSpace.single j.castSucc 1 := by
    intro j; ext i; fin_cases i <;> fin_cases j <;> simp [I, planeIncl]
  have hblock : M.det = M (EuclideanSpace.single 2 1) 2 * (P.comp (M.comp I)).det := by
    have h0 := hplane (EuclideanSpace.single 0 1)
    have h1 := hplane (EuclideanSpace.single 1 1)
    rw [hIs] at h0 h1
    rw [det_three, det_two, Matrix.det_fin_three, Matrix.det_fin_two]
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    simp [hIs, P, planeProj, h0, h1]
    ring
  have hpos : 0 < (P.comp (M.comp I)).det :=
    pos_of_mul_pos_right (hblock ▸ hMdet) h22.le
  have hcomp : (he'.innerChart x' ∘ (he.innerChart x).symm) =ᶠ[𝓝 z] T := by
    filter_upwards [continuous_planeIncl.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds hz),
      ((PiLp.continuous_apply 2 _ 0).continuousAt).eventually_const_lt hz0] with u hu hu0
    simp only [T, Function.comp_apply, he'.innerChart_apply,
      he.innerChart_symm_apply x ⟨hu, hu0⟩]
  have hTc : ∀ᶠ u in 𝓝 z, ContinuousAt T u := by
    have hc : ContinuousAt (fun u => e.symm (planeIncl u)) z :=
      (e.continuousAt_symm hz).comp continuous_planeIncl.continuousAt
    filter_upwards [continuous_planeIncl.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds hz), hc.preimage_mem_nhds (e'.open_source.mem_nhds hz')] with u hu
            hu'
    exact continuous_planeProj.continuousAt.comp ((e'.continuousAt hu').comp
      (f := fun u => e.symm (planeIncl u))
      ((e.continuousAt_symm hu).comp continuous_planeIncl.continuousAt))
  refine (isOrientationPreservingAt_iff_det_pos
    (L := (P.comp (M.comp I)).toContinuousLinearEquivOfDetNeZero hpos.ne') ?_ ?_).2 ?_
  · exact hTd.congr_of_eventuallyEq hcomp
  · filter_upwards [hTc, hcomp.eventuallyEq_nhds] with u hu hu'
    exact hu.congr hu'.symm
  · exact hpos

/-- A Seifert surface is orientable. -/
theorem isOrientableManifold_carrier : IsOrientableManifold 2 F.carrier := by
  refine ⟨F.isTopologicalManifoldWithBoundary_carrier,
    {c | ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (he :
        F.IsSliceChart e) (x : F.carrier),
      c = he.innerChart x}, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe, -, hnot⟩ := F.exists_sliceChart x.2
    refine ⟨he.innerChart x, ⟨e, he, x, rfl⟩, hxe, ?_⟩
    simpa [planeProj] using hnot fun h => F.mem_manifoldBoundary_carrier_iff.2 h hx
  · rintro _ ⟨e, he, x, rfl⟩ _ ⟨e', he', x', rfl⟩ y ⟨hy, hy'⟩
    refine he.isOrientationPreservingAt_transition he' x (z := he.innerChart x y)
      ((he.innerChart x).map_source hy).1 ((he.innerChart x).map_source hy).2 ?_ x'
    rw [show planeIncl (he.innerChart x y) = e y.1 from he.planeIncl_proj hy.1,
      e.left_inv hy.1]
    exact hy'.1

/-- A Seifert surface of a knot of genus `g` is a surface of type `(g, 1)`. -/
theorem isSurfaceOfType_carrier (hK : L.IsKnot) {g : ℕ} (hg : F.HasGenus g) :
    IsSurfaceOfType g 1 F.carrier where
  orientable := F.isOrientableManifold_carrier
  compactSpace := isCompact_iff_compactSpace.1 F.isCompact
  connectedSpace := isConnected_iff_connectedSpace.1 F.isConnected
  boundaryComponents := by
    let i₀ : Fin L.numComponents := ⟨0, F.numComponents_pos⟩
    have : Subsingleton (Fin L.numComponents) := by rw [hK]; infer_instance
    have himage : L.image = range (L.curve i₀) := by
      refine (iUnion_subset fun i => ?_).antisymm (subset_iUnion (fun i => range (L.curve i)) i₀)
      rw [Subsingleton.elim i i₀]
    have hB : IsConnected (manifoldBoundary 2 F.carrier) := by
      have hval : Subtype.val '' manifoldBoundary 2 F.carrier = L.image := by
        ext y
        exact ⟨fun ⟨z, hz, h⟩ => h ▸ F.mem_manifoldBoundary_carrier_iff.1 hz, fun hy =>
          ⟨⟨y, F.image_subset hy⟩, F.mem_manifoldBoundary_carrier_iff.2 hy, rfl⟩⟩
      have hc : IsConnected L.image := himage ▸ isConnected_range (L.smooth i₀).continuous
      rw [← hval] at hc
      exact ⟨hc.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hc.isPreconnected⟩
    have := isConnected_iff_connectedSpace.1 hB
    have : Subsingleton (ConnectedComponents (manifoldBoundary 2 F.carrier)) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn with
        | h x => induction b using Quotient.inductionOn with
          | h y => exact ConnectedComponents.coe_eq_coe.2 (by
              rw [PreconnectedSpace.connectedComponent_eq_univ,
                PreconnectedSpace.connectedComponent_eq_univ])⟩
    obtain ⟨p⟩ := (inferInstance : Nonempty (ConnectedComponents (manifoldBoundary 2 F.carrier)))
    exact ⟨{ toFun := fun _ => 0, invFun := fun _ => p, left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _ }⟩
  firstHomology x := by
    have := hg x
    rwa [show L.numComponents = 1 from hK] at this

end Canon.SeifertSurface
