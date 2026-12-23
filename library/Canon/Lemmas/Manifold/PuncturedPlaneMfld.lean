/-
The punctured plane as a smooth finitary manifold, and the four half-planes that cover it.
-/
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Lemmas.Covering.PuncturedPlane
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The punctured plane

`ℝ² ∖ 0` is a smooth manifold with a finite good cover by the four open half-planes of the
coordinate axes: a non-empty intersection of them is a half-plane or a quadrant, which is
diffeomorphic to `ℝ²` by the logarithm in the constrained coordinates.

## Main results

* `SmoothMfld.puncturedPlane`: the manifold.
* `SmoothMfld.halfPlaneEmbedding`: the four half-planes as images of embeddings of `ℝ²`; they
  cover the manifold and their derivatives have positive determinant.
* `SmoothMfld.not_simplyConnectedSpace_puncturedPlane`: it is not simply connected.
* `SmoothMfld.hasMFDerivAt_puncturedPlaneIncl`: the inclusion in `ℝ²` has the identity as derivative.
-/

open TopologicalSpace Topology Manifold CategoryTheory
open scoped ContDiff

noncomputable section

namespace SmoothMfld

/-- The Euclidean plane. -/
abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The open set `ℝ² ∖ 0`. -/
def planeMinusOrigin : Opens E₂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The points whose `i`-th coordinate has the sign `σ i`, for the `i` with `σ i ≠ 0`. -/
def signRegion (σ : Fin 2 → ℝ) : Opens E₂ :=
  ⟨⋂ i, ⋂ (_ : σ i ≠ 0), {x : E₂ | 0 < σ i * x i}, isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩

theorem mem_signRegion {σ : Fin 2 → ℝ} {x : E₂} :
    x ∈ signRegion σ ↔ ∀ i, σ i ≠ 0 → 0 < σ i * x i :=
  Set.mem_iInter₂

/-- The coordinates of `ℝ²` on a region: the logarithm where there is a sign, `c` times the
coordinate elsewhere. -/
def regionChart (σ c : Fin 2 → ℝ) (x : E₂) : E₂ :=
  WithLp.toLp 2 fun i => if σ i = 0 then c i * x i else Real.log (σ i * x i)

/-- The inverse of `regionChart`. -/
def regionParam (σ c : Fin 2 → ℝ) (a : E₂) : E₂ :=
  WithLp.toLp 2 fun i => if σ i = 0 then c i * a i else σ i * Real.exp (a i)

theorem regionParam_apply (σ c : Fin 2 → ℝ) (a : E₂) (i : Fin 2) :
    regionParam σ c a i = if σ i = 0 then c i * a i else σ i * Real.exp (a i) :=
  rfl

theorem regionChart_apply (σ c : Fin 2 → ℝ) (x : E₂) (i : Fin 2) :
    regionChart σ c x i = if σ i = 0 then c i * x i else Real.log (σ i * x i) :=
  rfl

theorem regionParam_mem {σ c : Fin 2 → ℝ} (hσ : ∀ i, σ i ≠ 0 → σ i * σ i = 1) (a : E₂) :
    regionParam σ c a ∈ signRegion σ := by
  refine mem_signRegion.2 fun i hi => ?_
  rw [regionParam_apply, if_neg hi, ← mul_assoc, hσ i hi, one_mul]
  exact Real.exp_pos _

theorem regionParam_regionChart {σ c : Fin 2 → ℝ} (hσ : ∀ i, σ i ≠ 0 → σ i * σ i = 1)
    (hc : ∀ i, c i * c i = 1) {x : E₂} (hx : x ∈ signRegion σ) :
    regionParam σ c (regionChart σ c x) = x := by
  ext i
  rw [regionParam_apply, regionChart_apply]
  split_ifs with h
  · rw [← mul_assoc, hc, one_mul]
  · rw [Real.exp_log (mem_signRegion.1 hx i h), ← mul_assoc, hσ i h, one_mul]

theorem regionChart_regionParam {σ c : Fin 2 → ℝ} (hσ : ∀ i, σ i ≠ 0 → σ i * σ i = 1)
    (hc : ∀ i, c i * c i = 1) (a : E₂) : regionChart σ c (regionParam σ c a) = a := by
  ext i
  rw [regionChart_apply, regionParam_apply]
  split_ifs with h
  · rw [← mul_assoc, hc, one_mul]
  · rw [← mul_assoc, hσ i h, one_mul, Real.log_exp]

theorem contDiff_regionParam (σ c : Fin 2 → ℝ) : ContDiff ℝ ∞ (regionParam σ c) := by
  refine contDiff_euclidean.2 fun i => ?_
  simp only [regionParam_apply]
  split_ifs
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  · exact contDiff_const.mul (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

theorem contDiffAt_regionChart {σ c : Fin 2 → ℝ} {x : E₂} (hx : x ∈ signRegion σ) :
    ContDiffAt ℝ ∞ (regionChart σ c) x := by
  refine contDiffAt_euclidean.2 fun i => ?_
  simp only [regionChart_apply]
  split_ifs with h
  · exact contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  · exact (Real.contDiffAt_log.2 (mem_signRegion.1 hx i h).ne').comp x
      (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt)

theorem signRegion_le {σ : Fin 2 → ℝ} (h : ∃ i, σ i ≠ 0) : signRegion σ ≤ planeMinusOrigin := by
  obtain ⟨i, hi⟩ := h
  intro x hx h0
  have := mem_signRegion.1 hx i hi
  rw [show x = 0 from h0] at this
  simp at this

/-- A region inside the punctured plane is diffeomorphic to `ℝ²`. -/
def regionDiffeomorph {σ c : Fin 2 → ℝ} (hσ : ∀ i, σ i ≠ 0 → σ i * σ i = 1)
    (hc : ∀ i, c i * c i = 1) (hne : ∃ i, σ i ≠ 0) (W : Opens planeMinusOrigin)
    (hW : ∀ x : planeMinusOrigin, x ∈ W ↔ (x : E₂) ∈ signRegion σ) :
    W ≃ₘ^∞⟮𝓘(ℝ, E₂), 𝓘(ℝ, E₂)⟯ E₂ where
  toFun w := regionChart σ c (w.1 : E₂)
  invFun a := ⟨⟨regionParam σ c a, signRegion_le hne (regionParam_mem hσ a)⟩,
    (hW _).2 (regionParam_mem hσ a)⟩
  left_inv w := Subtype.ext (Subtype.ext (regionParam_regionChart hσ hc ((hW w.1).1 w.2)))
  right_inv a := regionChart_regionParam hσ hc a
  contMDiff_toFun w :=
    ContMDiffAt.comp (g := regionChart σ c) (f := fun v : W => (v.1 : E₂)) w
      (contDiffAt_regionChart ((hW w.1).1 w.2)).contMDiffAt
      (contMDiff_subtype_val.comp contMDiff_subtype_val).contMDiffAt
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((ContMDiff.subtypeVal_comp_iff _ _).1 (contDiff_regionParam σ c).contMDiff)

/-- The sign `±1` named by a Boolean. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

/-- The open half-plane where the coordinate `i` has the sign `b`. -/
def halfPlane (p : Fin 2 × Bool) : Opens planeMinusOrigin :=
  ⟨{x | 0 < boolSign p.2 * (x : E₂) p.1}, isOpen_lt continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp continuous_subtype_val))⟩

theorem exists_mem_halfPlane (x : planeMinusOrigin) : ∃ p, x ∈ halfPlane p := by
  have hx : (x : E₂) ≠ 0 := x.2
  have h : ∃ i, (x : E₂) i ≠ 0 := by
    by_contra! h
    exact hx (PiLp.ext h)
  obtain ⟨i, hi⟩ := h
  rcases hi.lt_or_gt with h | h
  · exact ⟨(i, false), show 0 < boolSign false * (x : E₂) i by simpa [boolSign] using h⟩
  · exact ⟨(i, true), show 0 < boolSign true * (x : E₂) i by simpa [boolSign] using h⟩

theorem isFinitary_planeMinusOrigin : IsFinitary 2 planeMinusOrigin := by
  classical
  refine ⟨Fin 2 × Bool, inferInstance, halfPlane, eq_top_iff.2 fun x _ =>
    Opens.mem_iSup.2 (exists_mem_halfPlane x), fun S hS hne => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hS₀ := Opens.mem_finset_inf.1 hx₀
  let σ : Fin 2 → ℝ := fun i => if (i, true) ∈ S then 1 else if (i, false) ∈ S then -1 else 0
  have hσ : ∀ i, σ i ≠ 0 → σ i * σ i = 1 := by
    intro i hi
    simp only [σ] at hi ⊢
    split_ifs at hi ⊢ <;> first | exact absurd rfl hi | norm_num
  have hval : ∀ i b, (i, b) ∈ S → σ i = boolSign b := by
    intro i b h
    cases b
    · have hnot : (i, true) ∉ S := fun h' => by
        have h1 : 0 < boolSign true * (x₀ : E₂) i := hS₀ _ h'
        have h2 : 0 < boolSign false * (x₀ : E₂) i := hS₀ _ h
        simp [boolSign] at h1 h2
        linarith
      simp [σ, hnot, h, boolSign]
    · simp [σ, h, boolSign]
  have hzero : ∀ i, σ i ≠ 0 → ∃ b, (i, b) ∈ S := by
    intro i hi
    by_contra! h
    exact hi (by simp [σ, h true, h false])
  obtain ⟨⟨i₀, b₀⟩, h₀⟩ := hS
  refine ⟨regionDiffeomorph hσ (c := fun _ => 1) (fun _ => one_mul 1)
    ⟨i₀, hval i₀ b₀ h₀ ▸ (by cases b₀ <;> simp [boolSign])⟩ _ fun x => ?_⟩
  rw [Opens.mem_finset_inf, mem_signRegion]
  constructor
  · intro h i hi
    obtain ⟨b, hb⟩ := hzero i hi
    rw [hval i b hb]
    exact h _ hb
  · rintro h ⟨i, b⟩ hb
    have := h i (hval i b hb ▸ by cases b <;> simp [boolSign])
    rwa [hval i b hb] at this

/-- The punctured plane `ℝ² ∖ 0`. -/
def puncturedPlane : SmoothMfld 2 where
  carrier := planeMinusOrigin
  isFinitary := isFinitary_planeMinusOrigin

/-- The inclusion of the punctured plane in the plane. -/
def puncturedPlaneIncl (x : puncturedPlane.carrier) : E₂ :=
  (show planeMinusOrigin from x).1

/-- The inclusion has the identity as its derivative, the charts being its restrictions. -/
theorem hasMFDerivAt_puncturedPlaneIncl (x : puncturedPlane.carrier) :
    HasMFDerivAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) puncturedPlaneIncl x (ContinuousLinearMap.id ℝ E₂) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : ∀ᶠ y in 𝓝[Set.range (𝓘(ℝ, E₂) : E₂ → E₂)] extChartAt 𝓘(ℝ, E₂) x x,
      writtenInExtChartAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) x puncturedPlaneIncl y = y := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, E₂)) x] with y hy
    exact (extChartAt 𝓘(ℝ, E₂) x).right_inv hy
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin ⟨_, rfl⟩)

/-- The punctured plane is not simply connected. -/
theorem not_simplyConnectedSpace_puncturedPlane :
    ¬ SimplyConnectedSpace puncturedPlane.carrier := by
  intro h
  let e : puncturedPlane.carrier ≃ₜ (({0}ᶜ : Set ℂ)) :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun z => by
      change z ≠ 0 ↔ Complex.orthonormalBasisOneI.repr.symm z ≠ 0
      exact (LinearIsometryEquiv.map_eq_zero_iff _).not.symm
  exact Complex.not_simplyConnectedSpace_compl_zero
    e.toHomotopyEquiv.symm.simplyConnectedSpace

/-- The signs of a half-plane. -/
def halfPlaneSigns (p : Fin 2 × Bool) (i : Fin 2) : ℝ := if i = p.1 then boolSign p.2 else 0

/-- The factors that make the coordinates of a half-plane positively oriented. -/
def halfPlaneFactors (p : Fin 2 × Bool) (i : Fin 2) : ℝ := if i = p.1 then 1 else boolSign p.2

/-- The coordinates of a half-plane. -/
def halfPlaneChart (p : Fin 2 × Bool) :
    halfPlane p ≃ₘ^∞⟮𝓘(ℝ, E₂), 𝓘(ℝ, E₂)⟯ E₂ :=
  regionDiffeomorph (σ := halfPlaneSigns p) (c := halfPlaneFactors p)
    (fun i _ => by
      by_cases h : i = p.1
      · simpa [halfPlaneSigns, h] using boolSign_mul_self p.2
      · simp_all [halfPlaneSigns])
    (fun i => by
      by_cases h : i = p.1 <;> simp [halfPlaneFactors, h, boolSign_mul_self p.2])
    ⟨p.1, by cases h : p.2 <;> simp [halfPlaneSigns, boolSign, h]⟩ _
    fun x => by
      rw [mem_signRegion]
      constructor
      · intro hx i hi
        by_cases h : i = p.1
        · subst h; simp only [halfPlaneSigns, if_true]; exact hx
        · simp [halfPlaneSigns, h] at hi
      · intro hx
        have := hx p.1 (by cases h : p.2 <;> simp [halfPlaneSigns, boolSign, h])
        simp only [halfPlaneSigns, if_true] at this
        exact this

/-- A half-plane as an embedded copy of `ℝ²` in the punctured plane. -/
def halfPlaneEmbedding (p : Fin 2 × Bool) : SmoothMfld.euclidean 2 ⟶ puncturedPlane :=
  SmoothMfld.homMk (fun a => ((halfPlaneChart p).symm a).1)
    ((halfPlane p).isOpen.isOpenEmbedding_subtypeVal.comp
      (halfPlaneChart p).symm.toHomeomorph.isOpenEmbedding)
    fun a => ((halfPlaneChart p).symm.isLocalDiffeomorph a).comp _ _
      (FactorizationHomology.isLocalDiffeomorph_opens_val (halfPlane p) _)

/-- Every point of the punctured plane lies in one of the four half-planes. -/
theorem iUnion_range_halfPlaneEmbedding :
    ⋃ p, Set.range (⇑(halfPlaneEmbedding p) : E₂ → puncturedPlane.carrier) = Set.univ := by
  refine Set.iUnion_eq_univ_iff.2 fun x => ?_
  obtain ⟨p, hp⟩ := exists_mem_halfPlane x
  exact ⟨p, halfPlaneChart p ⟨x, hp⟩,
    congrArg Subtype.val ((halfPlaneChart p).symm_apply_apply ⟨x, hp⟩)⟩

/-- The derivatives of the embeddings of the half-planes have positive determinant. -/
theorem det_mfderiv_halfPlaneEmbedding_pos (p : Fin 2 × Bool) (a : E₂) :
    0 < (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (⇑(halfPlaneEmbedding p) : E₂ → puncturedPlane.carrier) a :
      E₂ →L[ℝ] E₂).det := by
  set f : E₂ → puncturedPlane.carrier := ⇑(halfPlaneEmbedding p)
  set σ := halfPlaneSigns p
  set c := halfPlaneFactors p
  let d : Fin 2 → ℝ := fun i => if σ i = 0 then c i else σ i * Real.exp (a i)
  let D : E₂ →L[ℝ] E₂ := (Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap
  have hD : HasFDerivAt (regionParam σ c) D a := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := a)
    simp only [regionParam_apply]
    split_ifs with h
    · refine (hcoord.const_mul (c i)).congr_fderiv ?_
      ext v
      simp [D, d, h, Matrix.mulVec_diagonal]
    · refine (hcoord.exp.const_mul (σ i)).congr_fderiv ?_
      ext v
      simp [D, d, h, Matrix.mulVec_diagonal, mul_assoc]
  have hmd : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) f a :=
    (halfPlaneEmbedding p).2.2.contMDiff.mdifferentiableAt (by simp)
  have hcomp := (hasMFDerivAt_puncturedPlaneIncl (f a)).comp a hmd.hasMFDerivAt
  have heq : (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) f a : E₂ →L[ℝ] E₂) = D := by
    refine Eq.trans ?_ (Eq.trans (hcomp.mfderiv.symm) ?_)
    · exact (ContinuousLinearMap.id_comp _).symm
    exact (hasMFDerivAt_iff_hasFDerivAt.2 hD).mfderiv
  rw [heq]
  show 0 < LinearMap.det (Matrix.toEuclideanLin (Matrix.diagonal d))
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal,
    Fin.prod_univ_two]
  obtain ⟨i, b⟩ := p
  have := Real.exp_pos (a i)
  fin_cases i <;> cases b <;>
    simp_all [d, σ, c, halfPlaneSigns, halfPlaneFactors, boolSign]

end SmoothMfld
