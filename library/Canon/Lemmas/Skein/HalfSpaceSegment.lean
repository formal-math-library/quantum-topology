/-
Straight segments of the closed half-space of dimension three, and their parametrisations.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Ray
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Manifold.TangentSection

/-!
# Segments of the closed half-space

The closed half-space `EuclideanHalfSpace 3` is the set of points `(a, t, c)` of the Euclidean
space with `0 ≤ a`; its boundary is the plane `a = 0`.  This file studies the open segments
`Skein.HalfSpaceSegment.segment a c` of the points `(a, t, c)` with `0 < t < 1`, which are
parallel to the second axis.

* The curve `t ↦ (a, t, c)` is smooth, its velocity is the second vector of the standard basis,
  and for distinct values of `c` these curves together embed a disjoint union of intervals.
* A curve of the half-space which is differentiable as a curve of the manifold is
  differentiable as a curve of the Euclidean space, with the same derivative.
* Curves, smooth on `(0, 1)` with velocity nowhere zero, which together embed a disjoint union
  of copies of `(0, 1)` onto one segment all run along it the same way: their velocities are
  either all positive or all negative multiples of the second vector of the standard basis.

The file imports Mathlib and lemmas over Mathlib only.
-/

open Set Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Skein.HalfSpaceSegment

/-! ### Disjoint unions of copies of the interval `(0, 1)` -/

section Joint

variable {X : Type*} {k : ℕ}

/-- The range of the joint map of finitely many curves restricted to `(0, 1)` is the union of
the images of `(0, 1)`. -/
theorem range_joint (γ : Fin k → ℝ → X) :
    range (fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 p.2) = ⋃ i, γ i '' Ioo 0 1 := by
  ext x
  simp only [mem_range, Prod.exists, Subtype.exists, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨i, t, ht, rfl⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨i, t, ht, rfl⟩

/-- Running a curve backwards does not change the image of `(0, 1)`. -/
theorem image_flip (γ : ℝ → X) : (fun t => γ (1 - t)) '' Ioo 0 1 = γ '' Ioo 0 1 := by
  have h : (fun t => γ (1 - t)) = γ ∘ fun t => 1 - t := rfl
  rw [h, image_comp, image_const_sub_Ioo, sub_self, sub_zero]

variable [TopologicalSpace X]

/-- If finitely many curves together embed the disjoint union of copies of `(0, 1)`, so do the
same curves run backwards. -/
theorem isEmbedding_flip {γ : Fin k → ℝ → X}
    (hemb : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 p.2) :
    IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 (1 - p.2) := by
  have hmem : ∀ t : Ioo (0 : ℝ) 1, 1 - (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hc : Continuous fun p : Fin k × Ioo (0 : ℝ) 1 =>
      ((p.1, ⟨1 - (p.2 : ℝ), hmem p.2⟩) : Fin k × Ioo (0 : ℝ) 1) :=
    continuous_fst.prodMk ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hφ : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 =>
      ((p.1, ⟨1 - (p.2 : ℝ), hmem p.2⟩) : Fin k × Ioo (0 : ℝ) 1) :=
    Function.LeftInverse.isEmbedding (f := fun p : Fin k × Ioo (0 : ℝ) 1 =>
      ((p.1, ⟨1 - (p.2 : ℝ), hmem p.2⟩) : Fin k × Ioo (0 : ℝ) 1))
      (fun p => by ext <;> simp) hc hc
  exact hemb.comp hφ

/-- A disjoint union of copies of `(0, 1)` embedded with compact image is empty: there are no
copies. -/
theorem eq_zero_of_isCompact {γ : Fin k → ℝ → X}
    (hemb : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 p.2)
    (hc : IsCompact (⋃ i, γ i '' Ioo 0 1)) : k = 0 := by
  by_contra hk
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  rw [← range_joint, ← image_univ, ← hemb.isInducing.isCompact_iff] at hc
  have h1 : IsCompact ((fun p : Fin k × Ioo (0 : ℝ) 1 => (p.2 : ℝ)) '' univ) :=
    hc.image (continuous_subtype_val.comp continuous_snd)
  have h2 : (fun p : Fin k × Ioo (0 : ℝ) 1 => (p.2 : ℝ)) '' univ = Ioo 0 1 := by
    ext t
    simp only [image_univ, mem_range, Prod.exists, Subtype.exists, exists_prop, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, hk'⟩, h⟩⟩
  rw [h2] at h1
  have h3 := h1.isClosed.closure_eq
  rw [closure_Ioo (zero_ne_one' ℝ)] at h3
  have h4 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [h3] at h4
  exact lt_irrefl _ h4.1

/-- A joint embedding of copies of `(0, 1)` indexed by `Fin k`, written on the sigma type. -/
theorem isEmbedding_sigma {γ : Fin k → ℝ → X}
    (hemb : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 p.2) :
    IsEmbedding fun p : (Σ _ : Fin k, Ioo (0 : ℝ) 1) => γ p.1 p.2 := by
  have hφ : IsEmbedding fun p : (Σ _ : Fin k, Ioo (0 : ℝ) 1) => (p.1, p.2) :=
    Function.LeftInverse.isEmbedding
      (f := fun p : Fin k × Ioo (0 : ℝ) 1 => (⟨p.1, p.2⟩ : Σ _ : Fin k, Ioo (0 : ℝ) 1))
      (fun p => rfl) (continuous_prod_of_discrete_left.2 fun i =>
        continuous_sigmaMk (σ := fun _ : Fin k => Ioo (0 : ℝ) 1) (i := i))
      (continuous_sigma fun i => continuous_const.prodMk continuous_id)
  exact hemb.comp hφ

end Joint

/-! ### Curves run backwards -/

section Flip

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve smooth on `(0, 1)` is smooth on `(0, 1)` when run backwards. -/
theorem contMDiffOn_flip {γ : ℝ → M} (h : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => γ (1 - t)) (Ioo 0 1) :=
  h.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The velocity of a curve run backwards is the opposite of the velocity of the curve. -/
theorem mfderiv_flip {γ : ℝ → M} {t : ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (1 - t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => γ (1 - s)) t (1 : ℝ) = -mfderiv 𝓘(ℝ, ℝ) I γ (1 - t) (1 : ℝ) := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) t (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).const_sub 1)
  have hcomp := HasMFDerivAt.comp t h.hasMFDerivAt hf
  have h1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (γ (1 - t)) => L (1 : ℝ)) hcomp.mfderiv
  refine h1.trans ?_
  change mfderiv 𝓘(ℝ, ℝ) I γ (1 - t) (-(1 : ℝ)) = _
  exact map_neg _ _

end Flip

/-! ### Curves of the half-space -/

section Curve

variable {n : ℕ} [NeZero n]

/-- A curve of the half-space that is smooth as a curve of the Euclidean space is a smooth curve
of the half-space. -/
theorem contMDiff_of_contDiff_val {γ : ℝ → EuclideanHalfSpace n}
    (h : ContDiff ℝ ∞ fun t => (γ t).1) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ γ := by
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ n)).comp_contMDiff h.contMDiff
    fun t => ?_).congr fun t => ?_
  · exact ⟨γ t, rfl⟩
  · exact ((𝓡∂ n).left_inv (γ t)).symm

/-- A curve of the half-space has the manifold derivative `f'` at `t` exactly when the curve of
the Euclidean space under it has the derivative `f'` at `t`. -/
theorem hasMFDerivAt_iff_hasFDerivAt_val {γ : ℝ → EuclideanHalfSpace n} {t : ℝ}
    {f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)} :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ n) γ t f' ↔ HasFDerivAt (fun s => (γ s).1) f' t := by
  unfold HasMFDerivAt
  simp only [writtenInExtChartAt, extChartAt_self_eq, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    modelWithCornersEuclideanHalfSpace_toFun, modelWithCornersSelf_coe, range_id, id]
  constructor
  · intro h
    exact hasFDerivWithinAt_univ.1 h.2
  · intro h
    exact ⟨Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 h.continuousAt,
      hasFDerivWithinAt_univ.2 h⟩

end Curve

/-! ### The segments parallel to the second axis -/

/-- The closed half-space of dimension three is a Hausdorff space. -/
theorem t2Space_halfSpace : T2Space (EuclideanHalfSpace 3) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})

/-- The closed half-space of dimension three has a countable basis of open sets. -/
theorem secondCountableTopology_halfSpace : SecondCountableTopology (EuclideanHalfSpace 3) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})

/-- The point `(a, t, c)` of the closed half-space, for `0 ≤ a`. -/
def pt (a : ℝ≥0) (t c : ℝ) : EuclideanHalfSpace 3 :=
  ⟨!₂[(a : ℝ), t, c], by simp⟩

/-- The coordinates of the point `pt a t c`. -/
theorem pt_val (a : ℝ≥0) (t c : ℝ) : (pt a t c).1 = !₂[(a : ℝ), t, c] :=
  rfl

/-- The open segment of the points `(a, t, c)` with `0 < t < 1`. -/
def segment (a : ℝ≥0) (c : ℝ) : Set (EuclideanHalfSpace 3) :=
  (fun t => pt a t c) '' Ioo 0 1

/-- A point of the segment `segment a c` has first coordinate `a` and third coordinate `c`. -/
theorem val_of_mem_segment {a : ℝ≥0} {c : ℝ} {x : EuclideanHalfSpace 3} (hx : x ∈ segment a c) :
    x.1 0 = a ∧ x.1 2 = c := by
  obtain ⟨t, -, rfl⟩ := hx
  simp [pt_val]

/-- The point `(a, t, c)` lies on the boundary of the half-space exactly when `a = 0`. -/
theorem pt_mem_boundary_iff (a : ℝ≥0) (t c : ℝ) :
    pt a t c ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ a = 0 := by
  rw [Manifold.euclideanHalfSpace_mem_boundary_iff]
  simp [pt_val]

/-- The segment `segment 0 c` lies on the boundary of the half-space. -/
theorem segment_zero_subset_boundary (c : ℝ) :
    segment 0 c ⊆ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rintro x ⟨t, -, rfl⟩
  exact (pt_mem_boundary_iff 0 t c).2 rfl

/-- The curve `t ↦ (a, t, c)` is a smooth curve of the half-space. -/
theorem contMDiff_pt (a : ℝ≥0) (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun t => pt a t c := by
  refine contMDiff_of_contDiff_val ?_
  simp only [pt_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id
  · exact contDiff_const

/-- The segments are preconnected. -/
theorem isPreconnected_segment (a : ℝ≥0) (c : ℝ) : IsPreconnected (segment a c) :=
  isPreconnected_Ioo.image _ (contMDiff_pt a c).continuous.continuousOn

/-- The second vector of the standard basis, as a tangent vector of the half-space at `x`. -/
def e (x : EuclideanHalfSpace 3) : TangentSpace (𝓡∂ 3) x :=
  (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))

/-- The tangent vector `e x` is not zero. -/
theorem e_ne_zero (x : EuclideanHalfSpace 3) : e x ≠ 0 := by
  intro h
  have h1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at h1

/-- The ray of the second vector of the standard basis in the tangent space of the half-space at
`x`: the direction of increasing second coordinate. -/
def ray (x : EuclideanHalfSpace 3) : Module.Ray ℝ (TangentSpace (𝓡∂ 3) x) :=
  rayOfNeZero ℝ (e x) (e_ne_zero x)

/-- The ray `ray x` and its opposite are different. -/
theorem ray_ne_neg (x : EuclideanHalfSpace 3) : ray x ≠ -ray x :=
  Module.Ray.ne_neg_self _

/-- The ray of a positive multiple of `e x` is `ray x`, and the ray of a negative multiple is the
opposite ray. -/
theorem rayOfNeZero_smul_e {x : EuclideanHalfSpace 3} {r : ℝ} {v : TangentSpace (𝓡∂ 3) x}
    (hv : v ≠ 0) (h : v = r • e x) :
    (0 < r → rayOfNeZero ℝ v hv = ray x) ∧ (r < 0 → rayOfNeZero ℝ v hv = -ray x) := by
  subst h
  refine ⟨fun hr => (ray_eq_iff _ _).2 (SameRay.sameRay_pos_smul_left (e x) hr), fun hr => ?_⟩
  rw [ray, neg_rayOfNeZero, ray_eq_iff]
  have h1 : r • e x = (-r) • (-e x) := by rw [neg_smul_neg]
  rw [h1]
  exact SameRay.sameRay_pos_smul_left (-e x) (neg_pos.2 hr)

/-- The curve `t ↦ (a, t, c)` has, as a curve of the half-space, the velocity `e`. -/
theorem hasMFDerivAt_pt (a : ℝ≥0) (c t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => pt a s c) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) := by
  refine hasMFDerivAt_iff_hasFDerivAt_val.2 ?_
  have h : (fun s => (pt a s c).1) = fun s : ℝ =>
      !₂[(a : ℝ), 0, c] + s • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) := by
    funext s
    ext i
    fin_cases i <;> simp [pt_val]
  rw [h]
  have h1 := (((hasDerivAt_id t).smul_const
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))).const_add
      !₂[(a : ℝ), 0, c]).hasFDerivAt
  rw [one_smul] at h1
  exact h1

/-- The velocity at time `t` of the curve `s ↦ (a, s, c)` of the half-space is the vector `e` at
the point `(a, t, c)`. -/
theorem mfderiv_pt (a : ℝ≥0) (c t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => pt a s c) t (1 : ℝ) = e (pt a t c) := by
  rw [(hasMFDerivAt_pt a c t).mfderiv]
  change ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = EuclideanSpace.single 1 1
  simp

/-- For distinct heights `c i`, the curves `t ↦ (a, t, c i)` together embed the disjoint union of
copies of the interval `(0, 1)` in the half-space. -/
theorem isEmbedding_pt (a : ℝ≥0) {k : ℕ} {c : Fin k → ℝ} (hc : Function.Injective c) :
    IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => pt a p.2 (c p.1) := by
  have h1 : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => (c p.1, (p.2 : ℝ)) :=
    ((continuous_of_discreteTopology (f := c)).isClosedEmbedding hc).isEmbedding.prodMap
      IsEmbedding.subtypeVal
  have h2 : IsEmbedding fun q : ℝ × ℝ => pt a q.2 q.1 := by
    refine Function.LeftInverse.isEmbedding
      (f := fun x : EuclideanHalfSpace 3 => (x.1 2, x.1 1)) ?_ ?_ ?_
    · intro q
      simp [pt_val]
    · fun_prop
    · refine IsEmbedding.subtypeVal.continuous_iff.2 ?_
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_snd
      · exact continuous_fst
  exact h2.comp h1

/-- The union of the images of `(0, 1)` under the curves `t ↦ (a, t, c i)` is the union of the
segments. -/
theorem iUnion_image_pt (a : ℝ≥0) {k : ℕ} (c : Fin k → ℝ) :
    ⋃ i, (fun t => pt a t (c i)) '' Ioo 0 1 = ⋃ i, segment a (c i) :=
  rfl

/-! ### Parametrisations of one segment -/

/-- A curve of the half-space, differentiable at `t`, which near `t` keeps its first and third
coordinates constant: its second coordinate has a derivative `r` at `t`, and the velocity of the
curve is `r • e`. -/
theorem exists_mfderiv_eq_smul_e {γ : ℝ → EuclideanHalfSpace 3} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ t) {a c : ℝ}
    (h : ∀ᶠ s in 𝓝 t, (γ s).1 0 = a ∧ (γ s).1 2 = c) :
    ∃ r : ℝ, HasDerivAt (fun s => (γ s).1 1) r t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ t (1 : ℝ) = r • e (γ t) := by
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ t with hLdef
  have hL : HasFDerivAt (fun s => (γ s).1) L t :=
    hasMFDerivAt_iff_hasFDerivAt_val.1 hγ.hasMFDerivAt
  have hi : ∀ i : Fin 3, HasDerivAt (fun s => (γ s).1 i) (L 1 i) t := fun i => by
    have h1 := ((hasFDerivWithinAt_euclidean.1 hL.hasFDerivWithinAt i).hasFDerivAt
      Filter.univ_mem).hasDerivAt
    simpa using h1
  have h0 : L 1 0 = 0 :=
    (hi 0).unique ((hasDerivAt_const t a).congr_of_eventuallyEq (h.mono fun s hs => hs.1))
  have h2 : L 1 2 = 0 :=
    (hi 2).unique ((hasDerivAt_const t c).congr_of_eventuallyEq (h.mono fun s hs => hs.2))
  refine ⟨L 1 1, hi 1, ?_⟩
  change L 1 = L 1 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
  ext i
  fin_cases i <;> simp [h0, h2]

/-- **Curves along one segment all run the same way.**  Let finitely many curves, smooth on
`(0, 1)` with velocity nowhere zero there, together embed the disjoint union of copies of
`(0, 1)` onto the segment `segment a c`.  Then either every velocity is a positive multiple of
`e`, or every velocity is a negative multiple of `e`. -/
theorem forall_pos_or_forall_neg_of_param_segment {k : ℕ} {γ : Fin k → ℝ → EuclideanHalfSpace 3}
    {a : ℝ≥0} {c : ℝ} (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (γ i) (Ioo 0 1))
    (hemb : IsEmbedding fun p : Fin k × Ioo (0 : ℝ) 1 => γ p.1 p.2)
    (hU : ⋃ i, γ i '' Ioo 0 1 = segment a c)
    (hv : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (γ i) t (1 : ℝ) ≠ 0) :
    (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (γ i) t (1 : ℝ) = r • e (γ i t)) ∨
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, r < 0 ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (γ i) t (1 : ℝ) = r • e (γ i t) := by
  have hmem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ segment a c := fun i t ht => by
    rw [← hU]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩
  have hex : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, HasDerivAt (fun s => (γ i s).1 1) r t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (γ i) t (1 : ℝ) = r • e (γ i t) := fun i t ht =>
    exists_mfderiv_eq_smul_e
      (((hsm i).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp))
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => val_of_mem_segment (hmem i s hs))
  choose! f' hf' hmf using hex
  have hne : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f' i t ≠ 0 := fun i t ht h0 =>
    hv i t ht (by rw [hmf i t ht, h0, zero_smul])
  have hsign : ∀ i, (∀ t ∈ Ioo (0 : ℝ) 1, f' i t < 0) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f' i t :=
    fun i => hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo 0 1)
      (fun t ht => (hf' i t ht).hasDerivWithinAt) (hne i)
  have hpre : IsPreconnected (univ : Set (Fin k × Ioo (0 : ℝ) 1)) := by
    refine hemb.isInducing.isPreconnected_image.1 ?_
    rw [image_univ, range_joint, hU]
    exact isPreconnected_segment a c
  have hsub : ∀ i j : Fin k, i = j := fun i j =>
    hpre.constant (f := Prod.fst) continuous_fst.continuousOn
      (x := (i, ⟨1 / 2, by norm_num⟩)) (y := (j, ⟨1 / 2, by norm_num⟩)) (mem_univ _) (mem_univ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl fun i => i.elim0
  · rcases hsign ⟨0, hk⟩ with h | h
    · exact Or.inr fun i t ht => ⟨f' i t, by rw [hsub i ⟨0, hk⟩]; exact h t ht, hmf i t ht⟩
    · exact Or.inl fun i t ht => ⟨f' i t, by rw [hsub i ⟨0, hk⟩]; exact h t ht, hmf i t ht⟩

end Skein.HalfSpaceSegment
