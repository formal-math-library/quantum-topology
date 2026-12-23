/-
Arcs of the closed half-plane that are graphs over the boundary line: smoothness, velocities,
transversality to the boundary, shears and translations of the half-plane.
-/
import Canon.Manifold.PointsInward
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.SurfaceDiagram.PuncturedPlane
import Canon.Lemmas.Skein.ArcTangle

/-!
# Arcs of the half-plane that are graphs over the boundary line

The closed half-plane `EuclideanHalfSpace 2` consists of the points `(x₀, x₁)` with `0 ≤ x₀`; its
boundary is the line `x₀ = 0`.  This file studies the arcs that are graphs `x₀ = f x₁` over a
segment `a ≤ x₁ ≤ b` of the boundary line, for a function `f` that is nowhere negative on the
segment.  The facts are stated without the notions of relative multicurves, for which they
provide examples.

## Main definitions

* `Surface.HalfPlaneArcs.bpt u`: the boundary point `(0, u)`.
* `Surface.HalfPlaneArcs.graphOn f a b`: the part of the graph `x₀ = f x₁` over `a ≤ x₁ ≤ b`.
* `Surface.HalfPlaneArcs.graphCurve f a b`: its parametrisation by `[0, 1]`.
* `Surface.HalfPlaneArcs.arch a b h`: the arch `x₀ = h (x₁ - a) (b - x₁)` over `a ≤ x₁ ≤ b`.

## Main results

* `Surface.HalfPlaneArcs.hasDerivWithinAt_val_apply`: the coordinates of the velocity of a curve
  of the half-plane are the derivatives of its coordinates.
* `Surface.HalfPlaneArcs.mem_boundaryTangentSpace_iff`: at a boundary point the vectors tangent
  to the boundary are those whose first coordinate vanishes.
* `Surface.HalfPlaneArcs.contMDiffOn_graphCurve`, `mfderivWithin_graphCurve_ne_zero`,
  `graphCurve_mem_boundary_iff`, `mfderivWithin_graphCurve_mem_boundaryTangentSpace_iff`: the
  curve `graphCurve f a b` is smooth with nonzero velocity, meets the boundary where `f`
  vanishes, and its velocity there is tangent to the boundary exactly when the derivative of `f`
  vanishes.
* `Surface.HalfPlaneArcs.shear_one_image_graphOn`, `slide_one_image_arch`: the images of graphs
  under the shears of the half-plane and of arches under the translations along the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace HalfPlaneArcs

open Skein.SurfaceDiagram

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-! ### Points, coordinates and velocities -/

/-- The point `(0, u)` of the boundary line of the closed half-plane. -/
def bpt (u : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[0, u], by simp⟩

/-- The first coordinate of a point of the boundary line vanishes. -/
theorem bpt_val_zero (u : ℝ) : (bpt u).1 0 = 0 :=
  rfl

/-- The second coordinate of the boundary point `(0, u)`. -/
theorem bpt_val_one (u : ℝ) : (bpt u).1 1 = u :=
  rfl

/-- The points `(0, u)` lie on the boundary of the half-plane. -/
theorem bpt_mem_boundary (u : ℝ) : bpt u ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
  (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 rfl

/-- The boundary points `(0, u)` are distinct for distinct `u`. -/
theorem bpt_injective : Function.Injective bpt := fun u u' h => by
  have := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  exact this

/-- A point of the half-plane is determined by its two coordinates. -/
theorem ext_val {x y : EuclideanHalfSpace 2} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) :
    x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The coordinate functions of the half-plane are continuous. -/
theorem continuous_val_apply (i : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- The velocity within a set of times of a curve of the half-plane: its coordinates are the
derivatives within that set of the coordinates of the curve. -/
theorem hasDerivWithinAt_val_apply {γ : ℝ → EuclideanHalfSpace 2} {s : Set ℝ} {t : ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t) (i : Fin 2) :
    HasDerivWithinAt (fun t => (γ t).val i)
      ((mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)).ofLp i) s t := by
  have key : ∀ f' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt (fun t => (γ t).val) f' s t →
        HasDerivWithinAt (fun t => (γ t).val i) (f' 1 i) s t := fun f' hf' =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      t hf').hasDerivWithinAt
  have h1 := h.hasMFDerivWithinAt.2
  have hs : (extChartAt 𝓘(ℝ, ℝ) t).symm ⁻¹' s ∩ range 𝓘(ℝ, ℝ) = s := by
    simp only [modelWithCornersSelf_coe, range_id, inter_univ]
    rfl
  rw [hs] at h1
  exact key _ h1

/-- At a boundary point of the half-plane, the vectors tangent to the boundary are those whose
first coordinate vanishes. -/
theorem mem_boundaryTangentSpace_iff {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x ↔ v 0 = 0 := by
  constructor
  · intro hv
    let ℓ : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
    have hle : Manifold.boundaryTangentSpace (𝓡∂ 2) x ≤ LinearMap.ker ℓ := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨ε, hε, p, hp, hpb, -, rfl⟩
      have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) p (Ioo (-ε) ε) 0 :=
        (hp 0 h0).mdifferentiableWithinAt (by simp)
      have h1 := hasDerivWithinAt_val_apply hmd 0
      rw [mfderivWithin_of_isOpen (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (f := p) isOpen_Ioo h0] at h1
      have h2 : HasDerivWithinAt (fun t => (p t).val 0) 0 (Ioo (-ε) ε) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ioo (-ε) ε) (0 : ℝ)).congr
          (fun t ht => (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hpb t ht))
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).1 (hpb 0 h0))
      exact (isOpen_Ioo.uniqueDiffWithinAt h0).eq_deriv _ h1 h2
    exact hle hv
  · intro hv
    exact Submodule.subset_span (Manifold.exists_boundary_path hx hv)

/-- At a point of the half-plane that is not on the boundary, no vector except zero is tangent to
the boundary. -/
theorem boundaryTangentSpace_eq_bot {x : EuclideanHalfSpace 2}
    (hx : x ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    Manifold.boundaryTangentSpace (𝓡∂ 2) x = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro v ⟨ε, hε, p, -, hpb, hp0, -⟩
  exact absurd (hp0 ▸ hpb 0 ⟨by linarith, hε⟩) hx

/-- A boundary point of the half-plane is the point `(0, u)` for its second coordinate `u`. -/
theorem eq_bpt_of_mem_boundary {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : x = bpt (x.1 1) :=
  ext_val ((Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hx) rfl

/-! ### Graphs over the boundary line -/

/-- The curve `t ↦ (f (a + (b - a) t), a + (b - a) t)` of the closed half-plane, which for
`t ∈ [0, 1]` runs along the graph `x₀ = f x₁` from `x₁ = a` to `x₁ = b`.  Where `f` is negative
the first coordinate is replaced by `0`, so that the curve stays in the half-plane. -/
def graphCurve (f : ℝ → ℝ) (a b t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max (f (a + (b - a) * t)) 0, a + (b - a) * t], by simp⟩

/-- The part of the graph `x₀ = f x₁` over the segment `a ≤ x₁ ≤ b` of the boundary line. -/
def graphOn (f : ℝ → ℝ) (a b : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc a b ∧ x.1 0 = f (x.1 1)}

section Graph

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The first coordinate of `graphCurve f a b t`. -/
theorem graphCurve_val_zero (f : ℝ → ℝ) (a b t : ℝ) :
    (graphCurve f a b t).val 0 = max (f (a + (b - a) * t)) 0 :=
  rfl

/-- The second coordinate of `graphCurve f a b t`. -/
theorem graphCurve_val_one (f : ℝ → ℝ) (a b t : ℝ) :
    (graphCurve f a b t).val 1 = a + (b - a) * t :=
  rfl

/-- For `t ∈ [0, 1]` the point `a + (b - a) t` lies in `[a, b]`. -/
theorem add_mul_mem_Icc (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Icc a b := by
  have h1 : 0 ≤ (b - a) * t := mul_nonneg (by linarith) ht.1
  have h2 : (b - a) * t ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left ht.2 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- For `t ∈ (0, 1)` the point `a + (b - a) t` lies in `(a, b)`. -/
theorem add_mul_mem_Ioo (hab : a < b) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    a + (b - a) * t ∈ Ioo a b := by
  have h1 : 0 < (b - a) * t := mul_pos (by linarith) ht.1
  have h2 : (b - a) * t < (b - a) * 1 := mul_lt_mul_of_pos_left ht.2 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The curve `graphCurve f a b` starts at the point `(0, a)` when `f a = 0`. -/
theorem graphCurve_zero (ha : f a = 0) : graphCurve f a b 0 = bpt a :=
  ext_val (by simp [graphCurve_val_zero, ha, bpt_val_zero])
    (by simp [graphCurve_val_one, bpt_val_one])

/-- The curve `graphCurve f a b` ends at the point `(0, b)` when `f b = 0`. -/
theorem graphCurve_one (hb : f b = 0) : graphCurve f a b 1 = bpt b :=
  ext_val (by simp [graphCurve_val_zero, hb, bpt_val_zero])
    (by simp [graphCurve_val_one, bpt_val_one])

/-- The curve `graphCurve f a b` is injective when `a ≠ b`. -/
theorem injective_graphCurve (hab : a ≠ b) : Function.Injective (graphCurve f a b) := by
  intro t t' h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h
  simp only [graphCurve_val_one] at h1
  have h2 : (b - a) * t = (b - a) * t' := by linarith
  exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hab)) h2

/-- The curve `graphCurve f a b` maps `[0, 1]` onto the graph of `f` over `[a, b]`, when `f`
is nowhere negative on `[a, b]`. -/
theorem graphCurve_image (hab : a < b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    graphCurve f a b '' Icc 0 1 = graphOn f a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hm := add_mul_mem_Icc hab.le ht
    exact ⟨hm, by rw [graphCurve_val_zero, graphCurve_val_one, max_eq_left (h0 _ hm)]⟩
  · rintro ⟨hx, hx0⟩
    have hba : 0 < b - a := by linarith
    have e : a + (b - a) * ((x.1 1 - a) / (b - a)) = x.1 1 := by
      field_simp
      ring
    refine ⟨(x.1 1 - a) / (b - a), ⟨div_nonneg (by linarith [hx.1]) hba.le, ?_⟩, ext_val ?_ ?_⟩
    · rw [div_le_one hba]
      linarith [hx.2]
    · rw [graphCurve_val_zero, e, max_eq_left (h0 _ hx), hx0]
    · rw [graphCurve_val_one, e]

/-- The curve `graphCurve f a b` is smooth on `[0, 1]` when `f` is smooth and nowhere negative
on `[a, b]`. -/
theorem contMDiffOn_graphCurve (hf : ContDiff ℝ ∞ f) (hab : a ≤ b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (graphCurve f a b) (Icc 0 1) := by
  apply Manifold.contMDiffOn_of_model_comp
  rw [contMDiffOn_iff_contDiffOn]
  have h : ContDiff ℝ ∞
      (fun t : ℝ => (!₂[f (a + (b - a) * t), a + (b - a) * t] : EuclideanSpace ℝ (Fin 2))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun t : ℝ => f (a + (b - a) * t)
      exact hf.comp (by fun_prop)
    · show ContDiff ℝ ∞ fun t : ℝ => a + (b - a) * t
      fun_prop
  refine h.contDiffOn.congr fun t ht => ?_
  simp [graphCurve, max_eq_left (h0 _ (add_mul_mem_Icc hab ht))]

/-- The second coordinate of the velocity of `graphCurve f a b` is `b - a`. -/
theorem mfderivWithin_graphCurve_apply_one (hf : ContDiff ℝ ∞ f) (hab : a ≤ b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)).ofLp 1 = b - a := by
  have hd := (contMDiffOn_graphCurve hf hab h0).mdifferentiableOn (by simp) t ht
  have h1 := hasDerivWithinAt_val_apply hd 1
  have h2 : HasDerivWithinAt (fun t => (graphCurve f a b t).val 1) (b - a) (Icc 0 1) t := by
    have : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
      simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    exact this.hasDerivWithinAt
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2

/-- The first coordinate of the velocity of `graphCurve f a b` is `(b - a) f'`. -/
theorem mfderivWithin_graphCurve_apply_zero (hf : ContDiff ℝ ∞ f) (hab : a ≤ b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)).ofLp 0 = deriv f (a + (b - a) * t) * (b - a) := by
  have hd := (contMDiffOn_graphCurve hf hab h0).mdifferentiableOn (by simp) t ht
  have h1 := hasDerivWithinAt_val_apply hd 0
  have h2 : HasDerivWithinAt (fun t => (graphCurve f a b t).val 0)
      (deriv f (a + (b - a) * t) * (b - a)) (Icc 0 1) t := by
    have hin : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
      simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    have hout : HasDerivAt f (deriv f (a + (b - a) * t)) (a + (b - a) * t) :=
      ((hf.differentiable (by simp)) _).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ => f (a + (b - a) * t))
        (deriv f (a + (b - a) * t) * (b - a)) t := hout.comp t hin
    refine hc.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · rw [graphCurve_val_zero, max_eq_left (h0 _ (add_mul_mem_Icc hab hs))]
    · rw [graphCurve_val_zero, max_eq_left (h0 _ (add_mul_mem_Icc hab ht))]
  exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2

/-- A function that is positive inside `[a, b]` and vanishes at `a` and `b` is nowhere negative
on `[a, b]`. -/
theorem nonneg_of_pos (hpos : ∀ x ∈ Ioo a b, 0 < f x) (ha : f a = 0) (hb : f b = 0) :
    ∀ x ∈ Icc a b, 0 ≤ f x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · exact ha.ge
  rcases eq_or_lt_of_le hx.2 with rfl | h2
  · exact hb.ge
  exact (hpos x ⟨h1, h2⟩).le

/-- The velocity of the curve `graphCurve f a b` vanishes nowhere on `[0, 1]` when `a < b`. -/
theorem mfderivWithin_graphCurve_ne_zero (hf : ContDiff ℝ ∞ f) (hab : a < b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) t ≠ 0 := by
  intro hzero
  have h1 := mfderivWithin_graphCurve_apply_one hf hab.le h0 ht
  rw [hzero] at h1
  exact sub_ne_zero.2 hab.ne' h1.symm

/-- A point of the curve `graphCurve f a b` with parameter in `[0, 1]` lies on the boundary of
the half-plane exactly when `f` vanishes there. -/
theorem graphCurve_mem_boundary_iff_eq_zero (hab : a ≤ b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    graphCurve f a b t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ f (a + (b - a) * t) = 0 := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff, graphCurve_val_zero,
    max_eq_left (h0 _ (add_mul_mem_Icc hab ht))]

/-- When `f` is positive inside `[a, b]` and vanishes at `a` and `b`, the curve
`graphCurve f a b` meets the boundary of the half-plane exactly at the parameters `0` and `1`. -/
theorem graphCurve_mem_boundary_iff (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x) (ha : f a = 0)
    (hb : f b = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    graphCurve f a b t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 := by
  rw [graphCurve_mem_boundary_iff_eq_zero hab.le (nonneg_of_pos hpos ha hb) ht]
  constructor
  · intro hft
    by_contra hne
    push Not at hne
    exact (hpos _ (add_mul_mem_Ioo hab ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht.2 hne.2⟩)).ne' hft
  · rintro (rfl | rfl)
    · simpa using ha
    · simpa using hb

/-- At a point of the curve `graphCurve f a b` on the boundary of the half-plane, the velocity
of the curve is tangent to the boundary exactly when the derivative of `f` vanishes there. -/
theorem mfderivWithin_graphCurve_mem_boundaryTangentSpace_iff (hf : ContDiff ℝ ∞ f) (hab : a < b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hbd : graphCurve f a b t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) t (1 : ℝ) ∈
        Manifold.boundaryTangentSpace (𝓡∂ 2) (graphCurve f a b t) ↔
      deriv f (a + (b - a) * t) = 0 := by
  refine (mem_boundaryTangentSpace_iff hbd _).trans ?_
  rw [mfderivWithin_graphCurve_apply_zero hf hab.le h0 ht, mul_eq_zero,
    or_iff_left (sub_ne_zero.2 hab.ne')]

/-- **The arc over a segment.**  Let `f` be a smooth function that is positive inside `[a, b]`,
vanishes at `a` and at `b`, and has nonzero derivative there.  Then the curve `graphCurve f a b`
is smooth on `[0, 1]` with nowhere vanishing velocity, is injective there, meets the boundary of
the half-plane exactly at the parameters `0` and `1`, and its velocity at these two parameters
is not tangent to the boundary. -/
theorem graphCurve_spec (hf : ContDiff ℝ ∞ f) (hab : a < b) (hpos : ∀ x ∈ Ioo a b, 0 < f x)
    (ha : f a = 0) (hb : f b = 0) (hda : deriv f a ≠ 0) (hdb : deriv f b ≠ 0) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (graphCurve f a b) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) t ≠ 0) ∧
      InjOn (graphCurve f a b) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        graphCurve f a b t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ),
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (graphCurve f a b) (Icc 0 1) e (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2) (graphCurve f a b e) := by
  have h0 := nonneg_of_pos hpos ha hb
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
      graphCurve f a b t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1 :=
    fun t ht => graphCurve_mem_boundary_iff hab hpos ha hb ht
  refine ⟨contMDiffOn_graphCurve hf hab.le h0,
    fun t ht => mfderivWithin_graphCurve_ne_zero hf hab h0 ht,
    (injective_graphCurve hab.ne).injOn, hbd, ?_⟩
  intro e he hmem
  have he' : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hv := (mfderivWithin_graphCurve_mem_boundaryTangentSpace_iff hf hab h0 he'
    ((hbd e he').2 he)).1 hmem
  rcases he with rfl | rfl
  · exact hda (by simpa using hv)
  · exact hdb (by simpa using hv)

/-- The union of no closed curve and of the single arc `graphCurve f a b` is the graph of `f`
over `[a, b]`. -/
theorem iUnion_graphCurve_image (hab : a < b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    graphOn f a b = (⋃ i : Fin 0, (Fin.elim0 i : Set (EuclideanHalfSpace 2))) ∪
      ⋃ _ : Fin 1, graphCurve f a b '' Icc 0 1 := by
  rw [iUnion_of_empty, empty_union, iUnion_const, graphCurve_image hab h0]

/-- The set of the two ends of the single arc `graphCurve f a b`. -/
theorem setOf_graphCurve_ends (ha : f a = 0) (hb : f b = 0) :
    ({bpt a, bpt b} : Set (EuclideanHalfSpace 2)) =
      {x | ∃ _ : Fin 1, graphCurve f a b 0 = x ∨ graphCurve f a b 1 = x} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, exists_const,
    graphCurve_zero ha, graphCurve_one hb, eq_comm]

/-- The graph of a continuous function over a segment of the boundary line is closed. -/
theorem isClosed_graphOn (hf : Continuous f) : IsClosed (graphOn f a b) :=
  (isClosed_Icc.preimage (continuous_val_apply 1)).inter
    (isClosed_eq (continuous_val_apply 0) (hf.comp (continuous_val_apply 1)))

/-- The graph over `[a, b]` of a smooth function that is nowhere negative there is connected. -/
theorem isPreconnected_graphOn (hf : ContDiff ℝ ∞ f) (hab : a < b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) : IsPreconnected (graphOn f a b) := by
  rw [← graphCurve_image hab h0]
  exact isPreconnected_Icc.image _ (contMDiffOn_graphCurve hf hab.le h0).continuousOn

/-- The boundary point `(0, u)` lies on the graph of `f` over `[a, b]` exactly when `u` lies in
`[a, b]` and `f` vanishes at `u`. -/
theorem bpt_mem_graphOn_iff {u : ℝ} : bpt u ∈ graphOn f a b ↔ u ∈ Icc a b ∧ f u = 0 := by
  show (bpt u).1 1 ∈ Icc a b ∧ (bpt u).1 0 = f ((bpt u).1 1) ↔ _
  rw [bpt_val_one, bpt_val_zero, eq_comm]

/-- The points of the graph of `f` over `[a, b]` on the boundary of the half-plane are the
points `(0, u)` with `u` in `[a, b]` a zero of `f`. -/
theorem graphOn_inter_boundary (f : ℝ → ℝ) (a b : ℝ) :
    graphOn f a b ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) =
      bpt '' {u | u ∈ Icc a b ∧ f u = 0} := by
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    have e := eq_bpt_of_mem_boundary hxb
    rw [e] at hx
    exact ⟨x.1 1, bpt_mem_graphOn_iff.1 hx, e.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨bpt_mem_graphOn_iff.2 hu, bpt_mem_boundary u⟩

end Graph

/-- The union of a family of two sets. -/
theorem iUnion_fin_two {α : Type*} (s : Fin 2 → Set α) : (⋃ j, s j) = s 0 ∪ s 1 := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union]

/-! ### Shears and translations -/

/-- The first coordinate of the image of a point under a shear of the half-plane. -/
theorem shear_snd_val_zero (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (shear c (t, p)).2.1 0 = p.1 0 :=
  rfl

/-- The second coordinate of the image of a point under a shear of the half-plane. -/
theorem shear_snd_val_one (c t : ℝ) (p : EuclideanHalfSpace 2) :
    (shear c (t, p)).2.1 1 = p.1 1 + t * c * p.1 0 :=
  rfl

/-- The shearing isotopy starts at the identity. -/
theorem shear_zero (c : ℝ) (p : EuclideanHalfSpace 2) : shear c (0, p) = (0, p) :=
  Prod.ext rfl (ext_val (shear_snd_val_zero c 0 p) (by rw [shear_snd_val_one]; ring))

/-- The shearing isotopy fixes every point of the boundary of the half-plane at all times. -/
theorem shear_apply_of_mem_boundary (c t : ℝ) {p : EuclideanHalfSpace 2}
    (hp : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : shear c (t, p) = (t, p) :=
  shear_apply_of_apply_zero c t ((Manifold.mem_boundary_euclideanHalfSpace_iff p).1 hp)

/-- The time-one map of the shearing isotopy, `(x₀, x₁) ↦ (x₀, x₁ + c x₀)`, carries the graph
`x₀ = f x₁` over `[a, b]` onto the sheared graph `x₀ = f (x₁ - c x₀)`. -/
theorem shear_one_image_graphOn (f : ℝ → ℝ) (a b c : ℝ) :
    (fun p => (shear c (1, p)).2) '' graphOn f a b =
      {x | x.1 1 - c * x.1 0 ∈ Icc a b ∧ x.1 0 = f (x.1 1 - c * x.1 0)} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp0⟩, rfl⟩
    have e : (shear c (1, p)).2.1 1 - c * (shear c (1, p)).2.1 0 = p.1 1 := by
      rw [shear_snd_val_one, shear_snd_val_zero]
      ring
    show (shear c (1, p)).2.1 1 - c * (shear c (1, p)).2.1 0 ∈ Icc a b ∧
      (shear c (1, p)).2.1 0 = f ((shear c (1, p)).2.1 1 - c * (shear c (1, p)).2.1 0)
    rw [e, shear_snd_val_zero]
    exact ⟨hp1, hp0⟩
  · rintro ⟨h1, h0⟩
    refine ⟨⟨!₂[x.1 0, x.1 1 - c * x.1 0], by simpa using x.2⟩, ⟨h1, h0⟩, ext_val ?_ ?_⟩
    · rw [shear_snd_val_zero]
      rfl
    · rw [shear_snd_val_one]
      show x.1 1 - c * x.1 0 + 1 * c * x.1 0 = x.1 1
      ring

/-- The first coordinate of the image of a point under a translation along the boundary. -/
theorem slide_snd_val_zero (d t : ℝ) (p : EuclideanHalfSpace 2) :
    (slide !₂[0, d] (by simp) (t, p)).2.1 0 = p.1 0 := by
  show (p.1 + t • (!₂[0, d] : EuclideanSpace ℝ (Fin 2))) 0 = p.1 0
  simp

/-- The second coordinate of the image of a point under a translation along the boundary. -/
theorem slide_snd_val_one (d t : ℝ) (p : EuclideanHalfSpace 2) :
    (slide !₂[0, d] (by simp) (t, p)).2.1 1 = p.1 1 + t * d := by
  show (p.1 + t • (!₂[0, d] : EuclideanSpace ℝ (Fin 2))) 1 = p.1 1 + t * d
  simp

/-- The sliding isotopy starts at the identity. -/
theorem slide_zero (d : ℝ) (p : EuclideanHalfSpace 2) :
    slide !₂[0, d] (by simp) (0, p) = (0, p) :=
  Prod.ext rfl (ext_val (slide_snd_val_zero d 0 p) (by rw [slide_snd_val_one]; ring))

/-! ### Arches -/

/-- The arch `x₀ = h (x₁ - a) (b - x₁)` over the segment `a ≤ x₁ ≤ b` of the boundary line: for
`0 < h` and `a < b` it runs from `(0, a)` to `(0, b)` through the open half-plane. -/
def arch (a b h : ℝ) : Set (EuclideanHalfSpace 2) :=
  graphOn (fun x => h * ((x - a) * (b - x))) a b

section Arch

variable {a b h : ℝ}

/-- The points of the arch. -/
theorem mem_arch_iff {x : EuclideanHalfSpace 2} :
    x ∈ arch a b h ↔ x.1 1 ∈ Icc a b ∧ x.1 0 = h * ((x.1 1 - a) * (b - x.1 1)) :=
  Iff.rfl

/-- The derivative of the function `x ↦ h (x - a) (b - x)`. -/
theorem hasDerivAt_arch (a b h x : ℝ) :
    HasDerivAt (fun x => h * ((x - a) * (b - x))) (h * ((b - x) - (x - a))) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => b - x) (-1) x := (hasDerivAt_id x).const_sub b
  have h3 : HasDerivAt (fun x : ℝ => h * ((x - a) * (b - x)))
      (h * (1 * (b - x) + (x - a) * -1)) x := (h1.mul h2).const_mul h
  exact h3.congr_deriv (by ring)

/-- The function `x ↦ h (x - a) (b - x)` is smooth. -/
theorem contDiff_arch (a b h : ℝ) : ContDiff ℝ ∞ fun x : ℝ => h * ((x - a) * (b - x)) := by
  fun_prop

/-- The function `x ↦ h (x - a) (b - x)` is positive inside `[a, b]` when `0 < h`. -/
theorem arch_pos (hh : 0 < h) : ∀ x ∈ Ioo a b, 0 < h * ((x - a) * (b - x)) := fun x hx =>
  mul_pos hh (mul_pos (by linarith [hx.1]) (by linarith [hx.2]))

/-- The derivative of `x ↦ h (x - a) (b - x)` at `a` does not vanish when `a < b` and
`0 < h`. -/
theorem deriv_arch_left_ne_zero (hab : a < b) (hh : 0 < h) :
    deriv (fun x => h * ((x - a) * (b - x))) a ≠ 0 := by
  rw [(hasDerivAt_arch a b h a).deriv]
  have : 0 < h * (b - a - (a - a)) := mul_pos hh (by linarith)
  exact this.ne'

/-- The derivative of `x ↦ h (x - a) (b - x)` at `b` does not vanish when `a < b` and
`0 < h`. -/
theorem deriv_arch_right_ne_zero (hab : a < b) (hh : 0 < h) :
    deriv (fun x => h * ((x - a) * (b - x))) b ≠ 0 := by
  rw [(hasDerivAt_arch a b h b).deriv]
  have : h * (b - b - (b - a)) < 0 := mul_neg_of_pos_of_neg hh (by linarith)
  exact this.ne

/-- The left end `(0, a)` of the arch. -/
theorem bpt_left_mem_arch (hab : a ≤ b) : bpt a ∈ arch a b h :=
  bpt_mem_graphOn_iff.2 ⟨⟨le_rfl, hab⟩, by simp⟩

/-- The right end `(0, b)` of the arch. -/
theorem bpt_right_mem_arch (hab : a ≤ b) : bpt b ∈ arch a b h :=
  bpt_mem_graphOn_iff.2 ⟨⟨hab, le_rfl⟩, by simp⟩

/-- A boundary point `(0, u)` with `u` outside `[a, b]` does not lie on the arch. -/
theorem bpt_notMem_arch {u : ℝ} (hu : u ∉ Icc a b) : bpt u ∉ arch a b h := fun hmem =>
  hu (bpt_mem_graphOn_iff.1 hmem).1

/-- An arch is closed. -/
theorem isClosed_arch (a b h : ℝ) : IsClosed (arch a b h) :=
  isClosed_graphOn (contDiff_arch a b h).continuous

/-- An arch is connected. -/
theorem isPreconnected_arch (hab : a < b) (hh : 0 < h) : IsPreconnected (arch a b h) :=
  isPreconnected_graphOn (contDiff_arch a b h) hab
    (nonneg_of_pos (arch_pos hh) (by simp) (by simp))

/-- Arches over disjoint segments of the boundary line are disjoint. -/
theorem disjoint_arch_of_lt {a' b' h' : ℝ} (hba : b < a') :
    Disjoint (arch a b h) (arch a' b' h') := by
  rw [disjoint_left]
  rintro x ⟨hx, -⟩ ⟨hx', -⟩
  linarith [hx.2, hx'.1]

/-- The arch of height coefficient `1` over `[0, 3]` passes above the arch of height
coefficient `1` over `[1, 2]`: the two are disjoint. -/
theorem disjoint_arch_nested : Disjoint (arch 0 3 1) (arch 1 2 1) := by
  rw [disjoint_left]
  rintro x ⟨-, hx0⟩ ⟨-, hx0'⟩
  rw [hx0] at hx0'
  nlinarith

/-- The translation of the half-plane by `d` along its boundary, the time-one map of the sliding
isotopy, carries the arch over `[a, b]` onto the arch over `[a + d, b + d]`. -/
theorem slide_one_image_arch (a b h d : ℝ) :
    (fun p => (slide !₂[0, d] (by simp) (1, p)).2) '' arch a b h = arch (a + d) (b + d) h := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp1, hp0⟩, rfl⟩
    rw [mem_arch_iff, slide_snd_val_one, slide_snd_val_zero, hp0]
    refine ⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ?_⟩
    ring
  · rintro ⟨h1, h0⟩
    refine ⟨⟨!₂[x.1 0, x.1 1 - d], by simpa using x.2⟩, ⟨⟨?_, ?_⟩, ?_⟩, ext_val ?_ ?_⟩
    · show a ≤ x.1 1 - d
      linarith [h1.1]
    · show x.1 1 - d ≤ b
      linarith [h1.2]
    · show x.1 0 = h * ((x.1 1 - d - a) * (b - (x.1 1 - d)))
      rw [h0]
      ring
    · rw [slide_snd_val_zero]
      rfl
    · rw [slide_snd_val_one]
      show x.1 1 - d + 1 * d = x.1 1
      ring

/-- The top of the arch over `[a, b]`, the point `(h ((b - a) / 2)², (a + b) / 2)`, does not lie
on the sheared arch `x₀ = h (x₁ - c x₀ - a) (b - x₁ + c x₀)` when `c ≠ 0`, `0 < h` and
`a < b`. -/
theorem top_notMem_sheared_arch {c : ℝ} (hc : c ≠ 0) (hab : a < b) (hh : 0 < h)
    {x : EuclideanHalfSpace 2} (hx1 : x.1 1 = (a + b) / 2)
    (hx0 : x.1 0 = h * ((b - a) / 2) ^ 2) :
    ¬ (x.1 1 - c * x.1 0 ∈ Icc a b ∧
      x.1 0 = h * ((x.1 1 - c * x.1 0 - a) * (b - (x.1 1 - c * x.1 0)))) := by
  rintro ⟨-, h0⟩
  have hpos : 0 < x.1 0 := by
    rw [hx0]
    exact mul_pos hh (pow_pos (by linarith) 2)
  have e : h * (c * x.1 0) ^ 2 = 0 := by
    have e1 : h * ((x.1 1 - c * x.1 0 - a) * (b - (x.1 1 - c * x.1 0))) =
        h * ((b - a) / 2) ^ 2 - h * (c * x.1 0) ^ 2 := by
      rw [hx1]
      ring
    rw [e1, ← hx0] at h0
    linarith
  have hne : h * (c * x.1 0) ^ 2 ≠ 0 :=
    mul_ne_zero hh.ne' (pow_ne_zero 2 (mul_ne_zero hc hpos.ne'))
  exact hne e

/-- The top of the arch over `[a, b]` is a point of the arch. -/
theorem top_mem_arch (hab : a ≤ b) {x : EuclideanHalfSpace 2} (hx1 : x.1 1 = (a + b) / 2)
    (hx0 : x.1 0 = h * ((b - a) / 2) ^ 2) : x ∈ arch a b h := by
  rw [mem_arch_iff, hx1, hx0]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  ring

/-- The arc over `[a, b]` along an arch: the curve `graphCurve` of the function
`x ↦ h (x - a) (b - x)` is smooth on `[0, 1]` with nowhere vanishing velocity, is injective
there, meets the boundary of the half-plane exactly at the parameters `0` and `1`, and its
velocity at these two parameters is not tangent to the boundary. -/
theorem arch_spec (hab : a < b) (hh : 0 < h) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (graphCurve (fun x => h * ((x - a) * (b - x))) a b)
        (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (graphCurve (fun x => h * ((x - a) * (b - x))) a b) (Icc 0 1) t ≠ 0) ∧
      InjOn (graphCurve (fun x => h * ((x - a) * (b - x))) a b) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, graphCurve (fun x => h * ((x - a) * (b - x))) a b t ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ t = 0 ∨ t = 1) ∧
      ∀ e ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (graphCurve (fun x => h * ((x - a) * (b - x))) a b) (Icc 0 1) e (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2)
            (graphCurve (fun x => h * ((x - a) * (b - x))) a b e) :=
  graphCurve_spec (contDiff_arch a b h) hab (arch_pos hh) (by simp) (by simp)
    (deriv_arch_left_ne_zero hab hh) (deriv_arch_right_ne_zero hab hh)

/-- The arc along an arch covers the arch. -/
theorem graphCurve_image_arch (hab : a < b) (hh : 0 < h) :
    graphCurve (fun x => h * ((x - a) * (b - x))) a b '' Icc 0 1 = arch a b h :=
  graphCurve_image hab (nonneg_of_pos (arch_pos hh) (by simp) (by simp))

/-- The arc along an arch starts at the left end of the arch. -/
theorem graphCurve_arch_zero (a b h : ℝ) :
    graphCurve (fun x => h * ((x - a) * (b - x))) a b 0 = bpt a :=
  graphCurve_zero (by simp)

/-- The arc along an arch ends at the right end of the arch. -/
theorem graphCurve_arch_one (a b h : ℝ) :
    graphCurve (fun x => h * ((x - a) * (b - x))) a b 1 = bpt b :=
  graphCurve_one (by simp)

/-- The points of an arch on the boundary of the half-plane are its two ends. -/
theorem arch_inter_boundary (hab : a ≤ b) (hh : h ≠ 0) :
    arch a b h ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {bpt a, bpt b} := by
  rw [arch, graphOn_inter_boundary]
  ext x
  constructor
  · rintro ⟨u, ⟨-, hu⟩, rfl⟩
    rcases mul_eq_zero.1 hu with h0 | h0
    · exact absurd h0 hh
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (congrArg bpt (by linarith))
    · exact Or.inr (congrArg bpt (by linarith))
  · rintro (rfl | rfl)
    · exact ⟨a, ⟨⟨le_rfl, hab⟩, by simp⟩, rfl⟩
    · exact ⟨b, ⟨⟨hab, le_rfl⟩, by simp⟩, rfl⟩

end Arch

/-! ### Curves that touch the boundary, stop short of it, or come back to their start -/

/-- The derivative of `x ↦ (x (1 - x))²`, whose graph over `[0, 1]` touches the boundary line at
both ends. -/
theorem hasDerivAt_tangent (x : ℝ) :
    HasDerivAt (fun x : ℝ => (x * (1 - x)) ^ 2) (2 * (x * (1 - x)) * (1 - 2 * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - x) + x * -1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
  have h2 : HasDerivAt (fun x : ℝ => (x * (1 - x)) ^ 2)
      (2 * (x * (1 - x)) ^ (2 - 1) * (1 * (1 - x) + x * -1)) x := h1.pow 2
  exact h2.congr_deriv (by ring)

/-- The derivative of `x ↦ x² (1 - x²)`, whose graph over `[-1, 1]` runs from `(0, -1)` to
`(0, 1)` and touches the boundary line at `(0, 0)` on the way. -/
theorem hasDerivAt_doubleArch (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x ^ 2)) (2 * x - 4 * x ^ 3) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x ^ (2 - 1) * 1) x := (hasDerivAt_id x).pow 2
  have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x ^ (2 - 1) * 1)) x := h1.const_sub 1
  have h3 : HasDerivAt (fun x : ℝ => x ^ 2 * (1 - x ^ 2))
      (2 * x ^ (2 - 1) * 1 * (1 - x ^ 2) + x ^ 2 * -(2 * x ^ (2 - 1) * 1)) x := h1.mul h2
  exact h3.congr_deriv (by ring)

/-- The derivative of `x ↦ x (2 - x)`, whose graph over `[0, 1]` runs from the boundary point
`(0, 0)` to the interior point `(1, 1)`. -/
theorem hasDerivAt_halfArch (x : ℝ) : HasDerivAt (fun x : ℝ => x * (2 - x)) (2 - 2 * x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x * (2 - x)) (1 * (2 - x) + x * -1) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 2)
  exact h1.congr_deriv (by ring)

/-- The function `x ↦ x² (1 - x²)` is nowhere negative on `[-1, 1]`. -/
theorem doubleArch_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ x ^ 2 * (1 - x ^ 2) := fun x hx =>
  mul_nonneg (sq_nonneg x) (by nlinarith [hx.1, hx.2])

/-- The velocity of the curve `Skein.arch g`, `t ↦ (t (1 - t), g t)`, at each of its two ends is
not tangent to the boundary of the half-plane. -/
theorem mfderivWithin_arch_notMem_boundaryTangentSpace {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e : ℝ}
    (he : e ∈ ({0, 1} : Set ℝ)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Skein.arch g) (Icc 0 1) e (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (Skein.arch g e) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hbd : Skein.arch g e ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    (Skein.arch_mem_boundary_iff g he').2 he
  intro hmem
  have hv := (mem_boundaryTangentSpace_iff hbd _).1 hmem
  have hd := (Skein.contMDiffOn_arch hg).mdifferentiableOn (by simp) e he'
  have h1 := hasDerivWithinAt_val_apply hd 0
  have h2 : HasDerivWithinAt (fun t => (Skein.arch g t).val 0) (1 - 2 * e) (Icc 0 1) e := by
    have a1 : HasDerivAt (fun s : ℝ => s) 1 e := hasDerivAt_id' e
    have a2 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - e) + e * -1) e :=
      a1.mul (a1.const_sub 1)
    refine (a2.congr_deriv (by ring)).hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
      simp [Skein.arch_val_zero, max_eq_left this]
    · have : 0 ≤ e * (1 - e) := mul_nonneg he'.1 (by linarith [he'.2])
      simp [Skein.arch_val_zero, max_eq_left this]
  have h3 := (uniqueDiffOn_Icc zero_lt_one e he').eq_deriv _ h1 h2
  rw [h3] at hv
  rcases he with rfl | rfl <;> norm_num at hv

/-- The teardrop of the half-plane: the image of `[0, 1]` under the curve
`t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, which leaves the boundary point `(0, 0)`, runs through
the open half-plane and comes back to `(0, 0)`. -/
def teardrop : Set (EuclideanHalfSpace 2) :=
  Skein.arch Skein.teardropCoord '' Icc 0 1

/-- The points of the teardrop. -/
theorem mem_teardrop_iff {x : EuclideanHalfSpace 2} :
    x ∈ teardrop ↔
      ∃ t ∈ Icc (0 : ℝ) 1, x.1 0 = t * (1 - t) ∧ x.1 1 = t * (1 - t) * (1 - 2 * t) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    exact ⟨t, ht, by rw [Skein.arch_val_zero, max_eq_left this], rfl⟩
  · rintro ⟨t, ht, h0, h1⟩
    have : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    exact ⟨t, ht, ext_val (by rw [Skein.arch_val_zero, max_eq_left this, h0]) h1.symm⟩

/-- The teardrop meets the boundary of the half-plane in the point `(0, 0)` alone. -/
theorem teardrop_inter_boundary :
    teardrop ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {bpt 0} := by
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    obtain ⟨t, -, h0, h1⟩ := mem_teardrop_iff.1 hx
    have hx0 := (Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hxb
    rw [hx0] at h0
    rw [← h0, zero_mul] at h1
    exact ext_val hx0 h1
  · rintro rfl
    exact ⟨mem_teardrop_iff.2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [bpt_val_zero],
      by simp [bpt_val_one]⟩, bpt_mem_boundary 0⟩

end HalfPlaneArcs

end Surface
