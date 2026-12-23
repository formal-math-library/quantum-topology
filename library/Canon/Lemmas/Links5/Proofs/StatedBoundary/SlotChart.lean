/-
An embedded half plane inside the picture of a boundary relation.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.EndNormal.Coords

/-!
# The chart of a slot

A boundary relation of tangles given by bands is drawn in a map `ψ` of the half plane which is
injective on the standard half disc. A boundary relation of tangles given by framed curves needs an
open embedding of the half plane. It is got from `ψ` by changing both coordinates of the half plane
so that they stay in the half disc.

## Main results

* `Links5.isPositiveHalfPlaneChart`: an oriented half disc that is injective on the whole half plane
  is an open embedding.
* `Links5.exists_slotChart`: the open embedding, with prescribed coordinates near the boundary and
  far from it.
-/

noncomputable section

open Set Function Module Skein
open Canon.Skein (IsPositiveHalfPlaneChart)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- An oriented half disc that is injective on the whole half plane is an open embedding which
makes the standard frame positive. -/
theorem isPositiveHalfPlaneChart (hψ : IsOrientedHalfDisc o ψ) (hi : Injective ψ) :
    IsPositiveHalfPlaneChart o.toOther ψ := by
  refine ⟨.of_continuous_injective_isOpenMap hψ.1.continuous hi
    (isOpenMap_iff_nhds_le.2 fun x => ?_), hψ.1, fun p => ?_⟩
  · obtain ⟨Φ, hx, hΦ⟩ := hψ.isLocalDiffeomorphAt x
    rw [Filter.map_congr (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) hΦ), hΦ hx]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hx).ge
  · refine ((((Manifold.Orientation.preserves_toOther_iff _ _ ψ).2 hψ.2.1 p).2 fun i =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)).1 ?_)
    show Canon.IsPositiveFrame (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr _) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) _
    rw [← Module.Basis.orientation_reindex, Canon.Basis.isPositiveFrame_orientation,
      Module.Basis.det_reindex]
    rw [show (fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)) ∘
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis by funext i; simp]
    rw [Module.Basis.det_self]
    exact zero_lt_one

variable {κ₀ κ₁ : ℝ → ℝ}

/-- An increasing change of each coordinate of the plane is smooth, and its derivative has positive
determinant. -/
theorem contDiff_det_fderiv_pos (h₀ : ContDiff ℝ ∞ κ₀) (h₁ : ContDiff ℝ ∞ κ₁)
    (d₀ : ∀ x, 0 < deriv κ₀ x) (d₁ : ∀ y, 0 < deriv κ₁ y) :
    let Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => !₂[κ₀ (z 0), κ₁ (z 1)]
    ContDiff ℝ ∞ Ψ ∧ ∀ z, 0 < LinearMap.det (fderiv ℝ Ψ z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  intro Ψ
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [h₀.comp (contDiff_euclidean.1 contDiff_id 0),
      h₁.comp (contDiff_euclidean.1 contDiff_id 1)]
  refine ⟨hΨ, fun z => ?_⟩
  have hk (k : Fin 2) (κ : ℝ → ℝ) (h : ContDiff ℝ ∞ κ) (e : ∀ z, Ψ z k = κ (z k))
      (v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ Ψ z v k = deriv κ (z k) * v k := by
    have h1 := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp z
      (hΨ.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun z => (e z).symm)
    have h2 := (h.differentiable (by simp) (z k)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    simpa using congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique h2)
  rw [HalfPlaneBoundary.det_eq, hk 0 κ₀ h₀ fun _ => rfl, hk 0 κ₀ h₀ fun _ => rfl,
    hk 1 κ₁ h₁ fun _ => rfl, hk 1 κ₁ h₁ fun _ => rfl]
  simpa using mul_pos (d₀ (z 0)) (d₁ (z 1))

/-- An oriented half disc, after an increasing change of both coordinates of the half plane into
the standard half disc, is an open embedding. -/
theorem isPositiveHalfPlaneChart_comp (hψ : IsOrientedHalfDisc o ψ) (h₀ : ContDiff ℝ ∞ κ₀)
    (h₁ : ContDiff ℝ ∞ κ₁) (d₀ : ∀ x, 0 < deriv κ₀ x) (d₁ : ∀ y, 0 < deriv κ₁ y)
    (hz : κ₀ 0 = 0) (b₀ : ∀ x, κ₀ x < 3) (b₁ : ∀ y, |κ₁ y| < 3) :
    IsPositiveHalfPlaneChart o.toOther fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1))) := by
  obtain ⟨hΨ, hdet⟩ := contDiff_det_fderiv_pos h₀ h₁ d₀ d₁
  set χ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun p =>
    halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1))
  have hχ0 (p : EuclideanHalfSpace 2) : (χ p).1 0 = κ₀ (p.1 0) :=
    max_eq_left (hz.symm.trans_le ((strictMono_of_deriv_pos d₀).monotone p.2))
  have hχc : Continuous χ := continuous_halfPlanePt.comp
    ((h₀.continuous.comp ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).prodMk
      (h₁.continuous.comp ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val)))
  have hmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (χ ((𝓡∂ 2).symm y)) = !₂[κ₀ (y 0), κ₁ (y 1)] := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    ext k
    fin_cases k
    exacts [hχ0 x, rfl]
  have hχs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ :=
    Manifold.contMDiff_modelSpace_iff.2 (hΨ.contDiffOn.congr hmodel)
  have hχp : halfPlaneOrientation.Preserves halfPlaneOrientation χ :=
    (Manifold.Orientation.preserves_ofModel_iff _ hχc (hΨ.differentiable (by simp)) hmodel).2
      fun _ => hdet _
  have hχi : Injective χ := fun x y h => PuncturedHalfPlane.ext_val
    ((strictMono_of_deriv_pos d₀).injective (by rw [← hχ0, ← hχ0, h]))
    ((strictMono_of_deriv_pos d₁).injective (congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) h))
  have hinj : Injective (ψ ∘ χ) := fun x y h => hχi (hψ.2.2.1
    (halfPlanePt_mem_standardHalfDisc (b₀ _).le (b₁ _).le)
    (halfPlanePt_mem_standardHalfDisc (b₀ _).le (b₁ _).le) h)
  refine isPositiveHalfPlaneChart ⟨hψ.1.comp hχs, fun x => (hψ.2.1 _).comp (hχp x)
    (hψ.1.mdifferentiableAt (by simp)) (hχs.mdifferentiableAt (by simp)), hinj.injOn,
    fun x => (hψ.2.2.2 _).trans ?_⟩ hinj
  rw [hχ0]
  exact ⟨fun h => (strictMono_of_deriv_pos d₀).injective (h.trans hz.symm),
    fun h => (congrArg κ₀ h).trans hz⟩

/-- Inside the picture of a boundary relation there is an embedded half plane. Near the boundary,
and between the distances `1 / 256` and `1` from it, its coordinates are proportional to those of
the picture, up to a shift. -/
theorem exists_slotChart (hψ : IsOrientedHalfDisc o ψ) :
    ∃ κ₀ κ₁ : ℝ → ℝ, ContDiff ℝ ∞ κ₀ ∧ ContDiff ℝ ∞ κ₁ ∧ (∀ x, 0 < deriv κ₀ x) ∧
      (∀ y, 0 < deriv κ₁ y) ∧ (∀ x, κ₀ x < 3) ∧ (∀ y, |κ₁ y| < 3) ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 1024), κ₀ x = 384 * x) ∧
      (∀ x ∈ Icc (1 / 256 : ℝ) 1, κ₀ x = 3 / 2 + 7 / 8 * ((256 * x - 1) / 255)) ∧
      (∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), κ₁ y = 4 * y) ∧
      IsPositiveHalfPlaneChart o.toOther
        fun p => ψ (halfPlanePt (κ₀ (p.1 0)) (κ₁ (p.1 1))) := by
  obtain ⟨φ, hφ, dφ, e₀, e₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 1024) (b := 1 / 256) (by norm_num) (f₀ := fun x => 384 * x)
    (f₁ := fun x => 3 / 2 + 7 / 8 * ((256 * x - 1) / 255)) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (by fun_prop) (by fun_prop)
    (fun t _ => by
      rw [((hasDerivAt_id' t).const_mul (384 : ℝ)).deriv]
      norm_num)
    (fun t _ => by
      rw [(((((hasDerivAt_id' t).const_mul (256 : ℝ)).sub_const 1).div_const 255).const_mul
        (7 / 8 : ℝ) |>.const_add (3 / 2 : ℝ)).deriv]
      norm_num)
    (fun t ht => by linarith [ht.2])
  set s : ℝ → ℝ := scaledCompress 0 (5 / 6) (3 / 5)
  have hs : ContDiff ℝ ∞ s := contDiff_scaledCompress _ _ _
  have ds : ∀ t, 0 < deriv s t := deriv_scaledCompress_pos (by norm_num) (by norm_num)
  have bs (t : ℝ) : |s t| < 3 := by
    have h := abs_scaledCompress_sub_lt (m := 0) (w := 5 / 6) (ε := 3 / 5) (by norm_num)
      (by norm_num) t
    rw [sub_zero] at h
    exact h.trans_eq (by norm_num)
  have es (t : ℝ) (ht : |t| ≤ 5 / 2) : s t = t :=
    scaledCompress_of_abs_le (by norm_num) (by norm_num) (by rw [sub_zero]; linarith)
  have hd (κ : ℝ → ℝ) (hκ : ContDiff ℝ ∞ κ) (dκ : ∀ t, 0 < deriv κ t) (t : ℝ) :
      0 < deriv (s ∘ κ) t := by
    rw [deriv_comp t (hs.differentiable (by simp) _) (hκ.differentiable (by simp) _)]
    exact mul_pos (ds _) (dκ t)
  have h4 : ContDiff ℝ ∞ fun y : ℝ => 4 * y := by fun_prop
  have d4 (t : ℝ) : 0 < deriv (fun y : ℝ => 4 * y) t := by
    rw [((hasDerivAt_id' t).const_mul (4 : ℝ)).deriv]
    norm_num
  have hz (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / 1024)) : (s ∘ φ) x = 384 * x := by
    rw [comp_apply, e₀ x hx.2]
    exact es _ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨s ∘ φ, s ∘ fun y => 4 * y, hs.comp hφ, hs.comp h4, hd _ hφ dφ, hd _ h4 d4,
    fun x => (abs_lt.1 (bs _)).2, fun y => bs _, hz, fun x hx => ?_,
    fun y hy => es _ (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    isPositiveHalfPlaneChart_comp hψ (hs.comp hφ) (hs.comp h4) (hd _ hφ dφ) (hd _ h4 d4)
      ((hz 0 (by norm_num)).trans (mul_zero _)) (fun x => (abs_lt.1 (bs _)).2) fun y => bs _⟩
  rw [comp_apply, e₁ x hx.1]
  exact es _ (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)

end Links5
