/-
Orientation-preserving charts of the bigon at its two edges.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Oriented charts of the strip

The bigon is the strip `[0, 1] × ℝ` with the product of the orientation of the segment by
increasing parameter and of the orientation of the line; this is the value of
`Skein.Bigon.orientation`, and the statements below are written with this value, so that this
file does not depend on the definitions of the bigon.
The boundary relations of its stated skein module are transported by orientation-preserving
charts of the strip at its boundary (`Skein.IsOrientedHalfDisc`), defined on the half-plane
`{x₀ ≥ 0}`.  This file gives such charts at the two edges.

The half-plane is the product of the half line and the line, and this splitting carries the
standard orientation of the half-plane to the product orientation.  A map
`(x₀, x₁) ↦ (φ x₀, g x₁)` from the half-plane to the strip is then a product of a map from the
half line to the segment and of a map of the line.  It preserves orientation where the
derivatives of `φ` and `g` are both positive, and also where both are negative.  At the right
end point of the segment Mathlib's preferred chart reverses the parameter; the lemmas on maps
from the half line to a segment take care of this.

## Main definitions

* `Skein.Bigon.halfPlaneSplit`: the half-plane as the product of the half line and the line.
* `Skein.Bigon.stripMap φ g`: the map `(x₀, x₁) ↦ (φ x₀, g x₁)` from the half-plane to the strip.
* `Skein.Bigon.leftChart a b`: the chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` at the left edge.
* `Skein.Bigon.rightChart a b`: the chart `(x₀, x₁) ↦ (1 / (1 + x₀), b - a x₁)` at the right
  edge.

## Main results

* `Skein.Bigon.preserves_halfPlaneSplit`: the splitting of the half-plane preserves orientation.
* `Skein.Bigon.preservesAt_stripMap_of_pos`, `Skein.Bigon.preservesAt_stripMap_of_neg`: the map
  `(x₀, x₁) ↦ (φ x₀, g x₁)` preserves orientation where `φ'` and `g'` have the same sign.
* `Skein.Bigon.preserves_projIcc_comp`: an increasing function with values in `(0, 1)` is an
  orientation-preserving map from the line to the segment.
* `Skein.Bigon.isOrientedHalfDisc_leftChart`, `Skein.Bigon.isOrientedHalfDisc_rightChart`: for
  `a > 0` the two charts are orientation-preserving charts of the bigon at its boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### The half-plane as a product -/

/-- The closed half-plane as the product of the half line and the line: the point `(x₀, x₁)`
goes to the pair of the point `x₀` of the half line and the number `x₁`. -/
def halfPlaneSplit (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 1 × ℝ :=
  (⟨WithLp.toLp 2 fun _ : Fin 1 => x.1 0, x.2⟩, x.1 1)

/-- The linear map `(u₀, u₁) ↦ (u₀, u₁)` from the plane to the product of two lines. -/
def halfPlaneSplitLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The values of the linear splitting of the plane. -/
theorem halfPlaneSplitLin_apply (u : EuclideanSpace ℝ (Fin 2)) :
    halfPlaneSplitLin u = (WithLp.toLp 2 fun _ : Fin 1 => u 0, u 1) := by
  refine Prod.ext ?_ rfl
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [halfPlaneSplitLin]

/-- The splitting of the half-plane is continuous. -/
theorem continuous_halfPlaneSplit : Continuous halfPlaneSplit := by
  unfold halfPlaneSplit
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop

/-- The differential of the splitting of the half-plane is the linear splitting of the plane, at
every point, boundary points included. -/
theorem hasMFDerivAt_halfPlaneSplit (x : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) halfPlaneSplit x halfPlaneSplitLin := by
  refine ⟨continuous_halfPlaneSplit.continuousAt, ?_⟩
  have key : ∀ q : EuclideanHalfSpace 2,
      writtenInExtChartAt (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) x halfPlaneSplit q.1 =
        halfPlaneSplitLin q.1 := by
    intro q
    rw [halfPlaneSplitLin_apply]
    simp only [writtenInExtChartAt, Function.comp_apply]
    have h1 : (extChartAt (𝓡∂ 2) x).symm q.1 = q := by
      have : q.1 = extChartAt (𝓡∂ 2) x q := by
        rw [extChartAt_self_apply]
        rfl
      rw [this]
      exact (extChartAt (𝓡∂ 2) x).left_inv (by simp [chartAt_self_eq])
    rw [h1, extChartAt_prod]
    simp only [PartialEquiv.prod_coe, extChartAt_self_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rfl
  refine halfPlaneSplitLin.hasFDerivAt.hasFDerivWithinAt.congr ?_ ?_
  · intro u hu
    obtain ⟨q, rfl⟩ := hu
    exact key q
  · exact key x

/-- The splitting of the half-plane is smooth. -/
theorem contMDiff_halfPlaneSplit :
    ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ halfPlaneSplit := by
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanHalfSpace 2 => z.val) := (𝓡∂ 2).contMDiff
  have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun z : EuclideanHalfSpace 2 => z.val 1) := by
    have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
        (fun v : EuclideanSpace ℝ (Fin 2) => v 1) := by
      rw [contMDiff_iff_contDiff]
      fun_prop
    exact h.comp h1
  have h3 : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞ (fun z : EuclideanHalfSpace 2 => (halfPlaneSplit z).1) := by
    rw [Manifold.contMDiff_modelSpace_iff]
    have h : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) =>
        (WithLp.toLp 2 fun _ : Fin 1 => u 0 : EuclideanSpace ℝ (Fin 1))) := by
      fun_prop
    refine h.contDiffOn.congr fun u hu => ?_
    obtain ⟨q, rfl⟩ := hu
    simp only [Function.comp_apply, ModelWithCorners.left_inv]
    rfl
  exact h3.prodMk h2

/-- The splitting of the half-plane carries the standard orientation of the half-plane to the
product of the orientation of the half line, by increasing coordinate, and of the orientation of
the line. -/
theorem preserves_halfPlaneSplit :
    halfPlaneOrientation.Preserves
      ((Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line).prod Manifold3.realLine)
      halfPlaneSplit := by
  intro x
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hF : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hn' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = 2 := by
    rw [Module.finrank_prod, hE, hF]
  let b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv
  have h0 : b' 0 = ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis 0, 0) :=
    Orientation.prod_reindex_finSumFinEquiv_zero _ _
  have h1 : b' 1 = (0, (Module.Basis.singleton (Fin 1) ℝ) 0) :=
    Orientation.prod_reindex_finSumFinEquiv_one _ _
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn'
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis b' ?_ ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · exact Orientation.prod_orientation_of_finrank_eq_one hE hF hn' _ _ b' h0 h1
  · rw [(hasMFDerivAt_halfPlaneSplit x).mfderiv]
    have h : (fun i => halfPlaneSplitLin ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = b' := by
      funext i
      fin_cases i
      · refine (halfPlaneSplitLin_apply _).trans (Eq.trans ?_ h0.symm)
        refine Prod.ext ?_ (by simp)
        ext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        simp
      · refine (halfPlaneSplitLin_apply _).trans (Eq.trans ?_ h1.symm)
        refine Prod.ext ?_ (by simp)
        ext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        simp
    change 0 < b'.det fun i => halfPlaneSplitLin ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)
    rw [h, Module.Basis.det_self]
    exact one_pos

/-! ### Maps from the half-plane to the strip -/

/-- The map from the half-plane to the strip given by a function `φ` of the first coordinate,
clamped to `[0, 1]`, and a function `g` of the second coordinate:
`(x₀, x₁) ↦ (φ x₀, g x₁)`. -/
def stripMap (φ g : ℝ → ℝ) (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (φ (x.1 0)), g (x.1 1))

/-- The map `(x₀, x₁) ↦ (φ x₀, g x₁)` from the half-plane to the strip is smooth when `φ` is
smooth on the half line, with values in `[0, 1]`, and `g` is smooth. -/
theorem contMDiff_stripMap {φ g : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ici 0))
    (h01 : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ℝ) 1) (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (stripMap φ g) := by
  have hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun p : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (φ (Manifold.halfLineCoord p))) :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
      (hφ.contMDiffOn.comp_contMDiff Manifold.contMDiff_halfLineCoord fun p => p.2)
      fun p => h01 _ p.2
  exact (hf.prodMap hg.contMDiff).comp contMDiff_halfPlaneSplit

/-- The map `(x₀, x₁) ↦ (φ x₀, g x₁)` from the half-plane to the strip preserves orientation at
every point where the derivatives of `φ` and of `g` are both positive. -/
theorem preservesAt_stripMap_of_pos {φ g : ℝ → ℝ} (h01 : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} {d c : ℝ} (hφ : HasDerivAt φ d (x.1 0))
    (hg : HasDerivAt g c (x.1 1)) (hd : 0 < d) (hc : 0 < c) :
    halfPlaneOrientation.PreservesAt (thickenedOrientation (Manifold.Orientation.icc 0 1))
      (stripMap φ g) x := by
  set f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun p =>
    projIcc (0 : ℝ) 1 zero_le_one (φ (Manifold.halfLineCoord p))
  have hf : ∀ p, (f p : ℝ) = φ (Manifold.halfLineCoord p) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (h01 _ p.2))
  have hφ' : HasDerivAt φ d (Manifold.halfLineCoord (halfPlaneSplit x).1) := hφ
  have h1 : (Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line).PreservesAt
      (Manifold.Orientation.icc 0 1) f (halfPlaneSplit x).1 :=
    Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hf hφ' hd
  have h2 : Manifold3.realLine.PreservesAt Manifold3.realLine g (halfPlaneSplit x).2 :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hg hc _
  have hfd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f (halfPlaneSplit x).1 :=
    Manifold.mdifferentiableAt_halfLine_icc hf hφ'
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (halfPlaneSplit x).2 :=
    hg.differentiableAt.mdifferentiableAt
  have h3 := Manifold.Orientation.PreservesAt.prodMap h1 h2 hfd hgd
  exact h3.comp (preserves_halfPlaneSplit x) (hfd.prodMap hgd)
    (hasMFDerivAt_halfPlaneSplit x).mdifferentiableAt

/-- The map `(x₀, x₁) ↦ (φ x₀, g x₁)` from the half-plane to the strip preserves orientation at
every point where the derivatives of `φ` and of `g` are both negative. -/
theorem preservesAt_stripMap_of_neg {φ g : ℝ → ℝ} (h01 : ∀ t, 0 ≤ t → φ t ∈ Icc (0 : ℝ) 1)
    {x : EuclideanHalfSpace 2} {d c : ℝ} (hφ : HasDerivAt φ d (x.1 0))
    (hg : HasDerivAt g c (x.1 1)) (hd : d < 0) (hc : c < 0) :
    halfPlaneOrientation.PreservesAt (thickenedOrientation (Manifold.Orientation.icc 0 1))
      (stripMap φ g) x := by
  set f : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun p =>
    projIcc (0 : ℝ) 1 zero_le_one (φ (Manifold.halfLineCoord p))
  have hf : ∀ p, (f p : ℝ) = φ (Manifold.halfLineCoord p) := fun p =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (h01 _ p.2))
  have hφ' : HasDerivAt φ d (Manifold.halfLineCoord (halfPlaneSplit x).1) := hφ
  have h1 : (Manifold.Orientation.ofModel (𝓡∂ 1) Manifold.Orientation.line).PreservesAt
      (-Manifold.Orientation.icc 0 1) f (halfPlaneSplit x).1 :=
    Manifold.Orientation.preservesAt_neg_icc_of_hasDerivAt_neg hf hφ' hd
  have h2 : Manifold3.realLine.PreservesAt (-Manifold3.realLine) g (halfPlaneSplit x).2 :=
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg hc _
  have hfd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) f (halfPlaneSplit x).1 :=
    Manifold.mdifferentiableAt_halfLine_icc hf hφ'
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (halfPlaneSplit x).2 :=
    hg.differentiableAt.mdifferentiableAt
  have h3 := Manifold.Orientation.PreservesAt.prodMap h1 h2 hfd hgd
  rw [Manifold.Orientation.neg_prod_neg] at h3
  exact h3.comp (preserves_halfPlaneSplit x) (hfd.prodMap hgd)
    (hasMFDerivAt_halfPlaneSplit x).mdifferentiableAt

/-! ### Maps from the line to the segment -/

/-- The differential of a map `t ↦ φ t` from the line to the segment `[0, 1]`, with values
in the open segment: in the chart of the segment it is the multiplication by the derivative of
`φ`. -/
theorem hasMFDerivAt_projIcc_comp {φ : ℝ → ℝ} (h01 : ∀ t, φ t ∈ Ioo (0 : ℝ) 1) {t d : ℝ}
    (hφ : HasDerivAt φ d t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ t)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (d • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  have hval : ∀ u, ((projIcc (0 : ℝ) 1 zero_le_one (φ u) : Icc (0 : ℝ) 1) : ℝ) = φ u := fun u =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 u)))
  have hlt : ((projIcc (0 : ℝ) 1 zero_le_one (φ t) : Icc (0 : ℝ) 1) : ℝ) < 1 := by
    rw [hval]
    exact (h01 t).2
  refine ⟨?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have : (Subtype.val ∘ fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ t)) = φ := funext hval
    rw [this]
    exact hφ.continuousAt
  · have key : ∀ u : ℝ, writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 1) t
        (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ t)) u =
          φ u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      intro u
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
        PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
      simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hlt, OpenPartialHomeomorph.extend,
        PartialEquiv.coe_trans, OpenPartialHomeomorph.toFun_eq_coe,
        ModelWithCorners.toPartialEquiv_coe, Function.comp_apply, IccLeftChart_apply]
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      show ((projIcc (0 : ℝ) 1 zero_le_one (φ u) : Icc (0 : ℝ) 1) : ℝ) - 0 = _
      rw [hval]
      simp
    have h1 : HasFDerivAt (fun u : ℝ => φ u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (d • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) t :=
      (hφ.smul_const _).hasFDerivAt
    exact h1.hasFDerivWithinAt.congr (fun u _ => key u) (key t)

/-- A smooth function on the line with values in the open segment `(0, 1)` and with positive
derivative, viewed as a map from the line to the segment `[0, 1]`, preserves orientation. -/
theorem preserves_projIcc_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h01 : ∀ t, φ t ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ t, 0 < deriv φ t) :
    Manifold3.realLine.Preserves (Manifold.Orientation.icc 0 1)
      (fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (φ t)) := by
  intro t
  have hder : HasDerivAt φ (deriv φ t) t :=
    (hφ.differentiable (by simp) t).hasDerivAt
  have hmf := hasMFDerivAt_projIcc_comp h01 hder
  have hlt : ((projIcc (0 : ℝ) 1 zero_le_one (φ t) : Icc (0 : ℝ) 1) : ℝ) < 1 := by
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (h01 t))]
    exact (h01 t).2
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (Module.finrank_self ℝ)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (Module.Basis.singleton (Fin 1) ℝ)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis rfl
    (Manifold.Orientation.icc_toFun_of_lt hlt) ?_
  have hdet : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (fun _ : Fin 1 =>
      (deriv φ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) =
        deriv φ t := by
    rw [Module.Basis.det_apply, Matrix.det_unique]
    simp [Module.Basis.toMatrix_apply]
  have hfun : (fun i : Fin 1 => ((1 : ℝ →L[ℝ] ℝ).smulRight
      (deriv φ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
        ((Module.Basis.singleton (Fin 1) ℝ) i)) = fun _ : Fin 1 =>
      (deriv φ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) := by
    funext i
    simp
  rw [hmf.mfderiv]
  change 0 < (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (fun i : Fin 1 =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      (deriv φ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
        ((Module.Basis.singleton (Fin 1) ℝ) i))
  rw [hfun, hdet]
  exact hd t

/-! ### The two charts -/

/-- The chart of the bigon at its left edge: `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)`.  It maps the
half-plane onto the strip without its right edge. -/
def leftChart (a b : ℝ) (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (x.1 0 / (1 + x.1 0)), a * x.1 1 + b)

/-- The chart of the bigon at its right edge: `(x₀, x₁) ↦ (1 / (1 + x₀), b - a x₁)`.  It maps
the half-plane onto the strip without its left edge. -/
def rightChart (a b : ℝ) (x : EuclideanHalfSpace 2) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (1 / (1 + x.1 0)), b - a * x.1 1)

/-- On the half line the function `t ↦ t / (1 + t)` has values in `[0, 1]`. -/
theorem div_one_add_mem_Icc {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- On the half line the function `t ↦ 1 / (1 + t)` has values in `[0, 1]`. -/
theorem one_div_one_add_mem_Icc {t : ℝ} (ht : 0 ≤ t) : 1 / (1 + t) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- The first coordinate of the image of a point under the left chart. -/
theorem leftChart_fst_coe (a b : ℝ) (x : EuclideanHalfSpace 2) :
    ((leftChart a b x).1 : ℝ) = x.1 0 / (1 + x.1 0) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (div_one_add_mem_Icc x.2))

/-- The first coordinate of the image of a point under the right chart. -/
theorem rightChart_fst_coe (a b : ℝ) (x : EuclideanHalfSpace 2) :
    ((rightChart a b x).1 : ℝ) = 1 / (1 + x.1 0) :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (one_div_one_add_mem_Icc x.2))

/-- For `a > 0` the map `(x₀, x₁) ↦ (x₀ / (1 + x₀), a x₁ + b)` is an orientation-preserving chart
of the bigon at its left edge. -/
theorem isOrientedHalfDisc_leftChart {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsOrientedHalfDisc (thickenedOrientation (Manifold.Orientation.icc 0 1)) (leftChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  refine ⟨?_, fun x => ?_, ?_, fun x => ?_⟩
  · refine contMDiff_stripMap (φ := fun t => t / (1 + t)) (g := fun y => a * y + b) ?_
      (fun t ht => div_one_add_mem_Icc ht) (by fun_prop)
    refine contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun t ht => ?_
    have h0 : (0 : ℝ) ≤ t := ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    exact h1.ne'
  · have h1 : HasDerivAt (fun t : ℝ => t / (1 + t))
        ((1 * (1 + x.1 0) - x.1 0 * 1) / (1 + x.1 0) ^ 2) (x.1 0) :=
      (hasDerivAt_id _).div ((hasDerivAt_id _).const_add 1) (hpos x).ne'
    have h2 : HasDerivAt (fun y : ℝ => a * y + b) a (x.1 1) := by
      simpa using ((hasDerivAt_id (x.1 1)).const_mul a).add_const b
    refine preservesAt_stripMap_of_pos (φ := fun t => t / (1 + t)) (g := fun y => a * y + b)
      (fun t ht => div_one_add_mem_Icc ht) h1 h2 ?_ ha
    have : (1 * (1 + x.1 0) - x.1 0 * 1) = 1 := by ring
    rw [this]
    exact div_pos one_pos (pow_pos (hpos x) 2)
  · intro x _ y _ h
    have h0 : x.1 0 / (1 + x.1 0) = y.1 0 / (1 + y.1 0) := by
      rw [← leftChart_fst_coe a b x, ← leftChart_fst_coe a b y, h]
    have h1 : a * x.1 1 + b = a * y.1 1 + b := congrArg Prod.snd h
    have h0' : x.1 0 = y.1 0 := by
      rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
      linarith
    have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (add_right_cancel h1)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
  · rw [mem_boundary_strip_iff, leftChart_fst_coe]
    constructor
    · rintro (h | h)
      · rcases div_eq_zero_iff.1 h with h | h
        · exact h
        · exact absurd h (hpos x).ne'
      · rw [div_eq_one_iff_eq (hpos x).ne'] at h
        linarith
    · intro h
      left
      rw [h]
      simp

/-- For `a > 0` the map `(x₀, x₁) ↦ (1 / (1 + x₀), b - a x₁)` is an orientation-preserving chart
of the bigon at its right edge. -/
theorem isOrientedHalfDisc_rightChart {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsOrientedHalfDisc (thickenedOrientation (Manifold.Orientation.icc 0 1)) (rightChart a b) := by
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < 1 + x.1 0 := fun x => by
    have := x.2
    linarith
  refine ⟨?_, fun x => ?_, ?_, fun x => ?_⟩
  · refine contMDiff_stripMap (φ := fun t => 1 / (1 + t)) (g := fun y => b - a * y) ?_
      (fun t ht => one_div_one_add_mem_Icc ht) (by fun_prop)
    refine contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun t ht => ?_
    have h0 : (0 : ℝ) ≤ t := ht
    have h1 : (0 : ℝ) < 1 + t := by linarith
    exact h1.ne'
  · have h1 : HasDerivAt (fun t : ℝ => 1 / (1 + t))
        ((0 * (1 + x.1 0) - 1 * 1) / (1 + x.1 0) ^ 2) (x.1 0) :=
      (hasDerivAt_const _ (1 : ℝ)).div ((hasDerivAt_id _).const_add 1) (hpos x).ne'
    have h2 : HasDerivAt (fun y : ℝ => b - a * y) (-a) (x.1 1) := by
      simpa using ((hasDerivAt_id (x.1 1)).const_mul a).const_sub b
    refine preservesAt_stripMap_of_neg (φ := fun t => 1 / (1 + t)) (g := fun y => b - a * y)
      (fun t ht => one_div_one_add_mem_Icc ht) h1 h2 ?_ (by linarith)
    have : (0 * (1 + x.1 0) - 1 * 1) = -1 := by ring
    rw [this]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (hpos x) 2)
  · intro x _ y _ h
    have h0 : 1 / (1 + x.1 0) = 1 / (1 + y.1 0) := by
      rw [← rightChart_fst_coe a b x, ← rightChart_fst_coe a b y, h]
    have h1 : b - a * x.1 1 = b - a * y.1 1 := congrArg Prod.snd h
    have h0' : x.1 0 = y.1 0 := by
      rw [div_eq_div_iff (hpos x).ne' (hpos y).ne'] at h0
      linarith
    have h1' : x.1 1 = y.1 1 := mul_left_cancel₀ ha.ne' (sub_right_injective h1)
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
  · rw [mem_boundary_strip_iff, rightChart_fst_coe]
    constructor
    · rintro (h | h)
      · rcases div_eq_zero_iff.1 h with h | h
        · exact absurd h one_ne_zero
        · exact absurd h (hpos x).ne'
      · rw [div_eq_one_iff_eq (hpos x).ne'] at h
        linarith
    · intro h
      right
      rw [h]
      simp

end Bigon

end Skein
