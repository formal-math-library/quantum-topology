/-
The chart around the cusps of a glued space of ideal triangles is a smooth local diffeomorphism
that preserves the orientation.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.Orientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Smoothness of the chart around the cusps

The chart `Surface.IdealRealization.cuspMapC` around the cusps of a glued space of ideal
triangles without boundary is, in every chart of the glued space and near every point of its
domain, the model chart of a cusp composed with an affine map of positive determinant: the corner
coordinate is an affine function of the coordinates adapted to a side, and passing across a side
multiplies it by `e^{iπ/3}`, which the model chart turns into the passage to the next corner.
Hence the chart around the cusps, read in the half-plane, is smooth on its domain, a local
diffeomorphism there, and it preserves the orientations.

## Main definitions

* `Surface.IdealRealization.cuspMap hs hb`: the chart around the cusps with values in the
  half-plane.

## Main statements

* `Surface.IdealRealization.exists_isPosAffine_cuspMapC`: the local form of the chart.
* `Surface.IdealRealization.contMDiffAt_cuspMap`: the chart is smooth on its domain.
* `Surface.IdealRealization.isLocalDiffeomorphAt_cuspMap`: it is a local diffeomorphism there.
* `Surface.IdealRealization.preservesAt_cuspMap`: it preserves the orientation there.
-/

open Complex Function Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-! ### The model chart of a cusp in affine coordinates -/

/-- The model chart of a cusp composed with an affine map of positive determinant, read in the
Euclidean plane, is smooth with a differential of positive determinant at every point that the
affine map sends to the right half-plane. -/
theorem exists_hasFDerivAt_cuspModel_comp {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsPosAffine φ) {m : ℕ} (hm : 0 < m) (j : ℕ) (a : ℂ) {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hre : 0 < (Complex.orthonormalBasisOneI.repr.symm (φ u₀)).re) :
    ContDiffAt ℝ ∞ (fun u => Complex.orthonormalBasisOneI.repr
        (a + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u)))) u₀ ∧
      ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        HasFDerivAt (fun u => Complex.orthonormalBasisOneI.repr
          (a + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u)))) L u₀ := by
  set Te : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv with hTe
  have hslit : Te.symm (φ u₀) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hre)
  constructor
  · have h1 : ContDiffAt ℝ ∞ (fun u => Te.symm (φ u)) u₀ :=
      Te.symm.contDiff.contDiffAt.comp u₀ (hφ.contDiff ∞).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u => a + cuspModel m j (Te.symm (φ u))) u₀ :=
      contDiffAt_const.add
        (ContDiffAt.comp (g := cuspModel m j) u₀ (contDiffAt_cuspModel m j hslit) h1)
    exact Te.contDiff.contDiffAt.comp u₀ h2
  · obtain ⟨Lφ, hLφ, hdφ⟩ := hφ.hasFDerivAt
    obtain ⟨D, hD, hDdet⟩ := exists_hasFDerivAt_cuspModel hm j hslit
    have h1 : HasFDerivAt (fun u => Te.symm (φ u))
        ((Te.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp Lφ) u₀ :=
      Te.symm.hasFDerivAt.comp u₀ (hdφ u₀)
    have h2 : HasFDerivAt (fun u => a + cuspModel m j (Te.symm (φ u)))
        (D.comp ((Te.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp Lφ)) u₀ :=
      (HasFDerivAt.comp (g := cuspModel m j) u₀ hD h1).const_add a
    have h3 : HasFDerivAt (fun u => Te (a + cuspModel m j (Te.symm (φ u))))
        ((Te : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (D.comp ((Te.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp Lφ))) u₀ :=
      Te.hasFDerivAt.comp u₀ h2
    refine ⟨_, ?_, h3⟩
    have e : (((Te : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (D.comp ((Te.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp Lφ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ((Te.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ (D : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (Te.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) ∘ₗ
          (Lφ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      ext v
      rfl
    rw [e, LinearMap.det_comp, LinearMap.det_conj]
    exact mul_pos hDdet hLφ

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The glued space has no boundary -/

/-- When no side is a boundary side, every point of the glued space is an interior point. -/
theorem isInteriorPoint_of_not_isBoundarySide [Fact (SideLeTwo side)]
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (z : IdealRealization side) :
    (𝓡∂ 2).IsInteriorPoint z := by
  by_contra h
  have h1 : z ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint z).2 h
  obtain ⟨g, x, rfl⟩ := exists_rep z
  obtain ⟨j, -, hj⟩ := (mk_mem_boundary_iff g x).1 h1
  exact hb g j hj

/-- When no side is a boundary side, the glued space has no boundary. -/
theorem boundary_eq_empty [Fact (SideLeTwo side)] (hb : ∀ f k, ¬ IsBoundarySide side f k) :
    (𝓡∂ 2).boundary (IdealRealization side) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  exact (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint z).1 hz)
    (isInteriorPoint_of_not_isBoundarySide hb z)

section Chart

variable [Finite F] [Nonempty F]

/-! ### The local form of the chart around the cusps -/

/-- A formula for the chart around the cusps that holds at the points of the source of a chart
of the glued space where an auxiliary continuous function is small holds near every such
point. -/
theorem eventually_cuspMapC_eq (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2)}
    {z₀ : IdealRealization side} (hz₀ : z₀ ∈ c.source) {A : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : Continuous A) {a : ℂ} {m j : ℕ} (h₀ : ‖A (c z₀).1‖ < 1 / 4)
    (H : ∀ z' ∈ c.source, ‖A (c z').1‖ < 1 / 4 →
      cuspMapC hs hb z' = a + cuspModel m j (A (c z').1)) :
    ∀ᶠ z' in 𝓝 z₀, cuspMapC hs hb z' = a + cuspModel m j (A (c z').1) := by
  have hcont : ContinuousOn (fun z => ‖A (c z).1‖) c.source :=
    (hA.norm.comp continuous_subtype_val).comp_continuousOn c.continuousOn
  have hopen : IsOpen (c.source ∩ (fun z => ‖A (c z).1‖) ⁻¹' Iio (1 / 4)) :=
    hcont.isOpen_inter_preimage c.open_source isOpen_Iio
  filter_upwards [hopen.mem_nhds ⟨hz₀, h₀⟩] with z' hz'
  exact H z' hz'.1 hz'.2

/-- **The local form of the chart around the cusps, in a chart of the atlas.**  Near every point
of its domain, the chart around the cusps is the model chart of a cusp, moved to its centre,
composed with an affine function of positive determinant of a chart of the atlas of the glued
space. -/
theorem exists_chart_cuspMapC_eq (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
    {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ c ∈ atlasSet hs, z₀ ∈ c.source ∧
      ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) (a : ℂ),
        IsPosAffine φ ∧ 0 < m ∧
        0 < (Complex.orthonormalBasisOneI.repr.symm (φ (c z₀).1)).re ∧
        ∀ᶠ z' in 𝓝 z₀, cuspMapC hs hb z' =
          a + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ (c z').1)) := by
  obtain ⟨f, x₀, rfl⟩ := exists_rep z₀
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz₀
  set σ := cornerPerm hs hb with hσ
  by_cases hpos : ∀ l, 0 < (x₀ : Fin 3 → ℝ) l
  · -- a point of the interior of a face
    have hsrc : mk side f x₀ ∈ (faceChart hs f).source := ⟨x₀, rfl, hpos⟩
    have hval : ∀ {x' : idealTriangle}, (∀ l, 0 < (x' : Fin 3 → ℝ) l) →
        sidePoint 0 (faceChart hs f (mk side f x')).1 = x' := by
      intro x' hpos'
      rw [faceChart_coe hs f hpos', sidePoint_sideCoord 0 (idealTriangle_sum x'.2 0)]
    refine ⟨faceChart hs f, Or.inl ⟨f, rfl⟩, hsrc,
      fun v => Complex.orthonormalBasisOneI.repr (cornerCoord i (sidePoint 0 v)),
      CuspCycle.per σ (f, i), CuspCycle.idx σ (f, i), cuspCentre (CuspCycle.label σ (f, i)),
      isPosAffine_repr_cornerCoord_sidePoint i 0, CuspCycle.per_pos σ (f, i), ?_, ?_⟩
    · rw [LinearIsometryEquiv.symm_apply_apply, hval hpos]
      exact cornerCoord_re_pos x₀.2 i
    · simp only [LinearIsometryEquiv.symm_apply_apply]
      refine eventually_cuspMapC_eq hs hb hsrc
        (A := fun v => cornerCoord i (sidePoint 0 v))
        ((continuous_cornerCoord i).comp (continuous_sidePoint 0)) ?_ ?_
      · rw [hval hpos]
        exact hi
      · rintro z' ⟨x', rfl, hpos'⟩ hlt
        rw [hval hpos'] at hlt ⊢
        rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hlt]
  · -- a point of a side
    push Not at hpos
    obtain ⟨l₀, hl₀⟩ := hpos
    have hl₀' : (x₀ : Fin 3 → ℝ) l₀ = 0 := le_antisymm hl₀ (idealTriangle_nonneg x₀.2 l₀)
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hl₀'
    have hnear : NearSide (x₀ : Fin 3 → ℝ) k := nearSide_of_side x₀.2 hk
    have hsrc : mk side f x₀ ∈ (edgeChart hs f k).source := ⟨f, x₀, k, rfl, hnear, rfl⟩
    have hshift : edgeShift side f k = !₂[1, 0] := edgeShift_of_not_boundary (hb f k)
    -- the chart around the side at a point of the face `f`
    have hvalf : ∀ {x' : idealTriangle}, NearSide (x' : Fin 3 → ℝ) k →
        sidePoint k ((edgeChart hs f k (mk side f x')).1 - !₂[1, 0]) = x' := by
      intro x' hx'
      rw [edgeChart_coe hs f k ⟨f, x', k, rfl, hx', rfl⟩, edgeChartMap_mk, edgeChartFun_self hx',
        hshift, add_sub_cancel_right, sidePoint_sideCoord k (idealTriangle_sum x'.2 k)]
    -- the chart around the side at a point of the other face
    have hvalg : ∀ {g' : F} {j' : Fin 3} {x' : idealTriangle}, NearSide (x' : Fin 3 → ℝ) j' →
        side g' j' = side f k → (g', j') ≠ (f, k) →
        sidePoint j' (edgeFlip ((edgeChart hs f k (mk side g' x')).1 - !₂[1, 0])) = x' := by
      intro g' j' x' hx' he' hne'
      rw [edgeChart_coe hs f k ⟨g', x', j', rfl, hx', he'⟩, edgeChartMap_mk,
        edgeChartFun_of_ne hx' he' hne', add_sub_cancel_right, edgeFlip_edgeFlip,
        sidePoint_sideCoord j' (idealTriangle_sum x'.2 j')]
    have hi' : 1 / 2 < (x₀ : Fin 3 → ℝ) i := lt_of_norm_cornerCoord_lt x₀.2 i hi
    have hcases : i = k ∨ i = k + 1 := by
      rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hk] at hi'
        norm_num at hi'
    refine ⟨edgeChart hs f k, Or.inr ⟨f, k, rfl⟩, hsrc,
      fun v => Complex.orthonormalBasisOneI.repr (cornerCoord i (sidePoint k (v - !₂[1, 0]))),
      CuspCycle.per σ (f, i), CuspCycle.idx σ (f, i), cuspCentre (CuspCycle.label σ (f, i)),
      (isPosAffine_repr_cornerCoord_sidePoint i k).comp_sub_const _,
      CuspCycle.per_pos σ (f, i), ?_, ?_⟩
    · rw [LinearIsometryEquiv.symm_apply_apply, hvalf hnear]
      exact cornerCoord_re_pos x₀.2 i
    · simp only [LinearIsometryEquiv.symm_apply_apply]
      refine eventually_cuspMapC_eq hs hb hsrc
        (A := fun v => cornerCoord i (sidePoint k (v - !₂[1, 0])))
        ((continuous_cornerCoord i).comp ((continuous_sidePoint k).comp
          (continuous_id.sub continuous_const))) ?_ ?_
      · change ‖cornerCoord i (sidePoint k ((edgeChart hs f k (mk side f x₀)).1 - !₂[1, 0]))‖
          < 1 / 4
        rw [hvalf hnear]
        exact hi
      · rintro z' ⟨g', x', j', rfl, hj', he'⟩ hlt
        change ‖cornerCoord i (sidePoint k ((edgeChart hs f k (mk side g' x')).1 - !₂[1, 0]))‖
          < 1 / 4 at hlt
        change _ = _ + cuspModel _ _
          (cornerCoord i (sidePoint k ((edgeChart hs f k (mk side g' x')).1 - !₂[1, 0])))
        by_cases hc : (g', j') = (f, k)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
          rw [hvalf hj'] at hlt ⊢
          rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hlt]
        · have hx' := hvalg hj' he' hc
          set w : EuclideanSpace ℝ (Fin 2) := (edgeChart hs f k (mk side g' x')).1 - !₂[1, 0]
            with hw
          rcases hcases with rfl | rfl
          · -- near the first vertex of the side: the corner of the other face comes before
            have hmul : cornerCoord (j' + 1) (x' : Fin 3 → ℝ) =
                cornerUnit * cornerCoord i (sidePoint i w) := by
              have := cornerCoord_add_one_sidePoint_edgeFlip i j' w
              rwa [hx'] at this
            have hlt' : ‖cornerCoord (j' + 1) (x' : Fin 3 → ℝ)‖ < 1 / 4 := by
              rwa [hmul, norm_mul, norm_cornerUnit, one_mul]
            rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hlt', hmul]
            exact cuspModel_cornerPerm hs hb
              (cornerPerm_of_side_eq hs hb (Ne.symm hc) he'.symm)
              (re_pos_of_cornerUnit_mul_eq x'.2 (j' + 1) hmul.symm)
          · -- near the second vertex of the side: the corner of the other face comes after
            have hmul : cornerCoord (k + 1) (sidePoint k w) =
                cornerUnit * cornerCoord j' (x' : Fin 3 → ℝ) := by
              have := cornerCoord_add_one_sidePoint_eq k j' w
              rwa [hx'] at this
            have hlt' : ‖cornerCoord j' (x' : Fin 3 → ℝ)‖ < 1 / 4 := by
              rwa [hmul, norm_mul, norm_cornerUnit, one_mul] at hlt
            rw [cuspMapC_mk, cuspFun_of_norm_lt hs hb hlt', hmul]
            exact (cuspModel_cornerPerm hs hb (cornerPerm_of_side_eq hs hb hc he')
              (cornerCoord_re_pos x'.2 j')).symm

variable [hs : Fact (SideLeTwo side)] (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-- **The local form of the chart around the cusps.**  Near every point of its domain, the chart
around the cusps is the model chart of a cusp, moved to its centre, composed with an affine
function of positive determinant of the preferred chart of the glued space at that point. -/
theorem exists_isPosAffine_cuspMapC {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) (a : ℂ),
      IsPosAffine φ ∧ 0 < m ∧
      0 < (Complex.orthonormalBasisOneI.repr.symm
        (φ (chartAt (EuclideanHalfSpace 2) z₀ z₀).1)).re ∧
      ∀ᶠ z' in 𝓝 z₀, cuspMapC hs.out hb z' = a + cuspModel m j
        (Complex.orthonormalBasisOneI.repr.symm
          (φ (chartAt (EuclideanHalfSpace 2) z₀ z').1)) := by
  obtain ⟨c, hc, hz, φ, m, j, a, hφ, hm, hre, hev⟩ := exists_chart_cuspMapC_eq hs.out hb hz₀
  obtain ⟨ψ, hψ, hevψ⟩ := exists_isPosAffine_chart hs.out (chartAt_mem_atlasSet z₀) hc
    (mem_chart_source _ z₀) hz
  refine ⟨fun u => φ (ψ u), m, j, a, hφ.comp hψ, hm, ?_, ?_⟩
  · change 0 < (Complex.orthonormalBasisOneI.repr.symm
      (φ (ψ (chartAt (EuclideanHalfSpace 2) z₀ z₀).1))).re
    rw [← hevψ.self_of_nhds]
    exact hre
  · filter_upwards [hev, hevψ] with z' h1 h2
    rw [h1, h2]

/-! ### The chart around the cusps with values in the half-plane -/

/-- The chart around the cusps takes its values in the half-plane of real part larger than
`3 / 4`. -/
theorem lt_re_cuspMapC (z : IdealRealization side) : 3 / 4 < (cuspMapC hs.out hb z).re := by
  obtain ⟨c, hc⟩ := exists_norm_cuspMapC_sub_lt hs.out hb z
  have h1 := abs_re_le_norm
    (cuspMapC hs.out hb z - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c))
  rw [sub_re, cuspCentre_re] at h1
  have h2 := abs_lt.1 (lt_of_le_of_lt h1 hc)
  linarith [h2.1]

/-- **The chart around the cusps** of a glued space of ideal triangles without boundary, with
values in the half-plane. -/
def cuspMap (z : IdealRealization side) : EuclideanHalfSpace 2 :=
  ⟨Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z), by
    have h := lt_re_cuspMapC hb z
    have e : Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z) 0 =
        (cuspMapC hs.out hb z).re := by simp
    rw [e]
    linarith⟩

/-- The chart around the cusps with values in the half-plane is the complex chart `cuspMapC`, read
in the coordinates of the plane. -/
theorem coe_cuspMap (z : IdealRealization side) :
    (cuspMap hb z).1 = Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z) :=
  rfl

/-- The chart around the cusps is continuous at the points of its domain. -/
theorem continuousAt_cuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ContinuousAt (cuspMap hb) z₀ := by
  obtain ⟨φ, m, j, a, hφ, hm, hre, hev⟩ := exists_isPosAffine_cuspMapC hb hz₀
  have hslit : Complex.orthonormalBasisOneI.repr.symm
      (φ (chartAt (EuclideanHalfSpace 2) z₀ z₀).1) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inl hre)
  have h1 : ContinuousAt (fun z' => Complex.orthonormalBasisOneI.repr.symm
      (φ (chartAt (EuclideanHalfSpace 2) z₀ z').1)) z₀ :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      ((hφ.contDiff 0).continuous.comp continuous_subtype_val)).continuousAt.comp
      ((chartAt (EuclideanHalfSpace 2) z₀).continuousAt (mem_chart_source _ z₀))
  have h2 : ContinuousAt (fun z' => a + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm
      (φ (chartAt (EuclideanHalfSpace 2) z₀ z').1))) z₀ :=
    continuousAt_const.add
      (ContinuousAt.comp (f := fun z' => Complex.orthonormalBasisOneI.repr.symm
        (φ (chartAt (EuclideanHalfSpace 2) z₀ z').1))
        (contDiffAt_cuspModel m j hslit (n := 0)).continuousAt h1)
  have h3 : ContinuousAt (cuspMapC hs.out hb) z₀ := h2.congr (hev.mono fun z' h => h.symm)
  rw [(Topology.IsInducing.subtypeVal : Topology.IsInducing
    (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2))).continuousAt_iff]
  exact Complex.orthonormalBasisOneI.repr.continuous.continuousAt.comp h3

/-- The chart around the cusps, written in the preferred chart of the glued space at a point of
its domain, agrees near the image of the point, within the half-plane, with the model chart of a
cusp composed with an affine map of positive determinant. -/
theorem exists_writtenInExtChartAt_cuspMap {z₀ : IdealRealization side}
    (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (m j : ℕ) (a : ℂ),
      IsPosAffine φ ∧ 0 < m ∧
      0 < (Complex.orthonormalBasisOneI.repr.symm (φ (extChartAt (𝓡∂ 2) z₀ z₀))).re ∧
      ∀ᶠ u in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) z₀ z₀),
        writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) z₀ (cuspMap hb) u =
          Complex.orthonormalBasisOneI.repr
            (a + cuspModel m j (Complex.orthonormalBasisOneI.repr.symm (φ u))) := by
  obtain ⟨φ, m, j, a, hφ, hm, hre, hev⟩ := exists_isPosAffine_cuspMapC hb hz₀
  refine ⟨φ, m, j, a, hφ, hm, hre, ?_⟩
  set c := chartAt (EuclideanHalfSpace 2) z₀ with hc
  have hzs : z₀ ∈ c.source := mem_chart_source _ z₀
  have hv : extChartAt (𝓡∂ 2) z₀ z₀ = (𝓡∂ 2) (c z₀) := rfl
  have hy : (𝓡∂ 2).symm ((𝓡∂ 2) (c z₀)) ∈ c.target := by
    rw [(𝓡∂ 2).left_inv]
    exact c.map_source hzs
  have hcont : ContinuousAt (fun u => c.symm ((𝓡∂ 2).symm u)) ((𝓡∂ 2) (c z₀)) :=
    (c.continuousAt_symm hy).comp (𝓡∂ 2).continuous_symm.continuousAt
  have hcz : c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z₀))) = z₀ := by
    rw [(𝓡∂ 2).left_inv, c.left_inv hzs]
  have h1 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z₀)),
      cuspMapC hs.out hb (c.symm ((𝓡∂ 2).symm u)) = a + cuspModel m j
        (Complex.orthonormalBasisOneI.repr.symm (φ (c (c.symm ((𝓡∂ 2).symm u))).1)) := by
    have hev' : ∀ᶠ z' in 𝓝 (c.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c z₀)))),
        cuspMapC hs.out hb z' = a + cuspModel m j
          (Complex.orthonormalBasisOneI.repr.symm (φ (c z').1)) := by
      rw [hcz]
      exact hev
    exact hcont.eventually hev'
  have h2 : ∀ᶠ u in 𝓝 ((𝓡∂ 2) (c z₀)), (𝓡∂ 2).symm u ∈ c.target :=
    (𝓡∂ 2).continuous_symm.continuousAt.eventually (c.open_target.mem_nhds hy)
  rw [hv]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h1,
    eventually_nhdsWithin_of_eventually_nhds h2, self_mem_nhdsWithin] with u hu1 hu2 hu3
  have h3 : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hu3
  change (cuspMap hb (c.symm ((𝓡∂ 2).symm u))).1 = _
  rw [coe_cuspMap, hu1, c.right_inv hu2, h3]

/-- **The chart around the cusps is smooth on its domain.** -/
theorem contMDiffAt_cuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cuspMap hb) z₀ := by
  obtain ⟨φ, m, j, a, hφ, hm, hre, hev⟩ := exists_writtenInExtChartAt_cuspMap hb hz₀
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_cuspMap hb hz₀, ?_⟩
  exact (exists_hasFDerivAt_cuspModel_comp hφ hm j a hre).1.contDiffWithinAt.congr_of_eventuallyEq
    hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The differential of the chart around the cusps is, at every point of its domain, a linear
map of positive determinant of the plane. -/
theorem exists_hasMFDerivAt_cuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
        HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (cuspMap hb) z₀ L := by
  obtain ⟨φ, m, j, a, hφ, hm, hre, hev⟩ := exists_writtenInExtChartAt_cuspMap hb hz₀
  obtain ⟨L, hL, hd⟩ := (exists_hasFDerivAt_cuspModel_comp hφ hm j a hre).2
  refine ⟨L, hL, continuousAt_cuspMap hb hz₀, ?_⟩
  exact hd.hasFDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The chart around the cusps preserves the orientation** at every point of its domain, for
the orientation of the glued space given by its charts and the standard orientation of the
half-plane. -/
theorem preservesAt_cuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    (orientation (side := side)).PreservesAt
      (Manifold.Orientation.ofModel (𝓡∂ 2) planeOrientation) (cuspMap hb) z₀ := by
  obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_cuspMap hb hz₀
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      planeOrientation = planeOrientation :=
    (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hmf.mfderiv]
    rfl
  · exact (Manifold.Orientation.reindex_finCongr_self _ _).trans hA

/-- **The chart around the cusps is a local diffeomorphism** at every point of its domain. -/
theorem isLocalDiffeomorphAt_cuspMap {z₀ : IdealRealization side} (hz₀ : z₀ ∈ cuspDomain side) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (cuspMap hb) z₀ := by
  obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_cuspMap hb hz₀
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (isInteriorPoint_of_not_isBoundarySide hb z₀) ?_ ?_
  · filter_upwards [isOpen_cuspDomain.mem_nhds hz₀] with z hz
    exact contMDiffAt_cuspMap hb hz
  · rw [hmf.mfderiv]
    exact (LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne').bijective

end Chart

end IdealRealization

end Surface
