/-
Forms of all degrees as sections with readings in positive orthonormal frames.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Frames
import Canon.Lemmas.Analysis.DiracSystem.SectionReadings
import Canon.Lemmas.Manifold.DifferentialForm.Basic

/-!
# Forms of all degrees as smooth sections

A form of mixed degree is read in the positive orthonormal frame of each chart as its
coefficients. The changes of frame are pullbacks along special orthogonal maps, which commute
with the star and so keep the inner product of the coefficients; with the Riemannian volume as
density the smooth families of forms become an inner product space with readings in charts.

## Main definitions

* `Manifold.FormsAt n x`: the forms of all degrees at a point.
* `Manifold.chartCoeff c s z`: the coefficients in the coordinates of a chart.
* `Manifold.formCharts g o`: the readings and the density.

## Main results

* `Manifold.IsPosOrthoFrame.exists_det_eq_one`: two positive frames differ by determinant one.
* `Manifold.IsPosOrthoFrame.inner_pointCoeff`: the inner product does not depend on the frame.
* `Manifold.contDiffOn_det_positiveFrameInChart`: the determinant of a frame in a chart.
* `Manifold.mem_sections_formCharts_iff`: the sections are the smooth families of forms.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

variable (n) in
/-- The forms of all degrees at a point. -/
abbrev FormsAt (x : M) : Type :=
  (q : ℕ) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ

/-- The coefficients of forms at a point along a linear map from `ℝⁿ`. -/
def pointCoeff {x : M} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x) :
    FormsAt n x →ₗ[ℝ] FormCoeff.Coeff n where
  toFun w := FormCoeff.formCoeff fun q => (w q).compContinuousLinearMap L
  map_add' w w' := by
    ext S
    simp [FormCoeff.formCoeff]
  map_smul' r w := by
    ext S
    simp [FormCoeff.formCoeff]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The coefficients at a point are those of the pulled back forms. -/
theorem pointCoeff_apply {x : M} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x)
    (w : FormsAt n x) :
    pointCoeff L w = FormCoeff.formCoeff fun q => (w q).compContinuousLinearMap L :=
  rfl

/-- The coefficients of a family of forms in the coordinates of the chart at `c`. -/
def chartCoeff (c : M) (s : ∀ x : M, FormsAt n x) (z : EuclideanSpace ℝ (Fin n)) :
    FormCoeff.Coeff n :=
  FormCoeff.formCoeff fun q => formInChartB (𝓡 n) c (fun x => s x q) z

omit [IsManifold (𝓡 n) ∞ M] in
/-- Changing the linear map pulls the coefficients back. -/
theorem pointCoeff_comp {x : M} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x)
    (N : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (w : FormsAt n x) :
    pointCoeff (L.comp N) w = FormCoeff.pull N (pointCoeff L w) := by
  rw [pointCoeff_apply, pointCoeff_apply, ← FormCoeff.formCoeff_comp]
  rfl

namespace IsPosOrthoFrame

variable {x : M} {L L' : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace (𝓡 n) x}

/-- A positive frame is invertible. -/
theorem isInvertible (hL : IsPosOrthoFrame g o x L) : L.IsInvertible := by
  obtain ⟨B, hLB, -, -⟩ := hL
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : T2Space (TangentSpace (𝓡 n) x) := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n)))
  refine ⟨((FormCoeff.stdBasis n).equiv B (Equiv.refl _)).toContinuousLinearEquiv, ?_⟩
  refine ContinuousLinearMap.coe_injective ((FormCoeff.stdBasis n).ext fun i => ?_)
  exact ((FormCoeff.stdBasis n).equiv_apply i B (Equiv.refl _)).trans (hLB i).symm

/-- **Two positive frames differ by a map of determinant one.** -/
theorem exists_det_eq_one (hL : IsPosOrthoFrame g o x L) (hL' : IsPosOrthoFrame g o x L') :
    ∃ N : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      L.comp N = L' ∧ N.det = 1 := by
  have hinv := hL.isInvertible
  refine ⟨L.inverse.comp L', ContinuousLinearMap.ext fun v => (hinv.inverse_apply_eq.1 rfl).symm,
    ?_⟩
  obtain ⟨B, hLB, hon, ho⟩ := hL
  obtain ⟨B', hLB', hon', ho'⟩ := hL'
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hdet : B.det B' = 1 := by
    have h : B.orientation = B'.orientation := by
      have hB := (Basis.orientation_reindex _ _).symm.trans (ho.trans
        (ho'.symm.trans (Basis.orientation_reindex _ _)))
      exact (_root_.Orientation.reindex ℝ _ _).injective hB
    exact (B.toOrthonormalBasis
        (orthonormal_iff_ite.2 hon)).det_to_matrix_orthonormalBasis_of_same_orientation
      (B'.toOrthonormalBasis (orthonormal_iff_ite.2 hon')) (by simpa using h) |> fun h' => by
        simpa using h'
  let Φ := (FormCoeff.stdBasis n).equiv B (Equiv.refl _)
  have hmap : (FormCoeff.stdBasis n).map Φ = B :=
    Basis.eq_of_apply_eq fun i => by rw [Basis.map_apply, Basis.equiv_apply]; rfl
  have hΦ : ∀ v, L v = Φ v := LinearMap.congr_fun ((FormCoeff.stdBasis n).ext
    (f₁ := L.toLinearMap) (f₂ := Φ.toLinearMap) fun i => by
      rw [LinearEquiv.coe_coe, Basis.equiv_apply]
      exact hLB i)
  have hN : ∀ i, Φ.symm (B' i) = L.inverse.comp L' (FormCoeff.stdBasis n i) := fun i => by
    rw [ContinuousLinearMap.comp_apply, hLB', LinearEquiv.symm_apply_eq, ← hΦ]
    exact hinv.inverse_apply_eq.1 rfl
  rw [← hmap, Basis.det_map] at hdet
  rw [ContinuousLinearMap.det, ← hdet, show ⇑Φ.symm ∘ ⇑B' =
      ⇑(L.inverse.comp L').toLinearMap ∘ ⇑(FormCoeff.stdBasis n) from funext hN,
    Basis.det_comp, Basis.det_self, mul_one]

/-- **The inner product of coefficients does not depend on the positive frame.** -/
theorem inner_pointCoeff (hL : IsPosOrthoFrame g o x L) (hL' : IsPosOrthoFrame g o x L')
    (w w' : FormsAt n x) :
    ⟪pointCoeff L' w, pointCoeff L' w'⟫ = ⟪pointCoeff L w, pointCoeff L w'⟫ := by
  obtain ⟨N, hN, hdet⟩ := hL.exists_det_eq_one hL'
  have hs : ∀ {K}, IsPosOrthoFrame g o x K →
      pointCoeff K (pointStar g o x w') = FormCoeff.star (pointCoeff K w') := fun hK =>
    hK.formCoeff_pointStar w'
  rw [← FormCoeff.wedgeTop_star, ← hs hL', ← hN, pointCoeff_comp, pointCoeff_comp,
    FormCoeff.wedgeTop_pull, hdet, one_mul, hs hL, FormCoeff.wedgeTop_star]

end IsPosOrthoFrame

variable [NeZero n]

variable (g o) in
/-- The forms with given coefficients in the frame of a chart. -/
def formVector (c x : M) : FormCoeff.Coeff n →ₗ[ℝ] FormsAt n x where
  toFun p q := (FormCoeff.forms (FormCoeff.ofCoeff p) q).compContinuousLinearMap
    (positiveFrameMap g o c x).inverse
  map_add' p p' := by
    funext q
    ext v
    simp [map_add]
  map_smul' r p := by
    funext q
    ext v
    simp [map_smul]

variable (g o) in
/-- The change between the frames of two charts, in the coordinates of the first. -/
def frameChange (c d : M) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((positiveFrameInChart g o d (extChartAt (𝓡 n) d ((extChartAt (𝓡 n) c).symm y))).inverse.comp
    (tangentCoordChange (𝓡 n) c d ((extChartAt (𝓡 n) c).symm y))).comp
      (positiveFrameInChart g o c y)

/-- Coefficients of forms given by coefficients in another chart. -/
theorem pointCoeff_formVector {c d : M} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) c).target)
    (hd : (extChartAt (𝓡 n) c).symm y ∈ (extChartAt (𝓡 n) d).source) (p : FormCoeff.Coeff n) :
    pointCoeff (positiveFrameMap g o c ((extChartAt (𝓡 n) c).symm y))
        (formVector g o d ((extChartAt (𝓡 n) c).symm y) p) =
      FormCoeff.pull (frameChange g o c d y) p := by
  set x := (extChartAt (𝓡 n) c).symm y with hx
  have hc : x ∈ (extChartAt (𝓡 n) c).source := (extChartAt (𝓡 n) c).map_target hy
  have hy' : extChartAt (𝓡 n) c x = y := (extChartAt (𝓡 n) c).right_inv hy
  have hDi := (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hd).isInvertible
  have hLi := isInvertible_positiveFrameInChart (g := g) (o := o)
    ((extChartAt (𝓡 n) d).map_source hd)
  have hN : (positiveFrameMap g o d x).inverse.comp (positiveFrameMap g o c x) =
      frameChange g o c d y := by
    refine ContinuousLinearMap.ext fun v => hDi.inverse_apply_eq.2 ?_
    rw [positiveFrameMap_eq hd, positiveFrameMap_eq hc, hy']
    simp only [ContinuousLinearMap.comp_apply, frameChange, ← hx]
    refine Eq.trans ?_ (congrArg (tangentCoordChange (𝓡 n) d x x) (hLi.inverse_apply_eq.1 rfl))
    exact (tangentCoordChange_comp ⟨⟨hc, hd⟩, mem_extChartAt_source x⟩).symm
  rw [← hN]
  rw [pointCoeff_apply]
  conv_rhs => rw [← FormCoeff.formCoeff_forms_ofCoeff p, ← FormCoeff.formCoeff_comp]
  rfl

/-- The change between the frames of two charts is smooth. -/
theorem contDiffOn_frameChange {c d : M} {O : Set (EuclideanSpace ℝ (Fin n))}
    (hO : O ⊆ (extChartAt (𝓡 n) c).target)
    (hOd : ∀ y ∈ O, (extChartAt (𝓡 n) c).symm y ∈ (extChartAt (𝓡 n) d).source) :
    ContDiffOn ℝ ∞ (frameChange g o c d) O := by
  set φ := extChartAt (𝓡 n) c
  set ψ := extChartAt (𝓡 n) d
  set S := (φ.symm ≫ ψ).source with hS
  have hOS : O ⊆ S := fun z hz => by
    rw [hS, PartialEquiv.trans_source]
    exact ⟨hO hz, hOd z hz⟩
  have hSo : IsOpen S := by
    rw [hS, PartialEquiv.trans_source]
    exact (continuousOn_extChartAt_symm (I := 𝓡 n) c).isOpen_inter_preimage
      (isOpen_extChartAt_target c) (isOpen_extChartAt_source d)
  have hT : ContDiffOn ℝ ∞ (fun z => ψ (φ.symm z)) S :=
    contDiffOn_ext_coord_change (I := 𝓡 n) (n := ∞) d c
  have hD : ContDiffOn ℝ ∞ (fun z => tangentCoordChange (𝓡 n) c d (φ.symm z)) O := by
    refine ((hT.fderiv_of_isOpen hSo le_rfl).mono hOS).congr fun z hz => ?_
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := c) (y := d) (z := φ.symm z)
      ⟨φ.map_target (hO hz), hOd z hz⟩
    rw [show extChartAt (𝓡 n) c (φ.symm z) = z from φ.right_inv (hO hz),
      ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h.fderiv.symm
  have hi : ContDiffOn ℝ ∞ (fun z => (positiveFrameInChart g o d (ψ (φ.symm z))).inverse) O :=
    fun z hz => (isInvertible_positiveFrameInChart
      (ψ.map_source (hOd z hz))).contDiffAt_map_inverse.comp_contDiffWithinAt
        (f := fun z => positiveFrameInChart g o d (ψ (φ.symm z))) z
        (((contDiffOn_positiveFrameInChart d).comp (hT.mono hOS)
          fun w hw => ψ.map_source (hOd w hw)) z hz)
  exact (hi.clm_comp hD).clm_comp ((contDiffOn_positiveFrameInChart c).mono hO)

/-- The determinant of the frame in the coordinates is smooth and has no zero. -/
theorem contDiffOn_det_positiveFrameInChart (c : M) :
    ContDiffOn ℝ ∞ (fun z => (positiveFrameInChart g o c z).det) (extChartAt (𝓡 n) c).target ∧
      ∀ z ∈ (extChartAt (𝓡 n) c).target, (positiveFrameInChart g o c z).det ≠ 0 := by
  refine ⟨?_, fun z hz => ?_⟩
  · have hd := fun i j => (contDiffOn_euclidean.1
      ((contDiffOn_positiveFrameInChart (g := g) (o := o) c).clm_apply
        (contDiffOn_const (c := FormCoeff.stdBasis n j)))) i
    refine ((ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => hd (σ i) i).const_smul
      ((Equiv.Perm.sign σ : ℤ) : ℝ)) : ContDiffOn ℝ ∞ (fun z => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, positiveFrameInChart g o c z
          (FormCoeff.stdBasis n i) (σ i)) _).congr fun z _ => ?_
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (FormCoeff.stdBasis n),
      Matrix.det_apply']
    simp [LinearMap.toMatrix_apply]
  · obtain ⟨e, he⟩ := isInvertible_positiveFrameInChart (g := g) (o := o) hz
    rw [← he]
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

variable (g o) in
/-- The Riemannian volume at a point, in the coordinates of the chart at the point. -/
def volumeDensity (x : M) : ℝ := |(positiveFrameInChart g o x (extChartAt (𝓡 n) x x)).det|⁻¹

/-- The volume in a chart is the inverse of the determinant of the frame. -/
theorem chartJac_mul_volumeDensity {c x : M} (hx : x ∈ (extChartAt (𝓡 n) c).source) :
    chartJac (𝓡 n) c x * volumeDensity g o x =
      |(positiveFrameInChart g o c (extChartAt (𝓡 n) c x)).det|⁻¹ := by
  have hxx := mem_extChartAt_source (I := 𝓡 n) x
  obtain ⟨N, hN, hdet⟩ := (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hxx).exists_det_eq_one
    (isPosOrthoFrame_positiveFrameMap hx)
  set A := positiveFrameInChart g o x (extChartAt (𝓡 n) x x)
  set C := positiveFrameInChart g o c (extChartAt (𝓡 n) c x)
  have key : A.comp N = (tangentCoordChange (𝓡 n) c x x).comp C := by
    refine Eq.trans ?_ (hN.trans (positiveFrameMap_eq hx))
    refine congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => K.comp N) ?_
    exact ContinuousLinearMap.ext fun v => (tangentCoordChange_self hxx).symm.trans
      (DFunLike.congr_fun (positiveFrameMap_eq hxx) v).symm
  have hd := congrArg ContinuousLinearMap.det key
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at hd hdet
  rw [hdet, mul_one] at hd
  have hne : ∀ {K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)},
      K.IsInvertible → LinearMap.det K.toLinearMap ≠ 0 := by
    rintro _ ⟨e, rfl⟩
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hA := hne (isInvertible_positiveFrameInChart (g := g) (o := o)
    (mem_extChartAt_target (I := 𝓡 n) x))
  rw [chartJac, volumeDensity, ContinuousLinearMap.det, ContinuousLinearMap.det, hd, abs_mul]
  rw [hd] at hA
  have h1 := abs_ne_zero.2 (left_ne_zero_of_mul hA)
  rw [ContinuousLinearMap.det]
  field_simp

variable (g o) in
/-- **The readings of forms of all degrees in the frames of the charts.** -/
def formCharts : DiracSystem.SectionCharts (𝓡 n) M (FormsAt n) (FormCoeff.Coeff n) where
  fibre _ := ⊤
  coord c x := pointCoeff (positiveFrameMap g o c x)
  vector := formVector g o
  vector_mem _ _ _ _ := Submodule.mem_top
  coord_vector c x hx p := by
    have hi := (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).isInvertible
    rw [pointCoeff_apply]
    conv_rhs => rw [← FormCoeff.formCoeff_forms_ofCoeff p]
    refine congrArg FormCoeff.formCoeff (funext fun q => ContinuousAlternatingMap.ext fun v => ?_)
    exact congrArg (FormCoeff.forms (FormCoeff.ofCoeff p) q)
      (funext fun i => hi.inverse_apply_eq.2 rfl)
  vector_coord c x hx w _ := by
    have hi := (isPosOrthoFrame_positiveFrameMap (g := g) (o := o) hx).isInvertible
    refine funext fun q => ContinuousAlternatingMap.ext fun v => ?_
    rw [pointCoeff_apply, formVector]
    simp only [LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      FormCoeff.forms_ofCoeff]
    exact congrArg (w q) (funext fun i => (hi.inverse_apply_eq.1 rfl).symm)
  inner_coord c d x hc hd w _ w' _ :=
    (isPosOrthoFrame_positiveFrameMap hd).inner_pointCoeff (isPosOrthoFrame_positiveFrameMap hc)
      w w'
  contDiffOn_transition c d f O hO hOd hf :=
    (((FormCoeff.contDiff_pull.comp_contDiffOn (contDiffOn_frameChange hO hOd))).clm_apply hf).congr
      fun y hy => pointCoeff_formVector (hO hy) (hOd y hy) (f y)
  density := volumeDensity g o
  contDiffOn_density c := by
    obtain ⟨hdet, hne⟩ := contDiffOn_det_positiveFrameInChart (g := g) (o := o) c
    refine ((hdet.norm ℝ hne).inv fun z hz => norm_ne_zero_iff.2 (hne z hz)).congr fun z hz => ?_
    rw [chartJac_mul_volumeDensity ((extChartAt (𝓡 n) c).map_target hz),
      (extChartAt (𝓡 n) c).right_inv hz, Pi.inv_apply, Real.norm_eq_abs]
  density_pos c x hx := by
    rw [chartJac_mul_volumeDensity hx]
    obtain ⟨e, he⟩ := isInvertible_positiveFrameInChart (g := g) (o := o)
      ((extChartAt (𝓡 n) c).map_source hx)
    rw [← he]
    exact inv_pos.2 (abs_pos.2 (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)

/-- The reading in a frame is the pullback of the coefficients in the coordinates. -/
theorem reading_formCharts (c : M) (s : ∀ x : M, FormsAt n x) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    (formCharts g o).reading c s z =
      FormCoeff.pull (positiveFrameInChart g o c z) (chartCoeff c s z) := by
  refine (congrArg (fun K : EuclideanSpace ℝ (Fin n) →L[ℝ]
      TangentSpace (𝓡 n) ((extChartAt (𝓡 n) c).symm z) =>
    pointCoeff K (s ((extChartAt (𝓡 n) c).symm z)))
      (positiveFrameMap_eq ((extChartAt (𝓡 n) c).map_target hz))).trans ?_
  rw [(extChartAt (𝓡 n) c).right_inv hz]
  exact pointCoeff_comp (x := (extChartAt (𝓡 n) c).symm z) _ _ _

/-- The coefficients in the coordinates from the reading in the frame. -/
theorem chartCoeff_eq (c : M) (s : ∀ x : M, FormsAt n x) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    chartCoeff c s z =
      FormCoeff.pull (positiveFrameInChart g o c z).inverse ((formCharts g o).reading c s z) := by
  rw [reading_formCharts c s hz, FormCoeff.pull_pull]
  have hi := isInvertible_positiveFrameInChart (g := g) (o := o) hz
  rw [show (positiveFrameInChart g o c z).comp (positiveFrameInChart g o c z).inverse =
      ContinuousLinearMap.id ℝ _ from
    ContinuousLinearMap.ext fun v => (hi.inverse_apply_eq.1 rfl).symm, FormCoeff.pull_id]

variable (g o) in
/-- **The sections are the smooth families of forms.** -/
theorem mem_sections_formCharts_iff (s : ∀ x : M, FormsAt n x) :
    s ∈ (formCharts g o).sections ↔ ∀ q, IsSmoothForm (𝓡 n) fun x => s x q := by
  constructor
  · intro h q c
    have hc : ContDiffOn ℝ ∞ (chartCoeff c s) (extChartAt (𝓡 n) c).target := by
      refine ((FormCoeff.contDiff_pull.comp_contDiffOn (f := fun z =>
        (positiveFrameInChart g o c z).inverse) fun z hz => ?_).clm_apply (h.2 c)).congr
          fun z hz => chartCoeff_eq c s hz
      exact (isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
        (contDiffOn_positiveFrameInChart c z hz)

    let R : FormCoeff.Coeff n →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u => FormCoeff.forms (FormCoeff.ofCoeff u) q
          map_add' := fun u v => by simp [map_add]
          map_smul' := fun r v => by simp [map_smul] }
    refine (R.contDiff.comp_contDiffOn hc).congr fun z _ => ?_
    exact (congrFun (FormCoeff.forms_ofCoeff fun q =>
      formInChartB (𝓡 n) c (fun x => s x q) z) q).symm
  · intro h
    refine ⟨fun _ => Submodule.mem_top, fun c => ?_⟩
    have hc : ContDiffOn ℝ ∞ (chartCoeff c s) (extChartAt (𝓡 n) c).target :=
      contDiffOn_euclidean.2 fun S =>
        (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
          (FormCoeff.stdBasis n ∘ FormCoeff.enum S)).contDiff.comp_contDiffOn (h S.card c)
    exact (((FormCoeff.contDiff_pull.comp_contDiffOn
      (contDiffOn_positiveFrameInChart c))).clm_apply hc).congr fun z hz =>
        reading_formCharts c s hz

end Manifold

end
