/-
Every closed oriented surface carries a complex structure.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.ModelDet
import Canon.Lemmas.Manifold.SurfaceComplexStructure

/-!
# Complex structures on closed oriented surfaces

Every point of a closed oriented surface has a smooth coordinate to the complex plane which
preserves the orientation, the conjugate of a chart where the chart reverses it.  The changes of
these coordinates have positive Jacobians, so isothermal coordinates of a patched metric make the
surface a Riemann surface, and give a complex structure in the sense of pointed curves.

## Main results

* `FarTopology.ConformalBlocks.exists_positiveCoordinate`: positive smooth coordinates.
* `FarTopology.ConformalBlocks.exists_complexStructure_of_coordinates`: complex structures with
  given coordinates at finitely many points.
* `FarTopology.ConformalBlocks.exists_complexStructure`: complex structures exist.
-/

noncomputable section

open BordismB Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable (S : BordismB.ClosedOrientedManifold 2)

/-- Complex conjugation carries the reversed orientation of the plane to the plane's. -/
theorem preservesAt_conj_neg (z : ℂ) :
    (-planeOrientation).PreservesAt planeOrientation (fun w => Complex.conjCLE w) z :=
  (Orientation.preservesAt_neg_of_det_mfderiv_neg (o := planeOrientation)
    (o₂ := planeOrientation) rfl rfl (D := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt (x := z)).mfderiv
    (by rw [show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
      Complex.det_conjAe]; norm_num)).of_neg_right

/-- **Positive smooth coordinates**: around every point a smooth coordinate to the plane
preserves the orientation. -/
theorem exists_positiveCoordinate (x : S.carrier) :
    ∃ e : OpenPartialHomeomorph S.carrier ℂ, x ∈ e.source ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ∀ y ∈ e.source, S.orientation.PreservesAt planeOrientation e y := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let e₀ := φ.transHomeomorph L.toHomeomorph
  have hx₀ : x ∈ e₀.source := mem_chart_source _ x
  have he₀ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e₀ e₀.source :=
    L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have he₀' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀.symm e₀.target :=
    contMDiffOn_chart_symm.comp L.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz
  have hbij : Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e₀ x) :=
    OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨he₀.mdifferentiableOn (by simp), he₀'.mdifferentiableOn (by simp)⟩ hx₀
  obtain ⟨e, hxe, he, hp⟩ : ∃ e : OpenPartialHomeomorph S.carrier ℂ, x ∈ e.source ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      S.orientation.PreservesAt planeOrientation e x := by
    rcases Orientation.preservesAt_or_neg S.orientation planeOrientation hbij with h | h
    · exact ⟨e₀, hx₀, he₀, h⟩
    · refine ⟨e₀.transHomeomorph Complex.conjCLE.toHomeomorph, hx₀,
        Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn he₀, ?_⟩
      exact (preservesAt_conj_neg (e₀ x)).comp h
        Complex.conjCLE.differentiableAt.mdifferentiableAt
        ((he₀.contMDiffAt (e₀.open_source.mem_nhds hx₀)).mdifferentiableAt (by simp))
  have hev := hp.eventually ((he.contMDiffAt (e.open_source.mem_nhds hxe)).of_le (by simp))
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  exact ⟨e.restrOpen U hUo, ⟨hxe, hxU⟩, he.mono inter_subset_left, fun y hy => hU y hy.2⟩

/-- **Complex structures with given coordinates at finitely many points**: given positive
smooth coordinates at distinct points, a complex structure has differentials at these points which
are complex multiples of theirs. -/
theorem exists_complexStructure_of_coordinates {ι : Type*} [Finite ι] (x : ι → S.carrier)
    (hx : Function.Injective x) (e : ι → OpenPartialHomeomorph S.carrier ℂ)
    (he : ∀ i, x i ∈ (e i).source) (hes : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e i) (e i).source)
    (hep : ∀ i, ∀ y ∈ (e i).source, S.orientation.PreservesAt planeOrientation (e i) y) :
    ∃ C : ComplexStructure S, ∀ (i : ι) (g : S.carrier → ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g (x i) →
        ∃ a : ℂ, ∀ v, coordinateDifferential g (x i) v =
          a * coordinateDifferential (e i) (x i) v := by
  classical
  choose c₀ hmem₀ hc₀ hp₀ using exists_positiveCoordinate S
  -- the given coordinates are the only ones at their points
  have hO : ∀ A : Set S.carrier, A ⊆ range x → IsOpen Aᶜ := fun A hA =>
    ((finite_range x).subset hA).isClosed.isOpen_compl
  let c : S.carrier → OpenPartialHomeomorph S.carrier ℂ := fun y =>
    if h : y ∈ range x then (e h.choose).restrOpen _ (hO (range x \ {y}) sdiff_subset)
    else (c₀ y).restrOpen _ (hO (range x) Subset.rfl)
  have hmem : ∀ y, y ∈ (c y).source := fun y => by
    by_cases h : y ∈ range x
    · rw [show c y = _ from dif_pos h]
      exact ⟨Eq.subst h.choose_spec (he h.choose), fun h' => h'.2 rfl⟩
    · rw [show c y = _ from dif_neg h]
      exact ⟨hmem₀ y, h⟩
  have hc : ∀ y, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (c y) (c y).source := fun y => by
    by_cases h : y ∈ range x
    · rw [show c y = _ from dif_pos h]
      exact (hes _).mono inter_subset_left
    · rw [show c y = _ from dif_neg h]
      exact (hc₀ y).mono inter_subset_left
  have hp : ∀ y, ∀ z ∈ (c y).source, S.orientation.PreservesAt planeOrientation (c y) z :=
    fun y => by
      by_cases h : y ∈ range x
      · rw [show c y = _ from dif_pos h]
        exact fun z hz => hep _ z hz.1
      · rw [show c y = _ from dif_neg h]
        exact fun z hz => hp₀ y z hz.1
  have hat : ∀ i, (c (x i) : S.carrier → ℂ) = e i := fun i => by
    rw [show c (x i) = _ from dif_pos (mem_range_self i)]
    exact congrArg (fun j => (e j : S.carrier → ℂ)) (hx (mem_range_self (f := x) i).choose_spec)
  have honly : ∀ i y, x i ∈ (c y).source → y = x i := fun i y hy => by
    by_cases h : y ∈ range x
    · rw [show c y = _ from dif_pos h] at hy
      by_contra hne
      exact hy.2 ⟨mem_range_self i, fun h' => hne h'.symm⟩
    · rw [show c y = _ from dif_neg h] at hy
      exact absurd (mem_range_self i) hy.2
  have hcs : ∀ x, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c x).symm (c x).target := fun x =>
    contMDiffOn_symm_of_bijective (hc x) fun y hy =>
      bijective_coordinateDifferential_of_preservesAt (hp x y hy)
  have hsmooth : ∀ x y, ContDiffOn ℝ ∞ (c y ∘ (c x).symm) ((c x).symm.trans (c y)).source :=
    fun x y => contMDiffOn_iff_contDiffOn.1
      ((hc y).comp ((hcs x).mono fun z hz => hz.1) fun z hz => hz.2)
  have hdet : ∀ x y, ∀ z ∈ ((c x).symm.trans (c y)).source,
      0 < (fderiv ℝ (c y ∘ (c x).symm) z).det := by
    intro x y z hz
    have hy : (c x).symm z ∈ (c x).source := (c x).map_target hz.1
    have hev : (c y ∘ (c x).symm) ∘ c x =ᶠ[𝓝 ((c x).symm z)] c y := by
      filter_upwards [(c x).open_source.mem_nhds hy] with w hw
      exact congrArg (c y) ((c x).left_inv hw)
    have hT : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c y ∘ (c x).symm) (c x ((c x).symm z)) := by
      rw [(c x).right_inv hz.1]
      exact (((hsmooth x y).contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds hz))
        |>.differentiableAt (by simp)).mdifferentiableAt
    have hpp := (hp x _ hy).of_comp_right ((hp y _ hz.2).congr_of_eventuallyEq hev.symm) hT
      (((hc x).contMDiffAt ((c x).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [(c x).right_inv hz.1] at hpp
    exact Orientation.det_pos_of_preservesAt_ofModel hpp
  obtain ⟨cs, hR, hconf⟩ :=
    Manifold.exists_riemannSurface_of_positiveCharts_conformal c hmem hsmooth hdet
  have h := fun y j => And.intro (hconf y j).1 (And.intro (hconf y j).2.1 (hconf y j).2.2.1)
  let f : S.carrier → OpenPartialHomeomorph S.carrier ℂ := fun j => chartAt ℂ j
  have hsrc : ∀ j y, y ∈ (f j).source → c y y ∈ ((c y).symm.trans (f j)).source := fun j y hy =>
    ⟨(c y).map_source (hmem y), by
      show (c y).symm (c y y) ∈ (f j).source
      rwa [(c y).left_inv (hmem y)]⟩
  have heq : ∀ j y, (f j : S.carrier → ℂ) =ᶠ[𝓝 y] (f j ∘ (c y).symm) ∘ c y := fun j y => by
    filter_upwards [(c y).open_source.mem_nhds (hmem y)] with w hw
    exact congrArg (f j) ((c y).left_inv hw).symm
  have hf : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f j) (f j).source := fun j y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f j ∘ (c y).symm) (c y y) :=
      ((h y j).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds (hsrc j y hy)))
        |>.contMDiffAt
    exact ((h1.comp y ((hc y).contMDiffAt ((c y).open_source.mem_nhds (hmem y))))
      |>.congr_of_eventuallyEq (heq j y)).contMDiffWithinAt
  have hfp : ∀ j, ∀ y ∈ (f j).source, S.orientation.PreservesAt planeOrientation (f j) y :=
    fun j y hy => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f j ∘ (c y).symm) (c y y) :=
        (((h y j).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds (hsrc j y hy)))
          |>.differentiableAt (by simp)).mdifferentiableAt
      have hpl : planeOrientation.PreservesAt planeOrientation (f j ∘ (c y).symm) (c y y) :=
        Orientation.preservesAt_of_det_mfderiv_pos (o := planeOrientation) (o₂ := planeOrientation)
          rfl rfl (D := fderiv ℝ (f j ∘ (c y).symm) (c y y)) (mfderiv_eq_fderiv ..)
          ((h y j).2.2 _ (hsrc j y hy))
      exact (hpl.comp (hp y y (hmem y)) hd
        (((hc y).contMDiffAt ((c y).open_source.mem_nhds (hmem y))).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq (heq j y).symm
  obtain ⟨C, hC⟩ := ComplexStructure.exists_of_coordinates (fun j => (f j).source)
    (fun j => (f j : S.carrier → ℂ)) (fun j => (f j).open_source)
    (fun y => ⟨y, mem_chart_source ℂ y⟩) hf hfp fun i j y hi hj => by
      have hT : DifferentiableAt ℂ (f j ∘ (f i).symm) (f i y) :=
        mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (f i y)
          (by rw [(f i).left_inv hi]; exact mdifferentiableAt_atlas (chart_mem_atlas ℂ j) hj)
          (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ i) ((f i).map_source hi)))
      refine ⟨deriv (f j ∘ (f i).symm) (f i y), fun v => ?_⟩
      have hev : (f j : S.carrier → ℂ) =ᶠ[𝓝 y] (f j ∘ (f i).symm) ∘ f i := by
        filter_upwards [(f i).open_source.mem_nhds hi] with w hw
        exact congrArg (f j) ((f i).left_inv hw).symm
      rw [coordinateDifferential, hev.mfderiv_eq]
      exact DFunLike.congr_fun ((hT.hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y
        (((hf i).contMDiffAt ((f i).open_source.mem_nhds hi)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv v
  refine ⟨C, fun i g hg => ?_⟩
  set y := x i
  let χ := chartAt ℂ (M := C.Curve) y
  have hyχ : y ∈ χ.source := mem_chart_source ℂ (M := C.Curve) y
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve :=
    IsManifold.chart_mem_maximalAtlas (M := C.Curve) y
  have hχd : MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ y :=
    ((C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) y)).contMDiffAt
      (χ.open_source.mem_nhds hyχ)).mdifferentiableAt (by simp)
  have hyf : y ∈ (f y).source := mem_chart_source ℂ y
  obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt hχ hyχ hχd hg
  obtain ⟨b, hb⟩ := C.exists_eq_mul_of_mdifferentiableAt hχ hyχ hχd (hC y y hyf)
  have hT : DifferentiableAt ℂ (f y ∘ (c y).symm) (c y y) := by
    refine ((hconf y y).2.2.2 y ⟨hmem y, hyf⟩ fun j k hj hk => ?_).1
    rw [honly i j hj, honly i k hk]
    refine (differentiableAt_id (𝕜 := ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(c y).open_target.mem_nhds ((c y).map_source (hmem y))] with w hw
    exact (c y).right_inv hw
  obtain ⟨k, hk⟩ : ∃ k : ℂ, ∀ v, coordinateDifferential (f y) y v =
      k * coordinateDifferential (e i) y v := by
    refine ⟨deriv (f y ∘ (c y).symm) (c y y), fun v => ?_⟩
    rw [← hat i, coordinateDifferential, (heq y y).mfderiv_eq]
    exact DFunLike.congr_fun ((hT.hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y
      (((hc y).contMDiffAt ((c y).open_source.mem_nhds (hmem y))).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v
  have hb0 : b ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := (bijective_coordinateDifferential_of_preservesAt (hfp y y hyf)).2 1
    exact one_ne_zero (hv.symm.trans ((hb v).trans (by rw [h0, zero_mul])))
  refine ⟨a / b * k, fun v => ?_⟩
  rw [ha v, mul_assoc, ← hk v, hb v]
  field_simp

/-- **Every closed oriented surface carries a complex structure.** -/
theorem exists_complexStructure : Nonempty (ComplexStructure S) :=
  let ⟨C, _⟩ := exists_complexStructure_of_coordinates S (Empty.elim : Empty → S.carrier)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) fun i => i.elim
  ⟨C⟩

end FarTopology.ConformalBlocks

end
