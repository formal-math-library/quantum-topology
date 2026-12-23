/-
The fields of the monopole map in cut-off frames.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.FormsInChart
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.SpinorAtlas
import Canon.Manifold.DeRham
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The fields of the monopole map

In cut-off frames of a spin-c structure: one-forms by their components, Clifford multiplication by
`i a` and the quadratic map as continuous fields of bilinear maps, and the action of `d a` on
positive spinors.  Clifford multiplication by `i a` of a spinor is a spinor, the pointwise norm of
the quadratic map is a quarter of the square of the norm, and its pairing with the action of `d a`
is a quarter of a scalar product in each frame.

## Main results

* `Manifold.SpincStructureFour.SpinorAtlas.formField`, `cliffordField`, `quadField`,
  `curvatureField`: the fields.
* `exists_cliffordField_eq_minusField`, `norm_quadField_plusField`.
-/

open Bundle Matrix Module Set Function Filter SeibergWitten
open scoped Manifold ContDiff Matrix Topology RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The action of two-forms is additive. -/
theorem cliffordTwoForm_add (i : S.Index) {x : M}
    (β β' : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x (β + β') = S.cliffordTwoForm i x β + S.cliffordTwoForm i x β' := by
  simp [cliffordTwoForm, add_smul, Finset.sum_add_distrib, smul_add]
  abel

/-- The action of two-forms is homogeneous. -/
theorem cliffordTwoForm_smul (i : S.Index) {x : M} (c : ℝ)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    S.cliffordTwoForm i x (c • β) = c • S.cliffordTwoForm i x β := by
  simp [cliffordTwoForm, Finset.smul_sum, smul_smul, ← Complex.coe_smul, mul_left_comm]

namespace SpinorAtlas

variable (𝔄 : S.SpinorAtlas)

/-- The values of one-forms read in all the charts. -/
abbrev Forms : Type := PiLp 2 fun _ : Fin 𝔄.count => EuclideanSpace ℝ (Fin 4)

/-- The values of endomorphisms of positive spinors read in all the frames. -/
abbrev Coords : Type := PiLp 2 fun _ : Fin 𝔄.count => EuclideanSpace ℝ (Fin 3)

/-- A function continuous on the domain of a frame, times `ext`, is continuous. -/
theorem continuous_ext_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 𝔄.count) {f : M → F} (hf : ContinuousOn f (𝔄.domain k)) :
    Continuous fun x => 𝔄.ext k x • f x :=
  continuous_of_tsupport fun _ hx =>
    (𝔄.contMDiff_ext k).continuous.continuousAt.smul (hf.continuousAt
      ((𝔄.isOpen_domain k).mem_nhds (𝔄.tsupport_ext k (tsupport_smul_subset_left _ f hx))))

/-- The chart maps the domain of a frame into its image. -/
theorem mapsTo_chart (k : Fin 𝔄.count) :
    MapsTo (𝔄.chart k) (𝔄.domain k)
      ((𝔄.chart k).target ∩ (𝔄.chart k).symm ⁻¹' S.baseSet (𝔄.index k)) := fun x hx =>
  ⟨(𝔄.chart k).map_source hx.1, by
    rw [mem_preimage, (𝔄.chart k).left_inv hx.1]
    exact hx.2⟩

/-- The chart is continuous on the domain of a frame. -/
theorem continuousOn_chart (k : Fin 𝔄.count) : ContinuousOn (𝔄.chart k) (𝔄.domain k) :=
  (𝔄.chart k).continuousOn.mono inter_subset_left

/-- **One-forms as functions.** -/
def formField : smoothForms (𝓡 4) M 1 →ₗ[ℝ] C(M, 𝔄.Forms) where
  toFun a := ⟨fun x => WithLp.toLp 2 fun k =>
      𝔄.ext k x • WithLp.toLp 2 fun j => formComponent (𝔄.center k) a.1 j (𝔄.chart k x),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => 𝔄.continuous_ext_smul k
      ((PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j =>
        ((contDiffOn_formComponent (𝔄.center k) a.2 j).continuousOn.comp (𝔄.continuousOn_chart k)
          fun x hx => (𝔄.mapsTo_chart k hx).1))))⟩
  map_add' a b := by
    ext x k j
    simp [formComponent, formInChart_add, mul_add]
  map_smul' c a := by
    ext x k j
    simp [formComponent, formInChart_smul, mul_left_comm]

/-- The value of `formField`. -/
theorem formField_apply (a : smoothForms (𝓡 4) M 1) (x : M) (k : Fin 𝔄.count) (j : Fin 4) :
    𝔄.formField a x k j = 𝔄.ext k x * formComponent (𝔄.center k) a.1 j (𝔄.chart k x) := rfl

/-- The cut-off coefficient of Clifford multiplication, times the imaginary unit. -/
def cliffordOp (k : Fin 𝔄.count) (j : Fin 4) (x : M) : Spinor →L[ℝ] Spinor :=
  𝔄.ext k x • spinorI ∘L chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j (𝔄.chart k x)

/-- The symbol is smooth where chart and frame are defined. -/
theorem contDiffOn_chartClifford (k : Fin 𝔄.count) (j : Fin 4) :
    ContDiffOn ℝ ∞ (chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j)
      ((𝔄.chart k).target ∩ (𝔄.chart k).symm ⁻¹' S.baseSet (𝔄.index k)) :=
  matrixRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b =>
    contDiffOn_clifford_chartPush (chart_mem_atlas _ _) (S.contMDiffOn_clifford _ a b)
      (contDiffOn_chartCoframe (chart_mem_atlas _ _) j))

/-- The cut-off coefficient is continuous. -/
theorem continuous_cliffordOp (k : Fin 𝔄.count) (j : Fin 4) : Continuous (𝔄.cliffordOp k j) :=
  𝔄.continuous_ext_smul k ((continuous_const (y := spinorI)).continuousOn.clm_comp
    ((𝔄.contDiffOn_chartClifford k j).continuousOn.comp (𝔄.continuousOn_chart k)
      (𝔄.mapsTo_chart k)))

/-- Clifford multiplication at a point, as a bilinear map. -/
def cliffordAt (x : M) : 𝔄.Forms →L[ℝ] 𝔄.Fields →L[ℝ] 𝔄.Fields :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun e v => WithLp.toLp 2 fun k => ∑ j, e k j • 𝔄.cliffordOp k j x (v k))
    (fun e e' v => by ext1 k; simp [add_smul, Finset.sum_add_distrib])
    (fun c e v => by ext1 k; simp [Finset.smul_sum, smul_smul])
    (fun e v v' => by ext1 k; simp [smul_add, Finset.sum_add_distrib])
    (fun c e v => by ext1 k; simp [Finset.smul_sum, smul_comm c])

/-- **The field of Clifford multiplication by `i a`.** -/
def cliffordField : C(M, 𝔄.Forms →L[ℝ] 𝔄.Fields →L[ℝ] 𝔄.Fields) :=
  ⟨𝔄.cliffordAt, continuous_clm_apply.2 fun e => continuous_clm_apply.2 fun _ =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_finsetSum _ fun j _ =>
      ((𝔄.continuous_cliffordOp k j).clm_apply continuous_const).const_smul (e k j))⟩

/-- The value of the field of Clifford multiplication. -/
theorem cliffordField_apply (x : M) (e : 𝔄.Forms) (v : 𝔄.Fields) (k : Fin 𝔄.count) :
    𝔄.cliffordField x e v k = ∑ j, e k j • 𝔄.cliffordOp k j x (v k) := rfl

/-- Clifford multiplication by the dual vector of a smooth one-form is smooth. -/
theorem contMDiffOn_clifford_sharpVector (i : S.Index)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (r s : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => S.clifford i x (sharpVector g x (a x)) r s)
      (S.baseSet i) := fun x hx => by
  set φ := chartAt (EuclideanSpace ℝ (Fin 4)) x with hφ
  have hd := contDiffOn_clifford_chartPush (chart_mem_atlas _ x) (S.contMDiffOn_clifford i r s)
    (v := fun y => ∑ j, formComponent x a j y • chartCoframe g φ j y)
    (ContDiffOn.sum fun j _ => (contDiffOn_formComponent x ha j).smul
      (contDiffOn_chartCoframe (chart_mem_atlas _ x) j))
  have hopen : IsOpen (φ.source ∩ S.baseSet i) := φ.open_source.inter (S.isOpen_baseSet i)
  refine (((hd.contMDiffOn.comp ((contMDiffOn_chart (I := 𝓡 4) (x := x)).mono
    inter_subset_left) (fun z hz => ?_)).congr fun z hz => ?_).contMDiffAt
      (hopen.mem_nhds ⟨mem_chart_source _ x, hx⟩)).contMDiffWithinAt
  · exact ⟨φ.map_source hz.1, by rw [mem_preimage, φ.left_inv hz.1]; exact hz.2⟩
  · have h : ∀ y ∈ φ.target, S.clifford i (φ.symm y) (sharpVector g _ (a (φ.symm y))) r s =
        S.clifford i (φ.symm y) (chartPush φ y
          (∑ j, formComponent x a j y • chartCoframe g φ j y)) r s := fun y hy => by
      rw [sharpVector_eq_chartPush x a hy]
    have := h (φ z) (φ.map_source hz.1)
    rw [φ.left_inv hz.1] at this
    rw [this, Function.comp_apply]
    exact congrArg (fun q => S.clifford i q (chartPush φ (φ z)
      (∑ j, formComponent x a j (φ z) • chartCoframe g φ j (φ z))) r s) (φ.left_inv hz.1).symm

/-- **Clifford multiplication by `i a` of a spinor is a spinor.** -/
theorem exists_cliffordField_eq_minusField (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections) :
    ∃ t : S.minusSections, ∀ x,
      𝔄.minusField t x = 𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x) := by
  set G := fun i x => S.clifford i x (sharpVector g x (a.1 x)) with hG
  set t : M → Fin 2 → ℂ := fun x => Complex.I • (G (S.indexAt x) x *ᵥ ψ.1 x) with ht
  have hframe : ∀ i, ∀ x ∈ S.baseSet i,
      S.minusCoord i t x = Complex.I • (G i x *ᵥ S.plusCoord i ψ.1 x) := fun i x hx => by
    simp only [ht, hG, minusCoord, plusCoord, mulVec_smul, mulVec_mulVec,
      S.clifford_coordChange i (S.indexAt x) x ⟨hx, S.mem_baseSet_at x⟩]
  have hsmooth : t ∈ S.minusSections := fun i => by
    refine ContMDiffOn.congr ?_ (hframe i)
    refine contMDiffOn_pi_space.2 fun r => ?_
    have hI : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => Complex.I * z :=
      (contDiff_const.mul contDiff_id).contMDiff
    have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2 := contDiff_fst.mul contDiff_snd
    have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
        (fun x => ∑ c, G i x r c * S.plusCoord i ψ.1 x c) (S.baseSet i) :=
      contMDiffOn_finsetSum fun c _ => hm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_clifford_sharpVector i a.2 r c).prodMk_space
          (contMDiffOn_pi_space.1 (ψ.2 i) c))
    exact (hI.comp_contMDiffOn hs).congr fun x _ => rfl
  refine ⟨⟨t, hsmooth⟩, fun x => ?_⟩
  ext1 k
  rw [minusField_apply, cliffordField_apply]
  simp only [plusField_apply, formField_apply, cliffordOp]
  by_cases hc : 𝔄.cut k x = 0
  · simp [hc]
  have hx := 𝔄.mem_domain_of_cut_ne_zero hc
  have he : 𝔄.ext k x = 1 := 𝔄.ext_eq_one k x (subset_closure hc)
  have hsharp : G (𝔄.index k) x = ∑ j, formComponent (𝔄.center k) a.1 j (𝔄.chart k x) •
      S.symbolMatrix (𝔄.index k) (𝔄.chart k) j (𝔄.chart k x) := by
    have h : ∀ y ∈ (𝔄.chart k).target,
        S.clifford (𝔄.index k) ((𝔄.chart k).symm y)
            (sharpVector g _ (a.1 ((𝔄.chart k).symm y))) =
          ∑ j, formComponent (𝔄.center k) a.1 j y • S.symbolMatrix (𝔄.index k) (𝔄.chart k) j y :=
      fun y hy => by
        rw [sharpVector_eq_chartPush (𝔄.center k) a.1 hy]
        simp only [map_sum, map_smul]
        rfl
    have := h (𝔄.chart k x) ((𝔄.chart k).map_source hx.1)
    rwa [(𝔄.chart k).left_inv hx.1] at this
  rw [minusReading, hframe _ x hx.2, hsharp, he]
  simp only [one_mul, one_smul, ContinuousLinearMap.comp_apply, map_smul,
    chartClifford_eq_symbolMatrix, matrixRealCLM_apply, plusReading, spinorI_apply,
    sum_mulVec, smul_mulVec, Finset.smul_sum, WithLp.toLp_sum, WithLp.toLp_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  module

/-- The change of frames cut off to both domains. -/
def transition (k l : Fin 𝔄.count) (x : M) : Spinor →L[ℝ] Spinor :=
  (𝔄.ext k x * 𝔄.ext l x) •
    matrixRealCLM (fun a b => S.coordPlus (𝔄.index k) (𝔄.index l) x a b)

/-- The cut-off change of frames is continuous. -/
theorem continuous_transition (k l : Fin 𝔄.count) : Continuous (𝔄.transition k l) := by
  set W := S.baseSet (𝔄.index k) ∩ S.baseSet (𝔄.index l) with hW
  set f : M → Spinor →L[ℝ] Spinor := fun x =>
    matrixRealCLM (fun a b => S.coordPlus (𝔄.index k) (𝔄.index l) x a b) with hf
  have hfc : ContinuousOn f W := matrixRealCLM.continuous.comp_continuousOn
    (continuousOn_pi.2 fun a => continuousOn_pi.2 fun b =>
      (S.contMDiffOn_coordPlus (𝔄.index k) (𝔄.index l) a b).continuousOn)
  set c : M → ℝ := fun x => 𝔄.ext k x * 𝔄.ext l x with hc
  change Continuous fun x => c x • f x
  refine continuous_of_tsupport fun x hx => ?_
  have h : x ∈ tsupport c := tsupport_smul_subset_left c f hx
  have hk : x ∈ tsupport (𝔄.ext k) := tsupport_mul_subset_left h
  have hl : x ∈ tsupport (𝔄.ext l) := tsupport_mul_subset_right h
  exact ((𝔄.contMDiff_ext k).continuous.mul (𝔄.contMDiff_ext l).continuous).continuousAt.smul
    (hfc.continuousAt (((S.isOpen_baseSet _).inter (S.isOpen_baseSet _)).mem_nhds
      ⟨(𝔄.tsupport_ext k hk).2, (𝔄.tsupport_ext l hl).2⟩))

/-- The quadratic map at a point, as a bilinear map. -/
def quadAt (x : M) : 𝔄.Fields →L[ℝ] 𝔄.Fields →L[ℝ] 𝔄.Coords :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ
    (fun v w => WithLp.toLp 2 fun k =>
      ((1 / 4 : ℝ) * 𝔄.cut k x) • ∑ l, quadCoords (𝔄.transition k l x (v l)) (𝔄.transition k l x (w l)))
    (fun v v' w => by ext1 k; simp [Finset.sum_add_distrib, smul_add])
    (fun c v w => by ext1 k; simp [← Finset.smul_sum, smul_comm c])
    (fun v w w' => by ext1 k; simp [Finset.sum_add_distrib, smul_add])
    (fun c v w => by ext1 k; simp [← Finset.smul_sum, smul_comm c])

/-- **The field of the quadratic map.** -/
def quadField : C(M, 𝔄.Fields →L[ℝ] 𝔄.Fields →L[ℝ] 𝔄.Coords) :=
  ⟨𝔄.quadAt, continuous_clm_apply.2 fun _ => continuous_clm_apply.2 fun _ =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
      (continuous_const.mul (𝔄.contMDiff_cut k).continuous).smul
        (continuous_finsetSum _ fun l _ =>
          (quadCoords.continuous.comp ((𝔄.continuous_transition k l).clm_apply
            continuous_const)).clm_apply ((𝔄.continuous_transition k l).clm_apply continuous_const)))⟩

/-- The value of the field of the quadratic map. -/
theorem quadField_apply (x : M) (v w : 𝔄.Fields) (k : Fin 𝔄.count) :
    𝔄.quadField x v w k = ((1 / 4 : ℝ) * 𝔄.cut k x) •
      ∑ l, quadCoords (𝔄.transition k l x (v l)) (𝔄.transition k l x (w l)) := rfl

/-- **The quadratic map of a spinor in a frame.** -/
theorem quadField_plusField (ψ : S.plusSections) (x : M) (k : Fin 𝔄.count) :
    𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k =
      ((1 / 4 : ℝ) * 𝔄.cut k x) • quadCoords (𝔄.plusReading k ψ.1 x) (𝔄.plusReading k ψ.1 x) := by
  rw [quadField_apply]
  by_cases hc : 𝔄.cut k x = 0
  · simp [hc]
  congr 1
  have hk := 𝔄.mem_domain_of_cut_ne_zero hc
  have he : 𝔄.ext k x = 1 := 𝔄.ext_eq_one k x (subset_closure hc)
  have hl : ∀ l, 𝔄.transition k l x (𝔄.plusField ψ x l) =
      𝔄.cut l x • 𝔄.plusReading k ψ.1 x := fun l => by
    rw [plusField_apply, map_smul]
    by_cases hcl : 𝔄.cut l x = 0
    · simp [hcl]
    congr 1
    rw [transition, he, 𝔄.ext_eq_one l x (subset_closure hcl), one_mul, one_smul, plusReading,
      matrixRealCLM_apply, WithLp.ofLp_toLp, plusReading, plusCoord, plusCoord, mulVec_mulVec,
      S.coordPlus_mul _ _ _ x ⟨⟨hk.2, (𝔄.mem_domain_of_cut_ne_zero hcl).2⟩, S.mem_baseSet_at x⟩]
  simp only [hl, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul, ← sq, ← Finset.sum_smul,
    𝔄.sum_sq_cut, one_smul]

/-- **The quadratic map of a spinor has norm a quarter of the square of the norm.** -/
theorem norm_quadField_plusField (ψ : S.plusSections) (x : M) :
    ‖𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x)‖ ^ 2 =
      1 / 16 * ‖𝔄.plusField ψ x‖ ^ 4 := by
  rw [PiLp.norm_sq_eq_of_L2, 𝔄.norm_plusField]
  calc ∑ k, ‖𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k‖ ^ 2
      = ∑ k, 𝔄.cut k x ^ 2 * (1 / 16 * ‖(WithLp.toLp 2 (ψ.1 x) : Spinor)‖ ^ 4) :=
        Finset.sum_congr rfl fun k _ => by
          rw [quadField_plusField, norm_smul, norm_quadCoords_self, mul_pow, Real.norm_eq_abs,
            sq_abs]
          by_cases hc : 𝔄.cut k x = 0
          · simp [hc]
          · rw [𝔄.norm_plusReading (𝔄.mem_domain_of_cut_ne_zero hc)]
            ring
    _ = _ := by rw [← Finset.sum_mul, 𝔄.sum_sq_cut, one_mul]

/-- The endomorphism of the exterior derivative of a one-form, in a frame. -/
def curvatureEndo (k : Fin 𝔄.count) (a : smoothForms (𝓡 4) M 1) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • S.cliffordTwoForm (𝔄.index k) x (extDeriv (𝓡 4) a.1 x)

/-- The coordinates of the endomorphism are continuous where the frame is defined. -/
theorem continuousOn_endoCoords_curvatureEndo (k : Fin 𝔄.count) (a : smoothForms (𝓡 4) M 1) :
    ContinuousOn (fun x => endoCoords (𝔄.curvatureEndo k a x)) (𝔄.domain k) := by
  set φ := 𝔄.chart k with hφ
  set U := φ.target ∩ φ.symm ⁻¹' S.baseSet (𝔄.index k)
  set F := fun y => Complex.I • ((1 / 2 : ℝ) • ∑ m, ∑ l,
    (fderiv ℝ (formComponent (𝔄.center k) a.1 l) y (EuclideanSpace.single m 1) -
      fderiv ℝ (formComponent (𝔄.center k) a.1 m) y (EuclideanSpace.single l 1)) •
        -((S.symbolMatrix (𝔄.index k) φ m y)ᴴ * S.symbolMatrix (𝔄.index k) φ l y)) with hF
  have hS : ∀ m, ContinuousOn (fun y => S.symbolMatrix (𝔄.index k) φ m y) U := fun m =>
    continuousOn_pi.2 fun r => continuousOn_pi.2 fun s =>
      (contDiffOn_clifford_chartPush (chart_mem_atlas _ _) (S.contMDiffOn_clifford _ r s)
        (contDiffOn_chartCoframe (chart_mem_atlas _ _) m)).continuousOn
  have hd : ∀ j (v : EuclideanSpace ℝ (Fin 4)),
      ContinuousOn (fun y => fderiv ℝ (formComponent (𝔄.center k) a.1 j) y v) U := fun j v =>
    (((contDiffOn_formComponent (𝔄.center k) a.2 j).continuousOn_fderiv_of_isOpen φ.open_target
      (by simp)).clm_apply continuousOn_const).mono inter_subset_left
  have hterm : ∀ m l : Fin 4, ContinuousOn (fun y =>
      (fderiv ℝ (formComponent (𝔄.center k) a.1 l) y (EuclideanSpace.single m 1) -
        fderiv ℝ (formComponent (𝔄.center k) a.1 m) y (EuclideanSpace.single l 1)) •
          -((S.symbolMatrix (𝔄.index k) φ m y)ᴴ * S.symbolMatrix (𝔄.index k) φ l y)) U := fun m l =>
    ((hd l _).sub (hd m _)).smul
      ((continuous_id.matrix_conjTranspose.comp_continuousOn (hS m)).mul (hS l)).neg
  have hFc : ContinuousOn F U :=
    ((continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun l _ =>
      hterm m l).const_smul (1 / 2 : ℝ)).const_smul Complex.I
  have heq : ∀ y ∈ φ.target, 𝔄.curvatureEndo k a (φ.symm y) = F y := fun y hy => by
    rw [curvatureEndo, cliffordTwoForm_chart S (chart_mem_atlas _ _) hy]
    simp only [hF]
    refine congrArg (Complex.I • ·) (congrArg ((1 / 2 : ℝ) • ·) ?_)
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      congrArg (fun r : ℝ => r • -((S.symbolMatrix (𝔄.index k) φ m y)ᴴ *
        S.symbolMatrix (𝔄.index k) φ l y)) (extDeriv_chartPush_pair (𝔄.center k) a.2 hy m l)
  have hlin : Continuous (endoCoords : Matrix (Fin 2) (Fin 2) ℂ → EuclideanSpace ℝ (Fin 3)) :=
    endoCoords.continuous_of_finiteDimensional
  refine (hlin.comp_continuousOn (hFc.comp (𝔄.continuousOn_chart k) (𝔄.mapsTo_chart k))).congr
    fun x hx => ?_
  have := heq (φ x) (φ.map_source hx.1)
  rw [φ.left_inv hx.1] at this
  exact congrArg endoCoords this

/-- **The action of `d a` as a function.** -/
def curvatureField : smoothForms (𝓡 4) M 1 →ₗ[ℝ] C(M, 𝔄.Coords) where
  toFun a := ⟨fun x => WithLp.toLp 2 fun k => 𝔄.cut k x • endoCoords (𝔄.curvatureEndo k a x),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_of_tsupport fun x hx =>
      (𝔄.contMDiff_cut k).continuous.continuousAt.smul
        ((𝔄.continuousOn_endoCoords_curvatureEndo k a).continuousAt ((𝔄.isOpen_domain k).mem_nhds
          (𝔄.tsupport_cut k (tsupport_smul_subset_left _ _ hx)))))⟩
  map_add' a b := by
    ext x k : 3
    have h : extDeriv (𝓡 4) (a.1 + b.1) x = extDeriv (𝓡 4) a.1 x + extDeriv (𝓡 4) b.1 x :=
      congrFun (map_add (extDerivLinear (𝓡 4) M 1) a b) x
    simp [curvatureEndo, h, cliffordTwoForm_add]
  map_smul' c a := by
    ext x k : 3
    have h : extDeriv (𝓡 4) (c • a.1) x = c • extDeriv (𝓡 4) a.1 x :=
      congrFun (map_smul (extDerivLinear (𝓡 4) M 1) c a) x
    simp [curvatureEndo, h, cliffordTwoForm_smul, smul_comm Complex.I c, smul_comm (𝔄.cut k x) c]

/-- The value of the action of `d a`. -/
theorem curvatureField_apply (a : smoothForms (𝓡 4) M 1) (x : M) (k : Fin 𝔄.count) :
    𝔄.curvatureField a x k = 𝔄.cut k x • endoCoords (𝔄.curvatureEndo k a x) := rfl

end SpinorAtlas

end Manifold.SpincStructureFour
