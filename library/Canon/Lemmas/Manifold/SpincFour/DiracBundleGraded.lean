/-
The complex inner product of sections and the two halves of a graded Dirac operator.
-/
import Canon.Lemmas.Analysis.HeatTrace.Index
import Canon.Lemmas.Analysis.HeatTrace.RegularEigenbasis
import Canon.Lemmas.Manifold.DiracBundle.Grading
import Canon.Lemmas.Manifold.SpincFour.DiracBundleCharts

/-!
# The halves of a graded Dirac operator in `L²`

The sections of a Dirac bundle over the cover of a spin-c structure carry the complex inner
product of `L²`.  A grading splits them into two orthogonal halves which the Dirac operator
exchanges by adjoint maps; the operator being regular, each half has a finite dimensional kernel
and the range of one is the orthogonal of the kernel of the other.

## Main definitions

* `Manifold.SpincStructureFour.complexInner B μ`: the inner product.
* `plusHalf`, `minusHalf`, `diracPlusHalf`, `diracMinusHalf`: the halves.

## Main results

* `isGradedOperator_diracEnd`: the hypotheses of the heat trace lemmas.
* `index_diracPlusHalf`: the index as a difference of zero eigenspaces.
-/

open Bundle Matrix Module Set Filter MeasureTheory
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}
  {κ : Type} [Fintype κ] [DecidableEq κ] (B : DiracBundle g S.frameCover κ)

section

variable [T2Space M] [CompactSpace M] [MeasurableSpace E4] [BorelSpace E4]
  (μ : Measure E4) [μ.IsAddHaarMeasure]

/-- The real inner product of two sections. -/
def realInner (ψ φ : B.sections) : ℝ :=
  (bundleCharts B).sectionInner μ (sectionsEquiv B ψ).1 (sectionsEquiv B φ).1

/-- The complex inner product of two sections, conjugate linear in the first. -/
def complexInner (ψ φ : B.sections) : ℂ :=
  ⟨realInner B μ ψ φ, realInner B μ (Complex.I • ψ) φ⟩

/-- The real inner product of sections through that of the readings. -/
theorem realInner_eq (ψ φ : B.sections) :
    realInner B μ ψ φ = letI := (bundleCharts B).normedAddCommGroup μ
      letI := (bundleCharts B).innerProductSpace μ
      inner ℝ (sectionsEquiv B ψ : (bundleCharts B).SmoothSection) (sectionsEquiv B φ) :=
  rfl

/-- The real inner product is symmetric. -/
theorem realInner_comm (ψ φ : B.sections) : realInner B μ ψ φ = realInner B μ φ ψ := by
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  rw [realInner_eq, realInner_eq]
  exact real_inner_comm _ _

/-- The real inner product is linear in the first section. -/
theorem realInner_add_smul (r s : ℝ) (ψ ψ' φ : B.sections) :
    realInner B μ (r • ψ + s • ψ') φ = r * realInner B μ ψ φ + s * realInner B μ ψ' φ := by
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  rw [realInner_eq, realInner_eq, realInner_eq, map_add, map_smul, map_smul, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]

omit [BorelSpace E4] [μ.IsAddHaarMeasure] in
/-- The real inner product of two sections is the same for two pairs that pair equally at every
point. -/
theorem realInner_congr {ψ φ ψ' φ' : B.sections}
    (h : ∀ c : S.Cover, inner ℝ (bundleCoord B c c (ψ.1 c.base)) (bundleCoord B c c (φ.1 c.base)) =
      inner ℝ (bundleCoord B c c (ψ'.1 c.base)) (bundleCoord B c c (φ'.1 c.base))) :
    realInner B μ ψ φ = realInner B μ ψ' φ' := by
  have e : (bundleCharts B).innerDensity (sectionsEquiv B ψ).1 (sectionsEquiv B φ).1 =
      (bundleCharts B).innerDensity (sectionsEquiv B ψ').1 (sectionsEquiv B φ').1 :=
    funext fun c => congrArg ((bundleCharts B).density c * ·) (h c)
  simp only [realInner, DiracSystem.SectionCharts.sectionInner, e]

omit [T2Space M] [CompactSpace M] [MeasurableSpace E4] [BorelSpace E4] in
/-- In the frame chosen at a point the coordinates are the vector. -/
theorem bundleCoord_self (c : S.Cover) (w : κ → ℂ) : bundleCoord B c c w = WithLp.toLp 2 w := by
  rw [bundleCoord_apply, B.coord_self (S.mem_baseSet_at _), one_mulVec]

/-- Multiplication by `i` is skew. -/
theorem realInner_I_smul (ψ φ : B.sections) :
    realInner B μ (Complex.I • ψ) φ = -realInner B μ ψ (Complex.I • φ) := by
  have h : realInner B μ (Complex.I • ψ) φ = realInner B μ ((-1 : ℝ) • ψ) (Complex.I • φ) :=
    realInner_congr B μ fun c => by
      simp only [bundleCoord_self]
      show inner ℝ (WithLp.toLp 2 (Complex.I • ψ.1 c.base) : EuclideanSpace ℂ κ)
        (WithLp.toLp 2 (φ.1 c.base)) = inner ℝ (WithLp.toLp 2 ((-1 : ℝ) • ψ.1 c.base))
        (WithLp.toLp 2 (Complex.I • φ.1 c.base))
      simp [PiLp.inner_apply, Complex.inner]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
  have h' := realInner_add_smul B μ (-1) 0 ψ ψ (Complex.I • φ)
  rw [zero_smul, add_zero] at h'
  rw [h, h']
  ring

omit [MeasurableSpace E4] [BorelSpace E4] in
/-- A complex multiple as a real combination. -/
theorem smul_eq_re_add_im {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (c : ℂ) (v : V) : c • v = c.re • v + c.im • (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul]
  simp [← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v)]

/-- The complex inner product as a core. -/
@[implicit_reducible]
def complexCore : InnerProductSpace.Core ℂ B.sections where
  inner := complexInner B μ
  conj_inner_symm ψ φ := by
    refine Complex.ext (realInner_comm B μ φ ψ) ?_
    show -realInner B μ (Complex.I • φ) ψ = realInner B μ (Complex.I • ψ) φ
    rw [realInner_I_smul B μ ψ φ, realInner_comm B μ ψ]
  re_inner_nonneg ψ := by
    let _ := (bundleCharts B).normedAddCommGroup μ
    let _ := (bundleCharts B).innerProductSpace μ
    exact (real_inner_self_nonneg
      (x := (sectionsEquiv B ψ : (bundleCharts B).SmoothSection))).trans_eq (realInner_eq B μ ψ ψ).symm
  definite ψ h := (sectionsEquiv B).injective (((bundleCharts B).eq_zero_of_sectionInner_self μ _
    (congrArg Complex.re h)).trans (map_zero (sectionsEquiv B)).symm)
  add_left ψ ψ' φ := by
    have h := fun a b : B.sections => realInner_add_smul B μ 1 1 a b φ
    simp only [one_smul, one_mul] at h
    refine Complex.ext (h ψ ψ') ?_
    show realInner B μ (Complex.I • (ψ + ψ')) φ = _
    rw [smul_add]
    exact h _ _
  smul_left ψ φ c := by
    have hI : Complex.I • (Complex.I • ψ) = (-1 : ℝ) • ψ := by
      simp [smul_smul]
    refine Complex.ext ?_ ?_
    · show realInner B μ (c • ψ) φ = _
      rw [smul_eq_re_add_im c ψ, realInner_add_smul]
      simp [complexInner]
    · show realInner B μ (Complex.I • (c • ψ)) φ = _
      rw [smul_comm, smul_eq_re_add_im c (Complex.I • ψ), hI, smul_smul, realInner_add_smul]
      simp [complexInner]

/-- The sections with the norm of `L²`. -/
abbrev complexNormedAddCommGroup : NormedAddCommGroup B.sections :=
  (complexCore B μ).toNormedAddCommGroup

/-- The sections as a complex inner product space. -/
abbrev complexInnerProductSpace :
    @InnerProductSpace ℂ B.sections _
      (complexNormedAddCommGroup B μ).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCore _

/-- The Dirac operator is symmetric for the real inner product. -/
theorem realInner_diracOperator (ψ φ : B.sections) :
    realInner B μ (B.diracOperator ψ) φ = realInner B μ ψ (B.diracOperator φ) := by
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  exact (isDirac_diracEnd B μ).isSymmetric (sectionsEquiv B ψ) (sectionsEquiv B φ)

/-- **The Dirac operator is symmetric for the complex inner product.** -/
theorem complexInner_diracOperator (ψ φ : B.sections) :
    complexInner B μ (B.diracOperator ψ) φ = complexInner B μ ψ (B.diracOperator φ) := by
  refine Complex.ext (realInner_diracOperator B μ ψ φ) ?_
  show realInner B μ (Complex.I • B.diracOperator ψ) φ = _
  rw [← map_smul, realInner_diracOperator]
  rfl

end

variable {B} {ε : Matrix κ κ ℂ} (h : B.IsGrading ε)

/-- The sections fixed by the grading. -/
def plusHalf : Submodule ℂ B.sections := LinearMap.ker (h.sectionMap - LinearMap.id)

/-- The sections negated by the grading. -/
def minusHalf : Submodule ℂ B.sections := LinearMap.ker (h.sectionMap + LinearMap.id)

/-- The sections of the positive half. -/
theorem mem_plusHalf {ψ : B.sections} : ψ ∈ plusHalf h ↔ h.sectionMap ψ = ψ := by
  simp [plusHalf, sub_eq_zero]

/-- The sections of the negative half. -/
theorem mem_minusHalf {ψ : B.sections} : ψ ∈ minusHalf h ↔ h.sectionMap ψ = -ψ := by
  simp [minusHalf, add_eq_zero_iff_eq_neg]

/-- The Dirac operator from the positive half to the negative one. -/
def diracPlusHalf : plusHalf h →ₗ[ℂ] minusHalf h :=
  (B.diracOperator ∘ₗ (plusHalf h).subtype).codRestrict _ fun ψ => (mem_minusHalf h).2 <| by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← neg_eq_iff_eq_neg, ← h.dirac_sectionMap,
      (mem_plusHalf h).1 ψ.2]

/-- The Dirac operator from the negative half to the positive one. -/
def diracMinusHalf : minusHalf h →ₗ[ℂ] plusHalf h :=
  (B.diracOperator ∘ₗ (minusHalf h).subtype).codRestrict _ fun ψ => (mem_plusHalf h).2 <| by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← neg_inj, ← h.dirac_sectionMap,
      (mem_minusHalf h).1 ψ.2, map_neg]

/-- The inclusion of the positive half in the sections of the readings. -/
def inclPlus : plusHalf h →ₗ[ℝ] (bundleCharts B).SmoothSection :=
  (sectionsEquiv B).toLinearMap ∘ₗ (plusHalf h).subtype.restrictScalars ℝ

/-- The inclusion of the negative half in the sections of the readings. -/
def inclMinus : minusHalf h →ₗ[ℝ] (bundleCharts B).SmoothSection :=
  (sectionsEquiv B).toLinearMap ∘ₗ (minusHalf h).subtype.restrictScalars ℝ

variable [T2Space M] [CompactSpace M] [MeasurableSpace E4] [BorelSpace E4]
  (μ : Measure E4) [μ.IsAddHaarMeasure]

omit [BorelSpace E4] [μ.IsAddHaarMeasure] in
/-- The grading is symmetric. -/
theorem realInner_sectionMap (ψ φ : B.sections) :
    realInner B μ (h.sectionMap ψ) φ = realInner B μ ψ (h.sectionMap φ) :=
  realInner_congr B μ fun c => by
    simp only [bundleCoord_self]
    show inner ℝ (WithLp.toLp 2 (ε *ᵥ ψ.1 c.base) : EuclideanSpace ℂ κ)
        (WithLp.toLp 2 (φ.1 c.base)) =
      inner ℝ (WithLp.toLp 2 (ψ.1 c.base) : EuclideanSpace ℂ κ) (WithLp.toLp 2 (ε *ᵥ φ.1 c.base))
    have hC : inner ℂ (WithLp.toLp 2 (ε *ᵥ ψ.1 c.base) : EuclideanSpace ℂ κ)
        (WithLp.toLp 2 (φ.1 c.base)) =
      inner ℂ (WithLp.toLp 2 (ψ.1 c.base) : EuclideanSpace ℂ κ)
        (WithLp.toLp 2 (ε *ᵥ φ.1 c.base)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_mulVec, h.conjTranspose_eq]
      rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    exact congrArg Complex.re hC |> fun h' => by
      simpa [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum] using h'

/-- **The halves of a graded Dirac operator are adjoint and make up the whole operator.** -/
theorem isGradedOperator_diracEnd :
    letI := (bundleCharts B).normedAddCommGroup μ
    letI := (bundleCharts B).innerProductSpace μ
    letI := complexNormedAddCommGroup B μ
    letI := complexInnerProductSpace B μ
    HeatTrace.IsGradedOperator (diracPlusHalf h) (diracMinusHalf h)
      (diracEnd B : End ℝ (bundleCharts B).SmoothSection) (inclPlus h) (inclMinus h) := by
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  let _ := complexNormedAddCommGroup B μ
  let _ := complexInnerProductSpace B μ
  refine ⟨fun a b => complexInner_diracOperator B μ a.1 b.1, fun a b => rfl, fun a b => rfl,
    fun a b => ?_, fun s => ?_, fun a => rfl, fun b => rfl⟩
  · show realInner B μ a.1 b.1 = 0
    have e := realInner_sectionMap h μ a.1 b.1
    rw [(mem_plusHalf h).1 a.2, (mem_minusHalf h).1 b.2, realInner_comm B μ a.1 (-b.1),
      show -b.1 = (-1 : ℝ) • b.1 + (0 : ℝ) • b.1 by simp, realInner_add_smul,
      realInner_comm B μ b.1 a.1] at e
    linarith
  · obtain ⟨ψ, rfl⟩ := (sectionsEquiv B).surjective s
    refine ⟨⟨(2⁻¹ : ℂ) • (ψ + h.sectionMap ψ), (mem_plusHalf h).2 ?_⟩,
      ⟨(2⁻¹ : ℂ) • (ψ - h.sectionMap ψ), (mem_minusHalf h).2 ?_⟩, ?_⟩
    · rw [map_smul, map_add, h.sectionMap_sectionMap, add_comm]
    · rw [map_smul, map_sub, h.sectionMap_sectionMap, ← smul_neg, neg_sub]
    · show sectionsEquiv B ψ = sectionsEquiv B ((2⁻¹ : ℂ) • (ψ + h.sectionMap ψ)) +
        sectionsEquiv B ((2⁻¹ : ℂ) • (ψ - h.sectionMap ψ))
      rw [← map_add, ← smul_add, add_add_sub_cancel, ← two_smul ℂ ψ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Eigenbases of both squares.** -/
theorem exists_eigenbases :
    letI := complexNormedAddCommGroup B μ
    letI := complexInnerProductSpace B μ
    (∃ (ι : Type) (φ : ι → plusHalf h) (eig : ι → ℝ), Orthonormal ℂ φ ∧
      (∀ i, diracMinusHalf h (diracPlusHalf h (φ i)) = (eig i : ℂ) • φ i) ∧ (∀ i, 0 ≤ eig i) ∧
      ∀ v, HasSum (fun i => ‖inner ℂ (φ i) v‖ ^ 2) (‖v‖ ^ 2)) ∧
    ∃ (ι : Type) (φ : ι → minusHalf h) (eig : ι → ℝ), Orthonormal ℂ φ ∧
      (∀ i, diracPlusHalf h (diracMinusHalf h (φ i)) = (eig i : ℂ) • φ i) ∧ (∀ i, 0 ≤ eig i) ∧
      ∀ v, HasSum (fun i => ‖inner ℂ (φ i) v‖ ^ 2) (‖v‖ ^ 2) :=
  letI := (bundleCharts B).normedAddCommGroup μ
  letI := (bundleCharts B).innerProductSpace μ
  letI := complexNormedAddCommGroup B μ
  letI := complexInnerProductSpace B μ
  ⟨(isGradedOperator_diracEnd h μ).exists_eigenbasis (regularOperator_diracEnd B μ),
    (isGradedOperator_diracEnd h μ).swap.exists_eigenbasis (regularOperator_diracEnd B μ)⟩

omit [MeasurableSpace E4] [BorelSpace E4] in
/-- **The index of the first half is a difference of zero eigenspaces.** -/
theorem index_diracPlusHalf :
    Module.Finite ℂ (LinearMap.ker (diracPlusHalf h)) ∧
      Module.Finite ℂ (minusHalf h ⧸ LinearMap.range (diracPlusHalf h)) ∧
        (diracPlusHalf h).index =
          (finrank ℂ (LinearMap.ker (diracMinusHalf h ∘ₗ diracPlusHalf h)) : ℤ) -
            finrank ℂ (LinearMap.ker (diracPlusHalf h ∘ₗ diracMinusHalf h)) := by
  borelize E4
  set μ : Measure E4 := Measure.addHaar
  let _ := (bundleCharts B).normedAddCommGroup μ
  let _ := (bundleCharts B).innerProductSpace μ
  let _ := complexNormedAddCommGroup B μ
  let _ := complexInnerProductSpace B μ
  have hG := isGradedOperator_diracEnd h μ
  have hT := regularOperator_diracEnd B μ
  have := hG.swap.finiteDimensional_ker hT
  have hsolve : ∀ f, (∀ u, diracMinusHalf h u = 0 → inner ℂ u f = 0) →
      ∃ v, diracPlusHalf h v = f := fun f hf =>
    hG.exists_apply_eq (fun f hf => (isDirac_diracEnd B μ).exists_apply_eq hf) hf
  exact ⟨hG.finiteDimensional_ker hT, HeatTrace.finite_quotient_range hG.adjoint hsolve,
    HeatTrace.index_eq_sub_finrank_ker hG.adjoint hsolve⟩

end Manifold.SpincStructureFour
