/-
Finite dimensional spaces of continuous functions on a compact group separate its points.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma

/-!
# Translation invariant spaces of functions on a compact group

Convolution with a symmetric continuous kernel is a compact self-adjoint operator on `L²` that
commutes with translations.  Its eigenfunctions for nonzero eigenvalues are continuous and span
finite dimensional translation invariant spaces, and these separate the points of the group: this
is the separation part of the theorem of Peter and Weyl.

## Main results

* `CompactGroup.translate`: left translation of continuous functions.
* `CompactGroup.exists_submodule_translate_ne`: separation.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation of continuous functions. -/
def translate (g : G) : C(G, ℝ) →L[ℝ] C(G, ℝ) :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun x => g⁻¹ * x, by fun_prop⟩

/-- The value of a translate. -/
@[simp] theorem translate_apply (g : G) (f : C(G, ℝ)) (x : G) : translate g f x = f (g⁻¹ * x) :=
  rfl

/-- The translate by a product. -/
theorem translate_mul (g h : G) (f : C(G, ℝ)) :
    translate (g * h) f = translate g (translate h f) := by
  ext x
  simp [mul_assoc]

/-- Translation by the identity. -/
@[simp] theorem translate_one (f : C(G, ℝ)) : translate 1 f = f := by
  ext x
  simp

/-- The translates of a function depend continuously on the group element. -/
theorem continuous_translate (f : C(G, ℝ)) : Continuous fun g => translate g f :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun p : G × G => f (p.1⁻¹ * p.2) by fun_prop)

/-- The kernel of the convolution with `k`: the translates of `k`, in `L²`. -/
def kernelCurve [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (k : C(G, ℝ)) : C(G, Lp ℝ 2 μ) :=
  ⟨fun x => ContinuousMap.toLp 2 μ ℝ (translate x k),
    (ContinuousMap.toLp 2 μ ℝ).continuous.comp (continuous_translate k)⟩

/-- Convolution with `k`, from `L²` to the continuous functions. -/
def convolution [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (k : C(G, ℝ)) : Lp ℝ 2 μ →L[ℝ] C(G, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => ⟪kernelCurve μ k x, f⟫_ℝ, by fun_prop⟩
      map_add' := fun f h => ContinuousMap.ext fun x => by simp [inner_add_right]
      map_smul' := fun c f => ContinuousMap.ext fun x => by simp [real_inner_smul_right] }
    ‖kernelCurve μ k‖ fun f => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((kernelCurve μ k).norm_coe_le_norm x) (norm_nonneg f))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ]

/-- The value of a convolution. -/
theorem convolution_apply (k : C(G, ℝ)) (f : Lp ℝ 2 μ) (x : G) :
    convolution μ k f x = ⟪ContinuousMap.toLp 2 μ ℝ (translate x k), f⟫_ℝ :=
  rfl

/-- The convolution of a continuous function is an integral. -/
theorem convolution_toLp (k f : C(G, ℝ)) (x : G) :
    convolution μ k (ContinuousMap.toLp 2 μ ℝ f) x = ∫ y, f y * k (x⁻¹ * y) ∂μ := by
  rw [convolution_apply, ContinuousMap.inner_toLp]
  simp

/-- Convolution followed by the inclusion in `L²` is a compact operator. -/
theorem isCompactOperator_convolution (k : C(G, ℝ)) :
    IsCompactOperator (ContinuousMap.toLp 2 μ ℝ ∘L convolution μ k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
  set T := (ContinuousMap.toLp 2 μ ℝ ∘L convolution μ k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  refine IsClosed.closure_subset_iff isClosed_setOfPred_isCompactOperator |>.2 subset_rfl
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  set c := ‖(ContinuousMap.toLp 2 μ ℝ : C(G, ℝ) →L[ℝ] Lp ℝ 2 μ)‖
  have hc : (0 : ℝ) < c + 1 := by positivity
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1
    (isCompact_range (kernelCurve μ k).continuous).totallyBounded (ε / (c + 1)) (by positivity)
  have := ht.fintype
  let P := Submodule.span ℝ t
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ ht
  have : P.HasOrthogonalProjection := inferInstance
  refine ⟨T ∘L P.starProjection, ?_, ?_⟩
  · have h0 : IsCompactOperator (P.orthogonalProjectionOnto : Lp ℝ 2 μ → P) :=
      have : ProperSpace P := FiniteDimensional.proper_real P
      isCompactOperator_of_locallyCompactSpace_dom P.orthogonalProjectionOnto
    exact (h0.clm_comp P.subtypeL).clm_comp T
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (by positivity : 0 ≤ c * (ε / (c + 1))) fun f => ?_)
      (by rw [mul_div, div_lt_iff₀ hc]; nlinarith)
    have h1 : ‖convolution μ k f - convolution μ k (P.starProjection f)‖ ≤
        ε / (c + 1) * ‖f‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      set y := kernelCurve μ k x
      rw [ContinuousMap.sub_apply]
      show ‖⟪y, f⟫_ℝ - ⟪y, P.starProjection f⟫_ℝ‖ ≤ _
      rw [← Submodule.inner_starProjection_left_eq_right, ← inner_sub_left]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      obtain ⟨z, hz, hzy⟩ := Set.mem_iUnion₂.1 (hcover ⟨x, rfl⟩)
      rw [Submodule.starProjection_minimal]
      refine (ciInf_le ⟨0, Set.forall_mem_range.2 fun i => norm_nonneg _⟩
        (⟨z, Submodule.subset_span hz⟩ : P)).trans ?_
      simpa [← dist_eq_norm] using hzy.le
    calc ‖(T - T ∘L P.starProjection) f‖
        = ‖ContinuousMap.toLp 2 μ ℝ
            (convolution μ k f - convolution μ k (P.starProjection f))‖ := by
          rw [map_sub]; rfl
      _ ≤ c * (ε / (c + 1) * ‖f‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ = c * (ε / (c + 1)) * ‖f‖ := (mul_assoc _ _ _).symm

/-- A symmetric kernel gives a self-adjoint operator. -/
theorem isSymmetric_convolution [T2Space G] [μ.WeaklyRegular] {k : C(G, ℝ)}
    (hk : ∀ x, k x⁻¹ = k x) :
    (ContinuousMap.toLp 2 μ ℝ ∘L convolution μ k : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ).IsSymmetric := by
  intro f h
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℝ : C(G, ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.ofNat_ne_top
  refine hd.induction_on₂ (p := fun f h =>
    ⟪ContinuousMap.toLp 2 μ ℝ (convolution μ k f), h⟫_ℝ =
      ⟪f, ContinuousMap.toLp 2 μ ℝ (convolution μ k h)⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => ?_) f h
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  simp only [convolution_toLp, conj_trivial, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport]
  · refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
    show b y * (a x * k (y⁻¹ * x)) = b y * k (x⁻¹ * y) * a x
    rw [← hk (y⁻¹ * x), mul_inv_rev, inv_inv]
    ring
  · fun_prop
  · exact HasCompactSupport.of_compactSpace _

/-- Convolution commutes with translations. -/
theorem convolution_translate [μ.IsMulLeftInvariant] (k f : C(G, ℝ)) (g : G) :
    convolution μ k (ContinuousMap.toLp 2 μ ℝ (translate g f)) =
      translate g (convolution μ k (ContinuousMap.toLp 2 μ ℝ f)) := by
  ext x
  simp only [translate_apply, convolution_toLp]
  rw [← integral_mul_left_eq_self _ g]
  simp [mul_assoc]

/-- An element that acts trivially on every finite dimensional invariant space of continuous
functions fixes every convolution with a symmetric kernel. -/
theorem translate_convolution_eq [T2Space G] [μ.WeaklyRegular] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {g : G}
    (hg : ∀ V : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ V →
      (∀ a, ∀ f ∈ V, translate a f ∈ V) → ∀ f ∈ V, translate g f = f)
    {k : C(G, ℝ)} (hk : ∀ x, k x⁻¹ = k x) (f : Lp ℝ 2 μ) :
    translate g (convolution μ k f) = convolution μ k f := by
  set A := convolution μ k
  set T := (ContinuousMap.toLp 2 μ ℝ ∘L A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  have hinj := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ (E := ℝ)
  let S : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.eqLocus (translate g ∘L A).toLinearMap A.toLinearMap
  have hS : IsClosed (S : Set (Lp ℝ 2 μ)) := isClosed_eq (translate g ∘L A).continuous A.continuous
  have hle : ⨆ c, Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c ≤ S := by
    refine iSup_le fun c h hc => ?_
    rw [Module.End.mem_eigenspace_iff] at hc
    have hc' : ContinuousMap.toLp 2 μ ℝ (A h) = c • h := hc
    show translate g (A h) = A h
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [zero_smul, ← map_zero (ContinuousMap.toLp 2 μ ℝ)] at hc'
      rw [hinj hc', map_zero]
    let V := Module.End.eigenspace
      (A ∘L ContinuousMap.toLp 2 μ ℝ : C(G, ℝ) →L[ℝ] C(G, ℝ)).toLinearMap c
    have hV : ∀ φ, φ ∈ V ↔ A (ContinuousMap.toLp 2 μ ℝ φ) = c • φ := fun φ =>
      Module.End.mem_eigenspace_iff
    have hfin : FiniteDimensional ℝ V := by
      have := T.finite_dimensional_eigenspace (isCompactOperator_convolution k) c hc0
      refine Module.Finite.of_injective
        (((ContinuousMap.toLp 2 μ ℝ : C(G, ℝ) →L[ℝ] Lp ℝ 2 μ).toLinearMap ∘ₗ V.subtype).codRestrict
          (Module.End.eigenspace (T : Module.End ℝ (Lp ℝ 2 μ)) c) fun φ => ?_)
        fun φ ψ h => Subtype.ext (hinj (congrArg Subtype.val h))
      rw [Module.End.mem_eigenspace_iff]
      show ContinuousMap.toLp 2 μ ℝ (A (ContinuousMap.toLp 2 μ ℝ (φ : C(G, ℝ)))) = _
      rw [(hV _).1 φ.2, map_smul]
      rfl
    refine hg V hfin (fun a φ hφ => (hV _).2 ?_) (A h) ((hV _).2 ?_)
    · rw [show A _ = _ from convolution_translate k φ a, (hV _).1 hφ, map_smul]
    · rw [hc', map_smul]
  have htop := Submodule.topologicalClosure_eq_top_iff.2
    (T.orthogonalComplement_iSup_eigenspaces_eq_bot (isCompactOperator_convolution k)
      (isSymmetric_convolution hk))
  have := Submodule.topologicalClosure_minimal _ hle hS
  rw [htop] at this
  exact this (Submodule.mem_top (x := f))

omit [MeasurableSpace G] [BorelSpace G] in
/-- **Separation of points by finite dimensional translation invariant spaces.** Every element
other than `1` of a compact group moves an element of a finite dimensional space of continuous
functions that is invariant under translations. -/
theorem exists_submodule_translate_ne [T2Space G] {g : G} (hg : g ≠ 1) :
    ∃ V : Submodule ℝ C(G, ℝ), FiniteDimensional ℝ V ∧
      (∀ a, ∀ f ∈ V, translate a f ∈ V) ∧ ∃ f ∈ V, translate g f ≠ f := by
  by_contra! H
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  obtain ⟨u, hu1, hu0, hu⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g)) (isClosed_singleton (x := (1 : G)))
    (Set.disjoint_singleton.2 hg)
  let k : C(G, ℝ) := u + u.comp ⟨fun x => x⁻¹, continuous_inv⟩
  have hk : ∀ x, k x⁻¹ = k x := fun x => by simp [k, add_comm]
  have heq : translate g⁻¹ k = k := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ
    refine ext_inner_right ℝ fun f => ?_
    have := DFunLike.congr_fun (translate_convolution_eq (μ := μ) H hk f) (1 : G)
    simpa [convolution_apply] using this
  have := DFunLike.congr_fun heq 1
  simp [k] at this
  have h1 : u 1 = 1 := hu0 (Set.mem_singleton 1)
  have h2 : u g = 0 := hu1 (Set.mem_singleton g)
  linarith [(hu g⁻¹).2]

end CompactGroup
