/-
The range of the extensions of an elliptic operator.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Canon.Lemmas.Manifold.EllipticGlobal.Adapted
import Canon.Lemmas.Manifold.EllipticGlobal.ClosedRange
import Canon.Lemmas.Manifold.EllipticGlobal.L2Norm
import Canon.Lemmas.Manifold.EllipticGlobal.Regularity
import Canon.Lemmas.Manifold.EllipticGlobal.SobolevBridge
import Canon.Lemmas.Manifold.EllipticGlobal.WeakCoeff

/-!
# The range of an elliptic operator

In the Hilbert space of square integrable sections the orthogonal complement of the closure of
the range of an elliptic operator consists of weak, hence smooth, solutions of the adjoint
equation.  With the closedness of the range and the regularity of solutions this identifies the
range of every extension with the annihilator of the kernel of the formal adjoint.

## Main definitions

* `Manifold.L2Sections`: smooth sections with the `L²` product.
* `Manifold.toSectionL2`: their inclusion in the completion.

## Main results

* `EllipticPatch.Atlas.IsAdapted.range_sobolevExtension`: the range.
-/

open Bundle MeasureTheory Set Function Filter Manifold UniformSpace EllipticTorus
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (𝕜 : Type*) [RCLike 𝕜]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]

variable {𝕜 F V}

/-- The `L²` product is additive on the left. -/
theorem sectionInner_add_left (s s' t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g (s + s') t = sectionInner g s t + sectionInner g s' t := by
  simp only [sectionInner, Submodule.coe_add, Pi.add_apply, inner_add_left]
  exact integral_add (integrable_inner_section g _ _) (integrable_inner_section g _ _)

/-- The `L²` product is conjugate homogeneous on the left. -/
theorem sectionInner_smul_left (c : 𝕜) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g (c • s) t = conj c * sectionInner g s t := by
  simp only [sectionInner, Submodule.coe_smul, Pi.smul_apply, inner_smul_left]
  exact integral_const_mul _ _

/-- The `L²` square is nonnegative. -/
theorem re_sectionInner_self_nonneg (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    0 ≤ RCLike.re (sectionInner g s s) := by
  rw [sectionInner, ← integral_re (integrable_inner_section g _ _)]
  exact integral_nonneg fun x => inner_self_nonneg

variable (𝕜 F V)

/-- The smooth sections, to carry the `L²` product of `g`. -/
def L2Sections (_g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) : Type _ :=
  contMDiffSections (𝓡 n) 𝕜 F V

instance : AddCommGroup (L2Sections 𝕜 F V g) :=
  inferInstanceAs (AddCommGroup (contMDiffSections (𝓡 n) 𝕜 F V))

instance : Module 𝕜 (L2Sections 𝕜 F V g) :=
  inferInstanceAs (Module 𝕜 (contMDiffSections (𝓡 n) 𝕜 F V))

/-- The `L²` product as an inner product. -/
@[instance_reducible]
def l2Core : InnerProductSpace.Core 𝕜 (L2Sections 𝕜 F V g) where
  inner s t := sectionInner g (F := F) (V := V) s t
  conj_inner_symm s t := sectionInner_conj_symm g t s
  re_inner_nonneg s := re_sectionInner_self_nonneg g s
  add_left s s' t := sectionInner_add_left g s s' t
  smul_left s t c := sectionInner_smul_left g c s t
  definite s h := eq_zero_of_sectionInner_self g s h

instance : NormedAddCommGroup (L2Sections 𝕜 F V g) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := l2Core g 𝕜 F V)

instance : InnerProductSpace 𝕜 (L2Sections 𝕜 F V g) :=
  InnerProductSpace.ofCore (l2Core g 𝕜 F V).toCore

variable {F V}

/-- A smooth section in the completion for the `L²` product. -/
def toSectionL2 :
    contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] Completion (L2Sections 𝕜 F V g) :=
  (Completion.toComplL (𝕜 := 𝕜) (E := L2Sections 𝕜 F V g)).toLinearMap ∘ₗ
    { toFun := fun s => s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

variable {𝕜}

/-- The product in the completion is the `L²` product. -/
theorem inner_toSectionL2 (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    ⟪toSectionL2 g 𝕜 s, toSectionL2 g 𝕜 t⟫_𝕜 = sectionInner g s t :=
  Completion.inner_coe (𝕜 := 𝕜) (E := L2Sections 𝕜 F V g) s t

/-- The norm in the completion is the `L²` norm. -/
theorem enorm_toSectionL2 (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    ‖toSectionL2 g 𝕜 s‖ₑ = ENNReal.ofReal (Real.sqrt (RCLike.re (sectionInner g s s))) := by
  rw [← ofReal_norm, norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_toSectionL2]

/-- The smooth sections are dense in the completion. -/
theorem denseRange_toSectionL2 :
    DenseRange (toSectionL2 g 𝕜 : contMDiffSections (𝓡 n) 𝕜 F V → _) :=
  Completion.denseRange_coe (α := L2Sections 𝕜 F V g)

end Manifold

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]
  {A : Atlas n M}

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- The size of a difference does not depend on the order of its terms. -/
theorem Atlas.size_sub_comm (hA : A.Fits F V) (k : ℤ) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k (s - t) = A.size k (t - s) := by
  simp only [Atlas.size, Atlas.pieceCoeffs_sub hA]
  exact Finset.sum_congr rfl fun i _ => by rw [← sobNorm_neg, neg_sub]

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- The size of a difference through a third section. -/
theorem Atlas.size_sub_le (hA : A.Fits F V) (k : ℤ) (s t r : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k (s - t) ≤ A.size k (s - r) + A.size k (t - r) := by
  rw [Atlas.size_sub_comm hA k t r]
  simpa using Atlas.size_add_le hA k (s - r) (r - t)

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- The difference of two sequences Cauchy in a size is Cauchy in it. -/
theorem Atlas.cauchy_sub (hA : A.Fits F V) {k : ℤ} {s t : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s a - s b) ≤ ε)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (t a - t b) ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k ((s a - t a) - (s b - t b)) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs _ (ENNReal.half_pos hε.ne')
  obtain ⟨N', hN'⟩ := ht _ (ENNReal.half_pos hε.ne')
  refine ⟨max N N', fun a ha b hb => ?_⟩
  rw [show (s a - t a) - (s b - t b) = (s a - s b) + (t b - t a) by abel, ← ENNReal.add_halves ε]
  exact (Atlas.size_add_le hA _ _ _).trans (add_le_add
    (hN a (le_of_max_le_left ha) b (le_of_max_le_left hb))
    (hN' b (le_of_max_le_right hb) a (le_of_max_le_right ha)))

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- A sequence whose limit of order zero is reached in every order has a smooth limit. -/
theorem Atlas.exists_tendsto_size_zero (hA : A.Fits F V) {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (h : ∀ k : ℕ, ∃ w : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (w a - w b) ≤ ε) ∧
      Tendsto (fun j => A.size 0 (w j - s j)) atTop (𝓝 0)) :
    ∃ s₀, Tendsto (fun j => A.size 0 (s j - s₀)) atTop (𝓝 0) := by
  choose w hw hws using h
  obtain ⟨s₀, hs₀⟩ := Atlas.exists_tendsto_size hA hw fun k =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hws k).add (hws 0)) (fun _ => bot_le)
      fun j => Atlas.size_sub_le hA 0 (w k j) (w 0 j) (s j)
  refine ⟨s₀, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => A.size 0 (w 0 j - s j) + A.size 0 (w 0 j - s₀)) atTop (𝓝 0) by
      simpa using (hws 0).add (hs₀ 0)) (fun _ => bot_le) fun j => ?_⟩
  rw [Atlas.size_sub_comm hA 0 (w 0 j) (s j), Atlas.size_sub_comm hA 0 (w 0 j) s₀]
  exact Atlas.size_sub_le hA 0 (s j) s₀ (w 0 j)

variable {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}

omit [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W] in
/-- A weak solution of the adjoint equation is a smooth solution. -/
theorem Atlas.IsAdapted.exists_smooth_of_weak (h' : A.IsAdapted (m + 1) D')
    {t : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (t a - t b) ≤ ε)
    (hweak : ∀ s, Tendsto (fun j => sectionInner g s (D' (t j))) atTop (𝓝 0)) :
    ∃ t₀, Tendsto (fun j => A.size 0 (t j - t₀)) atTop (𝓝 0) := by
  have h0 : ∀ k : ℤ, A.size k (0 : contMDiffSections (𝓡 n) 𝕜 F V) = 0 := fun k =>
    nonpos_iff_eq_zero.1 (by simpa using Atlas.size_sum_le h'.fits' (∅ : Finset ℕ) k fun _ => 0)
  refine Atlas.exists_tendsto_size_zero h'.fits fun k => ?_
  obtain ⟨w, hw, hwt⟩ := h'.exists_seq_of_weak (Atlas.exists_size_le_sobNorm_coeffs g h'.fits) k ht
    (g := fun _ => 0) (fun ε _ => ⟨0, fun a _ b _ => by simp [h0]⟩)
    fun i θ hθ p => by
      simpa using (A.patch i).tendsto_coeffs_of_tendsto_sectionInner (h'.fits' i) g hweak hθ p
  exact ⟨w, fun ε hε => (hw ε hε).imp fun N hN a ha b hb =>
    (Atlas.size_mono (by push_cast; omega) _).trans (hN a ha b hb), hwt⟩

/-- A sequence Cauchy in the size of order zero with limit orthogonal to the kernel of the adjoint is,
up to a null sequence, a sequence of images. -/
theorem Atlas.IsAdapted.exists_image_seq (h' : A.IsAdapted (m + 1) D')
    (hadj : IsFormalAdjoint g D D')
    {gs : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (hgs0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (gs a - gs b) ≤ ε)
    (hperp : ∀ t ∈ LinearMap.ker D',
      Tendsto (fun j => sectionInner g t (gs j)) atTop (𝓝 0)) :
    ∃ s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      Tendsto (fun j => A.size 0 (D (s j) - gs j)) atTop (𝓝 0) := by
  set T := toSectionL2 g 𝕜 (F := F') (V := W)
  obtain ⟨C₁, hC₁, hT⟩ := Atlas.exists_sqrt_sectionInner_le (𝕜 := 𝕜) (V := W) g h'.fits
  have hl2' := Atlas.exists_size_zero_le (𝕜 := 𝕜) (V := W) g h'.fits
  simp only [← enorm_toSectionL2] at hT hl2'
  obtain ⟨C₂, hC₂, hT'⟩ := hl2'
  have hedist : ∀ a b : contMDiffSections (𝓡 n) 𝕜 F' W, edist (T a) (T b) = ‖T (a - b)‖ₑ := fun a b => by
    rw [map_sub, edist_eq_enorm_sub]
  -- the limit in the completion
  have hcau : CauchySeq fun j => T (gs j) := EMetric.cauchySeq_iff.2 fun ε hε => by
    have hC : C₁ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC₁, ENNReal.one_ne_top⟩
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨0, fun a _ b _ => edist_lt_top _ _⟩
    obtain ⟨N, hN⟩ := hgs0 (ε / 2 / (C₁ + 1)) (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hC)
    refine ⟨N, fun a ha b hb => lt_of_le_of_lt ?_ (ENNReal.half_lt_self hε.ne' hεt)⟩
    rw [hedist]
    exact ((hT _).trans (mul_le_mul' le_self_add (hN a ha b hb))).trans ENNReal.mul_div_le
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete hcau
  set R := (LinearMap.range (T ∘ₗ D)).topologicalClosure
  have : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set ν := γ - R.starProjection γ with hν
  have hνR : ν ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal γ
  have hrange : ∀ s, T (D s) ∈ R := fun s =>
    Submodule.le_topologicalClosure _ ⟨s, rfl⟩
  -- the orthogonal part is a smooth solution of the adjoint equation
  obtain ⟨x, hx, hxν⟩ := mem_closure_iff_seq_limit.1 (denseRange_toSectionL2 g (𝕜 := 𝕜) ν)
  choose t ht using hx
  have htν : Tendsto (fun j => T (t j)) atTop (𝓝 ν) := hxν.congr fun j => (ht j).symm
  have htc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (t a - t b) ≤ ε := by
    intro ε hε
    have hC : C₂ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC₂, ENNReal.one_ne_top⟩
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 htν.cauchySeq _ (ENNReal.div_pos hε.ne' hC)
    refine ⟨N, fun a ha b hb => ((hT' _).trans (mul_le_mul' (le_self_add (b := 1)) ?_)).trans
      ENNReal.mul_div_le⟩
    exact (hedist _ _).symm.trans_le (hN a ha b hb).le
  have hweak : ∀ s, Tendsto (fun j => sectionInner g s (D' (t j))) atTop (𝓝 0) := fun s => by
    have h1 := tendsto_const_nhds.inner (𝕜 := 𝕜) htν (f := fun _ => T (D s))
    rw [Submodule.inner_right_of_mem_orthogonal (hrange s) hνR] at h1
    exact h1.congr fun j => by rw [inner_toSectionL2, hadj]
  obtain ⟨t₀, ht₀⟩ := h'.exists_smooth_of_weak htc hweak
  have hνt : ν = T t₀ := tendsto_nhds_unique htν <| tendsto_iff_edist_tendsto_0.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul ht₀ (Or.inr hC₁)) (fun _ => bot_le)
      fun j => (hedist _ _).trans_le (hT _)
  have hker : t₀ ∈ LinearMap.ker D' := eq_zero_of_sectionInner_self g _ <| by
    rw [← hadj, ← inner_toSectionL2]
    exact Submodule.inner_right_of_mem_orthogonal (hrange _) (hνt ▸ hνR)
  have hν0 : ν = 0 := by
    have h1 : ⟪T t₀, γ⟫_𝕜 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.inner hγ) ?_
      exact (hperp t₀ hker).congr fun j => by rw [inner_toSectionL2]
    rw [← hνt] at h1
    refine inner_self_eq_zero (𝕜 := 𝕜).1 ?_
    nth_rewrite 2 [hν]
    rw [inner_sub_right, h1, zero_sub, neg_eq_zero]
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem R γ) hνR
  -- so the section is in the closure of the range, which is closed
  have hγR : γ ∈ R := by
    rw [hν, sub_eq_zero] at hν0
    exact hν0 ▸ Submodule.starProjection_apply_mem R γ
  obtain ⟨y, hy, hyγ⟩ := mem_closure_iff_seq_limit.1
    ((Submodule.topologicalClosure_coe _).subset hγR)
  choose s hs using hy
  have hsγ : Tendsto (fun j => T (D (s j))) atTop (𝓝 γ) := hyγ.congr fun j => (hs j).symm
  have hsg : Tendsto (fun j => A.size 0 (D (s j) - gs j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => C₂ * edist (T (D (s j))) (T (gs j))) atTop (𝓝 0) by
        simpa using ENNReal.Tendsto.const_mul (hsγ.edist hγ) (Or.inr hC₂))
      (fun _ => bot_le) fun j => (hT' _).trans_eq (by rw [hedist])
  exact ⟨s, hsg⟩

/-- **The range of an extension.** -/
theorem Atlas.IsAdapted.range_sobolevExtension (h : A.IsAdapted (m + 1) D)
    (h' : A.IsAdapted (m + 1) D') (hadj : IsFormalAdjoint g D D')
    (k : ℕ) :
    (sobolevExtension g k h.isDifferentialOperator).range =
      sobolevAnnihilator g k (LinearMap.ker D') := by
  refine le_antisymm (range_sobolevExtension_le g h.isDifferentialOperator hadj) fun u hu => ?_
  obtain ⟨gs, hgs, hgu⟩ := (Atlas.measuresSobolev g h.fits' k).exists_cauchy_tendsto u
  have hgs0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (gs a - gs b) ≤ ε :=
    fun ε hε => (hgs ε hε).imp fun N hN a ha b hb =>
      (Atlas.size_mono (Int.natCast_nonneg k) _).trans (hN a ha b hb)
  obtain ⟨s, hsg⟩ := h'.exists_image_seq hadj hgs0 fun t ht => by
    have h2 := ((sobolevPairing g k t).continuous.tendsto u).comp hgu
    rw [(mem_sobolevAnnihilator g).1 hu t ht] at h2
    exact h2.congr fun j => by rw [comp_apply, sobolevPairing_toSobolevSections]
  obtain ⟨s', hs', hsg'⟩ := h.exists_cauchy_preimage hgs0 hsg
  obtain ⟨w, hw, hws⟩ := h.exists_seq_of_tendsto (Atlas.exists_size_le_sobNorm_coeffs g h.fits) k
    (fun ε hε => (hs' ε hε).imp fun N hN a ha b hb =>
      (Atlas.size_mono (Int.natCast_nonneg _) _).trans (hN a ha b hb)) hgs hsg'
  have hwm : Tendsto (fun j => A.size ((m + 1 : ℕ) : ℤ) (w j - s' j)) atTop (𝓝 0) :=
    Atlas.tendsto_size_zero_of_cauchy h.fits (Atlas.cauchy_sub h.fits
      (fun ε hε => (hw ε hε).imp fun N hN a ha b hb =>
        (Atlas.size_mono (by push_cast; omega) _).trans (hN a ha b hb)) hs') hws
  obtain ⟨C₀, hC₀, hD0⟩ := h.bounded (m + 1) D h.isDifferentialOperator 0
  obtain ⟨C, hC, hDk⟩ := h.bounded (m + 1) D h.isDifferentialOperator k
  simp only [zero_add, Nat.cast_zero] at hD0
  have hw0 : Tendsto (fun j => A.size 0 (D (w j) - gs j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => C₀ * A.size ((m + 1 : ℕ) : ℤ) (w j - s' j) +
          A.size 0 (D (s' j) - gs j)) atTop (𝓝 0) by
        simpa using (ENNReal.Tendsto.const_mul hwm (Or.inr hC₀)).add hsg')
      (fun _ => bot_le) fun j => ?_
    rw [show D (w j) - gs j = D (w j - s' j) + (D (s' j) - gs j) by rw [map_sub]; abel]
    exact (Atlas.size_add_le h.fits' _ _ _).trans (add_le_add (hD0 _) le_rfl)
  have hDw : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (D (w a) - D (w b)) ≤ ε := by
    intro ε hε
    have hC' : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
    obtain ⟨N, hN⟩ := hw _ (ENNReal.div_pos hε.ne' hC')
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [← map_sub]
    exact ((hDk _).trans (mul_le_mul' le_self_add (hN a ha b hb))).trans ENNReal.mul_div_le
  have hwk := Atlas.tendsto_size_zero_of_cauchy h.fits' (Atlas.cauchy_sub h.fits' hDw hgs) hw0
  obtain ⟨v, hv⟩ := (Atlas.measuresSobolev g h.fits (k + (m + 1))).exists_tendsto_of_cauchy hw
  refine ⟨v, tendsto_nhds_unique
    (((sobolevExtension g k h.isDifferentialOperator).continuous.tendsto v).comp hv) ?_⟩
  have h3 := ((Atlas.measuresSobolev g h.fits' k).tendsto_toSobolevSections_zero_iff.2 hwk).add hgu
  rw [zero_add] at h3
  exact h3.congr fun j => by simp [map_sub]

end EllipticPatch
