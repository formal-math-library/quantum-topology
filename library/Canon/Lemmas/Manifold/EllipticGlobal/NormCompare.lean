/-
The sizes of an atlas and the test operators bound each other.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.EllipticGlobal.TestOperator
import Canon.Geometry.Manifold.DifferentialOperator.SobolevSection

/-!
# Comparison of the sizes with the test operators

On a closed Riemannian manifold the size of order `k` of an atlas is equivalent to the `L²` norms
of finitely many differential operators of order at most `k` to functions, and bounds those of all
of them.  So cut-offs are bounded and differential operators lose at most their order.

## Main results

* `EllipticPatch.Patch.exists_eLpNorm_apply_le`: an operator to functions in one patch.
* `EllipticPatch.Atlas.exists_eLpNorm_apply_le`: an operator to functions in an atlas.
* `EllipticPatch.Atlas.exists_testOperators_size_le`: finitely many operators bound the size.
* `EllipticPatch.Atlas.cutoffBounded`, `EllipticPatch.Atlas.operatorBounded`: the bounds the
  elliptic estimates use.
* `EllipticPatch.Atlas.exists_size_le_sobNorm_coeffs`: the size of a section supported in one
  patch.
-/

open Bundle Set Function MeasureTheory EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

section Patch

variable (P : Patch n M) {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
  (he : P.chart.source ⊆ e.baseSet)
include he

omit [CompactSpace M] in
/-- An operator of order at most `k` to functions is bounded, on the sections supported in a fixed
compact part of a patch, by the norm of order `k` of their coefficients. -/
theorem Patch.exists_eLpNorm_apply_le {k : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hD : IsDifferentialOperator k D) {K : Set M} (hK : IsCompact K)
    (hKP : K ⊆ P.chart.source) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V, (∀ x, x ∉ K → s.1 x = 0) →
      eLpNorm (D s).1 2 (Riemannian.volumeMeasure g) ≤ C * sobNorm k (P.coeffs 𝕜 e s.1) := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization M 𝕜) := ⟨Set.mem_singleton _⟩
  obtain ⟨a, ha, hloc, -⟩ := hD.exists_localForm P e (Bundle.Trivial.trivialization M 𝕜) he
    (subset_univ _)
  classical
  have hK' : IsCompact (P.chart '' K) := hK.image_of_continuousOn (P.chart.continuousOn.mono hKP)
  have hK't : P.chart '' K ⊆ P.chart.target := image_subset_iff.2 fun x hx =>
    P.chart.map_source (hKP hx)
  choose! A hA using fun α hα =>
    hK'.exists_bound_of_continuousOn ((ha α hα).continuousOn.mono hK't)
  set c : (Fin n → ℕ) → ℝ := fun α => max (A α) 0 * ‖uncplx 𝕜 F‖
  obtain ⟨C₁, hC₁, hvol⟩ := P.exists_eLpNorm_bounds g hK hKP
  refine ⟨C₁ * ∑ α ∈ DifferentialOperator.multiIndices (Fin n) k,
    ‖c α‖ₑ * ENNReal.ofReal ((2 * Real.pi) ^ k), ENNReal.mul_ne_top hC₁
      (ENNReal.sum_ne_top.2 fun α _ => ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top),
    fun s hs => ?_⟩
  have hSI : P.SupportedIn s.1 := ⟨K, hK, hKP, hs⟩
  obtain ⟨hd, -, hcube⟩ := P.contDiff_cread (𝕜 := 𝕜) he s.2 hSI
  have h0 : ∀ x, x ∉ K → (D s).1 x = 0 := fun x hx =>
    apply_eq_zero_of_notMem hD hK.isClosed hs hx
  set G : (Fin n → ℕ) → (Fin n → ℝ) → ℝ := fun α =>
    c α • fun y => ‖multiPartial α (P.cread 𝕜 e s.1) y‖
  have hG : ∀ α, Continuous (G α) := fun α =>
    ((DifferentialOperator.contDiff_multiPartial α hd).continuous.norm).const_smul (c α)
  have hc0 : ∀ α, 0 ≤ c α := fun α => mul_nonneg (le_max_right _ _) (norm_nonneg _)
  set f : M → ℂ := fun x => toC 𝕜 ((D s).1 x)
  have hf : Continuous f := (toC 𝕜).continuous.comp (continuous_contMDiffSections_trivial (D s))
  have hf0 : ∀ x, x ∉ K → f x = 0 := fun x hx => by simp [f, h0 x hx]
  have hnorm : eLpNorm (D s).1 2 (Riemannian.volumeMeasure g) =
      eLpNorm f 2 (Riemannian.volumeMeasure g) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => (norm_toC _).symm)
  have hpt : ∀ y, ‖P.chart.target.indicator (f ∘ P.chart.symm) y‖ ≤
      (∑ α ∈ DifferentialOperator.multiIndices (Fin n) k, G α) y := by
    intro y
    rw [Finset.sum_apply]
    have hpos : 0 ≤ ∑ α ∈ DifferentialOperator.multiIndices (Fin n) k, G α y :=
      Finset.sum_nonneg fun α _ => mul_nonneg (hc0 α) (norm_nonneg _)
    by_cases hy : y ∈ P.chart '' K
    · have h := hloc s y (hK't hy)
      rw [P.read_of_mem _ (hK't hy)] at h
      rw [indicator_of_mem (hK't hy)]
      refine ((norm_toC _).trans (congrArg norm h)).trans_le ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun α hα => ?_
      have hr : multiPartial α (P.read e s.1) y =
          uncplx 𝕜 F (multiPartial α (P.cread 𝕜 e s.1) y) := by
        refine Eq.trans ?_ (DifferentialOperator.multiPartial_clm_comp isOpen_univ α
          (uncplx 𝕜 F) hd.contDiffOn (mem_univ y))
        simp [Patch.cread]
      refine (((a α y).le_opNorm _).trans (mul_le_mul ((hA α hα y hy).trans (le_max_left _ 0))
        (hr ▸ (uncplx 𝕜 F).le_opNorm _) (norm_nonneg _) (le_max_right _ _))).trans_eq ?_
      simp [G, c, mul_assoc]
    · refine (le_of_eq ?_).trans hpos
      rw [norm_eq_zero]
      exact indicator_apply_eq_zero.2 fun hyt =>
        hf0 _ fun h => hy ⟨_, h, P.chart.right_inv hyt⟩
  rw [hnorm]
  refine (hvol f hf.aestronglyMeasurable (support_subset_iff'.2 hf0)).1.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul' le_rfl ((eLpNorm_mono_real hpt).trans
    ((eLpNorm_sum_le (fun α _ => (hG α).aestronglyMeasurable) one_le_two).trans
      (Finset.sum_le_sum fun α hα => ?_)))
  rw [mul_assoc]
  refine eLpNorm_const_smul_le.trans (mul_le_mul' le_rfl ?_)
  rw [eLpNorm_norm]
  exact eLpNorm_multiPartial_le (DifferentialOperator.mem_multiIndices.1 hα) hcube hd

end Patch

variable {A : Atlas n M} (hA : A.Fits F V)
include hA

/-- An operator of order at most `k` to functions is bounded by the size of order `k`. -/
theorem Atlas.exists_eLpNorm_apply_le {k : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hD : IsDifferentialOperator k D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s, eLpNorm (D s).1 2 (Riemannian.volumeMeasure g) ≤ C * A.size k s := by
  choose C hC hle using fun i => (A.patch i).exists_eLpNorm_apply_le g (hA i) hD
    (isClosed_tsupport (A.weight i)).isCompact (A.tsupport_subset i)
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.2 fun i _ => hC i, fun s => ?_⟩
  have e : (D s).1 = ∑ i, ((D (A.piece i s)).1 : M → 𝕜) := by
    conv_lhs => rw [← A.sum_piece s, map_sum]
    simp
  rw [e, Finset.sum_mul]
  refine (eLpNorm_sum_le (fun i _ => (continuous_contMDiffSections_trivial
    (D (A.piece i s))).aestronglyMeasurable) one_le_two).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (hle i (A.piece i s) fun x hx => by
    simp [Atlas.piece, image_eq_zero_of_notMem_tsupport hx]).trans (mul_le_mul' le_rfl
      (Finset.single_le_sum (f := fun j => sobNorm (k : ℤ) (A.pieceCoeffs j s))
        (fun _ _ => bot_le) (Finset.mem_univ i)))

/-- Finitely many operators of order at most `k` to functions bound the size of order `k`. -/
theorem Atlas.exists_testOperators_size_le (k : ℕ) :
    ∃ (N : ℕ) (Q : Fin N → contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜]
        contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)),
      (∀ a, IsDifferentialOperator k (Q a)) ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s,
        A.size k s ≤ C * ∑ a, eLpNorm (Q a s).1 2 (Riemannian.volumeMeasure g) := by
  classical
  choose N Q hQ C hC hle using fun i => (A.patch i).exists_testOperators_sobNorm_le
    (𝕜 := 𝕜) (F := F) (V := V) (hA i) g (A.weight i) (A.tsupport_subset i) k
  let ε := (Fintype.equivFin (Σ i, Fin (N i))).symm
  refine ⟨_, fun a => Q (ε a).1 (ε a).2, fun a => hQ _ _, ∑ i, C i,
    ENNReal.sum_ne_top.2 fun i _ => hC i, fun s => ?_⟩
  rw [Equiv.sum_comp ε fun p => eLpNorm (Q p.1 p.2 s).1 2 (Riemannian.volumeMeasure g),
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (hle i s).trans (mul_le_mul' ?_ le_rfl)
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)

include g in
/-- A cut-off inside a patch is bounded by the size. -/
theorem Atlas.cutoffBounded : A.CutoffBounded 𝕜 F V := by
  intro i θ hθ k
  obtain ⟨N, Q, hQ, C, hC, hle⟩ := (A.patch i).exists_testOperators_sobNorm_le
    (𝕜 := 𝕜) (F := F) (V := V) (hA i) g θ hθ k
  choose B hB hb using fun a => Atlas.exists_eLpNorm_apply_le g hA (hQ a)
  refine ⟨C * ∑ a, B a, ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.2 fun a _ => hB a), fun s => ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact (hle s).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => hb a s))

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

include g in
/-- Differential operators lose at most their order. -/
theorem Atlas.operatorBounded (hA' : A.Fits F' W) : A.OperatorBounded 𝕜 F V F' W := by
  intro j E hE k
  obtain ⟨N, Q, hQ, C, hC, hle⟩ :=
    Atlas.exists_testOperators_size_le (𝕜 := 𝕜) (F := F') (V := W) g hA' k
  choose B hB hb using fun a => Atlas.exists_eLpNorm_apply_le g hA ((hQ a).comp hE)
  refine ⟨C * ∑ a, B a, ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.2 fun a _ => hB a), fun s => ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact (hle (E s)).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => hb a s))

include g in
/-- The size of a section cut off in a patch is bounded by the norm of its coefficients in that
patch. -/
theorem Atlas.exists_size_le_sobNorm_coeffs (i : Fin A.card) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hθ : tsupport θ ⊆ (A.patch i).chart.source) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      A.size k (contMDiffSections.smulFun θ s) ≤ C * sobNorm k ((A.patch i).coeffs 𝕜
        (trivializationAt F V (A.center i)) (contMDiffSections.smulFun θ s).1) := by
  obtain ⟨N, Q, hQ, C, hC, hle⟩ :=
    Atlas.exists_testOperators_size_le (𝕜 := 𝕜) (F := F) (V := V) g hA k
  choose B hB hb using fun a => (A.patch i).exists_eLpNorm_apply_le g (hA i) (hQ a)
    (isClosed_tsupport θ).isCompact hθ
  refine ⟨C * ∑ a, B a, ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.2 fun a _ => hB a), fun s => ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact (hle _).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ => hb a _ fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]))

end EllipticPatch
