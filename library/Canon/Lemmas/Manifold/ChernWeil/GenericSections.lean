/-
Generic complex sections of a real vector bundle of rank three along a four-chain.
-/
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Manifold.ChernWeil.CrossFrame
import Canon.Lemmas.FurtherNotions.P1Number.GeneralPosition
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Generic complex sections

Let `Z` be a real vector bundle of rank three with an inner product.  For three generic sections of
its complexification, at every point of a given four-chain the first is independent of the second or
of the third.

## Main results

* `ChernWeil.exists_spanning_complexSections`: finitely many sections which span over a compact set.
* `ChernWeil.exists_generic_complexSections`: the generic sections.
-/

open Bundle Module Set Filter Matrix
open scoped ComplexOrder Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {ι : Type*}
  {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin n)) ι}

section Gram

variable {N : ℕ} {u : Fin N → ι → M → Fin n → ℂ}

variable (Z u) in
/-- The inner products of sections. -/
def sectionGram (x : M) (a b : Fin N) : ℂ :=
  star (u a (Z.indexAt x) x) ⬝ᵥ u b (Z.indexAt x) x

/-- The inner products can be taken in every frame. -/
theorem sectionGram_eq (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (hu : ∀ a, IsComplexSection I Z id (u a)) {i : ι} {x : M}
    (hi : x ∈ Z.baseSet i) (a b : Fin N) : sectionGram Z u x a b = star (u a i x) ⬝ᵥ u b i x := by
  have hx : x ∈ Z.baseSet i ∩ Z.baseSet (Z.indexAt x) := ⟨hi, Z.mem_baseSet_at x⟩
  rw [sectionGram, (hu a).eq_mulVec i _ x hx, (hu b).eq_mulVec i _ x hx, star_mulVec,
    conjTranspose, transpose_map, map_star_complexMatrix, dotProduct_mulVec, vecMul_vecMul, id_eq,
    transpose_mul_complexMatrix (hZ i _ x hx), vecMul_one]

/-- The inner products are smooth. -/
theorem contMDiff_sectionGram (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (hu : ∀ a, IsComplexSection I Z id (u a)) :
    ContMDiff I 𝓘(ℝ, Fin N → Fin N → ℂ) ∞ (sectionGram Z u) := by
  refine contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b x => ?_
  have hi := Z.mem_baseSet_at x
  have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
      (fun y => star (u a (Z.indexAt x) y) ⬝ᵥ u b (Z.indexAt x) y) x := by
    refine ContMDiffAt.sum fun c _ => ?_
    exact (contDiff_mul (𝕜 := ℝ) (n := ∞)).contMDiff.contMDiffAt.comp x
      ((Complex.conjCLE.contDiff.contMDiff.contMDiffAt.comp x
        (contMDiffAt_pi_space.1 ((hu a).contMDiffAt _ x hi) c)).prodMk_space
          (contMDiffAt_pi_space.1 ((hu b).contMDiffAt _ x hi) c))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(Z.isOpen_baseSet _).mem_nhds hi] with y hy using sectionGram_eq hZ hu hy a b

variable (N) in
/-- A matrix applied to `j` vectors at once. -/
def applyMatrix (j : ℕ) :
    (Fin N → Fin N → ℂ) →L[ℝ] (Fin j → Fin N → ℂ) →L[ℝ] Fin j → Fin N → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G => LinearMap.toContinuousLinearMap
        { toFun := fun v l a => ∑ b, G a b * v l b
          map_add' := fun v w => by
            ext l a
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            ext l a
            simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun G G' => by
        ext v l a
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r G => by
        ext v l a
        simp [Finset.mul_sum, mul_assoc] }

/-- The inner products of sections with a combination of them. -/
theorem applyMatrix_sectionGram (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (hu : ∀ a, IsComplexSection I Z id (u a)) {i : ι} {x : M}
    (hi : x ∈ Z.baseSet i) {j : ℕ} (v : Fin j → Fin N → ℂ) (l : Fin j) (a : Fin N) :
    applyMatrix N j (sectionGram Z u x) v l a = star (u a i x) ⬝ᵥ ∑ b, v l b • u b i x := by
  rw [dotProduct_sum]
  change ∑ b, sectionGram Z u x a b * v l b = _
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sectionGram_eq hZ hu hi, dotProduct_smul, smul_eq_mul, mul_comm]

/-- The matrix of the inner products of spanning sections has rank `n`. -/
theorem le_finrank_range_applyMatrix (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (hu : ∀ a, IsComplexSection I Z id (u a)) {i : ι} {x : M}
    (hi : x ∈ Z.baseSet i) (hspan : Submodule.span ℂ (range fun a => u a i x) = ⊤) (j : ℕ) :
    2 * (n * j) ≤ finrank ℝ (LinearMap.range (applyMatrix N j (sectionGram Z u x) :
      (Fin j → Fin N → ℂ) →ₗ[ℝ] Fin j → Fin N → ℂ)) := by
  let r : (Fin j → Fin n → ℂ) →ₗ[ℝ] Fin j → Fin N → ℂ :=
    { toFun := fun w l a => star (u a i x) ⬝ᵥ w l
      map_add' := fun w w' => funext fun l => funext fun a => dotProduct_add _ _ _
      map_smul' := fun c w => funext fun l => funext fun a =>
        dotProduct_smul c (star (u a i x)) (w l) }
  have hmem (w : Fin n → ℂ) : ∃ v : Fin N → ℂ, ∑ b, v b • u b i x = w :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by rw [hspan]; exact Submodule.mem_top)
  have hrinj : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).2 fun w hw => ?_
    funext l
    obtain ⟨v, hv⟩ := hmem (w l)
    have h0 (b : Fin N) : star (u b i x) ⬝ᵥ w l = 0 := congrFun (congrFun hw l) b
    have h1 : star (∑ b, v b • u b i x) ⬝ᵥ w l = 0 := by
      rw [star_sum, sum_dotProduct]
      exact Finset.sum_eq_zero fun b _ => by rw [star_smul, smul_dotProduct, h0, smul_zero]
    rw [hv] at h1
    exact dotProduct_star_self_eq_zero.1 h1
  have hle : finrank ℝ (LinearMap.range r) ≤ finrank ℝ (LinearMap.range (applyMatrix N j
      (sectionGram Z u x) : (Fin j → Fin N → ℂ) →ₗ[ℝ] Fin j → Fin N → ℂ)) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨w, rfl⟩
    choose v hv using fun l => hmem (w l)
    refine ⟨v, funext fun l => funext fun a => ?_⟩
    exact (applyMatrix_sectionGram hZ hu hi v l a).trans (by rw [hv]; rfl)
  rw [LinearMap.finrank_range_of_inj hrinj] at hle
  refine le_trans (le_of_eq ?_) hle
  simp only [finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **General position**: `j` generic combinations of the sections do not all depend on `k` given
ones at one point of the image of a space of dimension `m`, when `m + 2 j k < 2 n j`. -/
theorem eventually_residual_exists_ne_zero (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (hu : ∀ a, IsComplexSection I Z id (u a)) {m j k : ℕ}
    (hjk : m + 2 * (j * k) < 2 * (n * j)) {f : (Fin m → ℝ) → M}
    (hf : ContMDiff 𝓘(ℝ, Fin m → ℝ) I ∞ f) {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hspan : ∀ x ∈ K, ∀ i, f x ∈ Z.baseSet i → Submodule.span ℂ (range fun a => u a i (f x)) = ⊤)
    (b : Fin k → Fin N → ℂ) : ∀ᶠ v : Fin j → Fin N → ℂ in residual _, ∀ x ∈ K,
      ∀ c : Fin j → Fin k → ℂ, ∃ l, ∀ i, f x ∈ Z.baseSet i →
        ∑ a, (v l + ∑ p, c l p • b p) a • u a i (f x) ≠ 0 := by
  let P := (Fin m → ℝ) × (Fin j → Fin k → ℂ)
  let S (p : P) : (Fin j → Fin N → ℂ) →L[ℝ] Fin j → Fin N → ℂ :=
    applyMatrix N j (sectionGram Z u (f p.1))
  let B (p : P) : Fin j → Fin N → ℂ := S p fun l => ∑ q, p.2 l q • b q
  have hS : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, (Fin j → Fin N → ℂ) →L[ℝ] Fin j → Fin N → ℂ) 1 S :=
    (applyMatrix N j).contDiff.contMDiff.comp (((contMDiff_sectionGram hZ hu).comp
      (hf.comp contDiff_fst.contMDiff)).of_le (by simp))
  have hB : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Fin j → Fin N → ℂ) 1 B := by
    have h : ContDiff ℝ 1 fun (p : (Fin m → ℝ) × (Fin j → Fin k → ℂ)) (l : Fin j) =>
        ∑ q, p.2 l q • b q := by
      fun_prop
    exact hS.clm_apply h.contMDiff
  have hr (p : P) (hp : p.1 ∈ K) : finrank ℝ P <
      finrank ℝ (LinearMap.range (S p : (Fin j → Fin N → ℂ) →ₗ[ℝ] Fin j → Fin N → ℂ)) := by
    refine lt_of_lt_of_le ?_ (le_finrank_range_applyMatrix hZ hu (Z.mem_baseSet_at (f p.1))
      (hspan p.1 hp _ (Z.mem_baseSet_at _)) j)
    rw [finrank_prod]
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_self]
    linarith
  have hK' (r : ℕ) : IsCompact (K ×ˢ Metric.closedBall (0 : Fin j → Fin k → ℂ) r) :=
    hK.prod (isCompact_closedBall _ _)
  have h1 : ∀ᶠ v : Fin j → Fin N → ℂ in residual _, ∀ r : ℕ,
      ∀ p ∈ K ×ˢ Metric.closedBall (0 : Fin j → Fin k → ℂ) r, B p + S p v ≠ 0 :=
    eventually_countable_forall.2 fun r => residual_of_dense_open
      (FurtherNotions.P1.isOpen_forall_ne_zero hB hS (hK' r))
      (FurtherNotions.P1.dense_forall_ne_zero hB hS (hK' r) fun p hp => hr p hp.1)
  filter_upwards [h1] with v hv x hx c
  by_contra! h
  obtain ⟨r, hr⟩ := exists_nat_ge ‖c‖
  refine hv r (x, c) ⟨hx, by simpa using hr⟩ (funext fun l => funext fun a => ?_)
  obtain ⟨i, hi, h0⟩ := h l
  have h2 := (applyMatrix_sectionGram hZ hu hi (fun l => v l + ∑ p, c l p • b p) l a).trans
    ((congrArg _ h0).trans (dotProduct_zero _))
  have h3 : (fun l => v l + ∑ p, c l p • b p) = v + fun l => ∑ p, c l p • b p := rfl
  rw [h3, map_add, add_comm] at h2
  exact h2

end Gram

variable [Z.IsContMDiff I ∞]

/-- A constant vector of a frame, multiplied by a function with support in its domain, is a
section. -/
theorem isComplexSection_smul {k : ι} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hk : tsupport φ ⊆ Z.baseSet k) (w : Fin n → ℂ) :
    IsComplexSection I Z id fun i x => φ x • complexMatrix n (Z.coordChange k i x) *ᵥ w where
  contMDiffAt i x hi := by
    by_cases hx : x ∈ tsupport φ
    · have h1 := (Z.contMDiffOn_coordChange (n := ∞) I k i).contMDiffAt
        (((Z.isOpen_baseSet k).inter (Z.isOpen_baseSet i)).mem_nhds ⟨hk hx, hi⟩)
      have h2 : ContMDiffAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
          (fun x => complexMatrix n (Z.coordChange k i x)) x :=
        (complexMatrixCLM n).contDiff.comp_contMDiffAt h1
      refine contMDiffAt_pi_space.2 fun a => ?_
      let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun C => (C *ᵥ w) a
          map_add' := fun C C' => by rw [Matrix.add_mulVec]; rfl
          map_smul' := fun r C => by rw [Matrix.smul_mulVec]; rfl }
      exact (hφ x).smul (L.contDiff.comp_contMDiffAt h2)
    · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      rw [hy]
      exact zero_smul ℝ _
  eq_mulVec i i' x hx := by
    by_cases hk' : x ∈ Z.baseSet k
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul]
      congr 3
      exact ContinuousLinearMap.ext fun w =>
        (Z.coordChange_comp k i i' x ⟨⟨hk', hx.1⟩, hx.2⟩ w).symm
    · have h0 : φ x = 0 := Function.notMem_support.1 fun h => hk' (hk (subset_tsupport _ h))
      rw [h0, zero_smul, zero_smul, Matrix.mulVec_zero]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- **Finitely many sections span the complexification over a compact set.** -/
theorem exists_spanning_complexSections {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (u : Fin N → ι → M → Fin n → ℂ), (∀ a, IsComplexSection I Z id (u a)) ∧
      ∀ x ∈ K, ∀ i, x ∈ Z.baseSet i → Submodule.span ℂ (range fun a => u a i x) = ⊤ := by
  have h (x : M) : ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ ∧
      tsupport φ ⊆ Z.baseSet (Z.indexAt x) ∧ φ x = 1 := by
    obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
      ((Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x))
    exact ⟨φ, φ.contMDiff, hφ, φ.eq_one⟩
  choose φ hφ hsub h1 using h
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | φ x y ≠ 0}) fun x _ =>
    (isOpen_ne.preimage (hφ x).continuous).mem_nhds (by simp [h1])
  let e := Fintype.equivFin (t × Fin n)
  refine ⟨_, fun a i x => φ (e.symm a).1 x •
    complexMatrix n (Z.coordChange (Z.indexAt (e.symm a).1.1) i x) *ᵥ Pi.single (e.symm a).2 1,
      fun a => isComplexSection_smul (hφ _) (hsub _) _, fun x hx i hi => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  set k := Z.indexAt y
  have hk : x ∈ Z.baseSet k := hsub y (subset_tsupport _ hxy)
  set C := complexMatrix n (Z.coordChange k i x)
  set D := complexMatrix n (Z.coordChange i k x)
  have hCD : C * D = 1 := by
    rw [← map_mul, ← map_one (complexMatrix n)]
    exact congrArg _ (ContinuousLinearMap.ext fun w => (Z.coordChange_comp i k i x
      ⟨⟨hi, hk⟩, hi⟩ w).trans (Z.coordChange_self i x hi w))
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = ∑ b, ((D *ᵥ w) b / φ y x) • (φ y x • C *ᵥ Pi.single b 1) := by
    have h1 : w = ∑ b, (D *ᵥ w) b • C *ᵥ Pi.single b 1 := by
      conv_lhs => rw [← one_mulVec w, ← hCD, ← mulVec_mulVec]
      ext a
      simp [mulVec, dotProduct, mul_comm]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.coe_smul, smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hxy)]
  rw [hw]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨e (⟨y, hy⟩, b), by simp [C, k]⟩)

omit [Z.IsContMDiff I ∞] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Combinations of sections are sections. -/
theorem isComplexSection_sum {N : ℕ} {u : Fin N → ι → M → Fin n → ℂ}
    (hu : ∀ a, IsComplexSection I Z id (u a)) (v : Fin N → ℂ) :
    IsComplexSection I Z id fun i x => ∑ a, v a • u a i x where
  contMDiffAt i x hi := by
    refine ContMDiffAt.sum fun a _ => ?_
    have h : ContDiff ℝ ∞ fun w : Fin n → ℂ => v a • w := contDiff_const_smul _
    exact h.comp_contMDiffAt ((hu a).contMDiffAt i x hi)
  eq_mulVec i k x hx := by
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [(hu a).eq_mulVec i k x hx, mulVec_smul]

/-- **Generic complex sections** along a four-chain: everywhere the first is independent of the
second or of the third. -/
theorem exists_generic_complexSections {Z : VectorBundleCore ℝ M (EuclideanSpace ℝ (Fin 3)) ι}
    [Z.IsContMDiff I ∞] (hZ : ∀ i k, ∀ x ∈ Z.baseSet i ∩ Z.baseSet k, ∀ w,
      ‖Z.coordChange i k x w‖ = ‖w‖) (c : Manifold.SmoothSimplex I M 4 →₀ ℤ) :
    ∃ s : Fin 3 → ι → M → Fin 3 → ℂ, (∀ k, IsComplexSection I Z id (s k)) ∧
      ∀ σ ∈ c.support, ∀ t i, σ.1 t ∈ Z.baseSet i →
        LinearIndependent ℂ ![s 0 i (σ.1 t), s 1 i (σ.1 t)] ∨
          LinearIndependent ℂ ![s 0 i (σ.1 t), s 2 i (σ.1 t)] := by
  choose f hf hσf using fun σ : Manifold.SmoothSimplex I M 4 => σ.exists_eq_map_inclusion
  have hK : IsCompact (⋃ σ ∈ c.support, f σ '' stdSimplex ℝ (Fin 5)) :=
    c.support.isCompact_biUnion fun σ _ =>
      (isCompact_stdSimplex ℝ (Fin 5)).image (hf σ).continuous
  obtain ⟨N, u, hu, hspan⟩ := exists_spanning_complexSections (I := I) (Z := Z) hK
  have hspan' (σ) (hσ : σ ∈ c.support) (x) (hx : x ∈ stdSimplex ℝ (Fin 5)) (i)
      (hi : f σ x ∈ Z.baseSet i) : Submodule.span ℂ (range fun a => u a i (f σ x)) = ⊤ :=
    hspan _ (mem_iUnion₂.2 ⟨σ, hσ, x, hx, rfl⟩) i hi
  obtain ⟨v₀, hv₀⟩ := (dense_of_mem_residual ((Filter.eventually_all_finset c.support).2
    fun σ hσ => eventually_residual_exists_ne_zero hZ hu (m := 5) (j := 1) (k := 0) (by norm_num)
      (hf σ) (isCompact_stdSimplex ℝ (Fin 5)) (hspan' σ hσ) Fin.elim0)).nonempty
  obtain ⟨v, hv⟩ := (dense_of_mem_residual ((Filter.eventually_all_finset c.support).2
    fun σ hσ => eventually_residual_exists_ne_zero hZ hu (m := 5) (j := 2) (k := 1) (by norm_num)
      (hf σ) (isCompact_stdSimplex ℝ (Fin 5)) (hspan' σ hσ) fun _ => v₀ 0)).nonempty
  refine ⟨![fun i x => ∑ a, v₀ 0 a • u a i x, fun i x => ∑ a, v 0 a • u a i x,
    fun i x => ∑ a, v 1 a • u a i x], fun k => ?_, fun σ hσ t i hi => ?_⟩
  · fin_cases k <;> exact isComplexSection_sum hu _
  · have hσt : σ.1 t = f σ t.1 := congrArg (fun τ : Manifold.SmoothSimplex I M 4 => τ.1 t) (hσf σ)
    rw [hσt] at hi ⊢
    obtain ⟨l, h0⟩ := hv₀ σ hσ t.1 t.2 fun _ => Fin.elim0
    obtain rfl : l = 0 := Subsingleton.elim _ _
    replace h0 := h0 i hi
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
    by_contra! h
    have h1 (w : Fin N → ℂ) (hw : ¬ LinearIndependent ℂ
        ![∑ a, v₀ 0 a • u a i (f σ t.1), ∑ a, w a • u a i (f σ t.1)]) :
        ∃ r : ℂ, ∑ a, (w + r • v₀ 0) a • u a i (f σ t.1) = 0 := by
      rw [LinearIndependent.pair_iff' h0] at hw
      push Not at hw
      obtain ⟨r, hr⟩ := hw
      refine ⟨-r, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        mul_smul, ← Finset.smul_sum, ← hr]
      rw [neg_smul, add_neg_cancel]
    obtain ⟨r, hr⟩ := h1 _ h.1
    obtain ⟨r', hr'⟩ := h1 _ h.2
    obtain ⟨l, hl⟩ := hv σ hσ t.1 t.2 ![fun _ => r, fun _ => r']
    refine hl i hi ?_
    fin_cases l
    · simpa using hr
    · simpa using hr'

end ChernWeil

end
