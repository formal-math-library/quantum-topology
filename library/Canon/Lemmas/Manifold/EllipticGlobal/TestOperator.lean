/-
Test operators reading the derivatives of a section in a patch.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Canon.Lemmas.Analysis.EllipticTorus.Freeze
import Canon.Lemmas.Manifold.DifferentialOperator.Generators
import Canon.Lemmas.Manifold.EllipticGlobal.Estimate
import Canon.Lemmas.Manifold.EllipticPatch.Volume

/-!
# Test operators of a patch

With a cut-off in a patch the partial derivatives of functions and the coordinates of sections
are differential operators on the whole manifold (`Manifold.patchDeriv`, `Manifold.cutoffCoord`).
Their composites give finitely many operators to functions, of order at most `k`, whose `L²` norms
bound the norm of order `k` of a section cut off in the patch.

## Main results

* `EllipticPatch.Patch.exists_coordPartial`: the derivatives of the coordinates of a cut-off
  section are differential operators.
* `EllipticPatch.Patch.exists_testOperators_sobNorm_le`: they control the norm of order `k`.
-/

open Bundle Set Function Filter MeasureTheory EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  (P : Patch n M) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (hθ : tsupport θ ⊆ P.chart.source)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
  (he : P.chart.source ⊆ e.baseSet)

variable [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]

omit θ hθ in
include he in
/-- A derivative of a coordinate of a cut-off section, extended by zero, is a differential
operator of the order of the derivative. -/
theorem Patch.exists_coordPartial (ψ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hψ : tsupport ψ ⊆ P.chart.source) (j : Fin (Module.finrank 𝕜 F)) (l : List (Fin n)) :
    ∃ Q : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      IsDifferentialOperator l.length Q ∧ ∀ s, (Q s).1 = P.chart.source.indicator fun x =>
        fibreCoord 𝕜 F j
          (partialList l (P.read e (contMDiffSections.smulFun ψ s).1) (P.chart x)) := by
  obtain ⟨θ, hθ1, hθ⟩ := exists_cutoff_eq_one (n := n) (isClosed_tsupport ψ)
    P.chart.open_source hψ
  have hr := fun s : contMDiffSections (𝓡 n) 𝕜 F V => P.contDiff_read he
    (contMDiffSections.smulFun ψ s).2 (isClosed_tsupport ψ).isCompact hψ
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  -- a quantity that vanishes off the support of `ψ` is not changed by the cut-off
  have key : ∀ (l : List (Fin n)) (s : contMDiffSections (𝓡 n) 𝕜 F V) x, x ∈ P.chart.source →
      (θ x : 𝕜) * fibreCoord 𝕜 F j
          (partialList l (P.read e (contMDiffSections.smulFun ψ s).1) (P.chart x)) =
        fibreCoord 𝕜 F j
          (partialList l (P.read e (contMDiffSections.smulFun ψ s).1) (P.chart x)) := by
    intro l s x hx
    by_cases hK : x ∈ tsupport ψ
    · simp [hθ1 x hK]
    · rw [partialList_eq_zero_of_notMem_tsupport (fun h => ?_) l, map_zero, mul_zero]
      obtain ⟨x', hx', he'⟩ := (hr s).2.2 h
      exact hK (P.chart.injOn (hψ hx') hx he' ▸ hx')
  induction l with
  | nil =>
    refine ⟨cutoffCoord θ e (hθ.trans he) (fibreCoord 𝕜 F j) ∘ₗ contMDiffSections.smulFun ψ,
      (isDifferentialOperator_cutoffCoord θ e (hθ.trans he) _).comp
        (isDifferentialOperator_smulFun ψ), fun s => funext fun x => ?_⟩
    rw [LinearMap.comp_apply, cutoffCoord_apply]
    by_cases hx : x ∈ P.chart.source
    · rw [indicator_of_mem hx, ← key [] s x hx, partialList,
        P.read_of_mem _ (P.chart.map_source hx), P.chart.left_inv hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)]
  | cons i l ih =>
    obtain ⟨Q, hQ, hQe⟩ := ih
    refine ⟨patchDeriv θ P hθ (Pi.single i 1) ∘ₗ Q,
      ((isDifferentialOperator_patchDeriv θ P hθ _).comp hQ).mono (by simp [add_comm]),
      fun s => funext fun x => ?_⟩
    rw [LinearMap.comp_apply, patchDeriv_apply, patchDerivFun, RCLike.real_smul_eq_coe_mul]
    by_cases hx : x ∈ P.chart.source
    · have hev : (Q s).1 ∘ P.chart.symm =ᶠ[𝓝 (P.chart x)]
          partialList l fun y => (fibreCoord 𝕜 F j).restrictScalars ℝ
            (P.read e (contMDiffSections.smulFun ψ s).1 y) := by
        filter_upwards [P.chart.open_target.mem_nhds (P.chart.map_source hx)] with y hy
        rw [DifferentialOperator.partialList_clm_comp isOpen_univ l _
          (hr s).1.contDiffOn (mem_univ y), comp_apply, hQe,
          indicator_of_mem (P.chart.map_target hy), P.chart.right_inv hy]
        rfl
      rw [indicator_of_mem hx, ← key (i :: l) s x hx, hev.fderiv_eq]
      exact congrArg _ (DifferentialOperator.partialList_clm_comp isOpen_univ (i :: l)
        ((fibreCoord 𝕜 F j).restrictScalars ℝ) (hr s).1.contDiffOn (mem_univ _))
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hθ h)]

variable [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

omit θ hθ in
include he in
/-- Finitely many test operators of order at most `k` bound the norm of order `k` of the
coefficients of a cut-off section. -/
theorem Patch.exists_testOperators_sobNorm_le (ψ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hψ : tsupport ψ ⊆ P.chart.source) (k : ℕ) :
    ∃ (N : ℕ) (Q : Fin N → contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜]
        contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)),
      (∀ a, IsDifferentialOperator k (Q a)) ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s,
        sobNorm k (P.coeffs 𝕜 e (contMDiffSections.smulFun ψ s).1) ≤
          C * ∑ a, eLpNorm (Q a s).1 2 (Riemannian.volumeMeasure g) := by
  classical
  let L : Option (Fin n) → List (Fin n) := fun o => o.elim [] fun i => indexList (Pi.single i k)
  have hL : ∀ o, (L o).length ≤ k := by
    rintro (_ | i)
    · simp [L]
    · simp [L, length_indexList, degree]
  choose Q hQ hQe using fun o j => P.exists_coordPartial (𝕜 := 𝕜) (F := F) (V := V) he ψ hψ j (L o)
  let ε := (Fintype.equivFin (Option (Fin n) × Fin (Module.finrank 𝕜 F))).symm
  refine ⟨_, fun a => Q (ε a).1 (ε a).2, fun a => (hQ _ _).mono (hL _), ?_⟩
  obtain ⟨C₁, hC₁, hvol⟩ := P.exists_eLpNorm_bounds g (isClosed_tsupport ψ).isCompact hψ
  obtain ⟨C₂, hC₂, hsob⟩ := exists_sobNorm_coeff_le (ι := Fin n) (E := CoordSpace 𝕜 F) k
  refine ⟨C₂ * C₁, ENNReal.mul_ne_top hC₂ hC₁, fun s => ?_⟩
  have hSI : P.SupportedIn (contMDiffSections.smulFun ψ s).1 := supportedIn_smulFun P ψ hψ s
  obtain ⟨hd, htgt, hcube⟩ := P.contDiff_cread (𝕜 := 𝕜) he (contMDiffSections.smulFun ψ s).2 hSI
  obtain ⟨hrd, -, hrs⟩ := P.contDiff_read he (contMDiffSections.smulFun ψ s).2
    (isClosed_tsupport ψ).isCompact hψ fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hbound : ∀ o, eLpNorm (partialList (L o) (P.cread 𝕜 e (contMDiffSections.smulFun ψ s).1))
      2 volume ≤ C₁ * ∑ j, eLpNorm (Q o j s).1 2 (Riemannian.volumeMeasure g) := by
    intro o
    set f : M → CoordSpace 𝕜 F := fun x =>
      ∑ j, toC 𝕜 ((Q o j s).1 x) • EuclideanSpace.single j (1 : ℂ)
    have hc : ∀ j, Continuous fun x =>
        toC 𝕜 ((Q o j s).1 x) • (EuclideanSpace.single j (1 : ℂ) : CoordSpace 𝕜 F) := fun j =>
      ((toC 𝕜).continuous.comp (mem_contMDiffSections_trivial_iff.1 (Q o j s).2).continuous).smul continuous_const
    have hf : AEStronglyMeasurable f (Riemannian.volumeMeasure g) :=
      (continuous_finsetSum _ fun j _ => hc j).aestronglyMeasurable
    have hfs : support f ⊆ tsupport ψ := support_subset_iff'.2 fun x hx => by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : (Q o j s).1 x = 0 := by
        rw [hQe]
        refine indicator_apply_eq_zero.2 fun hxs => ?_
        rw [partialList_eq_zero_of_notMem_tsupport (fun h => ?_), map_zero]
        obtain ⟨x', hx', he'⟩ := hrs h
        exact hx (P.chart.injOn (hψ hx') hxs he' ▸ hx')
      rw [h0, map_zero]
      simp
    have heq : P.chart.target.indicator (f ∘ P.chart.symm) =
        partialList (L o) (P.cread 𝕜 e (contMDiffSections.smulFun ψ s).1) := funext fun y => by
      by_cases hy : y ∈ P.chart.target
      · rw [indicator_of_mem hy]
        show _ = partialList (L o)
          (fun y => cplx 𝕜 F (P.read e (contMDiffSections.smulFun ψ s).1 y)) y
        rw [DifferentialOperator.partialList_clm_comp isOpen_univ (L o) (cplx 𝕜 F)
          hrd.contDiffOn (mem_univ y)]
        ext i
        simp [f, hQe, P.chart.map_target hy, P.chart.right_inv hy, cplx_apply, fibreCoord,
          Pi.single_apply]
      · rw [indicator_of_notMem hy,
          partialList_eq_zero_of_notMem_tsupport fun h => hy (htgt h)]
    rw [← heq]
    refine (hvol f hf hfs).2.trans (mul_le_mul' le_rfl ?_)
    calc eLpNorm f 2 (Riemannian.volumeMeasure g)
        = eLpNorm (∑ j, fun x => toC 𝕜 ((Q o j s).1 x) • EuclideanSpace.single j (1 : ℂ)) 2
            (Riemannian.volumeMeasure g) := by
          refine congrArg (eLpNorm · 2 _) (funext fun x => ?_)
          simp [f]
      _ ≤ ∑ j, eLpNorm (fun x => toC 𝕜 ((Q o j s).1 x) • EuclideanSpace.single j (1 : ℂ)) 2
            (Riemannian.volumeMeasure g) :=
          eLpNorm_sum_le (fun j _ => (hc j).aestronglyMeasurable) one_le_two
      _ = _ := Finset.sum_congr rfl fun j _ =>
          eLpNorm_congr_norm_ae (ae_of_all _ fun x => by simp [norm_smul, norm_toC])
  refine ((hsob _ hcube hd).trans (mul_le_mul' le_rfl ?_)).trans (mul_assoc _ _ _).symm.le
  rw [Equiv.sum_comp ε fun p => eLpNorm (Q p.1 p.2 s).1 2 (Riemannian.volumeMeasure g),
    Fintype.sum_prod_type, Fintype.sum_option, mul_add]
  exact add_le_add (hbound none)
    ((Finset.sum_le_sum fun i _ => hbound (some i)).trans_eq (Finset.mul_sum _ _ _).symm)

end EllipticPatch
