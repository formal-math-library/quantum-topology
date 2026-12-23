/-
The derivatives of tame perturbations on bounded sets of pairs.
-/
import Canon.Lemmas.Analysis.CountableSubsequence
import Canon.Lemmas.MonopoleFloer.Reducible.SimpleSpectrum
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm

/-!
# Derivatives of perturbations on bounded sets

The derivatives of a tame perturbation are bounded operators in square mean.  A set of pairs on a
closed three-manifold with bounded derivatives is precompact, so that one bound holds for the whole
set.  In a family that depends linearly on a parameter in a Banach space the bounds are uniform.

## Main results

* `FurtherProofs.MonopoleKnot.exists_subseq_isSupCauchy_succ`: functions with bounded derivatives
  have a subsequence that converges with one derivative less.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_fieldDerivative_le_of_supSize`: one perturbation.
* `FurtherProofs.MonopoleKnot.TameFamily.exists_fieldNorm_fieldDerivative_le_of_supSize`: families
  of perturbations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : ι → (x : M) → TangentSpace I x} {K : Set M}

/-- Norms of order `k` tend to zero if the derivatives up to this order do so uniformly. -/
private theorem tendsto_supSize_of_foldr {α : Type*} {l : Filter α} {k : ℕ} {f : α → M → V}
    (h : ∀ w : List ι, w.length ≤ k →
      Tendsto (fun a => supSize e K 0 (w.foldr (frameDeriv e) (f a))) l (𝓝 0)) :
    Tendsto (fun a => supSize e K k (f a)) l (𝓝 0) := by
  induction k generalizing f with
  | zero => exact h [] le_rfl
  | succ k ih =>
    have h1 := tendsto_finsetSum Finset.univ fun i _ => ih (f := fun a => frameDeriv e i (f a))
      fun w hw => by simpa using h (w ++ [i]) (by simpa using hw)
    simpa [supSize_succ] using (ih fun w hw => h w (hw.trans k.le_succ)).add h1

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M] [CompactSpace M]
  [FiniteDimensional ℝ V]

/-- **Functions with bounded derivatives** up to the order `k + 1` on a closed manifold have a
subsequence that is a Cauchy sequence in the uniform norm of order `k`. -/
theorem exists_subseq_isSupCauchy_succ (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → M → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) {k : ℕ} {C : ℝ≥0}
    (h : ∀ n, supSize e univ (k + 1) (f n) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSupCauchy e univ k fun n => f (φ n) := by
  have hd (w : List ι) (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (w.foldr (frameDeriv e) (f n)) :=
    contMDiff_foldr_frameDeriv he (hf n) w
  let p (w : List ι) (φ : ℕ → ℕ) : Prop := w.length ≤ k → Tendsto (fun p : ℕ × ℕ =>
    supSize e univ 0 (w.foldr (frameDeriv e) (f (φ p.1)) - w.foldr (frameDeriv e) (f (φ p.2))))
      atTop (𝓝 0)
  obtain ⟨φ, hφ, hp⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w, p w φ := by
    refine FarTopology.InstantonClosed.exists_subseq_forall (fun w φ Φ ψ hφ hψ hΦ hw => ?_)
      fun w φ _ => ?_
    · refine ((hφ hw).comp (hψ.prod_atTop hψ)).congr' ?_
      have h1 := hΦ.prod_mk hΦ
      rw [prod_atTop_atTop_eq] at h1
      filter_upwards [h1] with p hp
      simp [hp.1, hp.2]
    · by_cases hw : w.length ≤ k
      · have h1 (n : ℕ) : supSize e univ 1 (w.foldr (frameDeriv e) (f (φ n))) ≤ C :=
          (supSize_foldr_le 1 w _).trans ((monotone_nat_of_le_succ
            (f := fun m => supSize e univ m (f (φ n))) (fun _ => supSize_le_succ)
              (by omega : 1 + w.length ≤ k + 1)).trans (h (φ n)))
        obtain ⟨ψ, hψ, h2⟩ := exists_subseq_isSupCauchy he (fun n => hd w (φ n)) h1
        exact ⟨ψ, hψ, fun _ => h2⟩
      · exact ⟨id, strictMono_id, fun h => absurd h hw⟩
  refine ⟨φ, hφ, tendsto_supSize_of_foldr fun w hw => ?_⟩
  simpa only [foldr_frameDeriv_sub he (hf _) (hf _)] using hp w hw

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **The derivatives of a tame perturbation** are bounded, in square mean, on sets of pairs with
bounded derivatives. -/
theorem exists_fieldNorm_fieldDerivative_le_of_supSize (hq : IsTame he u q) (D : ℝ≥0) : ∃ C : ℝ,
    ∀ x, IsSmoothField x → supSize e univ 3 (fun y => (x.1 y, x.2 y)) ≤ D →
      ∀ v, IsSmoothField v → fieldNorm e 0 (fieldDerivative q ![v] x) ≤ C * fieldNorm e 0 v := by
  by_contra! H
  choose x hx hxD v hv hlt using fun n : ℕ => H n
  obtain ⟨φ, hφ, h0⟩ := exists_subseq_isSupCauchy_succ he
    (fun n => (hx n).1.prodMk_space (hx n).2) hxD
  obtain ⟨B, hB⟩ := exists_supSize_le_fieldNorm he 2
  have h : Tendsto (fun p : ℕ × ℕ => fieldNorm e 2 (x (φ p.1) - x (φ p.2))) atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_zero_of_le_mul
      (ENNReal.coe_ne_top (r := B)) h0 (.of_forall fun p =>
        (hB _ (isSmoothField_sub (hx (φ p.1)) (hx (φ p.2)))).2))).congr fun p =>
          ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have h1 := hq.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0
  have h2 := h1.2 (fun n _ => x (φ n)) (fun n => isSmoothFamily_const (hx _)) (h.congr fun p =>
    (pathNormNat_const 2 _).symm) 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 h2
  obtain ⟨C, hC⟩ := h1.1 (fun _ => x (φ N)) (isSmoothFamily_const (hx _))
  obtain ⟨n, hn, hCn⟩ := ((eventually_ge_atTop N).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + C))).exists
  have hD (m : ℕ) := isSmoothField_fieldDerivative hq.smooth (hx m) (hv (φ n))
  have hvs (i : Fin 1) : IsSmoothFamily fun _ : ℝ => ![v (φ n)] i := by
    fin_cases i
    exact isSmoothFamily_const (hv _)
  have h3 := hN n hn N le_rfl (fun i _ => ![v (φ n)] i) hvs
  have h4 := hC (fun i _ => ![v (φ n)] i) hvs
  rw [Fin.prod_univ_one] at h3 h4
  have h5 : fieldNorm e 0 (fieldDerivative q ![v (φ n)] (x (φ n)) -
      fieldDerivative q ![v (φ n)] (x (φ N))) ≤ 1 * fieldNorm e 0 (v (φ n)) :=
    (pathNormNat_const 0 _).symm.trans_le (h3.trans_eq (congrArg (1 * ·) (pathNormNat_const 0 _)))
  have h6 : fieldNorm e 0 (fieldDerivative q ![v (φ n)] (x (φ N))) ≤
      C * fieldNorm e 0 (v (φ n)) :=
    (pathNormNat_const 0 _).symm.trans_le (h4.trans_eq (congrArg (C * ·) (pathNormNat_const 0 _)))
  have h7 := fieldNorm_add_le he 0 (isSmoothField_sub (hD (φ n)) (hD (φ N))) (hD (φ N))
  rw [sub_add_cancel] at h7
  have h8 : (1 + C) * fieldNorm e 0 (v (φ n)) ≤ φ n * fieldNorm e 0 (v (φ n)) :=
    mul_le_mul_of_nonneg_right (hCn.trans (Nat.cast_le.2 hφ.le_apply)) (Real.sqrt_nonneg _)
  linarith [hlt (φ n)]

namespace TameFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily he u E)

/-- **Bounds of the derivatives** at the pairs of a set for each parameter are uniform. -/
theorem exists_forall_mem_fieldNorm_le {Z : Set (MonopoleFloer.Field Y)}
    (hZ : ∀ z ∈ Z, IsSmoothField z) (h : ∀ ε, ∃ C : ℝ, ∀ z ∈ Z, ∀ v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative (Q.map ε) ![v] z) ≤ C * fieldNorm e 0 v) :
    ∃ C : ℝ, ∀ z ∈ Z, ∀ ε v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative (Q.map ε) ![v] z) ≤ C * ‖ε‖ * fieldNorm e 0 v := by
  let ι := {i : Z × MonopoleFloer.Field Y // IsSmoothField i.2 ∧ 0 < fieldNorm e 0 i.2}
  have hs (i : ι) : IsSmoothField i.1.1.1 := hZ _ i.1.1.2
  have hD (ε : E) (i : ι) := isSmoothField_fieldDerivative (Q.isTame ε).smooth (hs i) i.2.1
  let p : ι → Seminorm ℝ E := fun i =>
    .of (fun ε => fieldNorm e 0 (fieldDerivative (Q.map ε) ![i.1.2] i.1.1) /
      fieldNorm e 0 i.1.2) (fun ε δ => by
        rw [← add_div, map_add]
        refine div_le_div_of_nonneg_right ?_ i.2.2.le
        have h2 := fieldDerivative_fun_add (Q.isTame ε).smooth (Q.isTame δ).smooth (hs i) i.2.1
        exact (congrArg _ h2).trans_le (fieldNorm_add_le he 0 (hD _ i) (hD _ i)))
      fun r ε => by
        rw [map_smul, MonopoleFloer.fieldDerivative_smul, fieldNorm_smul he 0 (hD _ i),
          Real.norm_eq_abs, mul_div_assoc]
  obtain ⟨C, hC⟩ := exists_forall_seminorm_le p (fun i => by
    obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_family_le Q (hs i) i.2.1
    refine Seminorm.continuous_of_le (q := (C / fieldNorm e 0 i.1.2).toNNReal • normSeminorm ℝ E)
      (continuous_const.mul continuous_norm) fun ε => ?_
    refine (div_le_div_of_nonneg_right (hC ε) i.2.2.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg ε)) fun ε =>
      (h ε).imp fun C hC i => (div_le_iff₀ i.2.2).2 (hC _ i.1.1.2 i.1.2 i.2.1)
  refine ⟨C, fun z hz ε v hv => ?_⟩
  rcases (show 0 ≤ fieldNorm e 0 v from Real.sqrt_nonneg _).eq_or_lt with h0 | h0
  · obtain ⟨C', hC'⟩ := h ε
    have h2 := hC' z hz v hv
    rwa [← h0, mul_zero] at h2 ⊢
  · exact (div_le_iff₀ h0).1 (hC ⟨(⟨z, hz⟩, v), hv, h0⟩ ε)

/-- **The derivatives of the perturbations of a family** are bounded by the parameter on sets of
pairs with bounded derivatives. -/
theorem exists_fieldNorm_fieldDerivative_le_of_supSize (D : ℝ≥0) : ∃ C : ℝ, ∀ x, IsSmoothField x →
    supSize e univ 3 (fun y => (x.1 y, x.2 y)) ≤ D → ∀ ε v, IsSmoothField v →
      fieldNorm e 0 (fieldDerivative (Q.map ε) ![v] x) ≤ C * ‖ε‖ * fieldNorm e 0 v := by
  obtain ⟨C, hC⟩ := Q.exists_forall_mem_fieldNorm_le
    (Z := {x | IsSmoothField x ∧ supSize e univ 3 (fun y => (x.1 y, x.2 y)) ≤ D})
    (fun _ h => h.1) fun ε => (MonopoleKnot.exists_fieldNorm_fieldDerivative_le_of_supSize
      (Q.isTame ε) D).imp fun C hC x hx => hC x hx.1 hx.2
  exact ⟨C, fun x hx hxD => hC x ⟨hx, hxD⟩⟩

end TameFamily

end FurtherProofs.MonopoleKnot
