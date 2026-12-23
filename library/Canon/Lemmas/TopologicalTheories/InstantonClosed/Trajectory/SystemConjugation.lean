/-
Multiplication of the fields of a system of Dirac type by fields of endomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Systems of Dirac type and multiplications

A field of endomorphisms that commutes with the symbol commutes with a system of Dirac type up to
a term of order zero made of its first derivatives.  So multiplications that converge in square
mean with their derivatives, bounded by one, and with limit derivatives bounded in the supremum
have a bounded limit on the completion of the fields whose defect of commutation is bounded in
square mean; in the orders from two on the defect is bounded by one order more of the
multiplication.  The powers of the system measure the jet norms.

## Main results

* `FarTopology.InstantonClosed.exists_jetNorm_le_sum_norm_pow`,
  `FarTopology.InstantonClosed.exists_norm_pow_le_jetNorm`: powers and jets.
* `FarTopology.InstantonClosed.exists_meanNorm_commutator_le`,
  `FarTopology.InstantonClosed.exists_jetNorm_commutator_le`: the defect.
* `FarTopology.InstantonClosed.exists_limit_multiplication`: the limit on the completion.
-/

open Set Module MeasureTheory Filter Topology UniformSpace
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {σ : ι → P →L[ℝ] P} {Y : M → P →L[ℝ] P} (hY : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y)

section Powers

variable {T : End ℝ (FrameFields he P)} (hT : ∀ u, ⇑(T u) = systemApply σ Y e ⇑u)

include hY hT

omit [T2Space M] in
/-- The powers of the system are bounded by the jet norms. -/
theorem exists_norm_pow_le_jetNorm (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FrameFields he P, ‖(T ^ n) u‖ ≤ C * jetNorm e n ⇑u := by
  induction n with
  | zero => exact ⟨1, zero_le_one, fun u => by rw [one_mul, FrameFields.norm_eq]; rfl⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, hD'⟩ := exists_jetNorm_firstOrder_le he n (Z := fun i _ => σ i)
      (fun _ => contMDiff_const) hY
    refine ⟨C * D, mul_nonneg hC hD, fun u => ?_⟩
    rw [pow_succ, Module.End.mul_apply, mul_assoc]
    refine (h (T u)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [hT]
    exact hD' ⇑u u.contMDiff

variable [DecidableEq ι] (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)

include hskew hcl

/-- The jet norms are bounded by the powers of the system. -/
theorem exists_jetNorm_le_sum_norm_pow (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FrameFields he P,
      jetNorm e m ⇑u ≤ C * ∑ j ∈ Finset.range (m + 1), ‖(T ^ j) u‖ := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun u => by simp [FrameFields.norm_eq]; rfl⟩
  | succ m ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨G, hG, hG'⟩ := jetNorm_succ_le_of_diracType he hskew hcl hY m
    refine ⟨2 * G * C, by positivity, fun u => ?_⟩
    refine (hG' ⇑u u.contMDiff).trans ?_
    rw [← hT]
    refine (mul_le_mul_of_nonneg_left (add_le_add (h (T u)) (h u)) hG).trans ?_
    have h1 : ∑ j ∈ Finset.range (m + 1), ‖(T ^ j) u‖ ≤
        ∑ j ∈ Finset.range (m + 1 + 1), ‖(T ^ j) u‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        fun _ _ _ => norm_nonneg _
    have h2 : ∑ j ∈ Finset.range (m + 1), ‖(T ^ j) (T u)‖ ≤
        ∑ j ∈ Finset.range (m + 1 + 1), ‖(T ^ j) u‖ := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (norm_nonneg _)
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ, Module.End.mul_apply]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) (mul_nonneg hG hC)]

end Powers

section Multiplication

/-- Multiplication of fields by a smooth field of endomorphisms. -/
def mulEndField (R : M → P →L[ℝ] P) (hR : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ R) :
    End ℝ (FrameFields he P) where
  toFun z := FrameFields.mk he (fun x => R x (z x))
    (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) hR z.contMDiff)
  map_add' z w := FrameFields.ext' (funext fun x => map_add (R x) (z x) (w x))
  map_smul' c z := FrameFields.ext' (funext fun x => map_smul (R x) c (z x))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [FiniteDimensional ℝ P] in
/-- The values of a multiple. -/
@[simp]
theorem mulEndField_apply (R : M → P →L[ℝ] P) (hR : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ R)
    (z : FrameFields he P) (x : M) : mulEndField he R hR z x = R x (z x) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P]
  [IsManifold I ∞ M] hY in
/-- **The defect of commutation** of a multiplication that commutes with the symbol. -/
theorem systemApply_apply_sub {R : M → P →L[ℝ] P} (hR : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ R)
    (hcomm : ∀ i x p, σ i (R x p) = R x (σ i p)) {f : M → P} (hf : ContMDiff I 𝓘(ℝ, P) ∞ f)
    (x : M) : systemApply σ Y e (fun y => R y (f y)) x - R x (systemApply σ Y e f x) =
      (∑ i, σ i (Manifold.frameDeriv e i R x (f x))) + (Y x (R x (f x)) - R x (Y x (f x))) := by
  have h : ∀ i, Manifold.frameDeriv e i (fun y => R y (f y)) x =
      Manifold.frameDeriv e i R x (f x) + R x (Manifold.frameDeriv e i f x) := fun i =>
    congrFun (frameDeriv_bilin' (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) hR hf i) x
  simp only [systemApply, h, map_add, map_sum, hcomm, Finset.sum_add_distrib]
  abel

include he hY

omit [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ P] in
/-- **The defect in square mean**, by the supremum of a limit of the derivatives. -/
theorem exists_meanNorm_commutator_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : M → P →L[ℝ] P), ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ R →
      (∀ i x p, σ i (R x p) = R x (σ i p)) → (∀ x, ‖R x‖ ≤ 1) →
      ∀ (θ : ι → M → P →L[ℝ] P) (Λ : ℝ), 0 ≤ Λ → (∀ i, Continuous (θ i)) →
        (∀ i x, ‖θ i x‖ ≤ Λ) →
        ∀ (f : M → P), ContMDiff I 𝓘(ℝ, P) ∞ f → ∀ B : ℝ, 0 ≤ B → (∀ x, ‖f x‖ ≤ B) →
          meanNorm e (fun x => systemApply σ Y e (fun y => R y (f y)) x -
              R x (systemApply σ Y e f x)) ≤
            C * ((1 + Λ) * meanNorm e f + B * ∑ i, meanNorm e (Manifold.frameDeriv e i R - θ i)) := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuous.continuousOn
  set β := (ContinuousLinearMap.id ℝ (P →L[ℝ] P)).flip with hβ
  set S := ∑ i, ‖σ i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨S * (1 + ‖β‖) + 2 * |D|, by positivity,
    fun R hR hcomm hR1 θ Λ hΛ hθ hθb f hf B hB hfB => ?_⟩
  have hm : 0 ≤ meanNorm e f := ENNReal.toReal_nonneg
  set δ : ι → M → P →L[ℝ] P := fun i => Manifold.frameDeriv e i R - θ i
  have hδ : ∀ i, Continuous (δ i) := fun i =>
    (contMDiff_frameDeriv' he i hR).continuous.sub (hθ i)
  set t1 : M → P := fun x => ∑ i, σ i (δ i x (f x))
  set t2 : M → P := fun x => (∑ i, σ i (θ i x (f x))) + (Y x (R x (f x)) - R x (Y x (f x)))
  have hsplit : (fun x => systemApply σ Y e (fun y => R y (f y)) x -
      R x (systemApply σ Y e f x)) = t1 + t2 := funext fun x => by
    rw [systemApply_apply_sub hR hcomm hf x]
    simp only [t1, t2, δ, Pi.add_apply, Pi.sub_apply, _root_.sub_apply, map_sub,
      Finset.sum_sub_distrib]
    abel
  have ht1c : Continuous t1 := continuous_finsetSum _ fun i _ =>
    (σ i).continuous.comp ((hδ i).clm_apply hf.continuous)
  have ht2c : Continuous t2 := (continuous_finsetSum _ fun i _ =>
    (σ i).continuous.comp ((hθ i).clm_apply hf.continuous)).add
      ((hY.continuous.clm_apply (hR.continuous.clm_apply hf.continuous)).sub
        (hR.continuous.clm_apply (hY.continuous.clm_apply hf.continuous)))
  have ht1 : meanNorm e t1 ≤ S * ‖β‖ * (B * ∑ i, meanNorm e (δ i)) := by
    set r : ι → M → P := fun i x => σ i (β (f x) (δ i x))
    have hrc : ∀ i, Continuous (r i) := fun i => (σ i).continuous.comp
      (β.continuous.comp hf.continuous |>.clm_apply (hδ i))
    have hsum : ∀ s : Finset ι, meanNorm e (fun x => ∑ i ∈ s, r i x) ≤
        ∑ i ∈ s, meanNorm e (r i) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (meanNorm_zero (e := e) (F := P)).le
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (meanNorm_add_le he (hrc a) (continuous_finsetSum _ fun i _ => hrc i)).trans
          (add_le_add le_rfl ih)
    refine (hsum Finset.univ).trans ?_
    rw [Finset.mul_sum (a := B), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (meanNorm_le_mul he (g := fun x => β (f x) (δ i x))
      (β.continuous.comp hf.continuous |>.clm_apply (hδ i)) (norm_nonneg (σ i))
      fun x => (σ i).le_opNorm _).trans ?_
    have hσ : ‖σ i‖ ≤ S :=
      Finset.single_le_sum (f := fun i => ‖σ i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    calc ‖σ i‖ * meanNorm e (fun x => β (f x) (δ i x)) ≤
        S * (‖β‖ * B * meanNorm e (δ i)) :=
          mul_le_mul hσ (meanNorm_bilin_le_sup he β (hδ i) hfB hB) ENNReal.toReal_nonneg hS
      _ = _ := by ring
  have ht2 : meanNorm e t2 ≤ (S * Λ + 2 * |D|) * meanNorm e f := by
    refine meanNorm_le_mul he hf.continuous (by positivity) fun x => ?_
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm)
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc]
      exact ((σ i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((θ i x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hθb i x) (norm_nonneg _)))
        (norm_nonneg _))
    · have hY' : ‖Y x‖ ≤ |D| := (hD x (mem_univ x)).trans (le_abs_self D)
      have hR' : ∀ p, ‖R x p‖ ≤ ‖p‖ := fun p => ((R x).le_opNorm p).trans
        (mul_le_of_le_one_left (norm_nonneg p) (hR1 x))
      refine (norm_sub_le _ _).trans ?_
      linarith [((Y x).le_opNorm (R x (f x))).trans (mul_le_mul hY' (hR' (f x)) (norm_nonneg _)
        (abs_nonneg D)), (hR' (Y x (f x))).trans (((Y x).le_opNorm (f x)).trans
        (mul_le_mul_of_nonneg_right hY' (norm_nonneg _)))]
  rw [hsplit]
  refine (meanNorm_add_le he ht1c ht2c).trans ((add_le_add ht1 ht2).trans ?_)
  have hd : 0 ≤ B * ∑ i, meanNorm e (δ i) :=
    mul_nonneg hB (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)
  nlinarith [mul_nonneg (mul_nonneg hS (norm_nonneg β)) (mul_nonneg (add_nonneg zero_le_one hΛ) hm),
    mul_nonneg hS hm, mul_nonneg (abs_nonneg D) hd, mul_nonneg hS hd,
    mul_nonneg (abs_nonneg D) (mul_nonneg hΛ hm)]

/-- **The defect in the orders from two on.** -/
theorem exists_jetNorm_commutator_le [ConnectedSpace M] (hE : finrank ℝ E = 3) {n : ℕ}
    (hn : 2 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (R : M → P →L[ℝ] P), ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ R →
      (∀ i x p, σ i (R x p) = R x (σ i p)) → ∀ f : M → P, ContMDiff I 𝓘(ℝ, P) ∞ f →
        jetNorm e n (fun x => systemApply σ Y e (fun y => R y (f y)) x -
          R x (systemApply σ Y e f x)) ≤ C * (jetNorm e (n + 1) R * jetNorm e n f) := by
  set app := ContinuousLinearMap.id ℝ (P →L[ℝ] P)
  obtain ⟨A, hA, hA'⟩ := exists_jetNorm_bilin_le he hE app n hn
  choose S hS hS' using fun i => exists_jetNorm_clm_le he n
    (contMDiff_const (I := I) (c := σ i))
  obtain ⟨D, hD, hD'⟩ := exists_jetNorm_clm_le he n hY
  refine ⟨A * ((∑ i, S i) + 2 * D),
    mul_nonneg hA (add_nonneg (Finset.sum_nonneg fun i _ => hS i) (mul_nonneg two_pos.le hD)),
    fun R hR hcomm f hf => ?_⟩
  have hJ := jetNorm_nonneg (e := e) n f
  have hJR := jetNorm_nonneg (e := e) (n + 1) R
  have hsum : ∀ i, ContMDiff I 𝓘(ℝ, P) ∞ fun x => σ i (Manifold.frameDeriv e i R x (f x)) :=
    fun i => (σ i).contMDiff.comp (Manifold.contMDiff_bilin app (contMDiff_frameDeriv' he i hR) hf)
  have hRf : ContMDiff I 𝓘(ℝ, P) ∞ fun x => R x (f x) := Manifold.contMDiff_bilin app hR hf
  have hYf : ContMDiff I 𝓘(ℝ, P) ∞ fun x => Y x (f x) := Manifold.contMDiff_bilin app hY hf
  have hYR : ContMDiff I 𝓘(ℝ, P) ∞ fun x => Y x (R x (f x)) :=
    Manifold.contMDiff_bilin app hY hRf
  have hRY : ContMDiff I 𝓘(ℝ, P) ∞ fun x => R x (Y x (f x)) :=
    Manifold.contMDiff_bilin app hR hYf
  rw [funext (systemApply_apply_sub (Y := Y) hR hcomm hf)]
  have hsm : ContMDiff I 𝓘(ℝ, P) ∞ fun x => ∑ i, σ i (Manifold.frameDeriv e i R x (f x)) :=
    contMDiff_finsetSum (t := Finset.univ) fun i _ => hsum i
  refine (jetNorm_add_le he n hsm (hYR.sub hRY)).trans ?_
  refine (add_le_add (b := ∑ i, jetNorm e n fun x => σ i (Manifold.frameDeriv e i R x (f x))) ?_
    (jetNorm_sub_le he n hYR hRY)).trans ?_
  · exact (congrArg (jetNorm e n) (funext fun x => (Finset.sum_apply x _ _).symm)).trans_le
      (jetNorm_sum_le he n Finset.univ hsum)
  have hRn : jetNorm e n R ≤ jetNorm e (n + 1) R := jetNorm_mono n.le_succ R
  have h1 : ∀ i, jetNorm e n (fun x => σ i (Manifold.frameDeriv e i R x (f x))) ≤
      S i * (A * (jetNorm e (n + 1) R * jetNorm e n f)) := fun i =>
    (hS' i _ (Manifold.contMDiff_bilin app (contMDiff_frameDeriv' he i hR) hf)).trans
      (mul_le_mul_of_nonneg_left ((hA' _ (contMDiff_frameDeriv' he i hR) f hf).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (jetNorm_frameDeriv_le n R i) hJ)
          hA)) (hS i))
  have h2 : jetNorm e n (fun x => Y x (R x (f x))) ≤
      D * (A * (jetNorm e (n + 1) R * jetNorm e n f)) :=
    (hD' _ hRf).trans (mul_le_mul_of_nonneg_left ((hA' R hR f hf).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRn hJ) hA)) hD)
  have h3 : jetNorm e n (fun x => R x (Y x (f x))) ≤
      D * (A * (jetNorm e (n + 1) R * jetNorm e n f)) := by
    refine (hA' R hR _ hYf).trans ?_
    calc A * (jetNorm e n R * jetNorm e n fun x => Y x (f x)) ≤
        A * (jetNorm e (n + 1) R * (D * jetNorm e n f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hRn (hD' f hf) (jetNorm_nonneg _ _) hJR) hA
      _ = _ := by ring
  refine (add_le_add (Finset.sum_le_sum fun i _ => h1 i) (add_le_add h2 h3)).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

omit hY

omit [T2Space M] [FiniteDimensional ℝ P] in
/-- **The limit of multiplications**: bounded by one and Cauchy in square mean, they have a limit
on the completion that is bounded by one, and an isometry if they are. -/
theorem exists_limit_multiplication {R : ℕ → M → P →L[ℝ] P}
    (hR : ∀ k, ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ (R k)) (hR1 : ∀ k x, ‖R k x‖ ≤ 1)
    (hcau : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, meanNorm e (R k - R l) < ε) :
    ∃ G : FrameFields he P →L[ℝ] Completion (FrameFields he P),
      (∀ z, Tendsto (fun k => ((mulEndField he (R k) (hR k) z :) :
          Completion (FrameFields he P))) atTop (𝓝 (G z))) ∧
      (∀ z, ‖G z‖ ≤ ‖z‖) ∧
      ((∀ k x p, ‖R k x p‖ = ‖p‖) → ∀ z, ‖G z‖ = ‖z‖) := by
  set β := (ContinuousLinearMap.id ℝ (P →L[ℝ] P)).flip with hβ
  have hex : ∀ z : FrameFields he P, ∃ y, Tendsto (fun k => ((mulEndField he (R k) (hR k) z :) :
      Completion (FrameFields he P))) atTop (𝓝 y) := fun z => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn z.contMDiff.continuous.continuousOn
    obtain ⟨N, hN⟩ := hcau (ε / ((‖β‖ + 1) * (|B| + 1))) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe, FrameFields.norm_eq,
      FrameFields.coe_sub, show ⇑(mulEndField he (R k) (hR k) z) - ⇑(mulEndField he (R l) (hR l) z) =
        fun x => β (z x) ((R k - R l) x) from funext fun x => by simp [hβ]]
    refine (meanNorm_bilin_le_sup he β ((hR k).continuous.sub (hR l).continuous)
      (fun x => (hB x (mem_univ x)).trans (le_abs_self B)) (abs_nonneg B)).trans_lt ?_
    have h := hN k hk l hl
    rw [lt_div_iff₀ (by positivity)] at h
    have h0 : 0 ≤ meanNorm e (R k - R l) := ENNReal.toReal_nonneg
    nlinarith [norm_nonneg β, abs_nonneg B, mul_nonneg (norm_nonneg β) h0,
      mul_nonneg (abs_nonneg B) h0]
  choose G hG using hex
  have hle : ∀ z k, ‖((mulEndField he (R k) (hR k) z :) : Completion (FrameFields he P))‖ ≤ ‖z‖ :=
    fun z k => by
    rw [Completion.norm_coe, FrameFields.norm_eq, FrameFields.norm_eq]
    refine (meanNorm_le_mul he z.contMDiff.continuous zero_le_one fun x => ?_).trans_eq (one_mul _)
    exact ((R k x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR1 k x) (norm_nonneg _))
  let L : FrameFields he P →ₗ[ℝ] Completion (FrameFields he P) :=
    { toFun := G
      map_add' := fun z w => tendsto_nhds_unique (hG (z + w))
        (((hG z).add (hG w)).congr fun k => by rw [map_add, Completion.coe_add])
      map_smul' := fun c z => tendsto_nhds_unique (hG (c • z))
        (((hG z).const_smul c).congr fun k => by rw [map_smul, Completion.coe_smul]) }
  refine ⟨L.mkContinuous 1 fun z => ?_, fun z => hG z, fun z => ?_, fun hiso z => ?_⟩
  · rw [one_mul]
    exact le_of_tendsto (hG z).norm (Eventually.of_forall (hle z))
  · exact le_of_tendsto (hG z).norm (Eventually.of_forall (hle z))
  · refine tendsto_nhds_unique (hG z).norm (tendsto_const_nhds.congr fun k => ?_)
    rw [Completion.norm_coe, FrameFields.norm_eq, FrameFields.norm_eq]
    exact le_antisymm
      ((meanNorm_le_mul he (mulEndField he (R k) (hR k) z).contMDiff.continuous zero_le_one
        fun x => by simp [hiso]).trans_eq (one_mul _))
      ((meanNorm_le_mul he z.contMDiff.continuous zero_le_one
        fun x => by simp [hiso]).trans_eq (one_mul _))

end Multiplication

end FarTopology.InstantonClosed
