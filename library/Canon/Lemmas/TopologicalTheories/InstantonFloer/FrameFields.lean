/-
Symmetric systems of Dirac type are solvable operators on the smooth fields of a closed manifold.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameJet
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SolvablePerturbation
import Canon.Lemmas.Manifold.FrameDiracType.Smooth

/-!
# Systems of Dirac type on smooth fields

The smooth fields with values in a Euclidean space on a closed manifold with a frame form an inner
product space for the volume of the frame, not a complete one.  A symmetric system of Dirac type
with smooth part of order zero is a solvable operator there: Rellich's theorem gives compactness
and elliptic regularity gives smooth weak solutions.  The orders of its scale are the jet norms,
so a symmetric term that is bounded in square mean and in every high jet norm keeps it solvable.

## Main definitions and results

* `FarTopology.InstantonClosed.FrameFields`: smooth fields with the inner product of `L²`.
* `FarTopology.InstantonClosed.solvableOperator_of_diracType`: solvability.
* `FarTopology.InstantonClosed.exists_jetNorm_le_norm_shiftEquiv_pow`,
  `FarTopology.InstantonClosed.exists_norm_shiftEquiv_pow_le_jetNorm`: the orders are the jets.
* `FarTopology.InstantonClosed.solvableOperator_add_of_jetBounded`: bounded perturbations.
-/

open Set Module MeasureTheory Filter Topology UniformSpace SpectralFlow
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The smooth fields with values in `P`; the frame gives their inner product. -/
def FrameFields (_he : IsLocalFrameOn I E ∞ e univ) (P : Type*) [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] : Type _ :=
  C^∞⟮I, M; 𝓘(ℝ, P), P⟯

namespace FrameFields

instance : AddCommGroup (FrameFields he P) := inferInstanceAs (AddCommGroup C^∞⟮I, M; 𝓘(ℝ, P), P⟯)

instance : Module ℝ (FrameFields he P) := inferInstanceAs (Module ℝ C^∞⟮I, M; 𝓘(ℝ, P), P⟯)

instance : FunLike (FrameFields he P) M P := inferInstanceAs (FunLike C^∞⟮I, M; 𝓘(ℝ, P), P⟯ M P)

/-- A smooth function as a field. -/
def mk (he : IsLocalFrameOn I E ∞ e univ) (u : M → P) (hu : ContMDiff I 𝓘(ℝ, P) ∞ u) :
    FrameFields he P :=
  (⟨u, hu⟩ : C^∞⟮I, M; 𝓘(ℝ, P), P⟯)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The values of a function as a field. -/
@[simp]
theorem coe_mk (u : M → P) (hu : ContMDiff I 𝓘(ℝ, P) ∞ u) : ⇑(mk he u hu) = u := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- Fields are smooth. -/
theorem contMDiff (u : FrameFields he P) : ContMDiff I 𝓘(ℝ, P) ∞ ⇑u :=
  ContMDiffMap.contMDiff (u : C^∞⟮I, M; 𝓘(ℝ, P), P⟯)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- Fields with equal values are equal. -/
theorem ext' {u v : FrameFields he P} (h : ⇑u = ⇑v) : u = v := DFunLike.coe_injective h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The values of a sum. -/
@[simp]
theorem coe_add (u v : FrameFields he P) : ⇑(u + v) = ⇑u + ⇑v := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The values of a difference. -/
@[simp]
theorem coe_sub (u v : FrameFields he P) : ⇑(u - v) = ⇑u - ⇑v := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The values of zero. -/
@[simp]
theorem coe_zero : ⇑(0 : FrameFields he P) = 0 := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The values of a multiple. -/
@[simp]
theorem coe_smul (c : ℝ) (u : FrameFields he P) : ⇑(c • u) = c • ⇑u := rfl

variable [CompactSpace M]

omit [BoundarylessManifold I M] in
/-- The product of two fields is integrable. -/
theorem integrable_inner (u v : FrameFields he P) :
    Integrable (fun x => ⟪u x, v x⟫) (Manifold.frameVolume e) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  exact (u.contMDiff.continuous.inner v.contMDiff.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The inner product of `L²`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (FrameFields he P) where
  inner u v := ∫ x, ⟪u x, v x⟫ ∂Manifold.frameVolume e
  conj_inner_symm u v := by simp only [real_inner_comm, conj_trivial]
  re_inner_nonneg u := integral_nonneg fun x => real_inner_self_nonneg
  add_left u v w := by
    simp only [coe_add, Pi.add_apply, inner_add_left]
    exact integral_add (integrable_inner u w) (integrable_inner v w)
  smul_left u v c := by
    simp only [coe_smul, Pi.smul_apply, real_inner_smul_left, integral_const_mul, conj_trivial]
  definite u h := by
    have := Manifold.isOpenPosMeasure_frameVolume he
    have h1 := ((u.contMDiff.continuous.inner u.contMDiff.continuous).ae_eq_iff_eq _
      continuous_const).1 ((integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
        (integrable_inner u u)).1 h)
    exact ext' (funext fun x => inner_self_eq_zero.1 (congrFun h1 x))

instance : NormedAddCommGroup (FrameFields he P) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core)

instance : InnerProductSpace ℝ (FrameFields he P) := InnerProductSpace.ofCore core.toCore

/-- The inner product is the integral of the products. -/
theorem inner_def (u v : FrameFields he P) :
    ⟪u, v⟫ = ∫ x, ⟪u x, v x⟫ ∂Manifold.frameVolume e := rfl

/-- The norm is the square mean norm. -/
theorem norm_eq (u : FrameFields he P) : ‖u‖ = meanNorm e ⇑u := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (show 0 ≤ meanNorm e ⇑u from ENNReal.toReal_nonneg)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_def, meanNorm_sq he u.contMDiff.continuous]
  simp only [real_inner_self_eq_norm_sq]

/-- The field as a class of square integrable functions. -/
def toLp (u : FrameFields he P) : Lp P 2 (Manifold.frameVolume e) :=
  (memLp_two_of_continuous he u.contMDiff.continuous).toLp ⇑u

/-- The embedding in `L²` is isometric. -/
theorem norm_toLp_sub (u v : FrameFields he P) : ‖u.toLp - v.toLp‖ = ‖u - v‖ := by
  rw [toLp, toLp, ← MemLp.toLp_sub, Lp.norm_toLp, norm_eq, coe_sub]
  rfl

/-- The embedding keeps the inner product. -/
theorem inner_toLp (u v : FrameFields he P) : ⟪u.toLp, v.toLp⟫ = ⟪u, v⟫ := by
  rw [L2.inner_def, inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_two_of_continuous he u.contMDiff.continuous),
    MemLp.coeFn_toLp (memLp_two_of_continuous he v.contMDiff.continuous)] with x h1 h2
  simp only [toLp, h1, h2]

end FrameFields

section Dirac

variable [DecidableEq ι] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P]
  {σ : ι → P →L[ℝ] P} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {Y : M → P →L[ℝ] P} (hY : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y)
  {D : End ℝ (FrameFields he P)} (hD : ∀ u, ⇑(D u) = systemApply σ Y e ⇑u)

include hskew hcl hY hD

/-- A square mean limit of fields that solves weakly with a smooth right hand side is smooth. -/
theorem exists_tendsto_of_weak (μ : ℝ) (f : FrameFields he P) (u : ℕ → FrameFields he P)
    (hu : CauchySeq u)
    (hv : ∀ v, Tendsto (fun n => ⟪u n, D v - μ • v⟫) atTop (𝓝 ⟪f, v⟫)) :
    ∃ a, Tendsto u atTop (𝓝 a) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete (u := fun n => (u n).toLp)
    (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun a ha b hb => by
        rw [dist_eq_norm, FrameFields.norm_toLp_sub, ← dist_eq_norm]; exact hN a ha b hb⟩)
  set Z : M → P →L[ℝ] P := fun x =>
    ContinuousLinearMap.adjoint (Y x - μ • ContinuousLinearMap.id ℝ P)
  let Aj : (P →L[ℝ] P) →ₗ[ℝ] (P →L[ℝ] P) :=
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun L L' => map_add _ L L'
      map_smul' := fun c L => by simp }
  have hZ : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Z :=
    Aj.toContinuousLinearMap.contMDiff.comp (hY.sub contMDiff_const)
  obtain ⟨h₀, hh₀, hae⟩ := Manifold.FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution he hskew
    hcl hZ (Lp.memLp h) f.contMDiff fun φ hφ _ => by
      set v := FrameFields.mk he φ hφ
      have hlim := tendsto_nhds_unique
        (hh.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (D v - μ • v).toLp)))
        ((hv v).congr fun n => (FrameFields.inner_toLp _ _).symm)
      rw [L2.inner_def] at hlim
      refine Eq.trans ?_ (hlim.trans (FrameFields.inner_def f v))
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp
        (memLp_two_of_continuous he (D v - μ • v).contMDiff.continuous)] with x hx
      simp only [FrameFields.toLp, hx]
      simp only [FrameFields.coe_sub, FrameFields.coe_smul, hD, Pi.sub_apply, Pi.smul_apply,
        systemApply, Z, ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply,
        _root_.smul_apply, ContinuousLinearMap.id_apply, v, FrameFields.coe_mk, inner_add_right,
        inner_sub_right]
      ring
  refine ⟨FrameFields.mk he h₀ hh₀, tendsto_iff_norm_sub_tendsto_zero.mpr
    ((tendsto_iff_norm_sub_tendsto_zero.mp hh).congr fun n => ?_)⟩
  rw [← FrameFields.norm_toLp_sub]
  congr 2
  exact Lp.ext (hae.trans (MemLp.coeFn_toLp _).symm)

/-- **A symmetric system of Dirac type is solvable on the smooth fields.** -/
theorem solvableOperator_of_diracType (hsymm : D.IsSymmetric) : SolvableOperator D where
  isSymmetric := hsymm
  exists_cauchySeq_subseq C u hu hDu := by
    obtain ⟨B, hB, hgard⟩ := jetNorm_succ_le_of_diracType he hskew hcl hY 0
    obtain ⟨φ, hφ, hC⟩ := exists_subseq_cauchy_meanNorm he (fun n => (u n).contMDiff)
      (C := B * (C + C)) fun n => by
        refine (hgard _ (u n).contMDiff).trans (mul_le_mul_of_nonneg_left ?_ hB)
        rw [← hD]
        exact add_le_add ((FrameFields.norm_eq _).ge.trans (hDu n))
          ((FrameFields.norm_eq _).ge.trans (hu n))
    refine ⟨φ, hφ, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun a ha b hb => by
      rw [dist_eq_norm, FrameFields.norm_eq]; exact hN a ha b hb⟩
  exists_tendsto μ u hu hv := exists_tendsto_of_weak hskew hcl hY hD μ 0 u hu (by simpa using hv)
  exists_tendsto_source := exists_tendsto_of_weak hskew hcl hY hD

variable (hT : SolvableOperator D)

/-- The jet norms are bounded by the orders of the scale. -/
theorem exists_jetNorm_le_norm_shiftEquiv_pow (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FrameFields he P, jetNorm e m ⇑u ≤ C * ‖(hT.shiftEquiv ^ m) u‖ := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun u => by simp [jetNorm, FrameFields.norm_eq]⟩
  | succ m ih =>
    obtain ⟨B, hB, hell⟩ := jetNorm_succ_le_of_diracType he hskew hcl
      (hY.sub (contMDiff_const (c := hT.shiftConst • ContinuousLinearMap.id ℝ P))) m
    obtain ⟨C, hC, hle⟩ := ih
    obtain ⟨C', hC', hpow⟩ := hT.exists_norm_pow_le m.le_succ
    refine ⟨B * (C + C * C'), by positivity, fun u => ?_⟩
    refine (hell _ u.contMDiff).trans ?_
    have hA : systemApply σ (fun x => Y x - hT.shiftConst • ContinuousLinearMap.id ℝ P) e ⇑u =
        ⇑(hT.shiftEquiv u) := by
      rw [SolvableOperator.shiftEquiv_apply, FrameFields.coe_sub, FrameFields.coe_smul, hD]
      funext x
      simp [systemApply, add_sub_assoc]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [add_mul, hA]
    refine add_le_add ((hle _).trans_eq (by rw [pow_succ, LinearEquiv.mul_apply])) ?_
    rw [mul_assoc]
    exact (hle u).trans (mul_le_mul_of_nonneg_left (hpow u) hC)

omit [DecidableEq ι] [T2Space M] hskew hcl in
/-- The orders of the scale are bounded by the jet norms. -/
theorem exists_norm_shiftEquiv_pow_le_jetNorm (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FrameFields he P,
      ‖(hT.shiftEquiv ^ m) u‖ ≤ C * jetNorm e m ⇑u := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun u => by simp [jetNorm, FrameFields.norm_eq]⟩
  | succ m ih =>
    obtain ⟨C, hC, hle⟩ := ih
    obtain ⟨B, hB, hfo⟩ := exists_jetNorm_firstOrder_le he m (Z := fun i _ => σ i)
      (fun _ => contMDiff_const)
      (hY.sub (contMDiff_const (c := hT.shiftConst • ContinuousLinearMap.id ℝ P)))
    refine ⟨C * B, mul_nonneg hC hB, fun u => ?_⟩
    rw [pow_succ, LinearEquiv.mul_apply, mul_assoc]
    refine (hle _).trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (hfo _ u.contMDiff)) hC)
    rw [SolvableOperator.shiftEquiv_apply, FrameFields.coe_sub, FrameFields.coe_smul, hD]
    congr 1
    funext x
    simp [systemApply, add_sub_assoc]

/-- A point that lies in every order of the scale is a smooth field. -/
theorem exists_coe_eq_of_forall_mem_range {x : Completion (FrameFields he P)}
    (hx : ∀ n, x ∈ (hT.inclusion ^ n).range) :
    ∃ p : FrameFields he P, (p : Completion (FrameFields he P)) = x := by
  obtain ⟨u, hu, hux⟩ := hT.exists_seq_cauchy_of_mem_range (m := 0) hx
  obtain ⟨v, hv, hlim⟩ := exists_contMDiff_tendsto_of_cauchy he (fun n => (u n).contMDiff)
    fun m ε hε => by
      obtain ⟨C, hC, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow hskew hcl hY hD hT m
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu m) (ε / (C + 1)) (by positivity)
      refine ⟨N, fun a ha b hb => ?_⟩
      have h1 := hN a ha b hb
      rw [dist_eq_norm, ← map_sub, SolvableOperator.norm_embed] at h1
      rw [lt_div_iff₀ (by positivity)] at h1
      refine ((hle (u a - u b)).trans ?_).trans_lt h1
      nlinarith [norm_nonneg ((hT.shiftEquiv ^ m) (u a - u b))]
  have hup : Tendsto u atTop (𝓝 (FrameFields.mk he v hv)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (hlim.congr fun n => by rw [FrameFields.norm_eq]; rfl)
  exact ⟨FrameFields.mk he v hv, tendsto_nhds_unique
    (((Completion.continuous_coe _).tendsto _).comp hup)
    (by simpa only [SolvableOperator.embed_zero, Function.comp_def] using hux)⟩

/-- **A symmetric term bounded in square mean and in every high jet norm keeps solvability.** -/
theorem solvableOperator_add_of_jetBounded (hsymm : D.IsSymmetric)
    {K : End ℝ (FrameFields he P)} (hK : K.IsSymmetric)
    (hK0 : ∃ C : ℝ, ∀ u, ‖K u‖ ≤ C * ‖u‖) {k : ℕ}
    (hKk : ∀ n, k ≤ n → ∃ C : ℝ, ∀ u : FrameFields he P, jetNorm e n ⇑(K u) ≤ C * jetNorm e n ⇑u) :
    SolvableOperator (D + K) := by
  have hT := solvableOperator_of_diracType hskew hcl hY hD hsymm
  obtain ⟨C₀, hC₀⟩ := hK0
  refine solvableOperator_add_of_isScaleBounded hT hK ⟨C₀, fun u => by simpa using hC₀ u⟩ (k := k)
    (fun n hn => ?_) fun x hx => exists_coe_eq_of_forall_mem_range hskew hcl hY hD hT hx
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow hskew hcl hY hD hT n
  obtain ⟨b, hb, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT n
  obtain ⟨C, hC⟩ := hKk n hn
  refine ⟨b * (|C| * a), fun u => (hge _).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC u).trans ?_) hb
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (jetNorm_nonneg n _)).trans
    (mul_le_mul_of_nonneg_left (hle u) (abs_nonneg C))

end Dirac

end FarTopology.InstantonClosed
