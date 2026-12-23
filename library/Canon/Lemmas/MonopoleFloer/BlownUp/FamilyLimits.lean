/-
Small members of a family of tame perturbations are tame all at once.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CovariantBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily

/-!
# Sequences of parameters

A family of tame perturbations depends linearly on a parameter in a Banach space.  By the principle
of uniform boundedness the estimates of tame perturbations hold uniformly for bounded parameters, so
the compactness theorem for monopole trajectories applies to the members of the family for
parameters which tend to zero.

## Main results

* `FurtherProofs.MonopoleKnot.TameFamily.exists_forall_pathNormNat_le`: uniform bounds of paths.
* `FurtherProofs.MonopoleKnot.TameFamily.exists_covariantNormSq_le`: uniform covariant bounds.
* `FurtherProofs.MonopoleKnot.TameFamily.isTameFamily`: parameters which tend to zero.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

/-- **Uniform boundedness in square mean.** -/
theorem MeasureTheory.exists_forall_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} (T : ι → E →ₗ[ℝ] X → V)
    (hm : ∀ i ε, AEStronglyMeasurable (T i ε) μ)
    (hc : ∀ i, ∃ C : ℝ≥0, ∀ ε, eLpNorm (T i ε) 2 μ ≤ C * ‖ε‖ₑ)
    (hb : ∀ ε, ∃ C : ℝ≥0, ∀ i, eLpNorm (T i ε) 2 μ ≤ C) :
    ∃ C : ℝ≥0, ∀ i ε, eLpNorm (T i ε) 2 μ ≤ C * ‖ε‖ₑ := by
  have hT (i : ι) (ε : E) : MemLp (T i ε) 2 μ := by
    obtain ⟨C, hC⟩ := hc i
    exact ⟨hm i ε, (hC ε).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
  have hn (i : ι) (ε : E) : ‖(hT i ε).toLp _‖ₑ = eLpNorm (T i ε) 2 μ := Lp.enorm_toLp _
  let L : ι → E →ₗ[ℝ] Lp V 2 μ := fun i =>
    { toFun := fun ε => (hT i ε).toLp _
      map_add' := fun ε δ => by
        rw [← MemLp.toLp_add (hT i ε) (hT i δ)]
        exact MemLp.toLp_congr _ _ (.of_eq (map_add (T i) ε δ))
      map_smul' := fun r ε => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul r (hT i ε)]
        exact MemLp.toLp_congr _ _ (.of_eq (map_smul (T i) r ε)) }
  have key {x : Lp V 2 μ} {C : ℝ≥0} {r : ℝ≥0} (h : ‖x‖ₑ ≤ C * r) : ‖x‖ ≤ C * r := by
    rw [enorm_eq_nnnorm] at h
    exact_mod_cast h
  have hL (i : ι) : ∃ C : ℝ, ∀ ε, ‖L i ε‖ ≤ C * ‖ε‖ := by
    obtain ⟨C, hC⟩ := hc i
    exact ⟨C, fun ε => key ((hn i ε).trans_le (hC ε))⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i => (L i).mkContinuousOfExistsBound (hL i))
    fun ε => by
      obtain ⟨C, hC⟩ := hb ε
      refine ⟨C, fun i => ?_⟩
      have h := (hn i ε).trans_le (hC i)
      rw [enorm_eq_nnnorm] at h
      exact_mod_cast h
  refine ⟨C.toNNReal, fun i ε => (hn i ε).symm.trans_le ?_⟩
  have h := (((L i).mkContinuousOfExistsBound (hL i)).le_of_opNorm_le (hC i) ε).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg ε))
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact_mod_cast h

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (Q : TameFamily he u E)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Differences of smooth paths are smooth. -/
theorem isSmoothFamily_sub {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) : IsSmoothFamily (z - w) :=
  (smoothPaths Y).sub_mem hz hw

omit [T2Space Y] in
variable (he) in
include he in
/-- The norm of a difference of paths. -/
theorem pathNormNat_sub_le (k : ℕ) {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) :
    pathNormNat e k (z - w) ≤ pathNormNat e k z + pathNormNat e k w := by
  have h := pathNormNat_add_le he k hz ((smoothPaths Y).smul_mem (-1) hw)
  rwa [pathNormNat_smul he k hw, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The terms of order zero of the covariant derivatives are additive. -/
theorem slabTwist_add (A : PiLp 2 fun _ : Fin 4 => ℝ) (y : Y) (v w : PairSpace) (k : Fin 4) :
    slabTwist he u A y (v + w) k = slabTwist he u A y v k + slabTwist he u A y w k := by
  refine WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm ?_)
  simp only [slabTwist, WithLp.add_snd, WithLp.ofLp_add, Prod.snd_add, mul_add, add_mul, smul_add]
  abel

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The terms of order zero of the covariant derivatives are homogeneous. -/
theorem slabTwist_smul (A : PiLp 2 fun _ : Fin 4 => ℝ) (y : Y) (r : ℝ) (v : PairSpace) (k : Fin 4) :
    slabTwist he u A y (r • v) k = r • slabTwist he u A y v k := by
  refine WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm ?_)
  simp only [slabTwist, WithLp.smul_snd, WithLp.ofLp_smul, Prod.smul_snd, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_comm r]

namespace TameFamily

omit [CompleteSpace E] in
/-- The perturbations take smooth paths to smooth paths. -/
theorem isSmoothFamily (ε : E) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun t => Q.map ε (z t) :=
  IsSmoothMap.isSmoothFamily (Q.isTame ε).smooth hz

/-- Bounds of the values along paths for each parameter are uniform. -/
theorem exists_forall_pathNormNat_le (k : ℕ) {ι : Type*} {z : ι → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ i, IsSmoothFamily (z i)) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h : ∀ ε, ∃ C : ℝ, ∀ i, pathNormNat e k (fun t => Q.map ε (z i t)) ≤ C * a i) :
    ∃ C : ℝ, ∀ i ε, pathNormNat e k (fun t => Q.map ε (z i t)) ≤ C * ‖ε‖ * a i := by
  let p : ι → Seminorm ℝ E := fun i =>
    .of (fun ε => pathNormNat e k (fun t => Q.map ε (z i t)) / a i) (fun ε δ => by
      rw [← add_div, map_add]
      exact div_le_div_of_nonneg_right (pathNormNat_add_le he k (Q.isSmoothFamily ε (hz i))
        (Q.isSmoothFamily δ (hz i))) (ha i).le) fun r ε => by
      rw [map_smul, Real.norm_eq_abs, ← mul_div_assoc]
      exact congrArg (· / a i) (pathNormNat_smul he k (Q.isSmoothFamily ε (hz i)) r)
  have hp : ∀ i, Continuous (p i) := fun i => by
    obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le k (z i) (hz i)
    refine Seminorm.continuous_of_le (q := (C / a i).toNNReal • normSeminorm ℝ E)
      (continuous_const.mul continuous_norm) fun ε => ?_
    refine (div_le_div_of_nonneg_right (hC ε) (ha i).le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg ε)
  obtain ⟨C, hC⟩ := exists_forall_seminorm_le p hp fun ε => (h ε).imp fun C hC i =>
    (div_le_iff₀ (ha i)).2 (hC i)
  exact ⟨C, fun i ε => (div_le_iff₀ (ha i)).1 (hC i ε)⟩

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The covariant bounds are uniform** in the parameter. -/
theorem exists_covariantNormSq_le (R : ℝ) : ∃ C : ℝ, ∀ (ε : E) (c : ℝ → Y → ℝ)
    (z : ℝ → MonopoleFloer.Field Y),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
    covariantNormSq he u 0 0 z + functionNormSq e c ≤ R →
    covariantNormSq he u c (fun t => (z t).1) (fun t => Q.map ε (z t)) ≤ C * ‖ε‖ ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  have hT := isLocalFrameOn_cylinderFrame he
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  let ι := {i : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y) //
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => i.1 p.1 p.2) ∧
      IsSmoothFamily i.2 ∧ covariantNormSq he u 0 0 i.2 + functionNormSq e i.1 ≤ R}
  -- the value and its covariant derivatives
  let F (i : ι) (v : ℝ → MonopoleFloer.Field Y) (o : Option (Fin 4)) (p : ℝ × Y) : PairSpace :=
    o.elim (slabField 0 v p) fun k => frameDeriv (cylinderFrame e) k (slabField 0 v) p +
      slabTwist he u (slabField i.1.1 i.1.2 p).fst p.2 (slabField 0 v p) k
  have hV {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) :=
    contMDiff_slabField (c := 0) contMDiff_const hv
  have hA (i : ι) := (contMDiff_slabField i.2.1 i.2.2.1).continuous
  have hF (i : ι) {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (o : Option (Fin 4)) :
      Continuous (F i v o) := by
    cases o with
    | none => exact (hV hv).continuous
    | some k => exact (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hT k)
        (hV hv)).continuous.add (continuous_slabTwist hn ((WithLp.fstL 2 ℝ
          (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).continuous.comp (hA i)) (hV hv).continuous k)
  have hQ (i : ι) (ε : E) := Q.isSmoothFamily ε i.2.2.1
  have hadd (v w : ℝ → MonopoleFloer.Field Y) :
      slabField 0 (v + w) = slabField 0 v + slabField 0 w := funext fun p =>
    WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun k => by
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [slabField]) rfl)
  have hsmul (r : ℝ) (v : ℝ → MonopoleFloer.Field Y) :
      slabField 0 (r • v) = r • slabField 0 v := funext fun p =>
    WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun k => by
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [slabField]) rfl)
  have hd {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (p : ℝ × Y) :=
    (hV hv).mdifferentiableAt (x := p) (by simp)
  let T : ι × Option (Fin 4) → E →ₗ[ℝ] ℝ × Y → PairSpace := fun j =>
    { toFun := fun ε => F j.1 (fun t => Q.map ε (j.1.1.2 t)) j.2
      map_add' := fun ε δ => by
        have h : (fun t => Q.map (ε + δ) (j.1.1.2 t)) =
          (fun t => Q.map ε (j.1.1.2 t)) + fun t => Q.map δ (j.1.1.2 t) := by
            simp only [map_add]; rfl
        funext p
        obtain ⟨i, _ | k⟩ := j
        · exact congrFun ((congrArg (slabField 0) h).trans (hadd _ _)) p
        · simp only [F, Option.elim, h, hadd, Pi.add_apply]
          have h1 := frameDeriv_fun_add (cylinderFrame e) k (hd (hQ i ε) p) (hd (hQ i δ) p)
          rw [slabTwist_add]
          exact (congrArg (· + _) h1).trans (add_add_add_comm _ _ _ _)
      map_smul' := fun r ε => by
        have h : (fun t => Q.map (r • ε) (j.1.1.2 t)) = r • fun t => Q.map ε (j.1.1.2 t) := by
          simp only [map_smul]; rfl
        funext p
        obtain ⟨i, _ | k⟩ := j
        · exact congrFun ((congrArg (slabField 0) h).trans (hsmul _ _)) p
        · simp only [F, Option.elim, h, hsmul, Pi.smul_apply, RingHom.id_apply, smul_add]
          have h1 := frameDeriv_clm_apply (cylinderFrame e) k
            (r • ContinuousLinearMap.id ℝ PairSpace) (hd (hQ i ε) p)
          exact congrArg₂ (· + ·) h1 (slabTwist_smul _ _ _ _ _) }
  set μ := (frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ (univ : Set Y))
  obtain ⟨C₀, hC₀⟩ := exists_norm_slabTwist_le (he := he) hn
  obtain ⟨C₁, hC₁⟩ := exists_pathNormNat_le_slabField he 1
  obtain ⟨C, hC⟩ := exists_forall_eLpNorm_le (μ := μ) T
    (fun j ε => (hF j.1 (hQ j.1 ε) j.2).aestronglyMeasurable) (fun j => by
      obtain ⟨D, hD⟩ := Q.exists_pathNormNat_le 1 j.1.1.2 j.1.2.2.1
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hA j.1).continuousOn
      refine ⟨(1 + C₀ * (1 + B.toNNReal)) * (C₁ * D.toNNReal), fun ε => ?_⟩
      have h1 : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) 1
          (slabField 0 fun t => Q.map ε (j.1.1.2 t)) ≤ C₁ * D.toNNReal * ‖ε‖ₑ := by
        refine (hC₁ _ (hQ j.1 ε)).2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal ((hD ε).trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal D) (norm_nonneg ε)))).trans_eq ?_) _
        rw [ENNReal.ofReal_mul D.toNNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
      have h2 : eLpNorm (slabField 0 fun t => Q.map ε (j.1.1.2 t)) 2 μ ≤
          C₁ * D.toNNReal * ‖ε‖ₑ := (sobolevSize_le_succ (k := 0)).trans h1
      obtain ⟨i, _ | k⟩ := j
      · refine h2.trans (mul_le_mul_left ?_ _)
        rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, add_mul, one_mul]
        exact le_self_add
      · have h3 : eLpNorm (frameDeriv (cylinderFrame e) k (slabField 0 fun t =>
            Q.map ε (i.1.2 t))) 2 μ ≤ C₁ * D.toNNReal * ‖ε‖ₑ :=
          (sobolevSize_frameDeriv_le (k := 0) k).trans h1
        have h4 : eLpNorm (fun p => slabTwist he u (slabField i.1.1 i.1.2 p).fst p.2
            (slabField 0 (fun t => Q.map ε (i.1.2 t)) p) k) 2 μ ≤
            (C₀ * (1 + B.toNNReal) : ℝ≥0) * (C₁ * D.toNNReal * ‖ε‖ₑ) := by
          refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff'
            (measurableSet_Icc.prod MeasurableSet.univ)).2 (ae_of_all _ fun p hp => ?_)) 2).trans
              (mul_le_mul_right h2 _)
          rw [← NNReal.coe_le_coe]
          refine (hC₀ _ _ _ k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          change _ ≤ (C₀ : ℝ) * (1 + B.toNNReal)
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((WithLp.norm_fst_le _ _).trans
            ((hB p hp).trans (Real.le_coe_toNNReal B)))) C₀.coe_nonneg
        refine (eLpNorm_add_le (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hT k)
          (hV (hQ i ε))).continuous.aestronglyMeasurable (continuous_slabTwist hn
            ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).continuous.comp (hA i))
              (hV (hQ i ε)).continuous k).aestronglyMeasurable one_le_two).trans
                ((add_le_add h3 h4).trans_eq ?_)
        push_cast
        ring) fun ε => by
      obtain ⟨r, hr⟩ := (isTameFamily_const (m := 0) he hu hu0 (Q.isTame ε)).covariant_bound R
      refine ⟨NNReal.sqrt r.toNNReal, fun j => ?_⟩
      have h1 := hr 0 0 j.1.1.1 j.1.1.2 j.1.2.1 j.1.2.2.1 j.1.2.2.2
      obtain ⟨h2, h3⟩ := eLpNorm_le_of_covariantNormSq_le (he := he) hn (hA j.1) (hQ j.1 ε)
        (r := NNReal.sqrt r.toNNReal) (h1.trans (by
          rw [← NNReal.coe_pow, NNReal.sq_sqrt]
          exact Real.le_coe_toNNReal r))
      obtain ⟨i, _ | k⟩ := j
      · exact h2
      · exact h3 k
  refine ⟨5 * C ^ 2, fun ε c z hc hz h => ?_⟩
  let i : ι := ⟨(c, z), hc, hz, h⟩
  have h1 (o : Option (Fin 4)) :
      cylinderIntegral e (fun p => ‖F i (fun t => Q.map ε (z t)) o p‖ ^ 2) ≤ (C * ‖ε‖) ^ 2 :=
    (cylinderIntegral_le_iff (he := he) (hF i (hQ i ε) o) (C * ‖ε‖₊)).1 (by
      rw [ENNReal.coe_mul]
      exact hC (i, o) ε)
  calc _ = ∑ o, cylinderIntegral e fun p => ‖F i (fun t => Q.map ε (z t)) o p‖ ^ 2 := by
        refine (covariantNormSq_eq (c := c) (a := fun t => (z t).1) (hQ i ε)
          (A := fun p => (slabField c z p).fst) (fun _ _ => rfl) fun _ _ _ => rfl).trans ?_
        rw [← cylinderIntegral_sum he _ (G := fun o p => ‖F i (fun t => Q.map ε (z t)) o p‖ ^ 2)
          fun o _ => (hF i (hQ i ε) o).norm.pow 2]
        simp [F, i, Fintype.sum_option]
    _ ≤ ∑ _o : Option (Fin 4), (C * ‖ε‖) ^ 2 := Finset.sum_le_sum fun o _ => h1 o
    _ = _ := by
        simp
        ring

/-- **The members of a family for parameters which tend to zero** are tame all at once. -/
theorem isTameFamily {m : ℕ∞} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) :
    IsTameFamily he u m fun n _ => Q.map (ε n) where
  smooth n _ hz := Q.isSmoothFamily (ε n) hz
  apply_gaugeField n _ _ hg _ hx :=
    apply_gaugeField_of_isTame (Q.isTame (ε n)) hu0 (contMDiff_direction he u hu hu0) hg hx
  linear_bound := by
    obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
    obtain ⟨B, hB⟩ := hε.norm.bddAbove_range
    refine ⟨|C| * B, fun n _ x hx => (hC (ε n) x hx).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    exact mul_le_mul (le_abs_self C) (hB ⟨n, rfl⟩) (norm_nonneg _) (abs_nonneg C)
  covariant_bound R := by
    obtain ⟨C, hC⟩ := Q.exists_covariantNormSq_le hu hu0 R
    obtain ⟨B, hB⟩ := hε.norm.bddAbove_range
    refine ⟨|C| * B ^ 2, fun n _ c z hc hz h => (hC (ε n) c z hc hz h).trans ?_⟩
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (hB ⟨n, rfl⟩) 2)
      (by positivity) (abs_nonneg C)
  cauchy j _ l z hj hjm hl hz h := by
    obtain ⟨C, hC⟩ := Q.exists_forall_pathNormNat_le j hz (a := fun _ => 1) (fun _ => one_pos)
      fun δ => by
        have h1 := (isTameFamily_const he hu hu0 (Q.isTame δ)).cauchy j 0 id z hj hjm tendsto_id
          hz h
        obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (h1.eventually_le_const one_pos)
        have h2 (n : ℕ) := Q.isSmoothFamily δ (hz n)
        obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le (f := atTop)
          (u := fun n => pathNormNat e j fun t => Q.map δ (z n t))
          (a := 1 + pathNormNat e j fun t => Q.map δ (z N' t))
          (eventually_atTop.2 ⟨N, fun n hn => by
            have h3 := pathNormNat_add_le he j (isSmoothFamily_sub (h2 n) (h2 N')) (h2 N')
            rw [sub_add_cancel] at h3
            exact h3.trans (add_le_add_left (hN (n, N') ⟨hn, le_rfl⟩) _)⟩)).bddAbove_range
        exact ⟨B, fun n => (hB ⟨n, rfl⟩).trans_eq (mul_one B).symm⟩
    simp only [mul_one] at hC
    have h1 : Tendsto (fun m : ℕ × ℕ => C * ‖ε (l m.1)‖ + C * ‖ε (l m.2)‖) atTop (𝓝 0) := by
      have h2 := (hε.comp hl).norm.const_mul C
      rw [norm_zero, mul_zero] at h2
      rw [← prod_atTop_atTop_eq, ← add_zero (0 : ℝ)]
      exact (h2.comp tendsto_fst).add (h2.comp tendsto_snd)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun m => ?_) h1
    exact (pathNormNat_sub_le he j (Q.isSmoothFamily _ (hz _)) (Q.isSmoothFamily _ (hz _))).trans
      (add_le_add (hC _ _) (hC _ _))

end TameFamily

end FurtherProofs.MonopoleKnot
