/-
Systems of Dirac type on a vector space which commute with an involution.
-/
import Canon.Lemmas.Manifold.BasisFrame
import Canon.Lemmas.Manifold.FrameDiracType.Smooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Invariant solutions of linear systems of Dirac type

On a vector space let `D V = ∑ i, σ i (∂ᵢ V) + Z V` be a symmetric operator of Dirac type that
commutes with the involution `V ↦ T ∘ V ∘ R` of the fields. If `D` is bounded below in mean square
on the invariant fields of compact support, then `D V = F` has an invariant solution for every
invariant `F`: estimates that fail for other fields are not needed.

## Main definitions

* `SeibergWitten.ZeroLine.systemOperator`: the operator `D`.
* `SeibergWitten.ZeroLine.IsInvariantSystem`: symmetric operators of Dirac type which commute with
  an involution.

## Main result

* `SeibergWitten.ZeroLine.IsInvariantSystem.exists_eq`: invariant solutions of `D V = F`.
-/

open Filter Manifold MeasureTheory Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The inner product of two square integrable fields. -/
private theorem inner_toLp {X P : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] {f g : X → P} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, ⟪f x, g x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- A functional which is bounded by an operator is represented on its values. -/
private theorem exists_inner_eq {X Y : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : X →ₗ[ℝ] Y) (l : X →ₗ[ℝ] ℝ) {C : ℝ}
    (h : ∀ x, ‖l x‖ ≤ C * ‖A x‖) : ∃ u : Y, ∀ x, ⟪u, A x⟫ = l x := by
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range A) (l.compLeftInverse A)
  refine ⟨(InnerProductSpace.toDual ℝ Y).symm g, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hg ⟨_, x, rfl⟩).trans (LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C, h⟩ x _ rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {ι : Type*} [Fintype ι]

/-- The operator `∑ i, σ i ∂ᵢ + Z`, for the derivatives `∂ᵢ` along a basis. -/
def systemOperator (b : Basis ι ℝ E) (σ : ι → P →L[ℝ] P) (Z : E → P →L[ℝ] P) (V : E → P) (x : E) :
    P :=
  ∑ i, σ i (fderiv ℝ V x (b i)) + Z x (V x)

/-- The operator `∑ i, σ i ∂ᵢ + Z` is symmetric and of Dirac type, and it commutes with the
involution that takes a field `V` to `T ∘ V ∘ R`. -/
structure IsInvariantSystem [DecidableEq ι] (b : Basis ι ℝ E) (σ : ι → P →L[ℝ] P)
    (Z : E → P →L[ℝ] P) (R : E →L[ℝ] E) (T : P →L[ℝ] P) : Prop where
  inner_symbol (i : ι) (p q : P) : ⟪σ i p, q⟫ = -⟪p, σ i q⟫
  clifford (i j : ι) (p : P) : σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p
  contDiff : ContDiff ℝ ∞ Z
  inner_potential (x : E) (p q : P) : ⟪Z x p, q⟫ = ⟪p, Z x q⟫
  turn_turn (x : E) : R (R x) = x
  twist_twist (p : P) : T (T p) = p
  inner_twist (p q : P) : ⟪T p, T q⟫ = ⟪p, q⟫
  symbol_comm (L : E →L[ℝ] P) : ∑ i, σ i (T (L (R (b i)))) = T (∑ i, σ i (L (b i)))
  potential_comm (x : E) (p : P) : Z x (T p) = T (Z (R x) p)

/-- A smooth field which is square integrable and invariant under the involution. -/
structure IsInvariantField [MeasurableSpace E] (μ : Measure E) (R : E →L[ℝ] E) (T : P →L[ℝ] P)
    (V : E → P) : Prop where
  contDiff : ContDiff ℝ ∞ V
  memLp : MemLp V 2 μ
  map_turn (x : E) : V (R x) = T (V x)

variable {b : Basis ι ℝ E} {σ : ι → P →L[ℝ] P} {Z : E → P →L[ℝ] P} {R : E →L[ℝ] E} {T : P →L[ℝ] P}

/-- Differences of invariant fields. -/
theorem IsInvariantField.sub [MeasurableSpace E] {μ : Measure E} {V W : E → P}
    (hV : IsInvariantField μ R T V) (hW : IsInvariantField μ R T W) :
    IsInvariantField μ R T fun x => V x - W x where
  contDiff := hV.contDiff.sub hW.contDiff
  memLp := hV.memLp.sub hW.memLp
  map_turn x := by rw [hV.map_turn, hW.map_turn, map_sub]

/-- The operator preserves smoothness. -/
theorem contDiff_systemOperator (hZ : ContDiff ℝ ∞ Z) {V : E → P} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (systemOperator b σ Z V) :=
  (ContDiff.sum fun i _ => (σ i).contDiff.comp
    ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).add (hZ.clm_apply hV)

/-- The operator does not increase supports. -/
theorem systemOperator_eq_zero {V : E → P} {x : E} (hx : x ∉ tsupport V) :
    systemOperator b σ Z V x = 0 := by
  have h : fderiv ℝ V x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx (tsupport_fderiv_subset ℝ h)
  simp [systemOperator, h, image_eq_zero_of_notMem_tsupport hx]

/-- The operator preserves compact supports. -/
theorem hasCompactSupport_systemOperator {V : E → P} (hV : HasCompactSupport V) :
    HasCompactSupport (systemOperator b σ Z V) :=
  HasCompactSupport.intro hV fun _ => systemOperator_eq_zero

/-- Sums of fields. -/
theorem systemOperator_add {V W : E → P} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : E) :
    systemOperator b σ Z (fun y => V y + W y) x =
      systemOperator b σ Z V x + systemOperator b σ Z W x := by
  simp only [systemOperator, fderiv_fun_add (hV.differentiable (by simp) x)
    (hW.differentiable (by simp) x), _root_.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- Multiples of fields. -/
theorem systemOperator_smul {V : E → P} (hV : ContDiff ℝ ∞ V) (c : ℝ) (x : E) :
    systemOperator b σ Z (fun y => c • V y) x = c • systemOperator b σ Z V x := by
  simp only [systemOperator, fderiv_fun_const_smul (hV.differentiable (by simp) x),
    _root_.smul_apply, map_smul, ← Finset.smul_sum, ← smul_add]

/-- Differences of fields. -/
theorem systemOperator_sub {V W : E → P} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : E) :
    systemOperator b σ Z (fun y => V y - W y) x =
      systemOperator b σ Z V x - systemOperator b σ Z W x := by
  have h := systemOperator_add (b := b) (σ := σ) (Z := Z) hV (hW.const_smul (-1 : ℝ)) x
  rw [systemOperator_smul hW] at h
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h

variable [DecidableEq ι]

/-- The involution commutes with the operator. -/
theorem IsInvariantSystem.systemOperator_comp (h : IsInvariantSystem b σ Z R T) {V : E → P}
    (hV : ContDiff ℝ ∞ V) (x : E) :
    systemOperator b σ Z (fun y => T (V (R y))) x = T (systemOperator b σ Z V (R x)) := by
  have h1 : fderiv ℝ (fun y => T (V (R y))) x = T ∘L (fderiv ℝ V (R x) ∘L R) :=
    (T.hasFDerivAt.comp x (((hV.differentiable (by simp) (R x)).hasFDerivAt).comp x
      R.hasFDerivAt)).fderiv
  simp only [systemOperator, h1, ContinuousLinearMap.comp_apply, h.symbol_comm, map_add,
    h.potential_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- An involution of a vector space preserves the volume. -/
theorem IsInvariantSystem.measurePreserving (h : IsInvariantSystem b σ Z R T) :
    MeasurePreserving R μ μ := by
  have h1 : LinearMap.det (R : E →ₗ[ℝ] E) * LinearMap.det (R : E →ₗ[ℝ] E) = 1 := by
    rw [← map_mul, show (R : E →ₗ[ℝ] E) * (R : E →ₗ[ℝ] E) = 1 from LinearMap.ext h.turn_turn,
      map_one]
  have h2 : |(LinearMap.det (R : E →ₗ[ℝ] E))⁻¹| = 1 := by
    rw [abs_inv, inv_eq_one, abs_eq zero_le_one]
    exact mul_self_eq_one_iff.1 h1
  refine ⟨R.continuous.measurable, ?_⟩
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar μ (left_ne_zero_of_mul_eq_one h1)
  rwa [h2, ENNReal.ofReal_one, one_smul] at h3

/-- The operator is symmetric. -/
theorem IsInvariantSystem.integral_inner (h : IsInvariantSystem b σ Z R T) {V W : E → P}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) :
    ∫ x, ⟪V x, systemOperator b σ Z W x⟫ ∂μ = ∫ x, ⟪systemOperator b σ Z V x, W x⟫ ∂μ := by
  have hI {f g : E → P} (hf : Continuous f) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x => ⟪f x, g x⟫) μ :=
    (hf.inner hg).integrable_of_hasCompactSupport (hgc.mono fun x hx hx' => hx (by simp [hx']))
  have hd {f : E → P} (hf : ContDiff ℝ ∞ f) (i : ι) : Continuous fun x => fderiv ℝ f x (b i) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hWd (i : ι) : HasCompactSupport fun x => fderiv ℝ W x (b i) :=
    (hWc.fderiv (𝕜 := ℝ)).mono fun x hx hx' => hx (by simp [hx'])
  have h1 (i : ι) : ∫ x, ⟪V x, σ i (fderiv ℝ W x (b i))⟫ ∂μ =
      ∫ x, ⟪σ i (fderiv ℝ V x (b i)), W x⟫ ∂μ := by
    have h2 := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := μ) (f := V) (g := W)
      (v := b i) (B := innerSL ℝ ∘L σ i)
      (hI ((σ i).continuous.comp (hd hV i)) hW.continuous hWc)
      (hI ((σ i).continuous.comp hV.continuous) (hd hW i) (hWd i))
      (hI ((σ i).continuous.comp hV.continuous) hW.continuous hWc)
      (fun x _ => hV.differentiable (by simp) x) fun x _ => hW.differentiable (by simp) x
    have h3 (x : E) : ⟪V x, σ i (fderiv ℝ W x (b i))⟫ = -⟪σ i (V x), fderiv ℝ W x (b i)⟫ := by
      rw [h.inner_symbol, neg_neg]
    simp only [h3, integral_neg]
    exact neg_eq_iff_eq_neg.2 h2
  simp only [systemOperator, inner_add_right, inner_add_left, inner_sum, sum_inner,
    ← h.inner_potential]
  rw [integral_add, integral_add, integral_finsetSum, integral_finsetSum]
  · simp only [h1]
  · exact fun i _ => hI ((σ i).continuous.comp (hd hV i)) hW.continuous hWc
  · exact fun i _ => hI hV.continuous ((σ i).continuous.comp (hd hW i))
      ((hWd i).comp_left (map_zero _))
  · exact integrable_finsetSum _ fun i _ => hI ((σ i).continuous.comp (hd hV i)) hW.continuous hWc
  · exact hI (h.contDiff.continuous.clm_apply hV.continuous) hW.continuous hWc
  · exact integrable_finsetSum _ fun i _ => hI hV.continuous ((σ i).continuous.comp (hd hW i))
      ((hWd i).comp_left (map_zero _))
  · exact hI (h.contDiff.continuous.clm_apply hV.continuous) hW.continuous hWc

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ E] in
/-- A square integrable solution in the weak sense. -/
private theorem IsInvariantSystem.exists_memLp (h : IsInvariantSystem b σ Z R T) {C : ℝ}
    (hC : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport V →
      ∫ x, ‖V x‖ ^ 2 ∂μ ≤ C * ∫ x, ‖systemOperator b σ Z V x‖ ^ 2 ∂μ) {F : E → P}
    (hF : MemLp F 2 μ) :
    ∃ u : E → P, MemLp u 2 μ ∧ ∀ V : E → P, ContDiff ℝ ∞ V → HasCompactSupport V →
      (∀ x, V (R x) = T (V x)) → ∫ x, ⟪u x, systemOperator b σ Z V x⟫ ∂μ = ∫ x, ⟪F x, V x⟫ ∂μ := by
  set X : Submodule ℝ (E → P) :=
    { carrier := {V | ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ ∀ x, V (R x) = T (V x)}
      add_mem' := fun hV hW => ⟨hV.1.add hW.1, hV.2.1.add hW.2.1, fun x => by
        simp [hV.2.2 x, hW.2.2 x]⟩
      zero_mem' := ⟨contDiff_const, .zero, fun x => by simp⟩
      smul_mem' := fun c V hV => ⟨hV.1.const_smul c, hV.2.1.smul_left (f := fun _ => c), fun x => by
        simp [hV.2.2 x]⟩ }
  have h1 {V : E → P} (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V) : MemLp V 2 μ :=
    hV.continuous.memLp_of_hasCompactSupport hVc
  have h2 (V : X) : MemLp (systemOperator b σ Z V.1) 2 μ :=
    h1 (contDiff_systemOperator h.contDiff V.2.1) (hasCompactSupport_systemOperator V.2.2.1)
  let A : X →ₗ[ℝ] Lp P 2 μ :=
    { toFun V := (h2 V).toLp _
      map_add' V W := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ (systemOperator_add V.2.1 W.2.1))
      map_smul' c V := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ (systemOperator_smul V.2.1 c)) }
  let l : X →ₗ[ℝ] ℝ :=
    { toFun V := ⟪hF.toLp F, (h1 V.2.1 V.2.2.1).toLp _⟫
      map_add' V W := by rw [← inner_add_right, ← MemLp.toLp_add]; rfl
      map_smul' c V := by rw [RingHom.id_apply, smul_eq_mul, ← real_inner_smul_right,
        ← MemLp.toLp_const_smul]; rfl }
  have h3 {V : E → P} (hV : MemLp V 2 μ) : ‖hV.toLp V‖ ^ 2 = ∫ x, ‖V x‖ ^ 2 ∂μ := by
    simp only [← real_inner_self_eq_norm_sq, inner_toLp]
  obtain ⟨u, hu⟩ := exists_inner_eq A l (C := ‖hF.toLp F‖ * √|C|) fun V => by
    refine (abs_real_inner_le_norm (hF.toLp F) ((h1 V.2.1 V.2.2.1).toLp _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (abs_nonneg C), h3, show ‖A V‖ ^ 2 = _ from h3 (h2 V)]
    exact (hC V ⟨V.2.1, h1 V.2.1 V.2.2.1, V.2.2.2⟩ V.2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun _ => sq_nonneg _))
  refine ⟨u, Lp.memLp u, fun V hV hVc hVR => ?_⟩
  have h4 : ⟪u, (h2 ⟨V, hV, hVc, hVR⟩).toLp _⟫ = ⟪hF.toLp F, (h1 hV hVc).toLp V⟫ :=
    hu ⟨V, hV, hVc, hVR⟩
  rwa [← Lp.toLp_coeFn u (Lp.memLp u), inner_toLp, inner_toLp] at h4

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ P] in
/-- The involution is symmetric. -/
private theorem IsInvariantSystem.integral_inner_comp (h : IsInvariantSystem b σ Z R T)
    (hR : MeasurePreserving R μ μ) (f g : E → P) :
    ∫ x, ⟪T (f (R x)), g x⟫ ∂μ = ∫ x, ⟪f x, T (g (R x))⟫ ∂μ := by
  have hR' : MeasurableEmbedding R := (ContinuousLinearEquiv.equivOfInverse R R h.turn_turn
    h.turn_turn).toHomeomorph.measurableEmbedding
  rw [← hR.integral_comp hR' fun x => ⟪f x, T (g (R x))⟫]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [h.turn_turn, ← h.inner_twist (f (R x)), h.twist_twist]

/-- A square integrable solution in the weak sense, against all test fields. -/
private theorem IsInvariantSystem.exists_memLp_invariant (h : IsInvariantSystem b σ Z R T) {C : ℝ}
    (hC : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport V →
      ∫ x, ‖V x‖ ^ 2 ∂μ ≤ C * ∫ x, ‖systemOperator b σ Z V x‖ ^ 2 ∂μ) {F : E → P}
    (hF : MemLp F 2 μ) (hFR : ∀ x, F (R x) = T (F x)) :
    ∃ u : E → P, MemLp u 2 μ ∧ (∀ x, u (R x) = T (u x)) ∧ ∀ V : E → P, ContDiff ℝ ∞ V →
      HasCompactSupport V → ∫ x, ⟪u x, systemOperator b σ Z V x⟫ ∂μ = ∫ x, ⟪F x, V x⟫ ∂μ := by
  obtain ⟨u, hu, huV⟩ := h.exists_memLp hC hF
  have hR : MeasurePreserving R μ μ := h.measurePreserving
  have hu' : MemLp (fun x => T (u (R x))) 2 μ := T.comp_memLp' (hu.comp_measurePreserving hR)
  refine ⟨fun x => (1 / 2 : ℝ) • (u x + T (u (R x))), (hu.add hu').const_smul _, fun x => ?_,
    fun V hV hVc => ?_⟩
  · simp only [h.turn_turn, map_smul, map_add, h.twist_twist, add_comm]
  have hVT : ContDiff ℝ ∞ fun x => T (V (R x)) := T.contDiff.comp (hV.comp R.contDiff)
  have hVTc : HasCompactSupport fun x => T (V (R x)) :=
    HasCompactSupport.intro (hVc.isCompact.image R.continuous) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun hx' => hx ⟨_, hx', h.turn_turn x⟩, map_zero]
  have hI {f g : E → P} (hf : MemLp f 2 μ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
      Integrable (fun x => ⟪f x, g x⟫) μ :=
    (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f)
      ((hg.continuous.memLp_of_hasCompactSupport hgc).toLp g)).congr (by
        filter_upwards [hf.coeFn_toLp,
          (hg.continuous.memLp_of_hasCompactSupport (μ := μ) (p := 2) hgc).coeFn_toLp] with x h1 h2
        rw [h1, h2])
  have hD {W : E → P} (hW : ContDiff ℝ ∞ W) :=
    contDiff_systemOperator (b := b) (σ := σ) h.contDiff hW
  have hDc {W : E → P} (hW : HasCompactSupport W) :=
    hasCompactSupport_systemOperator (b := b) (σ := σ) (Z := Z) hW
  have h1 := huV (fun x => V x + T (V (R x))) (hV.add hVT) (hVc.add hVTc) fun x => by
    simp only [h.turn_turn, map_add, h.twist_twist, add_comm]
  simp only [systemOperator_add hV hVT, inner_add_right] at h1
  rw [integral_add (hI hu (hD hV) (hDc hVc)) (hI hu (hD hVT) (hDc hVTc)),
    integral_add (hI hF hV hVc) (hI hF hVT hVTc)] at h1
  have h2 : ∫ x, ⟪F x, T (V (R x))⟫ ∂μ = ∫ x, ⟪F x, V x⟫ ∂μ := by
    rw [← h.integral_inner_comp hR]
    simp only [hFR, h.twist_twist]
  have h3 : ∫ x, ⟪u x, systemOperator b σ Z (fun x => T (V (R x))) x⟫ ∂μ =
      ∫ x, ⟪T (u (R x)), systemOperator b σ Z V x⟫ ∂μ := by
    rw [h.integral_inner_comp hR]
    simp only [h.systemOperator_comp hV]
  simp only [inner_smul_left, inner_add_left]
  rw [integral_const_mul, integral_add (hI hu (hD hV) (hDc hVc)) (hI hu' (hD hV) (hDc hVc)), ← h3,
    h1, h2]
  simp
  ring

/-- Continuous fields are equal if their inner products with test fields are. -/
private theorem eq_of_integral_inner_eq {f g : E → P} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : E → P, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪f x, φ x⟫ ∂μ = ∫ x, ⟪g x, φ x⟫ ∂μ) : f = g := by
  refine (Continuous.ae_eq_iff_eq μ hf hg).1 (ae_eq_of_integral_contDiff_smul_eq
    hf.locallyIntegrable hg.locallyIntegrable fun θ hθ hθc => ext_inner_left ℝ fun p => ?_)
  have h1 {k : E → P} (hk : Continuous k) :
      ⟪p, ∫ x, θ x • k x ∂μ⟫ = ∫ x, ⟪k x, θ x • p⟫ ∂μ := by
    have h2 : Integrable (fun x => θ x • k x) μ :=
      (hθ.continuous.smul hk).integrable_of_hasCompactSupport hθc.smul_right
    rw [← integral_inner h2]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [real_inner_smul_right, real_inner_comm])
  exact (h1 hf).trans ((h _ (hθ.smul contDiff_const) hθc.smul_right).trans (h1 hg).symm)

/-- **Invariant solutions** of linear systems. -/
theorem IsInvariantSystem.exists_eq (h : IsInvariantSystem b σ Z R T) {C : ℝ}
    (hC : ∀ V : E → P, IsInvariantField μ R T V → HasCompactSupport V →
      ∫ x, ‖V x‖ ^ 2 ∂μ ≤ C * ∫ x, ‖systemOperator b σ Z V x‖ ^ 2 ∂μ) {F : E → P}
    (hF : IsInvariantField μ R T F) :
    ∃ V : E → P, IsInvariantField μ R T V ∧ systemOperator b σ Z V = F := by
  obtain ⟨u, hu, huR, huV⟩ := h.exists_memLp_invariant hC hF.memLp hF.map_turn
  obtain ⟨c, hc0, hct, hc⟩ := exists_frameVolume_basisFrame b μ
  obtain ⟨V, hV, huV'⟩ := FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution
    (isLocalFrameOn_basisFrame b) h.inner_symbol h.clifford h.contDiff.contMDiff (h := u) (k := F)
    (by rw [hc]; exact hu.smul_measure hct) hF.contDiff.contMDiff fun φ hφ hφc => by
      rw [hc, integral_smul_measure, integral_smul_measure, ← huV φ hφ.contDiff hφc]
      simp only [frameDeriv_basisFrame, systemOperator, inner_add_right, h.inner_potential]
  rw [hc, Measure.ae_ennreal_smul_measure_eq hc0] at huV'
  have hVs := hV.contDiff
  refine ⟨V, ⟨hVs, hu.ae_eq huV', ?_⟩, ?_⟩
  · refine congrFun ((Continuous.ae_eq_iff_eq μ (hVs.continuous.comp R.continuous)
      (T.continuous.comp hVs.continuous)).1 ?_)
    filter_upwards [huV', h.measurePreserving.quasiMeasurePreserving.ae huV'] with x h1 h2
    exact h2.symm.trans ((huR x).trans (congrArg T h1))
  · refine eq_of_integral_inner_eq (μ := μ) (contDiff_systemOperator h.contDiff hVs).continuous
      hF.contDiff.continuous fun φ hφ hφc => ?_
    rw [← h.integral_inner hVs hφ hφc, ← huV φ hφ hφc]
    exact integral_congr_ae (huV'.mono fun x hx => by simp only [hx])

end SeibergWitten.ZeroLine
