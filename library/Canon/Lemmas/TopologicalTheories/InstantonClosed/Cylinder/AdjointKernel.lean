/-
The right hand sides of the equation on the cylinder as an annihilator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointPairing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AnnihilatorCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.FloerAnalysis.CR.LineDerivative
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The cokernel of the equation on the cylinder

Let `v' + A v + B(t) v = f` have symmetric terms of order zero which converge exponentially to
ends with eigenbases without the eigenvalue zero.  A linear functional on the bounded paths which
kills all right hand sides of bounded solutions is the pairing with a decaying solution `g` of the
adjoint equation, in other words with a path whose reversal solves `w' + A w + B(-t) w = 0`.  So a
bounded path is a right hand side if and only if it is orthogonal to these solutions.

The parametrix of two ends turns the equation into `1 + K`, the transposed parametrix into
`1 + L`, and the pairing puts the kernel of each in the annihilator of the range of the other.  This
part allows terms which are not symmetric, when the transposed ends have Green operators too.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsTransposedEnd`: Green operators with their transposes.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_adjoint_of_endOperators`: the functionals, when the
  ends and their transposes have Green operators.
* `FarTopology.InstantonClosed.Cylinder.exists_adjoint_of_annihilates`: the functionals.
* `FarTopology.InstantonClosed.Cylinder.exists_isWeak_of_orthogonal`: the right hand sides.
-/

open Real Set Filter Topology MeasureTheory Module
open scoped BoundedContinuousFunction RealInnerProductSpace ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι ι' S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The pairing with a decaying continuous path, as a functional of bounded paths. -/
def pairingMap {κ : ℝ} (hκ : 0 < κ) (g : ℝ →ᵇ H) (hg : IsDecayingPath κ g) :
    (ℝ →ᵇ H) →ₗ[ℝ] ℝ where
  toFun f := ∫ t, ⟪f t, g t⟫
  map_add' f f' := by
    simp only [BoundedContinuousFunction.add_apply, inner_add_left]
    exact integral_add (hg.integrable_inner hκ g.continuous f)
      (hg.integrable_inner hκ g.continuous f')
  map_smul' c f := by
    simp only [BoundedContinuousFunction.smul_apply, real_inner_smul_left, RingHom.id_apply,
      smul_eq_mul, integral_const_mul]

/-- The value of the pairing. -/
@[simp]
theorem pairingMap_apply {κ : ℝ} (hκ : 0 < κ) (g : ℝ →ᵇ H) (hg : IsDecayingPath κ g)
    (f : ℝ →ᵇ H) : pairingMap hκ g hg f = ∫ t, ⟪f t, g t⟫ := rfl

/-- A decaying path orthogonal to itself is zero. -/
theorem eq_zero_of_pairing_self {κ : ℝ} (hκ : 0 < κ) {g : ℝ →ᵇ H}
    (hg : IsDecayingPath κ g) (h : ∫ t, ⟪g t, g t⟫ = 0) : g = 0 := by
  have hz := ((g.continuous.inner g.continuous).ae_eq_iff_eq volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun t => real_inner_self_nonneg)
      (hg.integrable_inner hκ g.continuous g)).1 h)
  ext t
  exact inner_self_eq_zero.1 (congrFun hz t)

variable {i A : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {μ κ : ℝ} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- A term of order zero which decays, after the transposed Green operator, is close to finite
rank. -/
theorem IsEndOperator.exists_finiteRank_reverse (hG : IsEndOperator i A B₀ G)
    (m : ℝ →ᵇ (H →L[ℝ] H)) (hκ : 0 < κ) (hm : IsDecayingPath κ m) :
    (∃ F : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), FiniteDimensional ℝ F.toLinearMap.range ∧
      ‖mulOp m ∘L G - F‖ ≤ 1 / 8) ∧
    ∃ F : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), FiniteDimensional ℝ F.toLinearMap.range ∧
      ‖mulOp m ∘L (reverseTime H ∘L G ∘L reverseTime H) - F‖ ≤ 1 / 8 := by
  have hsmall : ∀ {m' : ℝ → H →L[ℝ] H}, IsDecayingPath κ m' →
      ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m' t‖ ≤ η := fun {m'} hm' η hη => by
    obtain ⟨C, hC⟩ := hm'
    have hlim : Tendsto (fun s : ℝ => C * exp (-κ * s)) atTop (𝓝 0) := by
      simpa using ((tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))).const_mul C)
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds hη))
    exact ⟨a, fun t ht => (hC t).trans (ha _ ht)⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, hle⟩ := hG.exists_finiteRank m (hsmall hm) (ContinuousLinearMap.id ℝ _)
      (show (0 : ℝ) < 1 / 8 by norm_num)
    exact ⟨F, hF, by simpa using hle⟩
  · set m' : ℝ →ᵇ (H →L[ℝ] H) := m.compContinuous ⟨fun t => -t, continuous_neg⟩
    obtain ⟨F, hF, hle⟩ := hG.exists_finiteRank m' (hsmall hm.reverse) (reverseTime H)
      (show (0 : ℝ) < 1 / 8 by norm_num)
    refine ⟨reverseTime H ∘L F, ?_, ?_⟩
    · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
      infer_instance
    · refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_).trans le_rfl
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (norm_nonneg f))
      refine le_trans ?_ ((mulOp m' ∘L G ∘L reverseTime H - F).le_opNorm f)
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => ?_
      refine le_trans (le_of_eq ?_) (BoundedContinuousFunction.norm_coe_le_norm _ (-t))
      simp [m']

/-- The operator `G` is the Green operator of the end with the term `B₀`, and its transpose is the
operator `G'` in reversed time. -/
structure IsTransposedEnd (i A : S →ₗ[ℝ] H) (κ : ℝ) (B₀ B₀' : H →L[ℝ] H)
    (G G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) : Prop where
  /-- It is a Green operator. -/
  isEndOperator : IsEndOperator i A B₀ G
  /-- It keeps decay. -/
  isDecayingPath {f : ℝ →ᵇ H} : IsDecayingPath κ f → IsDecayingPath κ (G f)
  /-- The terms of order zero are transposed. -/
  inner_left (x y : H) : ⟪B₀ x, y⟫ = ⟪x, B₀' y⟫
  /-- The operators are transposed in reversed time. -/
  integral_inner {f : ℝ →ᵇ H} : IsDecayingPath κ f → ∀ h : ℝ →ᵇ H,
    ∫ t, ⟪G f t, h t⟫ = ∫ t, ⟪f t, reverseTime H (G' (reverseTime H h)) t⟫

variable [CompleteSpace H]

section Parametrix

variable {B B' : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bp' Bm Bm' : H →L[ℝ] H}
  {Gp Gp' Gm Gm' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B' t y⟫)
  (hp : IsTransposedEnd i A κ Bp Bp' Gp Gp') (hp' : IsTransposedEnd i A κ Bp' Bp Gp' Gp)
  (hm : IsTransposedEnd i A κ Bm Bm' Gm Gm') (hm' : IsTransposedEnd i A κ Bm' Bm Gm' Gm)
  (hκ : 0 < κ) {C : ℝ} (hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * |t|))
  (hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (-κ * |t|))

include hsymm hB hp hp' hm hm' hκ hlimp hlimm in
/-- The functionals which kill all right hand sides, in terms of the two end operators and their
transposes. -/
theorem exists_adjoint_of_endOperators {φ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ}
    (hφ : ∀ f v : ℝ →ᵇ H, IsWeak i A B f v → φ f = 0) :
    ∃ g : ℝ →ᵇ H, IsDecayingPath κ g ∧
      IsWeak i A (fun t => B' (-t)) 0 (reverseTime H g) ∧ ∀ f, φ f = ∫ t, ⟪f t, g t⟫ := by
  obtain ⟨Cd, -, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep 0
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hχ1' : ∀ t, |χ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩
  have hξ1' : ∀ t, |1 - χ t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hχ01 t).2], by linarith [(hχ01 t).1]⟩
  set one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  set mp := scalePath d hd hdC one +
    scalePath χ hχc hχ1' (B - BoundedContinuousFunction.const ℝ Bp) with hmp
  set mm := scalePath (fun t => -d t) hd.neg (C := Cd) (fun t => by simpa using hdC t) one +
    scalePath (fun t => 1 - χ t) (continuous_const.sub hχc) hξ1'
      (B - BoundedContinuousFunction.const ℝ Bm) with hmm
  set mp' := scalePath d hd hdC one +
    scalePath χ hχc hχ1' (B' - BoundedContinuousFunction.const ℝ Bp') with hmp'
  set mm' := scalePath (fun t => -d t) hd.neg (C := Cd) (fun t => by simpa using hdC t) one +
    scalePath (fun t => 1 - χ t) (continuous_const.sub hχc) hξ1'
      (B' - BoundedContinuousFunction.const ℝ Bm') with hmm'
  have hC0 : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlimp 0 le_rfl)) (exp_pos _)
  have hmid : ∀ t, 0 ≤ t → t ≤ 1 → exp (-κ) ≤ exp (-κ * |t|) := fun t h0 h1 => by
    rw [abs_of_nonneg h0]
    exact exp_le_exp.2 (by nlinarith)
  have hdecp : IsDecayingPath κ mp := by
    refine ⟨‖mp‖ * exp κ + C, fun t => ?_⟩
    rcases le_or_gt 0 t with h0 | h0
    · rcases le_or_gt t 1 with h1 | h1
      · calc ‖mp t‖ ≤ ‖mp‖ * exp κ * exp (-κ) := by
              rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
              exact mp.norm_coe_le_norm t
          _ ≤ (‖mp‖ * exp κ + C) * exp (-κ * |t|) :=
            mul_le_mul (le_add_of_nonneg_right hC0) (hmid t h0 h1) (exp_pos _).le
              (by positivity)
      · calc ‖mp t‖ = ‖B t - Bp‖ := by simp [hmp, hd0 t (.inr (by linarith)), hχ1 t (by linarith)]
          _ ≤ C * exp (-κ * |t|) := hlimp t h0
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
            (exp_pos _).le
    · have : mp t = 0 := by simp [hmp, hd0 t (.inl h0), hχ0 t h0.le]
      rw [this, norm_zero]
      positivity
  have hdecm : IsDecayingPath κ mm := by
    refine ⟨‖mm‖ * exp κ + C, fun t => ?_⟩
    rcases le_or_gt 0 t with h0 | h0
    · rcases le_or_gt t 1 with h1 | h1
      · calc ‖mm t‖ ≤ ‖mm‖ * exp κ * exp (-κ) := by
              rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
              exact mm.norm_coe_le_norm t
          _ ≤ (‖mm‖ * exp κ + C) * exp (-κ * |t|) :=
            mul_le_mul (le_add_of_nonneg_right hC0) (hmid t h0 h1) (exp_pos _).le
              (by positivity)
      · have : mm t = 0 := by simp [hmm, hd0 t (.inr (by linarith)), hχ1 t (by linarith)]
        rw [this, norm_zero]
        positivity
    · calc ‖mm t‖ = ‖B t - Bm‖ := by simp [hmm, hd0 t (.inl h0), hχ0 t h0.le]
        _ ≤ C * exp (-κ * |t|) := hlimm t h0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (exp_pos _).le
  have htp : ∀ t x y, ⟪mp t x, y⟫ = ⟪x, mp' t y⟫ := fun t x y => by
    simp [hmp, hmp', one, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hB, hp.inner_left]
  have htm : ∀ t x y, ⟪mm t x, y⟫ = ⟪x, mm' t y⟫ := fun t x y => by
    simp [hmm, hmm', one, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hB, hm.inner_left]
  have hdec' : ∀ {m m' : ℝ →ᵇ (H →L[ℝ] H)}, (∀ t x y, ⟪m t x, y⟫ = ⟪x, m' t y⟫) →
      IsDecayingPath κ m → IsDecayingPath κ m' := fun {m m'} h hm =>
    hm.of_norm_le zero_le_one fun t => by
      rw [one_mul, (ContinuousLinearMap.eq_adjoint_iff _ _).2 (h t), LinearIsometryEquiv.norm_map]
  have hdecp' := hdec' htp hdecp
  have hdecm' := hdec' htm hdecm
  have hmul : ∀ {m : ℝ →ᵇ (H →L[ℝ] H)}, IsDecayingPath κ m → ∀ x : ℝ →ᵇ H,
      IsDecayingPath κ (mulOp m x) := fun {m} hm x =>
    hm.of_norm_le (norm_nonneg x) fun t => by
      rw [mulOp_apply, mul_comm]
      exact ((m t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg _))
  set R := reverseTime H
  set K : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := mulOp mp ∘L Gp + mulOp mm ∘L Gm with hK
  set Γ : (ℝ →ᵇ H) × (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
    (R ∘L Gp' ∘L R) ∘L ContinuousLinearMap.fst ℝ _ _ +
      (R ∘L Gm' ∘L R) ∘L ContinuousLinearMap.snd ℝ _ _ with hΓ
  set L : (ℝ →ᵇ H) × (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) × (ℝ →ᵇ H) :=
    (mulOp mp' ∘L Γ).prod (mulOp mm' ∘L Γ) with hL
  obtain ⟨⟨Fp, hFp, hFp'⟩, -⟩ := hp.isEndOperator.exists_finiteRank_reverse mp hκ hdecp
  obtain ⟨⟨Fm, hFm, hFm'⟩, -⟩ := hm.isEndOperator.exists_finiteRank_reverse mm hκ hdecm
  obtain ⟨-, Fpp, hFpp, hFpp'⟩ := hp'.isEndOperator.exists_finiteRank_reverse mp' hκ hdecp'
  obtain ⟨-, Fmm, hFmm, hFmm'⟩ := hm'.isEndOperator.exists_finiteRank_reverse mm' hκ hdecm'
  obtain ⟨-, Fpm, hFpm, hFpm'⟩ := hm'.isEndOperator.exists_finiteRank_reverse mp' hκ hdecp'
  obtain ⟨-, Fmp, hFmp, hFmp'⟩ := hp'.isEndOperator.exists_finiteRank_reverse mm' hκ hdecm'
  have hF : FiniteDimensional ℝ (Fp + Fm).toLinearMap.range := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := Fp.toLinearMap.range ⊔ Fm.toLinearMap.range) ?_
    rintro _ ⟨f, rfl⟩
    exact Submodule.add_mem_sup ⟨f, rfl⟩ ⟨f, rfl⟩
  have hKF : ‖K - (Fp + Fm)‖ < 1 := by
    rw [show K - (Fp + Fm) = (mulOp mp ∘L Gp - Fp) + (mulOp mm ∘L Gm - Fm) by rw [hK]; abel]
    linarith [norm_add_le (mulOp mp ∘L Gp - Fp) (mulOp mm ∘L Gm - Fm)]
  set E : (ℝ →ᵇ H) × (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) × (ℝ →ᵇ H) :=
    (Fpp ∘L ContinuousLinearMap.fst ℝ _ _ + Fpm ∘L ContinuousLinearMap.snd ℝ _ _).prod
      (Fmp ∘L ContinuousLinearMap.fst ℝ _ _ + Fmm ∘L ContinuousLinearMap.snd ℝ _ _) with hE
  have hEfin : FiniteDimensional ℝ E.toLinearMap.range := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (Fpp.toLinearMap.range ⊔ Fpm.toLinearMap.range).map (LinearMap.inl ℝ _ _) ⊔
        (Fmp.toLinearMap.range ⊔ Fmm.toLinearMap.range).map (LinearMap.inr ℝ _ _)) ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.mem_sup.2
      ⟨(_, 0), ⟨_, Submodule.add_mem_sup ⟨y.1, rfl⟩ ⟨y.2, rfl⟩, rfl⟩,
        (0, _), ⟨_, Submodule.add_mem_sup ⟨y.1, rfl⟩ ⟨y.2, rfl⟩, rfl⟩, by simp [hE]⟩
  have hLE : ‖L - E‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      fun y => ?_) (by norm_num)
    have key : ∀ (m : ℝ →ᵇ (H →L[ℝ] H)) (F F' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        ‖mulOp m ∘L (R ∘L Gp' ∘L R) - F‖ ≤ 1 / 8 → ‖mulOp m ∘L (R ∘L Gm' ∘L R) - F'‖ ≤ 1 / 8 →
        ‖mulOp m (Γ y) - (F y.1 + F' y.2)‖ ≤ 1 / 4 * ‖y‖ := fun m F F' h h' => by
      rw [show mulOp m (Γ y) - (F y.1 + F' y.2) = (mulOp m ∘L (R ∘L Gp' ∘L R) - F) y.1 +
        (mulOp m ∘L (R ∘L Gm' ∘L R) - F') y.2 by simp [hΓ]; abel]
      refine (norm_add_le _ _).trans ?_
      have h1 := (mulOp m ∘L (R ∘L Gp' ∘L R) - F).le_of_opNorm_le h y.1
      have h2 := (mulOp m ∘L (R ∘L Gm' ∘L R) - F').le_of_opNorm_le h' y.2
      linarith [norm_fst_le y, norm_snd_le y]
    exact max_le (key mp' Fpp Fpm hFpp' hFpm') (key mm' Fmp Fmm hFmp' hFmm')
  -- the kernels
  have hker₁ : ∀ f ∈ (1 + K).toLinearMap.ker,
      f = -(mulOp mp (Gp f) + mulOp mm (Gm f)) ∧ IsDecayingPath κ (f : ℝ →ᵇ H) := fun f hf => by
    have h0 : f + (mulOp mp (Gp f) + mulOp mm (Gm f)) = 0 := hf
    have heq := eq_neg_of_add_eq_zero_left h0
    refine ⟨heq, ?_⟩
    rw [heq, BoundedContinuousFunction.coe_neg]
    refine ((hmul hdecp (Gp f)).add (hmul hdecm (Gm f))).of_norm_le zero_le_one fun t => ?_
    simp [-neg_add_rev]
  have hker₂ : ∀ h ∈ (1 + L).toLinearMap.ker, h = (-(mulOp mp' (Γ h)), -(mulOp mm' (Γ h))) ∧
      IsDecayingPath κ (Γ h : ℝ →ᵇ H) := fun h hh => by
    have h0 : h + (mulOp mp' (Γ h), mulOp mm' (Γ h)) = 0 := hh
    have heq : h = (-(mulOp mp' (Γ h)), -(mulOp mm' (Γ h))) := eq_neg_of_add_eq_zero_left h0
    refine ⟨heq, ?_⟩
    have h1 : IsDecayingPath κ (h.1 : ℝ →ᵇ H) := by
      rw [heq]
      exact (hmul hdecp' (Γ h)).of_norm_le zero_le_one fun t => by simp
    have h2 : IsDecayingPath κ (h.2 : ℝ →ᵇ H) := by
      rw [heq]
      exact (hmul hdecm' (Γ h)).of_norm_le zero_le_one fun t => by simp
    exact ((hp'.isDecayingPath (f := R h.1) h1.reverse).reverse).add
      ((hm'.isDecayingPath (f := R h.2) h2.reverse).reverse)
  let a : (1 + K).toLinearMap.ker →ₗ[ℝ] (ℝ →ᵇ H) × (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (pairingMap hκ f.1 (hker₁ f.1 f.2).2) ∘ₗ Γ.toLinearMap
      map_add' := fun f f' => LinearMap.ext fun y => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, pairingMap_apply,
          Submodule.coe_add, BoundedContinuousFunction.add_apply, inner_add_right]
        exact integral_add ((hker₁ f.1 f.2).2.integrable_inner hκ f.1.continuous _)
          ((hker₁ f'.1 f'.2).2.integrable_inner hκ f'.1.continuous _)
      map_smul' := fun c f => LinearMap.ext fun y => by
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, pairingMap_apply,
          Submodule.coe_smul, BoundedContinuousFunction.smul_apply, real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul, integral_const_mul] }
  let b : (1 + L).toLinearMap.ker →ₗ[ℝ] (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun h => pairingMap hκ (Γ h.1) (hker₂ h.1 h.2).2
      map_add' := fun h h' => LinearMap.ext fun f => by
        simp only [LinearMap.add_apply, pairingMap_apply, Submodule.coe_add, map_add,
          BoundedContinuousFunction.add_apply, inner_add_right]
        exact integral_add ((hker₂ h.1 h.2).2.integrable_inner hκ (Γ h.1).continuous _)
          ((hker₂ h'.1 h'.2).2.integrable_inner hκ (Γ h'.1).continuous _)
      map_smul' := fun c h => LinearMap.ext fun f => by
        simp only [LinearMap.smul_apply, pairingMap_apply, Submodule.coe_smul, map_smul,
          BoundedContinuousFunction.smul_apply, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul, integral_const_mul] }
  -- the transpose
  have hmove : ∀ {m m' : ℝ →ᵇ (H →L[ℝ] H)}, (∀ t x y, ⟪m t x, y⟫ = ⟪x, m' t y⟫) →
      ∀ x y : ℝ →ᵇ H, ∫ t, ⟪x t, mulOp m' y t⟫ = ∫ t, ⟪mulOp m x t, y t⟫ := fun {m m'} hm x y => by
    simp only [mulOp_apply, hm]
  have hflip : ∀ x y : ℝ →ᵇ H, ∫ t, ⟪x t, y t⟫ = ∫ t, ⟪y t, x t⟫ := fun x y => by
    simp only [real_inner_comm]
  have hint : ∀ {x : ℝ →ᵇ H}, IsDecayingPath κ (x : ℝ → H) → ∀ y : ℝ →ᵇ H,
      Integrable fun t => ⟪y t, x t⟫ := fun {x} hx y => hx.integrable_inner hκ x.continuous y
  have hint' : ∀ {x : ℝ →ᵇ H}, IsDecayingPath κ (x : ℝ → H) → ∀ y : ℝ →ᵇ H,
      Integrable fun t => ⟪x t, y t⟫ := fun {x} hx y => by
    simpa only [real_inner_comm] using hint hx y
  have ha_apply : ∀ (f : (1 + K).toLinearMap.ker) y,
      a f y = ∫ t, ⟪Γ y t, f.1 t⟫ := fun f y => rfl
  have hb_apply : ∀ (h : (1 + L).toLinearMap.ker) f, b h f = ∫ t, ⟪f t, Γ h.1 t⟫ := fun h f => rfl
  have hpair₁ : ∀ f : (1 + K).toLinearMap.ker, ∀ y,
      ∫ t, ⟪Γ y t, f.1 t⟫ = (∫ t, ⟪Gp f.1 t, y.1 t⟫) + ∫ t, ⟪Gm f.1 t, y.2 t⟫ := fun f y => by
    have hfd := (hker₁ f.1 f.2).2
    rw [hp.integral_inner hfd, hm.integral_inner hfd, hflip,
      ← integral_add (hint' hfd _) (hint' hfd _)]
    simp [hΓ, R, inner_add_right]
  have haL : ∀ f y, a f ((1 + L) y) = 0 := fun f y => by
    obtain ⟨hf, hfd⟩ := hker₁ f.1 f.2
    have hsum : (1 + L) y = y + (mulOp mp' (Γ y), mulOp mm' (Γ y)) := rfl
    rw [hsum, map_add, ha_apply, ha_apply, hpair₁ f (mulOp mp' (Γ y), mulOp mm' (Γ y)),
      hmove htp, hmove htm]
    have hsumK : (∫ t, ⟪mulOp mp (Gp f.1) t, Γ y t⟫) + ∫ t, ⟪mulOp mm (Gm f.1) t, Γ y t⟫ =
        -∫ t, ⟪f.1 t, Γ y t⟫ := by
      rw [← integral_add (hint' (hmul hdecp _) _) (hint' (hmul hdecm _) _), ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      have := congrArg (fun x : ℝ →ᵇ H => x t) hf
      simp only [BoundedContinuousFunction.neg_apply, BoundedContinuousFunction.add_apply] at this
      simp [this, inner_neg_left, inner_add_left]
    rw [hsumK, hflip (Γ y), add_neg_cancel]
  have hrev : ∀ {B₀ B₀' : H →L[ℝ] H} {G G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)},
      IsTransposedEnd i A κ B₀' B₀ G' G → ∀ (x h : ℝ →ᵇ H), IsDecayingPath κ (h : ℝ → H) →
        ∫ t, ⟪G x t, h t⟫ = ∫ t, ⟪x t, R (G' (R h)) t⟫ := fun {_ _ G G'} hG x h hh => by
    have h1 := hG.integral_inner (f := R h) hh.reverse (R x)
    rw [← integral_neg_eq_self, ← integral_neg_eq_self (f := fun t => ⟪R h t, _⟫)] at h1
    have hRR : R (R x) = x := by ext t; simp [R]
    simp only [R, reverseTime_apply, neg_neg] at h1 hRR ⊢
    rw [hRR] at h1
    simp only [real_inner_comm] at h1 ⊢
    exact h1.symm
  have hbK : ∀ h x, b h ((1 + K) x) = 0 := fun h x => by
    obtain ⟨hh, hgd⟩ := hker₂ h.1 h.2
    have hsum : (1 + K) x = x + (mulOp mp (Gp x) + mulOp mm (Gm x)) := rfl
    have h1 : h.1.1 = -(mulOp mp' (Γ h.1)) := congrArg Prod.fst hh
    have h2 : h.1.2 = -(mulOp mm' (Γ h.1)) := congrArg Prod.snd hh
    have hd1 : IsDecayingPath κ (h.1.1 : ℝ → H) := h1 ▸
      (hmul hdecp' (Γ h.1)).of_norm_le zero_le_one fun t => by simp
    have hd2 : IsDecayingPath κ (h.1.2 : ℝ → H) := h2 ▸
      (hmul hdecm' (Γ h.1)).of_norm_le zero_le_one fun t => by simp
    have hneg : ∀ z z' : ℝ →ᵇ H, ∫ t, ⟪z t, z' t⟫ = -∫ t, ⟪z t, (-z') t⟫ := fun z z' => by
      simp [integral_neg]
    rw [hsum, map_add, map_add, hb_apply, hb_apply, hb_apply, ← hmove htp, ← hmove htm,
      hneg (Gp x), hneg (Gm x), ← h1, ← h2, hrev hp' x _ hd1, hrev hm' x _ hd2, ← neg_add,
      ← integral_add]
    · simp [hΓ, R, inner_add_right]
    · exact hint ((hp'.isDecayingPath (f := R h.1.1) hd1.reverse).reverse) x
    · exact hint ((hm'.isDecayingPath (f := R h.1.2) hd2.reverse).reverse) x
  have ha : Function.Injective a := (injective_iff_map_eq_zero a).2 fun f hf => by
    obtain ⟨hf', hfd⟩ := hker₁ f.1 f.2
    have h1 : Gp f.1 = 0 := by
      have := LinearMap.congr_fun hf (Gp f.1, 0)
      rw [ha_apply, hpair₁] at this
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, inner_zero_right,
        integral_zero, add_zero, LinearMap.zero_apply] at this
      exact eq_zero_of_pairing_self hκ (hp.isDecayingPath hfd) this
    have h2 : Gm f.1 = 0 := by
      have := LinearMap.congr_fun hf (0, Gm f.1)
      rw [ha_apply, hpair₁] at this
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, inner_zero_right,
        integral_zero, zero_add, LinearMap.zero_apply] at this
      exact eq_zero_of_pairing_self hκ (hm.isDecayingPath hfd) this
    refine Subtype.ext (hf'.trans ?_)
    simp [h1, h2]
  have hb : Function.Injective b := (injective_iff_map_eq_zero b).2 fun h hh => by
    obtain ⟨hh', hgd⟩ := hker₂ h.1 h.2
    have h1 := eq_zero_of_pairing_self hκ hgd (LinearMap.congr_fun hh (Γ h.1))
    refine Subtype.ext (hh'.trans ?_)
    simp [h1]
  have hrhs : ∀ x, ∃ v : ℝ →ᵇ H, IsWeak i A B ((1 + K) x) v := fun x => by
    refine ⟨mulOp (scalePath χ hχc hχ1' one) (Gp x) +
      mulOp (scalePath (fun t => 1 - χ t) (continuous_const.sub hχc) hξ1' one) (Gm x), ?_⟩
    have h1 := ((hp.isEndOperator.isWeak x).timeSmul hχ).change B
    have h2 := ((hm.isEndOperator.isWeak x).timeSmul (χ := fun t => 1 - χ t) (d := fun t => -d t)
      (fun t => by simpa using (hχ t).const_sub 1)).change B
    convert h1.add h2 using 1
    · funext t
      simp [hK, hmp, hmm, one, smul_sub, sub_smul]
      abel
    · funext t
      simp [one]
  obtain ⟨h, hh⟩ := exists_eq_of_annihilates hF hKF hEfin hLE a ha haL b hb hbK (φ := φ)
    fun x => (hrhs x).elim fun v hv => hφ _ v hv
  have hrep : ∀ f, φ f = ∫ t, ⟪f t, Γ h.1 t⟫ := fun f => by rw [← hh, hb_apply]
  refine ⟨Γ h.1, (hker₂ h.1 h.2).2, fun ξ t => ?_, hrep⟩
  set g := Γ h.1
  set q : ℝ → ℝ := fun s => ⟪i ξ, g s⟫
  set r : ℝ → ℝ := fun s => ⟪A ξ + B s (i ξ), g s⟫
  have hqc : Continuous q := continuous_const.inner g.continuous
  have hrc : Continuous r :=
    (continuous_const.add (B.continuous.clm_apply continuous_const)).inner g.continuous
  set P : ℝ → ℝ := fun s => q s - ∫ x in (0 : ℝ)..s, r x
  have hR : ∀ s, HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, r x) (r s) s := fun s =>
    (hrc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hPc : Continuous P :=
    hqc.sub (continuous_iff_continuousAt.2 fun s => (hR s).continuousAt)
  have hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ s, deriv ψ s * P s = 0 := fun ψ hψ hψ' => by
    have hdψ : ∀ s, HasDerivAt ψ (deriv ψ s) s := fun s =>
      (hψ.differentiable (by simp) s).hasDerivAt
    have hψd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    obtain ⟨M₀, hM₀⟩ := (hψ'.isCompact_range hψ.continuous).exists_bound_of_continuousOn
      (f := fun x : ℝ => x) continuousOn_id
    have hBc := B.continuous.clm_apply (continuous_const (y := i ξ))
    set fψ : ℝ → H := fun s => deriv ψ s • i ξ + ψ s • (A ξ + B s (i ξ))
    obtain ⟨M₁, hM₁⟩ := ((hψd.smul continuous_const).add
      (hψ.continuous.smul (continuous_const.add hBc))).bounded_above_of_compact_support
        (f := fψ) (hψ'.deriv.smul_right.add hψ'.smul_right)
    let v : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun s => ψ s • i ξ)
      (hψ.continuous.smul continuous_const) (M₀ * ‖i ξ‖) fun s => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM₀ _ ⟨s, rfl⟩) (norm_nonneg _)
    let f : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup fψ
      ((hψd.smul continuous_const).add (hψ.continuous.smul (continuous_const.add hBc))) M₁ hM₁
    have hfv : IsWeak i A B f v := fun η s => by
      refine ((hdψ s).mul_const ⟪i ξ, i η⟫).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp [f, fψ, v, inner_add_left, real_inner_smul_left, hsymm]
        ring
      · exact .of_forall fun y => by simp [v, real_inner_smul_left]
    have h0 : ∫ s, deriv ψ s * q s + ψ s * r s = 0 := by
      refine Eq.trans ?_ ((hrep f).symm.trans (hφ f v hfv))
      simp [f, fψ, q, r, inner_add_left, real_inner_smul_left, mul_add]
    have hcs : HasCompactSupport fun s => ψ s * ∫ x in (0 : ℝ)..s, r x := hψ'.mul_right
    have hint₀ : Integrable fun s => deriv ψ s * (∫ x in (0 : ℝ)..s, r x) + ψ s * r s :=
      ((hψd.mul (continuous_iff_continuousAt.2 fun s => (hR s).continuousAt)).add
        (hψ.continuous.mul hrc)).integrable_of_hasCompactSupport
          (hψ'.deriv.mul_right.add hψ'.mul_right)
    have hparts : ∫ s, deriv ψ s * (∫ x in (0 : ℝ)..s, r x) + ψ s * r s = 0 := by
      rw [integral_of_hasDerivAt_of_tendsto (fun s => (hdψ s).mul (hR s)) hint₀
        (hcs.is_zero_at_infty.mono_left atBot_le_cocompact)
        (hcs.is_zero_at_infty.mono_left atTop_le_cocompact), sub_zero]
    have hint₁ : Integrable fun s => deriv ψ s * q s + ψ s * r s :=
      ((hψd.mul hqc).add (hψ.continuous.mul hrc)).integrable_of_hasCompactSupport
        (hψ'.deriv.mul_right.add hψ'.mul_right)
    rw [show (fun s => deriv ψ s * P s) = fun s => (deriv ψ s * q s + ψ s * r s) -
        (deriv ψ s * (∫ x in (0 : ℝ)..s, r x) + ψ s * r s) from funext fun s => by
          simp only [P]; ring,
      integral_sub hint₁ hint₀, h0, hparts, sub_zero]
  have hq : ∀ s, HasDerivAt q (r s) s := fun s => by
    have hP : q = fun y => P 0 + ∫ x in (0 : ℝ)..y, r x := funext fun y => by
      rw [FloerAnalysis.eq_const_of_integral_deriv_eq_zero hPc hweak 0 y]
      simp [P]
    rw [hP]
    exact (hR s).const_add _
  refine ((hq (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [r, R, reverseTime_apply, Pi.zero_apply, inner_zero_left, inner_add_left, hB]
    rw [real_inner_comm (g (-t)) (A ξ), real_inner_comm (B' (-t) (g (-t))) (i ξ)]
    ring
  · exact .of_forall fun y => by simp [q, R, real_inner_comm (i ξ)]

end Parametrix

variable {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {b : HilbertBasis ι ℝ H} {e : ι → S} {lam : ι → ℝ}
  {b' : HilbertBasis ι' ℝ H} {e' : ι' → S} {lam' : ι' → ℝ}
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫)
  (hBp : ∀ x y, ⟪Bp x, y⟫ = ⟪x, Bp y⟫) (hBm : ∀ x y, ⟪Bm x, y⟫ = ⟪x, Bm y⟫)
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) + Bp (b k) = lam k • b k)
  (hne : ∀ k, lam k ≠ 0) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
  (hie' : ∀ k, i (e' k) = b' k) (hAe' : ∀ k, A (e' k) + Bm (b' k) = lam' k • b' k)
  (hne' : ∀ k, lam' k ≠ 0) (hfin' : ∀ N, ∃ F : Finset ι', ∀ k ∉ F, N ≤ |lam' k|)
  {C κ₀ : ℝ} (hκ₀ : 0 < κ₀)
  (hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ₀ * |t|))
  (hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (-κ₀ * |t|))

include hsymm hB hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm

/-- **The cokernel.**  A functional on the bounded paths which kills all right hand sides of bounded
solutions is the pairing with a decaying solution of the adjoint equation. -/
theorem exists_adjoint_of_annihilates :
    ∃ κ > 0, ∀ φ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ, (∀ f v : ℝ →ᵇ H, IsWeak i A B f v → φ f = 0) →
      ∃ g : ℝ →ᵇ H, IsDecayingPath κ g ∧
        IsWeak i A (fun t => B (-t)) 0 (reverseTime H g) ∧ ∀ f, φ f = ∫ t, ⟪f t, g t⟫ := by
  obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
  obtain ⟨μ', hμ', hgap'⟩ := exists_gap hne' hfin'
  have hgp : IsEndGap i A Bp μ := by
    simpa using isEndGap_of_eigenbasis hie hAe hsymm hBp hfin hμ 0 fun k => by simpa using hgap k
  have hgm : IsEndGap i A Bm μ' := by
    simpa using isEndGap_of_eigenbasis hie' hAe' hsymm hBm hfin' hμ' 0 fun k => by
      simpa using hgap' k
  obtain ⟨Gp, hp⟩ := hgp.exists_end 0 (by simpa using hμ)
  obtain ⟨Gm, hm⟩ := hgm.exists_end 0 (by simpa using hμ')
  rw [zero_smul, add_zero] at hp hm
  set κ := min κ₀ (min μ μ' / 2)
  have hκ : 0 < κ := lt_min hκ₀ (half_pos (lt_min hμ hμ'))
  have hκp : κ < μ :=
    (min_le_right _ _).trans_lt ((half_lt_self (lt_min hμ hμ')).trans_le (min_le_left _ _))
  have hκm : κ < μ' :=
    (min_le_right _ _).trans_lt ((half_lt_self (lt_min hμ hμ')).trans_le (min_le_right _ _))
  have hexp : ∀ t, C * exp (-κ₀ * |t|) ≤ max C 0 * exp (-κ * |t|) := fun t =>
    mul_le_mul (le_max_left _ _) (exp_le_exp.2 (by
      nlinarith [abs_nonneg t, min_le_left κ₀ (min μ μ' / 2)])) (exp_pos _).le (le_max_right _ _)
  have hp' : IsTransposedEnd i A κ Bp Bp Gp Gp := ⟨hp, hgp.isDecayingPath hp hκ.le hκp, hBp,
    integral_inner_green hie hAe hBp hfin hgp hp hκ hκp⟩
  have hm' : IsTransposedEnd i A κ Bm Bm Gm Gm := ⟨hm, hgm.isDecayingPath hm hκ.le hκm, hBm,
    integral_inner_green hie' hAe' hBm hfin' hgm hm hκ hκm⟩
  exact ⟨κ, hκ, fun φ hφ => exists_adjoint_of_endOperators hsymm hB hp' hp' hm' hm' hκ
    (fun t ht => (hlimp t ht).trans (hexp t)) (fun t ht => (hlimm t ht).trans (hexp t)) hφ⟩

/-- **The right hand sides.**  A bounded path which is orthogonal to all decaying solutions of the
adjoint equation is the right hand side of a bounded solution. -/
theorem exists_isWeak_of_orthogonal :
    ∃ κ > 0, ∀ f : ℝ →ᵇ H, (∀ g : ℝ →ᵇ H, IsDecayingPath κ g →
      IsWeak i A (fun t => B (-t)) 0 (reverseTime H g) → ∫ t, ⟪f t, g t⟫ = 0) →
      ∃ v : ℝ →ᵇ H, IsWeak i A B f v := by
  obtain ⟨κ, hκ, hrep⟩ := exists_adjoint_of_annihilates hsymm hB hBp hBm hie hAe hne hfin hie'
    hAe' hne' hfin' hκ₀ hlimp hlimm
  refine ⟨κ, hκ, fun f hf => ?_⟩
  let R₀ : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {y | ∃ v : ℝ →ᵇ H, IsWeak i A B y v}
      zero_mem' := ⟨0, fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
      add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', hv.add hv'⟩
      smul_mem' := fun c y ⟨v, hv⟩ => ⟨c • v, hv.smul c⟩ }
  by_contra hne
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := R₀) (x := f)
    (fun ⟨v, hv⟩ => hne ⟨v, hv⟩) inferInstance
  obtain ⟨g, hg, hgw, hgφ⟩ := hrep φ fun y v hv =>
    LinearMap.mem_ker.1 ((LinearMap.le_ker_iff_map).2 hφ ⟨v, hv⟩)
  exact hφf ((hgφ f).trans (hf g hg hgw))

end FarTopology.InstantonClosed.Cylinder
