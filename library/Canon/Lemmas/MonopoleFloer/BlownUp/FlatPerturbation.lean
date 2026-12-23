/-
Small perturbations which are flat at the zeros of the gradient keep the critical points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilyLimits
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.ZeroLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Near

/-!
# Small perturbations which are flat at the zeros

Let all critical points on the blow-up be non-degenerate, and let a family of tame perturbations
vanish with its derivatives at the zeros of the gradient.  If the parameter is small, the perturbed
gradient has no other zeros: they would subconverge modulo gauge to one of the old zeros, where the
gradient bounds the distance and the perturbation is small compared to it.  So the critical points
on the blow-up do not change, and they stay non-degenerate.

## Main results

* `MonopoleFloer.IsCriticalPoint.of_eq`: critical points depend on the gradient and its derivative.
* `MonopoleFloer.exists_forall_gradient_add_eq_zero`: there are no other zeros.
* `MonopoleFloer.exists_forall_isCriticalPoint_iff`: the critical points do not change.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The gradient for a sum of perturbations. -/
theorem gradient_add_apply (x : Field Y) :
    gradient he u (q + q') x = gradient he u q x + q' x := by
  rw [gradient_eq_add, gradient_eq_add he u q, Pi.add_apply, add_assoc]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

variable [ConnectedSpace Y]

/-- **Critical points and their non-degeneracy** depend only on the gradient and its derivative at
the pair below. -/
theorem IsCriticalPoint.of_eq (hq' : IsTame he u q') {c : BlownUp Y} (hc : IsCriticalPoint he u q c)
    (h0 : gradient he u q' c.blowDown = 0) (hD : ∀ h, IsSmoothField h →
      fieldDerivative (gradient he u q') ![h] c.blowDown =
        fieldDerivative (gradient he u q) ![h] c.blowDown) :
    IsCriticalPoint he u q' c ∧ (IsNondegenerate he u q c → IsNondegenerate he u q' c) := by
  have hn := contMDiff_direction he u hu hu0
  by_cases hr : c.radius = 0
  · obtain ⟨a, r, φ⟩ := c
    obtain rfl : r = 0 := hr
    have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a := hc.1.1.1
    have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
    have h1 : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
    rw [h1] at h0 hD
    have hK {η : Y → ℍ[ℝ]} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
        reducibleDirac he u q' a η = reducibleDirac he u q a η := by
      have h2 := hD (0, η) ⟨contMDiff_const, hη⟩
      rw [fieldDerivative_reducible_spinor hu hu0 hq ha hη,
        fieldDerivative_reducible_spinor hu hu0 hq' ha hη] at h2
      exact congrArg Prod.snd h2
    obtain ⟨hc', hr'⟩ := isCriticalPoint_reducible ha hφ h0 hc.1.2.2
      ((hK hφ).trans hc.reducibleDirac_eq)
    refine ⟨hc', fun hN => ?_⟩
    obtain ⟨h2, h3, h4⟩ := (isNondegenerate_reducible_iff hu hu0 hq hc).1 hN
    refine (isNondegenerate_reducible_iff hu hu0 hq' hc').2 ⟨fun b hb h5 => h2 b hb ?_,
      by rwa [hr'], fun η hη h5 => h4 η hη ?_⟩
    · rwa [hD (b, 0) ⟨hb, contMDiff_const⟩] at h5
    · rwa [hr', hK hη] at h5
  · have h1 := (isCriticalPoint_iff hc.1 hr).1 hc
    have hc' : IsCriticalPoint he u q' c :=
      (isCriticalPoint_iff hc.1 hr).2 ⟨⟨h1.smooth, h0⟩, h1.spinor_ne_zero⟩
    refine ⟨hc', fun hN => (isNondegenerate_iff hn hq'.smooth hc' hr).2 fun h hh hf => ?_⟩
    rw [hD h hh] at hf
    exact (isNondegenerate_iff hn hq.smooth hc hr).1 hN h hh hf

variable (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Q : TameFamily he u E}
include hc

/-- **Small perturbations which vanish at the zeros of the gradient** create no others. -/
theorem exists_forall_gradient_add_eq_zero
    (hQ : Q.VanishesOn {x | IsSmoothField x ∧ gradient he u q x = 0}) :
    ∃ r > 0, ∀ ε, ‖ε‖ < r → ∀ x, IsSmoothField x → gradient he u (q + Q.map ε) x = 0 →
      gradient he u q x = 0 := by
  by_contra! H
  have hn := contMDiff_direction he u hu hu0
  choose ε hε x hx hg hm using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hε n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : IsTameFamily he u ⊤ fun n _ => q + Q.map (ε n) :=
    (isTameFamily_const he hu hu0 hq).add hu hu0 (Q.isTameFamily hu hu0 hε0)
  -- gauge transforms which tend to a zero
  obtain ⟨φ, hφ, g, hgg, w, hw, hw0, hlim⟩ := hp.exists_subseq_gradient_eq_zero hu hu0 hq
    (fun x hx => by
      obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le 0 _ (isSmoothFamily_const hx)
      refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_)
        (by simpa using hε0.norm.const_mul C)
      rw [Pi.add_apply, add_sub_cancel_left, ← pathNormNat_const]
      exact hC (ε n)) hx hg
  obtain ⟨r, hr, C, hC⟩ := ((isMorse_of_isNondegenerate hu hu0 hq hc).isMorseAt w (mem_univ w)
    ⟨hw, hw0⟩).exists_gaugeField_sub_le_and hu hu0 hq le_rfl
  have hs (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hgg n) (hx (φ n))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim 2).eventually_le_const hr)
  choose k hk h1 h2 using fun n => hC _ (hs (n + N)) (hN (n + N) (Nat.le_add_left N n))
  set y : ℕ → Field Y := fun n =>
    gaugeField he u (k n) (gaugeField he u (g (n + N)) (x (φ (n + N))))
  have hy (n : ℕ) : IsSmoothField (y n) := isSmoothField_gaugeField hn (hk n) (hs _)
  have hy0 {p : Field Y → Field Y} (hp : IsTame he u p) (n : ℕ) :
      gradient he u p (y n) = 0 ↔ gradient he u p (x (φ (n + N))) = 0 :=
    (gradient_gaugeField_eq_zero_iff hu hu0 hp (hk n) (hs _)).trans
      (gradient_gaugeField_eq_zero_iff hu hu0 hp (hgg _) (hx _))
  have hv (n : ℕ) : IsSmoothField (y n - w) := ⟨(hy n).1.sub hw.1, (hy n).2.sub hw.2⟩
  have hv0 (n : ℕ) : 0 < fieldNorm e 2 (y n - w) := by
    by_contra! h
    refine hm (φ (n + N)) ((hy0 hq n).1 ?_)
    rw [eq_of_fieldNorm_sub_le_zero he (hy n) hw h, hw0]
  have hvl : Tendsto (fun n => fieldNorm e 2 (y n - w)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hv0 n).le) h1 ((hlim 2).comp (tendsto_add_atTop_nat N))
  -- the perturbations are small compared to the distance
  obtain ⟨B, hB⟩ := Q.exists_forall_pathNormNat_le 2 (z := fun n _ => y n)
    (fun n => isSmoothFamily_const (hy n)) hv0 fun δ => by
      obtain ⟨s, hs, h⟩ := exists_fieldNorm_apply_sub_le (Q.isTame δ) hw le_rfl one_pos
      obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le (f := atTop)
        (u := fun n => fieldNorm e 2 (Q.map δ (y n)) / fieldNorm e 2 (y n - w)) (a := 1)
        ((hvl.eventually_le_const hs).mono fun n hn => (div_le_one (hv0 n)).2 (by
          have h3 := h _ (hv n) hn
          rwa [add_sub_cancel, (hQ w ⟨hw, hw0⟩ δ).1, (hQ w ⟨hw, hw0⟩ δ).2 _ (hv n), sub_zero,
            sub_zero, one_mul] at h3))).bddAbove_range
      refine ⟨B, fun n => ?_⟩
      rw [pathNormNat_const]
      exact (div_le_iff₀ (hv0 n)).1 (hB ⟨n, rfl⟩)
  -- so they are not small
  have key (n : ℕ) : 1 ≤ |C| * |B| * ‖ε (φ (n + N))‖ := by
    have h3 := (hy0 (isTame_add hu hu0 hq (Q.isTame (ε (φ (n + N))))) n).2 (hg _)
    have h4 := h2 n
    have h5 := hB n (ε (φ (n + N)))
    rw [gradient_add_apply] at h3
    rw [eq_neg_of_add_eq_zero_left h3, ← neg_one_smul ℝ, fieldNorm_smul he _
      (Q.isSmoothField _ (hy n)), abs_neg, abs_one, one_mul] at h4
    rw [pathNormNat_const] at h5
    have h6 := fieldNorm_mono (e := e) (Nat.sub_le 2 1) (Q.map (ε (φ (n + N))) (y n))
    have h7 : 0 ≤ fieldNorm e (2 - 1) (Q.map (ε (φ (n + N))) (y n)) := Real.sqrt_nonneg _
    refine le_of_mul_le_mul_right ?_ (hv0 n)
    rw [one_mul, mul_assoc, mul_assoc]
    refine h4.trans (mul_le_mul (le_abs_self C) (h6.trans (h5.trans ?_)) h7 (abs_nonneg C))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self B) (mul_nonneg (norm_nonneg _) (hv0 n).le)
  have hl : Tendsto (fun n => |C| * |B| * ‖ε (φ (n + N))‖) atTop (𝓝 0) := by
    simpa using ((hε0.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat N)).norm.const_mul
      (|C| * |B|)
  exact zero_lt_one.not_ge (ge_of_tendsto' hl key)

/-- **Small perturbations which are flat at the zeros of the gradient** keep the critical points. -/
theorem exists_forall_isCriticalPoint_iff
    (hQ : Q.IsFlatOn 2 {x | IsSmoothField x ∧ gradient he u q x = 0}) :
    ∃ r > 0, ∀ ε, ‖ε‖ < r → (∀ x, IsSmoothField x →
        (gradient he u (q + Q.map ε) x = 0 ↔ gradient he u q x = 0)) ∧
      (∀ c, IsCriticalPoint he u (q + Q.map ε) c ↔ IsCriticalPoint he u q c) ∧
      ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u (q + Q.map ε) c := by
  have hn := contMDiff_direction he u hu hu0
  have hV : Q.VanishesOn {x | IsSmoothField x ∧ gradient he u q x = 0} := fun x hx ε =>
    ⟨hQ x hx ε 0 (by norm_num) ![] fun i => i.elim0, fun h hh => hQ x hx ε 1 (by norm_num) ![h]
      (by simpa using hh)⟩
  obtain ⟨r, hr, h⟩ := exists_forall_gradient_add_eq_zero hu hu0 hq hc hV
  refine ⟨r, hr, fun ε hε => ?_⟩
  have hq' := isTame_add hu hu0 hq (Q.isTame ε)
  have h0 (x : Field Y) (hx : IsSmoothField x) :
      gradient he u (q + Q.map ε) x = 0 ↔ gradient he u q x = 0 :=
    ⟨h ε hε x hx, fun h1 => by rw [gradient_add_apply, h1, (hV x ⟨hx, h1⟩ ε).1, add_zero]⟩
  have hD {x : Field Y} (hx : IsSmoothField x) (h1 : gradient he u q x = 0) (h : Field Y)
      (hh : IsSmoothField h) : fieldDerivative (gradient he u (q + Q.map ε)) ![h] x =
        fieldDerivative (gradient he u q) ![h] x := by
    rw [fieldDerivative_gradient_eq_add hn hq'.isSmoothMap hx hh,
      fieldDerivative_gradient_eq_add hn hq.isSmoothMap hx hh,
      fieldDerivative_add hq.isSmoothMap (Q.isTame ε).isSmoothMap hx hh, (hV x ⟨hx, h1⟩ ε).2 h hh,
      add_zero]
  have key {c : BlownUp Y} (h1 : IsCriticalPoint he u q c) :=
    have h2 := isStationary_blowDown hu hu0 hq h1
    h1.of_eq hu hu0 hq hq' ((h0 _ h2.1).2 h2.2) (hD h2.1 h2.2)
  refine ⟨h0, fun c => ⟨fun h1 => ?_, fun h1 => (key h1).1⟩, fun c h1 => (key h1).2 (hc c h1)⟩
  have h2 := isStationary_blowDown hu hu0 hq' h1
  have h3 := (h0 _ h2.1).1 h2.2
  exact (h1.of_eq hu hu0 hq' hq h3 fun h hh => (hD h2.1 h3 h hh).symm).1

end MonopoleFloer
