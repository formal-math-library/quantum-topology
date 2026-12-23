/-
Logarithms of circle valued maps on the annulus.
-/
import Canon.Lemmas.Surface.AnnulusDualMap
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Circle valued maps on the annulus

* `Surface.exists_log_annulus`: such a map is a power of the angle times an exponential.
* `Surface.exists_twist_log`: its change under a twist has a logarithm.
-/

open Set

noncomputable section

namespace Surface

open AnnulusTwist

/-- A map from the annulus to the circle is the power given by the degree on the core times a map
with a logarithm. -/
theorem exists_log_annulus (φ : C(Circle × Icc (0 : ℝ) 1, Circle)) :
    ∃ F : C(Circle × Icc (0 : ℝ) 1, ℝ),
      ∀ p, φ p = p.1 ^ Circle.degree (core φ) * Circle.exp (F p) := by
  let m : ℤ := Circle.degree (core φ)
  let ψ : C(Circle × Icc (0 : ℝ) 1, Circle) :=
    φ / ⟨fun p => p.1 ^ m, (continuous_zpow m).comp continuous_fst⟩
  let mid : C(Circle × Icc (0 : ℝ) 1, Circle × Icc (0 : ℝ) 1) :=
    ⟨fun p => (p.1, ⟨1 / 2, by norm_num⟩), by fun_prop⟩
  have hm : ∀ p : unitInterval × Circle × Icc (0 : ℝ) 1,
      (1 - (p.1 : ℝ)) * (1 / 2) + (p.1 : ℝ) * (p.2.2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun p => by
    have := p.1.2.1
    have := p.1.2.2
    have := p.2.2.2.1
    have := p.2.2.2.2
    constructor <;> nlinarith
  have hh : (ψ.comp mid).Homotopic ψ := by
    refine ⟨⟨⟨fun p => ψ (p.2.1, ⟨_, hm p⟩), ψ.continuous.comp ((continuous_fst.comp
      continuous_snd).prodMk (((((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).mul continuous_const).add ((continuous_subtype_val.comp
        continuous_fst).mul (continuous_subtype_val.comp (continuous_snd.comp
        continuous_snd)))).subtype_mk hm)))⟩, fun p => ?_, fun p => ?_⟩⟩
    · change ψ (p.1, _) = ψ (p.1, _)
      congr 2
      simp
    · change ψ (p.1, _) = ψ p
      congr 1
      exact Prod.ext rfl (Subtype.ext (by simp))
  have hhom : (core φ).Homotopic ⟨fun z => z ^ m, continuous_zpow m⟩ :=
    Circle.homotopic_of_degree_eq (Circle.degree_zpow m).symm
  have hnull : Bruschlinsky.IsNull (core φ / ⟨fun z => z ^ m, continuous_zpow m⟩) := by
    rw [← Bruschlinsky.cls_eq_zero_iff, Bruschlinsky.cls_div, sub_eq_zero,
      Bruschlinsky.cls_eq_cls_iff]
    obtain ⟨H⟩ := hhom
    exact (Bruschlinsky.isNull_iff_of_homotopic ⟨⟨⟨fun p => H p / p.2 ^ m,
      H.continuous.div' ((continuous_zpow m).comp continuous_snd)⟩,
      fun z => congrArg (· / z ^ m) (H.apply_zero z),
      fun z => (congrArg (· / z ^ m) (H.apply_one z)).trans (div_self' _)⟩⟩).2
        Bruschlinsky.isNull_one
  have hmid : Bruschlinsky.IsNull (ψ.comp mid) :=
    hnull.comp ⟨Prod.fst, continuous_fst⟩
  obtain ⟨F, hF⟩ := (Bruschlinsky.isNull_iff_of_homotopic hh).1 hmid
  refine ⟨F, fun p => ?_⟩
  rw [← hF p]
  exact (mul_div_cancel _ _).symm

/-- The logarithm of the quotient of a map to the circle after and before a twist of `k` turns of
an annulus, zero at the height `0`. -/
theorem exists_twist_log (φ : C(Circle × Icc (0 : ℝ) 1, Circle)) (k : ℤ) :
    ∃ L : C(Circle × Icc (0 : ℝ) 1, ℝ),
      (∀ p, φ (twist k p) = φ p * Circle.exp (L p)) ∧
      ∀ p, ((p.2 : ℝ) ≤ 1 / 3 → L p = 0) ∧
        (2 / 3 ≤ (p.2 : ℝ) → L p = 2 * Real.pi * (k * Circle.degree (core φ))) := by
  obtain ⟨F, hF⟩ := exists_log_annulus φ
  refine ⟨⟨fun p => 2 * Real.pi * (k * Circle.degree (core φ)) * profile p.2 +
      (F (twist k p) - F p), ?_⟩, fun p => ?_, fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · exact (continuous_const.mul (contDiff_profile.continuous.comp
      (continuous_subtype_val.comp continuous_snd))).add
      ((F.continuous.comp (twist k).continuous).sub F.continuous)
  · rw [hF, hF p, twist_apply, mul_zpow, ← Circle.exp_intCast_mul]
    simp only [ContinuousMap.coe_mk, mul_assoc, ← Circle.exp_add, twist_apply]
    congr 2
    ring
  · have e : twist k p = p := by
      rw [twist_apply, profile_of_le hp, mul_zero, Circle.exp_zero, mul_one]
    simp only [ContinuousMap.coe_mk, e, profile_of_le hp]
    ring
  · have e : twist k p = p := by
      rw [twist_apply, profile_of_ge hp, mul_one, mul_comm (2 * Real.pi) (k : ℝ),
        Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, mul_one]
    simp only [ContinuousMap.coe_mk, e, profile_of_ge hp]
    ring

end Surface
