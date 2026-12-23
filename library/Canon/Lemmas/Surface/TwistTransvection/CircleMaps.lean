/-
The twist of an annulus on maps to the circle.
-/
import Canon.Lemmas.Surface.AnnulusLog

/-!
# The twist of an annulus on maps to the circle
-/

open Set Bruschlinsky
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

open AnnulusTwist

/-- **The twist of an annulus on maps to the circle.**  It adds the class of the dual map times
the degree on the core. -/
theorem cls_comp_twist {e : C(Circle × Icc (0 : ℝ) 1, S)} (he : Topology.IsEmbedding e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {f : C(S, S)} (hfe : ∀ p, f (e p) = e (twist 1 p)) (hfo : ∀ x, x ∉ range e → f x = x)
    {d : C(S, Circle)} (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))
    (hdo : ∀ x, x ∉ range e → d x = 1) (u : C(S, Circle)) :
    cls (u.comp f) = cls u + degree (core e) (cls u) • cls d := by
  obtain ⟨L, hL, hL'⟩ := exists_twist_log (u.comp e) 1
  set m : ℤ := Circle.degree (u.comp (core e))
  have hL1 : ∀ p, 2 / 3 ≤ (p.2 : ℝ) → L p = 2 * Real.pi * m := fun p hp => by
    rw [(hL' p).2 hp]
    simp [m, core, ContinuousMap.comp_assoc]
  classical
  let G : S → ℝ := fun x =>
    if h : x ∈ range e then L h.choose - 2 * Real.pi * m * profile h.choose.2 else 0
  have hG : ∀ p, G (e p) = L p - 2 * Real.pi * m * profile p.2 := fun p => by
    have h : e p ∈ range e := mem_range_self p
    simp only [G, dif_pos h, he.injective h.choose_spec]
  have hGc : Continuous G := by
    refine continuous_of_annulus he hsm hbij (z₀ := 0) ?_ fun x hx => ?_
    · simp only [hG]
      exact L.continuous.sub (continuous_const.mul
        (contDiff_profile.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    · by_cases h : x ∈ range e
      · obtain ⟨p, rfl⟩ := h
        rw [hG]
        rcases le_or_gt (p.2 : ℝ) (1 / 4) with hp | hp
        · rw [(hL' p).1 (by linarith), profile_of_le (by linarith), mul_zero, sub_zero]
        · have hp' : 3 / 4 ≤ (p.2 : ℝ) := by
            by_contra hp'
            exact hx ⟨p, ⟨hp, by linarith [not_le.1 hp']⟩, rfl⟩
          rw [hL1 p (by linarith), profile_of_ge (by linarith), mul_one, sub_self]
      · exact dif_neg h
  rw [degree_cls, ← cls_zsmul, ← cls_mul, cls_eq_cls_iff]
  refine ⟨⟨G, hGc⟩, fun x => ?_⟩
  change u (f x) / (u x * d x ^ m) = Circle.exp (G x)
  rw [div_eq_iff_eq_mul]
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    have hu : u (e (twist 1 p)) = u (e p) * Circle.exp (L p) := by exact_mod_cast hL p
    rw [hfe, hu, hd, hG, ← Circle.exp_intCast_mul, mul_left_comm, ← Circle.exp_add]
    congr 2
    ring
  · rw [hfo x h, hdo x h, one_zpow, mul_one]
    rw [show G x = 0 from dif_neg h, Circle.exp_zero, one_mul]

end Surface
