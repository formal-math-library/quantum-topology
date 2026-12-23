import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Extending a fibre-preserving map of the torus over the solid torus

A continuous map of the torus which keeps the first angle and is injective on each circle of the
second one is a bijection of each of these circles, and coning it gives a continuous bijection of
the solid torus.

## Main results

* `Canon.CraneYetter.exists_solidTorusExtension`
* `Canon.CraneYetter.continuousOn_image_of_isCompact`: continuity read on a compact domain.
-/

noncomputable section

open Set Function Topology

namespace Canon.CraneYetter

/-- A function on the image of a compact set is continuous there if its composite with the map
onto the image is. -/
theorem continuousOn_image_of_isCompact {Z A B : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [T2Space A] [TopologicalSpace B] {K : Set Z} (hK : IsCompact K) {f : Z → A}
    (hf : ContinuousOn f K) {g : A → B} (hg : ContinuousOn (g ∘ f) K) :
    ContinuousOn g (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hg C hC
  refine ⟨f '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  rw [inter_eq_left.2 (image_mono inter_subset_right), ← hu', preimage_comp, image_preimage_inter]

/-- The closed solid torus. -/
def solidSet : Set (Circle × ℂ) := {p | ‖p.2‖ ≤ 1}

/-- The closed solid torus is compact. -/
theorem isCompact_solidSet : IsCompact solidSet := by
  convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 1) using 1
  ext p
  simp [solidSet]

/-- A point of the plane in polar coordinates. -/
theorem norm_mul_exp_arg (z : ℂ) : (‖z‖ : ℂ) * (Circle.exp z.arg : ℂ) = z := by
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- A fibre-preserving map of the torus which is injective on the fibres extends to a bijection
of the solid torus, keeping the first angle and the distance from the core. -/
theorem exists_solidTorusExtension {G : Circle × Circle → Circle} (hG : Continuous G)
    (hi : ∀ a, Injective fun b => G (a, b)) :
    ∃ H : Circle × ℂ → Circle × ℂ, ContinuousOn H solidSet ∧ BijOn H solidSet solidSet ∧
      (∀ p, ‖(H p).2‖ = ‖p.2‖) ∧ (∀ p, (H p).1 = p.1) ∧
      ∀ a b : Circle, H (a, b) = (a, (G (a, b) : ℂ)) := by
  let H : Circle × ℂ → Circle × ℂ := fun p =>
    (p.1, (‖p.2‖ : ℂ) * G (p.1, Circle.exp p.2.arg))
  have hn : ∀ p, ‖(H p).2‖ = ‖p.2‖ := fun p => by simp [H, Circle.norm_coe]
  have harg : ∀ (r : ℝ), 0 < r → ∀ b : Circle, Circle.exp ((r : ℂ) * (b : ℂ)).arg = b :=
    fun r hr b => by rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
  have hHb : ∀ (a : Circle) (r : ℝ), 0 ≤ r → ∀ b : Circle,
      H (a, (r : ℂ) * b) = (a, (r : ℂ) * G (a, b)) := fun a r hr b => by
    rcases hr.eq_or_lt with rfl | hr
    · simp [H]
    · simp [H, harg r hr b, abs_of_pos hr, Circle.norm_coe]
  refine ⟨H, ?_, ⟨fun p hp => ?_, ?_, ?_⟩, hn, fun _ => rfl, fun a b => ?_⟩
  · let q : Circle × ℝ × Circle → Circle × ℂ := fun x => (x.1, (x.2.1 : ℂ) * x.2.2)
    let K : Set (Circle × ℝ × Circle) := univ ×ˢ (Icc 0 1 ×ˢ univ)
    have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_univ)
    have hq : q '' K = solidSet := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun p hp => ?_
      · show ‖(x.2.1 : ℂ) * x.2.2‖ ≤ 1
        simpa [abs_of_nonneg hx.2.1.1, Circle.norm_coe] using hx.2.1.2
      · exact ⟨(p.1, ‖p.2‖, Circle.exp p.2.arg), ⟨trivial, ⟨norm_nonneg _, hp⟩, trivial⟩,
          Prod.ext rfl (norm_mul_exp_arg p.2)⟩
    rw [← hq]
    refine continuousOn_image_of_isCompact hK (by fun_prop) ?_
    refine ContinuousOn.congr (f := fun x : Circle × ℝ × Circle =>
      (x.1, (x.2.1 : ℂ) * G (x.1, x.2.2))) (by fun_prop) fun x hx => hHb _ _ hx.2.1.1 _
  · show ‖(H p).2‖ ≤ 1
    rw [hn]
    exact hp
  · rintro ⟨a, z⟩ - ⟨a', z'⟩ - e
    obtain rfl : a = a' := congrArg Prod.fst e
    have hnorm : ‖z‖ = ‖z'‖ := by simpa [H, Circle.norm_coe] using congrArg (fun p => ‖p.2‖) e
    rcases eq_or_ne z 0 with rfl | hz
    · rw [norm_zero] at hnorm
      rw [norm_eq_zero.1 hnorm.symm]
    have e2 : (‖z‖ : ℂ) * G (a, Circle.exp z.arg) = (‖z'‖ : ℂ) * G (a, Circle.exp z'.arg) :=
      congrArg Prod.snd e
    rw [← hnorm] at e2
    have e3 := hi a (Circle.ext (mul_left_cancel₀ (by simpa using hz) e2))
    rw [← norm_mul_exp_arg z, ← norm_mul_exp_arg z', show Circle.exp z.arg = Circle.exp z'.arg
      from e3, hnorm]
  · rintro ⟨a, w⟩ hw
    obtain ⟨b, hb⟩ := surjective_of_injective_circle
      (hG.comp (continuous_const.prodMk continuous_id)) (hi a) (Circle.exp w.arg)
    refine ⟨(a, (‖w‖ : ℂ) * b), show ‖(‖w‖ : ℂ) * b‖ ≤ 1 by
      simpa [solidSet, Circle.norm_coe] using hw, ?_⟩
    rw [hHb a _ (norm_nonneg w) b, show G (a, b) = Circle.exp w.arg from hb, norm_mul_exp_arg]
  · simpa using hHb a 1 zero_le_one b

end Canon.CraneYetter

end
