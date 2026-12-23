import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves in the solid torus and their winding

A closed curve that winds `n ≠ 0` times about the solid torus lies in no ball, and an embedded
closed curve that winds `n ≠ ±1` times is not ambient isotopic to the core.
-/

noncomputable section

open Topology Real
open scoped unitInterval

namespace Canon

/-- A map of the circle whose `n`-th power is homotopic to the identity forces `n = ±1`. -/
theorem isUnit_of_zpow_homotopic_id {n : ℤ} {g f : C(Circle, Circle)} (hf : ∀ z, f z = g z ^ n)
    (h : f.Homotopic (ContinuousMap.id Circle)) : IsUnit n := by
  obtain ⟨H⟩ := h.symm
  let K : C(I × Circle, Circle) := ⟨fun p => H p * (f p.2)⁻¹, by fun_prop⟩
  let G := Circle.isCoveringMap_exp.liftHomotopy
    ⟨fun p => K (unitInterval.symm p.1, p.2), by fun_prop⟩
    (ContinuousMap.const Circle 0) (fun z => by simp [K])
  have hG : ∀ p, Circle.exp (G p) = K (unitInterval.symm p.1, p.2) := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ _) p
  let k : C(Circle, ℝ) := ⟨fun z => G (1, z), by fun_prop⟩
  have hk : ∀ z, Circle.exp (k z) = z * (f z)⁻¹ := fun z => by simp [k, hG, K]
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = g (Circle.exp 0) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun t => g (Circle.exp t), by fun_prop⟩ : C(ℝ, Circle)) 0 a ha
  have hL' : ∀ t, Circle.exp (L t) = g (Circle.exp t) := congr_fun hL
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (L (2 * π)) = Circle.exp (L 0) by simp [hL'])
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (k 1 + n * L 0) = Circle.exp 0 by
      simp only [Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, hk, hf, hL', Circle.exp_zero]
      simp)
  have key : (fun t => k (Circle.exp t) + n * L t) =
      fun t => t + (k 1 + n * L 0) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_)
      0 (by simp)
    simp only [Function.comp_apply, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, hk, hf, hL']
    simp
  have h2 := congr_fun key (2 * π)
  simp only [Circle.exp_two_pi, hm] at h2
  have hnm : ((n * m : ℤ) : ℝ) = 1 := by
    push_cast
    have : (n : ℝ) * (m * (2 * π)) = 2 * π := by linarith
    exact mul_right_cancel₀ (b := 2 * π) (by positivity) (by linarith)
  exact IsUnit.of_mul_eq_one m (by exact_mod_cast hnm)

/-- An embedded curve in the solid torus that winds `n ≠ ±1` times is not isotopic to the core. -/
theorem not_areAmbientIsotopic_core_of_winding {η : C(Circle, SolidTorus)}
    (hη : Function.Injective η) {n : ℤ} (hn : ¬IsUnit n) {f : C(Circle, Circle)}
    (hf : ∀ z, f z = z ^ n)
    (hw : ((⟨Prod.fst, continuous_fst⟩ : C(SolidTorus, Circle)).comp η).Homotopic f) :
    ¬AreAmbientIsotopic (Set.range η) (Set.range SolidTorus.core) := by
  rintro ⟨h, ⟨F, -, hF0, hF1⟩, himage⟩
  have hmem : ∀ z, h (η z) ∈ Set.range SolidTorus.core := fun z => himage ▸ ⟨_, ⟨z, rfl⟩, rfl⟩
  let φ : C(Circle, Circle) := ⟨fun z => (h (η z)).1, by fun_prop⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b e => hη (h.injective ?_), fun w => ?_⟩
    · obtain ⟨u, hu⟩ := hmem a
      obtain ⟨v, hv⟩ := hmem b
      have e' : (h (η a)).1 = (h (η b)).1 := e
      rw [← hu, ← hv] at e'
      rw [← hu, ← hv, show u = v from e']
    · have hw' : SolidTorus.core w ∈ h '' Set.range η := himage.symm ▸ Set.mem_range_self w
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hw'
      exact ⟨z, congrArg Prod.fst hz⟩
  let ψ : Circle ≃ₜ Circle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) φ.continuous
  let g : C(Circle, Circle) := ⟨ψ.symm, ψ.symm.continuous⟩
  have hid : φ.comp g = ContinuousMap.id Circle := ContinuousMap.ext ψ.apply_symm_apply
  have hφf : φ.Homotopic f := by
    refine ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ⟨?_⟩) hw
    exact
      { toFun := fun p => (F (p.1, η p.2)).2.1
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp [hF0]
        map_one_left := fun z => by simp [hF1, φ] }
  exact hn (isUnit_of_zpow_homotopic_id (f := f.comp g) (fun z => hf _)
    (hid ▸ hφf.symm.comp (ContinuousMap.Homotopic.refl g)))

/-- A curve that winds a non-zero number of times about the solid torus lies in no ball. -/
theorem not_subset_ball_of_winding {η : C(Circle, SolidTorus)} {n : ℤ} (hn : n ≠ 0)
    (hw : ∀ z, (η z).1 = z ^ n) :
    ¬∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus,
      IsOpenEmbedding b ∧ Set.range η ⊆ Set.range b := by
  rintro ⟨b, hb, hsub⟩
  choose ξ hξ using fun z => hsub (Set.mem_range_self z)
  have hξc : Continuous ξ :=
    hb.isInducing.continuous_iff.2 ((funext hξ : b ∘ ξ = η) ▸ η.continuous)
  have hnull : (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))).Nullhomotopic := id_nullhomotopic _
  have h' := (hnull.comp_right
    (⟨fun x => (b x).1, continuous_fst.comp hb.continuous⟩ : C(_, Circle))).comp_left
      (⟨ξ, hξc⟩ : C(Circle, EuclideanSpace ℝ (Fin 3)))
  exact hn (Circle.eq_zero_of_nullhomotopic_zpow (fun z => by simp [hξ, hw]) h')

end Canon

end
