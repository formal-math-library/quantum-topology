/-
The gauge transformation of a nowhere zero eigenfunction between two connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.TwistedMinimum
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The gauge of an eigenfunction

A nowhere zero function divided by its length is a gauge transformation.  If the function is an
eigenfunction of the twisted Laplacian of `B` and `A`, it carries `A` to a connection whose
difference from `B`, times the squared length of the function, is coclosed for `B`; that
difference is bounded by the twisted derivative.

* `FarTopology.InstantonClosed.exists_gauge_of_intertwine`: the gauge transformation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A B : Form M} {g : M → ℍ[ℝ]}

/-- The coderivative of `B` sees a product of a twisted derivative with the conjugate as the
coderivative of the twisted derivative and squares. -/
theorem covAdjoint_mul_star (hB : IsConnection B) (hA : IsConnection A)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {D : Form M}
    (hD : D = intertwineDeriv e B A g) (x : M) :
    covAdjoint e B (fun a y => D a y * star (g y)) x =
      intertwineCoderiv e B A D x * star (g x) - ∑ a, D a x * star (D a x) := by
  subst hD
  have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x := hg.mdifferentiableAt (by simp)
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => star (g y) := by
    simp only [← hL]
    exact L.contMDiff.comp hg
  simp only [covAdjoint, intertwineCoderiv, Ring.lie_def, neg_mul, Finset.sum_mul]
  rw [← neg_add', ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  set d := intertwineDeriv e B A g a with hd'
  have hds := contMDiff_intertwineDeriv (e := e) hB hA hg a
  rw [e.deriv_fun_mul a (hds.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp)),
    e.deriv_star a hgd]
  have hdg : e.deriv a g x = d x - (B a x * g x - g x * A a x) := by
    simp [hd', intertwineDeriv]
  have hBs : star (B a x) = -B a x := by
    ext <;> simp [(hB a).2 x]
  have hAs : star (A a x) = -A a x := by
    ext <;> simp [(hA a).2 x]
  rw [hdg, star_sub, star_sub, star_mul, star_mul, hBs, hAs]
  simp only [mul_sub, sub_mul, add_mul, mul_neg, neg_mul, smul_mul_assoc, mul_assoc]
  abel

/-- The coderivative commutes with conjugation on quaternion valued forms. -/
theorem covAdjoint_star (hB : IsConnection B) {T : Form M}
    (hT : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T a)) (x : M) :
    covAdjoint e B (fun a y => star (T a y)) x = star (covAdjoint e B T x) := by
  simp only [covAdjoint, Ring.lie_def, star_neg, star_sum, star_add, star_sub, star_mul,
    Quaternion.star_smul]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  have hBs : star (B a x) = -B a x := by
    ext <;> simp [(hB a).2 x]
  rw [e.deriv_star a ((hT a).mdifferentiableAt (by simp)), hBs]
  simp only [mul_neg, neg_mul]
  abel

/-- **The gauge transformation of an eigenfunction.** -/
theorem exists_gauge_of_intertwine (hB : IsConnection B) (hA : IsConnection A)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hne : ∀ x, g x ≠ 0) {l : ℝ}
    (heq : ∀ x, intertwineCoderiv e B A (intertwineDeriv e B A g) x = l • g x) :
    ∃ h ∈ gaugeGroup M,
      covAdjoint e B (fun a x => ‖g x‖ ^ 2 • (gaugeTransform e h A a x - B a x)) = 0 ∧
      ∀ a x, ‖g x‖ * ‖gaugeTransform e h A a x - B a x‖ ≤ ‖intertwineDeriv e B A g a x‖ := by
  set r : M → ℝ := fun x => ‖g x‖⁻¹
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r := fun x =>
    (((contDiffAt_norm ℝ (hne x)).contMDiffAt.comp x (hg x))).inv₀ (norm_ne_zero_iff.2 (hne x))
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => star (g y) := by
    simp only [← hL]
    exact L.contMDiff.comp hg
  set h : M → ℍ[ℝ] := fun y => r y • star (g y)
  have hh : h ∈ gaugeGroup M := ⟨hr.smul hgs, fun x => by
    simp [h, r, norm_smul, norm_ne_zero_iff.2 (hne x)]⟩
  have hC := isConnection_gaugeTransform e hh hA
  set C := gaugeTransform e h A with hCdef
  set D := intertwineDeriv e B A g with hDdef
  have key : ∀ a x, (2 : ℝ) • (‖g x‖ ^ 2 • (C a x - B a x)) =
      g x * star (D a x) - D a x * star (g x) := fun a x => by
    have hρ : ‖g x‖ ^ 2 * (r x * r x) = 1 := by
      simp only [r]
      field_simp [norm_ne_zero_iff.2 (hne x)]
    have hgg : g x * star (g x) = ((‖g x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
    have hd : e.deriv a h x = Manifold.frameDeriv e.toFun a r x • star (g x) +
        r x • star (e.deriv a g x) := by
      rw [← e.deriv_star a (hg.mdifferentiableAt (by simp))]
      exact (Manifold.frameDeriv_fun_smul e.toFun a (hr.mdifferentiableAt (by simp))
        (hgs.mdifferentiableAt (by simp))).trans (add_comm _ _)
    have hCx : C a x = (r x * r x) • (g x * A a x * star (g x) + g x * star (e.deriv a g x)) +
        (r x * Manifold.frameDeriv e.toFun a r x * ‖g x‖ ^ 2) • (1 : ℍ[ℝ]) := by
      have hs : star (h x) = r x • g x := by simp [h]
      rw [hCdef, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hh, hs, hd]
      simp only [h, smul_mul_assoc, mul_smul_comm, mul_add, smul_add, smul_smul, hgg,
        Quaternion.smul_coe, Algebra.smul_def (R := ℝ) _ (1 : ℍ[ℝ])]
      simp only [Quaternion.algebraMap_def, mul_one]
      rw [show Manifold.frameDeriv e.toFun a r x * (r x * ‖g x‖ ^ 2) =
        r x * Manifold.frameDeriv e.toFun a r x * ‖g x‖ ^ 2 by ring]
      abel
    have hCi : star (C a x) = -C a x := by
      ext <;> simp [(hC a).2 x]
    have hBs : star (B a x) = -B a x := by
      ext <;> simp [(hB a).2 x]
    have hAs : star (A a x) = -A a x := by
      ext <;> simp [(hA a).2 x]
    have h2 : (2 : ℝ) • C a x = (r x * r x) • ((2 : ℝ) • (g x * A a x * star (g x)) +
        (g x * star (e.deriv a g x) - e.deriv a g x * star (g x))) := by
      rw [two_smul, show C a x + C a x = C a x - star (C a x) by rw [hCi, sub_neg_eq_add], hCx]
      simp only [star_add, Quaternion.star_smul, star_mul, star_star, star_one, hAs, mul_assoc,
        mul_neg, neg_mul, smul_neg, smul_sub, smul_add, two_smul]
      abel
    rw [smul_sub, smul_sub, smul_comm (2 : ℝ), h2, smul_smul, hρ, one_smul]
    have hdg : e.deriv a g x = D a x - (B a x * g x - g x * A a x) := by
      simp [hDdef, intertwineDeriv]
    have hB2 : ‖g x‖ ^ 2 • B a x = B a x * (g x * star (g x)) := by
      rw [hgg, Quaternion.mul_coe_eq_smul]
    have hB3 : ‖g x‖ ^ 2 • B a x = g x * star (g x) * B a x := by
      rw [hgg, Quaternion.coe_mul_eq_smul]
    rw [two_smul, two_smul, hB2]
    nth_rw 2 [show B a x * (g x * star (g x)) = g x * star (g x) * B a x from hB2.symm.trans hB3]
    rw [hdg, star_sub, star_sub, star_mul, star_mul, hBs, hAs]
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
    abel
  refine ⟨h, hh, funext fun x => ?_, fun a x => ?_⟩
  · have hT : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => D a y * star (g y) := fun a =>
      Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (contMDiff_intertwineDeriv hB hA hg a) hgs
    have hTs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => g y * star (D a y) := fun a => by
      have h' := L.contMDiff.comp (hT a)
      simp only [Function.comp_def, hL, star_mul, star_star] at h'
      exact h'
    have hv : (fun a y => ‖g y‖ ^ 2 • (C a y - B a y)) =
        fun a y => (2 : ℝ)⁻¹ • (g y * star (D a y) - D a y * star (g y)) :=
      funext fun a => funext fun y => by rw [← key, smul_smul]; norm_num
    have hreal : ∃ c : ℝ, covAdjoint e B (fun a y => D a y * star (g y)) x = (c : ℍ[ℝ]) := by
      refine ⟨l * ‖g x‖ ^ 2 - ∑ a, ‖D a x‖ ^ 2, ?_⟩
      rw [covAdjoint_mul_star hB hA hg hDdef, heq, smul_mul_assoc, Quaternion.self_mul_star,
        Quaternion.smul_coe, Quaternion.normSq_eq_norm_mul_self]
      simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq,
        ← Quaternion.algebraMap_def, map_mul, map_sum]
    have hst : covAdjoint e B (fun a y => g y * star (D a y)) x =
        covAdjoint e B (fun a y => D a y * star (g y)) x := by
      have h1 := covAdjoint_star (e := e) hB hT x
      simp only [star_mul, star_star] at h1
      obtain ⟨c, hc⟩ := hreal
      rw [h1, hc, Quaternion.star_coe]
    rw [hv]
    simp only [covAdjoint] at hst ⊢
    have hd : ∀ a, e.deriv a (fun y => (2 : ℝ)⁻¹ • (g y * star (D a y) - D a y * star (g y))) x =
        (2 : ℝ)⁻¹ • (e.deriv a (fun y => g y * star (D a y)) x -
          e.deriv a (fun y => D a y * star (g y)) x) := fun a => by
      have hsub := (hTs a).sub (hT a)
      have h1 := e.deriv_fun_add a (x := x) (hsub.mdifferentiableAt (by simp))
        ((hT a).mdifferentiableAt (by simp))
      simp only [sub_add_cancel] at h1
      exact (e.deriv_const_smul a _ (hsub.mdifferentiableAt (by simp))).trans
        (congrArg ((2 : ℝ)⁻¹ • ·) (eq_sub_of_add_eq h1.symm))
    rw [Pi.zero_apply]
    simp only [hd, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_comm _ ((2 : ℝ)⁻¹),
      ← smul_sub, ← smul_add, ← Finset.smul_sum, ← smul_neg]
    refine smul_eq_zero_of_right _ ?_
    rw [neg_eq_zero]
    rw [neg_inj] at hst
    rw [← sub_eq_zero] at hst
    rw [← Finset.sum_sub_distrib] at hst
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hst
    simp only [Ring.lie_def, smul_sub, mul_sub, sub_mul]
    abel
  · have hg0 : 0 < ‖g x‖ := norm_pos_iff.2 (hne x)
    have hk := congrArg norm (key a x)
    rw [norm_smul, norm_smul, norm_pow, norm_norm, Real.norm_two] at hk
    refine le_of_mul_le_mul_left (a := 2 * ‖g x‖) ?_ (by positivity)
    calc 2 * ‖g x‖ * (‖g x‖ * ‖C a x - B a x‖) = 2 * (‖g x‖ ^ 2 * ‖C a x - B a x‖) := by ring
      _ = ‖g x * star (D a x) - D a x * star (g x)‖ := hk
      _ ≤ 2 * ‖g x‖ * ‖D a x‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_star, norm_star]
        ring

end FarTopology.InstantonClosed

end
