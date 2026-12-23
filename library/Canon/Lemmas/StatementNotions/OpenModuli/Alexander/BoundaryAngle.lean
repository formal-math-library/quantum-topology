/-
A diffeomorphism of a surface that keeps a boundary circle, in the angle of the circle.
-/
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.StatementNotions.OpenModuli.CollarReading

/-!
# Diffeomorphisms on a boundary circle

An orientation-preserving diffeomorphism of a surface which carries a point of a boundary circle
into the circle acts on the angle of the circle by an increasing map.

## Main results

* `StatementNotions.OpenModuli.exists_strictMono_angle`.
* `StatementNotions.OpenModuli.exists_boundary_turn`: the angle by which it turns the points.
-/

open Set Filter Topology Function Manifold Real
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : EuclideanHalfSpace 1 × Circle → S}

/-- A diffeomorphism which carries one point of a boundary circle into the circle restricts to a
smooth self-map of the circle. -/
theorem exists_contMDiff_end [T2Space S]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {y₀ y₁ : Circle}
    (h : φ (c (halfLineMk 0, y₀)) = c (halfLineMk 0, y₁)) :
    ∃ f : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ f ∧
      ∀ y, φ (c (halfLineMk 0, y)) = c (halfLineMk 0, f y) := by
  have hend : ∀ y, ∃ y', φ (c (halfLineMk 0, y)) = c (halfLineMk 0, y') :=
    exists_eq_end hc (k := fun y => φ (c (halfLineMk 0, y)))
      (φ.continuous.comp (hc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)))
      (fun y => ((φ.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1
        (isBoundaryPoint_end hc y)) h
  choose f hf using hend
  refine ⟨f, fun y => ?_, hf⟩
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (reading c fun w : ℝ × S => φ w.2) (0, (halfLineMk 0, y)) :=
    contMDiffAt_reading hc hinj (φ.contMDiff.comp contMDiff_snd) ⟨_, (hf y).symm⟩
  have h2 : f = fun y => (reading c (fun w : ℝ × S => φ w.2) (0, (halfLineMk 0, y))).2 :=
    funext fun y => congrArg Prod.snd
      (reading_eq hinj (k := fun w : ℝ × S => φ w.2) (w := (0, (halfLineMk 0, y))) (hf y)).symm
  rw [h2]
  exact contMDiffAt_snd.comp y (ContMDiffAt.comp (g := reading c fun w : ℝ × S => φ w.2) y h1
    (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffAt)

/-- **The angle of a boundary circle.** An orientation-preserving diffeomorphism which carries one
point of a boundary circle into the circle acts on its angle by an increasing map of degree one. -/
theorem exists_strictMono_angle [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : o.Preserves o φ) {y₀ y₁ : Circle}
    (h : φ (c (halfLineMk 0, y₀)) = c (halfLineMk 0, y₁)) :
    ∃ D : ℝ → ℝ, Continuous D ∧ StrictMono D ∧
      (∀ (θ : ℝ) (k : ℤ), D (θ + k * (2 * π)) = D θ + k * (2 * π)) ∧
      ∀ θ, φ (c (halfLineMk 0, Circle.exp θ)) = c (halfLineMk 0, Circle.exp (D θ)) := by
  obtain ⟨f, hfs, hf⟩ := exists_contMDiff_end hc hinj φ h
  obtain ⟨g, hgs, hg⟩ := exists_contMDiff_end hc hinj φ.symm (y₀ := y₁) (y₁ := y₀)
    (by rw [← h, φ.symm_apply_apply])
  have hend : ∀ {y y'}, c (halfLineMk 0, y) = c (halfLineMk 0, y') → y = y' := fun h =>
    congrArg Prod.snd (hinj h)
  let d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toFun := f
      invFun := g
      left_inv := fun y => hend (by rw [← hg, ← hf, φ.symm_apply_apply])
      right_inv := fun y => hend (by rw [← hf, ← hg, φ.apply_symm_apply])
      contMDiff_toFun := hfs
      contMDiff_invFun := hgs }
  have hd : Surface.circleOrientation.Preserves Surface.circleOrientation d := fun y => by
    have hdy := d.isLocalDiffeomorph y
    refine (Orientation.preservesAt_or_neg _ _
      (hdy.mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun hneg => ?_
    set oP := BordismB.halfLine.prod Surface.circleOrientation with hoP
    obtain ⟨o', hco, ho'⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 2) S,
        (∀ z, oP.PreservesAt o' c z) ∧ o'.Preserves o' φ := by
      have := preconnectedSpace_cylinder
      rcases oP.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) isPreconnected_univ
        (fun z _ => hc z) with h | h
      · exact ⟨o, fun z => h z (mem_univ _), hφ⟩
      · exact ⟨-o, fun z => h z (mem_univ _), Orientation.preserves_neg_neg_iff.2 hφ⟩
    have h1 : oP.PreservesAt o' (φ ∘ c) (halfLineMk 0, y) := (ho' _).comp (hco _)
      (φ.mdifferentiable (by simp) _) ((hc _).mdifferentiableAt (by simp))
    have h2 : oP.PreservesAt (-oP) (Prod.map id d) (halfLineMk 0, y) := by
      rw [hoP, ← Orientation.prod_neg]
      exact Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) hneg
        mdifferentiableAt_id (hdy.mdifferentiableAt (by simp))
    have h3 : oP.PreservesAt (-o') (c ∘ Prod.map id d) (halfLineMk 0, y) :=
      (hco _).neg_neg.comp h2 ((hc _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap (hdy.mdifferentiableAt (by simp)))
    exact h1.not_neg (h3.of_eventuallyEq_bottom
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (hc _) (φ.isLocalDiffeomorph _))
      (IsLocalDiffeomorphAt.comp (𝓡∂ 2) S
        (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr d).isLocalDiffeomorph _)
        (hc _)) (Eventually.of_forall hf)
      (((φ.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1 (isBoundaryPoint_end hc y)))
  obtain ⟨D, hDs, hDe, hDk, hDpos⟩ := Circle.exists_lift_of_preserves d hd
  exact ⟨D, hDs.continuous, strictMono_of_deriv_pos hDpos, hDk, fun θ => by rw [hf, hDe]; rfl⟩

/-- An increasing map of degree one moves all angles that it fixes modulo `2π` by one multiple. -/
theorem exists_eq_add_of_exp_eq {D : ℝ → ℝ} (hD : StrictMono D)
    (hk : ∀ (θ : ℝ) (k : ℤ), D (θ + k * (2 * π)) = D θ + k * (2 * π)) :
    ∃ m : ℤ, ∀ θ, Circle.exp (D θ) = Circle.exp θ → D θ = θ + m * (2 * π) := by
  by_cases h : ∃ θ, Circle.exp (D θ) = Circle.exp θ
  swap
  · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ h⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha
  refine ⟨m, fun θ hθ => ?_⟩
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 hθ
  have hpi := two_pi_pos
  -- a representative of the second angle next to the first one
  set n : ℤ := ⌊(a - θ) / (2 * π)⌋ + 1 with hn
  have h1 : a < θ + n * (2 * π) := by
    have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one ((a - θ) / (2 * π)))
    rw [hn]
    push_cast
    linarith
  have h2 : θ + n * (2 * π) ≤ a + (1 : ℤ) * (2 * π) := by
    have h3 := (le_div_iff₀ hpi).1 (Int.floor_le ((a - θ) / (2 * π)))
    rw [hn]
    push_cast
    linarith
  have h3 := hD h1
  have h4 := hD.monotone h2
  rw [hk, hl, hm] at h3
  rw [hk, hk, hl, hm] at h4
  push_cast at h2 h4
  have h5 : ((m - l : ℤ) : ℝ) < 1 := by
    push_cast
    nlinarith
  have h6 : ((l - m : ℤ) : ℝ) < 1 := by
    push_cast
    nlinarith
  have h7 : l = m := by
    have h8 : m - l < 1 := by exact_mod_cast h5
    have h9 : l - m < 1 := by exact_mod_cast h6
    omega
  rw [hl, h7]

/-- **The turn of a boundary circle.** An orientation-preserving diffeomorphism which carries one
point of a boundary circle into the circle turns its points by a continuous angle, which is zero at
all fixed points. -/
theorem exists_boundary_turn [T2Space S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : o.Preserves o φ) {y₀ y₁ : Circle}
    (h : φ (c (halfLineMk 0, y₀)) = c (halfLineMk 0, y₁)) :
    ∃ v : Circle → ℝ, Continuous v ∧
      (∀ y, φ (c (halfLineMk 0, y)) = c (halfLineMk 0, Circle.exp (v y) * y)) ∧
      ∀ y, φ (c (halfLineMk 0, y)) = c (halfLineMk 0, y) → v y = 0 := by
  obtain ⟨D, hDc, hD, hDk, hφD⟩ := exists_strictMono_angle hc hinj hφ h
  obtain ⟨m, hm⟩ := exists_eq_add_of_exp_eq hD hDk
  set v : Circle → ℝ := fun y => D (Complex.arg y) - Complex.arg y - m * (2 * π) with hv
  have hval : ∀ θ, v (Circle.exp θ) = D θ - θ - m * (2 * π) := fun θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    rw [hv]
    simp only
    rw [hk, hDk]
    ring
  have hexp : ∀ θ, Circle.exp (v (Circle.exp θ)) * Circle.exp θ = Circle.exp (D θ) := fun θ => by
    rw [hval, ← Circle.exp_add]
    exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩
  refine ⟨v, (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 ?_,
    fun y => ?_, fun y hy => ?_⟩
  · exact ((hDc.sub continuous_id).sub continuous_const).congr fun θ => (hval θ).symm
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
    rw [hφD, hexp]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
    rw [hval, hm θ (congrArg Prod.snd (hinj ((hφD θ).symm.trans hy)))]
    ring

end StatementNotions.OpenModuli
