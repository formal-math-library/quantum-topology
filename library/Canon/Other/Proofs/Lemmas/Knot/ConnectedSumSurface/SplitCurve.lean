import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# A curve split into two null-homologous curves

Two null-homologous curves that run in opposite directions along a common arc are joined, leaving
out that arc, to a null-homologous curve.

## Main results

* `Canon.isNullHomologousCurve_of_split`
* `Canon.IsTube.isNullHomologousCurve_exterior`
-/

noncomputable section

open Topology Real
open scoped unitInterval

namespace Canon

/-- A null-homologous curve through `p` at the parameter `1` gives a trivial abelianised class. -/
lemma IsNullHomologousCurve.abelianization_mapOfEq {X : Type*} [TopologicalSpace X]
    {k : C(Circle, X)} (h : IsNullHomologousCurve k) {p : X} (hk : k 1 = p) :
    Abelianization.of (FundamentalGroup.mapOfEq k hk (FundamentalGroup.fromPath ⟦circlePath⟧)) =
      1 := by
  subst hk
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact h

/-- The loop of the curve `k` rotated by a quarter turn, through two half circles. -/
lemma mapOfEq_circlePath_eq {X : Type*} [TopologicalSpace X] {k : C(Circle, X)} {p q : X}
    (hk : k 1 = p) (P : Path p q) (Q : Path q p) (hP : ∀ t : I, P t = k (Circle.exp (π * t)))
    (hQ : ∀ t : I, Q t = k (Circle.exp (π + π * t))) :
    FundamentalGroup.mapOfEq k hk (FundamentalGroup.fromPath ⟦circlePath⟧) =
      FundamentalGroup.fromPath ⟦P.trans Q⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show k (Circle.exp (2 * π * t)) = _
  rw [Path.trans_apply]
  split_ifs with h
  · rw [hP]
    exact congrArg k (congrArg Circle.exp (by push_cast; ring))
  · rw [hQ]
    exact congrArg k (congrArg Circle.exp (by push_cast; ring))

/-- A curve that follows one null-homologous curve on `Re z ≤ 0` and another on `Re z ≥ 0`, where
the rest of the two curves is one arc in opposite directions, is null-homologous. -/
theorem isNullHomologousCurve_of_split {X : Type} [TopologicalSpace X] {γ γ₁ γ₂ : C(Circle, X)}
    (h₁ : IsNullHomologousCurve γ₁) (h₂ : IsNullHomologousCurve γ₂)
    (hl : ∀ z : Circle, (z : ℂ).re ≤ 0 → γ₁ z = γ z)
    (hr : ∀ z : Circle, 0 ≤ (z : ℂ).re → γ₂ z = γ z)
    (hm : ∀ z : Circle, 0 ≤ (z : ℂ).re → γ₁ z = γ₂ (Circle.exp π * z⁻¹)) :
    IsNullHomologousCurve γ := by
  -- the quarter turn
  let g : C(Circle, Circle) := ⟨fun z => Circle.exp (π / 2) * z, by fun_prop⟩
  let g' : C(Circle, Circle) := ⟨fun z => Circle.exp (-(π / 2)) * z, by fun_prop⟩
  have hg : (ContinuousMap.id Circle).Homotopic g :=
    ⟨⟨⟨fun x => Circle.exp ((x.1 : ℝ) * (π / 2)) * x.2, by fun_prop⟩, fun z => by simp,
      fun z => by simp [g]⟩⟩
  have hgg : g.comp g' = ContinuousMap.id Circle := by
    ext z : 1
    show Circle.exp (π / 2) * (Circle.exp (-(π / 2)) * z) = z
    rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]
  have turn : ∀ k : C(Circle, X), k.Homotopic (k.comp g) := fun k =>
    (ContinuousMap.Homotopic.refl k).comp hg
  have hre : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).re = cos θ := fun θ => by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hP : ∀ t : I, cos (π / 2 + π * t) ≤ 0 := fun t =>
    cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [t.2.1, pi_pos]) (by nlinarith [t.2.2, pi_pos])
  have hQ : ∀ t : I, 0 ≤ cos (π / 2 + (π + π * t)) := fun t => by
    rw [show π / 2 + (π + π * (t : ℝ)) = (π * t - π / 2) + 2 * π by ring, cos_add_two_pi]
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [t.2.1, pi_pos], by nlinarith [t.2.2, pi_pos]⟩
  set a : X := γ (g 1)
  set b : X := γ (g (Circle.exp π))
  have hexp : ∀ x : ℝ, g (Circle.exp x) = Circle.exp (π / 2 + x) := fun x =>
    (Circle.exp_add _ _).symm
  have hg1 : g 1 = Circle.exp (π / 2) := mul_one _
  have h1a : γ₁ (g 1) = a := hl _ (by rw [hg1, hre, cos_pi_div_two])
  have h2a : γ₂ (g 1) = a := hr _ (by rw [hg1, hre, cos_pi_div_two])
  have h1b : γ₁ (g (Circle.exp π)) = b := hl _ (by rw [hexp, hre, cos_add_pi, cos_pi_div_two]; simp)
  let P : Path a b :=
    { toFun := fun t => γ (g (Circle.exp (π * t)))
      source' := by simp [a]
      target' := by simp [b] }
  let Q : Path b a :=
    { toFun := fun t => γ (g (Circle.exp (π + π * t)))
      source' := by simp [b]
      target' := by simp [a, ← two_mul] }
  let G : Path b a :=
    { toFun := fun t => γ₁ (g (Circle.exp (π + π * t)))
      source' := by simp [h1b]
      target' := by simp [← two_mul, h1a] }
  have e0 := mapOfEq_circlePath_eq (k := γ.comp g) (show (γ.comp g) 1 = a from rfl) P Q
    (fun t => rfl) fun t => rfl
  have e1 := mapOfEq_circlePath_eq (k := γ₁.comp g) (show (γ₁.comp g) 1 = a from h1a) P G
    (fun t => (hl _ (by rw [hexp, hre]; exact hP t)).symm) fun t => rfl
  have e2 := mapOfEq_circlePath_eq (k := γ₂.comp g) (show (γ₂.comp g) 1 = a from h2a) G.symm Q
    (fun t => by
      show γ₁ (g (Circle.exp (π + π * ((σ t : I) : ℝ)))) = _
      rw [hm _ (by rw [hexp, hre]; exact hQ (σ t))]
      refine congrArg γ₂ ?_
      rw [hexp, ← Circle.exp_neg, ← Circle.exp_add]
      show Circle.exp _ = Circle.exp (π / 2) * Circle.exp (π * (t : ℝ))
      rw [← Circle.exp_add, Circle.exp_eq_exp]
      exact ⟨-1, by simp [unitInterval.coe_symm_eq]; ring⟩)
    (fun t => (hr _ (by rw [hexp, hre]; exact hQ t)).symm)
  have n1 := (h₁.of_homotopic (turn γ₁)).abelianization_mapOfEq (show (γ₁.comp g) 1 = a from h1a)
  have n2 := (h₂.of_homotopic (turn γ₂)).abelianization_mapOfEq (show (γ₂.comp g) 1 = a from h2a)
  rw [e1] at n1
  rw [e2] at n2
  have hprod : FundamentalGroup.fromPath ⟦G.symm.trans Q⟧ * FundamentalGroup.fromPath ⟦P.trans G⟧ =
      FundamentalGroup.fromPath ⟦P.trans Q⟧ := by
    rw [FundamentalGroup.mul_def]
    show (Path.Homotopic.Quotient.mk (P.trans G)).trans
        (Path.Homotopic.Quotient.mk (G.symm.trans Q))
      = Path.Homotopic.Quotient.mk (P.trans Q)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk G),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hn : IsNullHomologousCurve (γ.comp g) := by
    have hcl : curveClass (γ.comp g) =
        FundamentalGroup.mapOfEq (γ.comp g) rfl (FundamentalGroup.fromPath ⟦circlePath⟧) := by
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    show Additive.ofMul (Abelianization.of (curveClass (γ.comp g))) = 0
    rw [hcl, e0, ← hprod]
    refine ofMul_eq_zero.2 ?_
    rw [map_mul, n2, n1, one_mul]
  exact hn.of_homotopic (turn γ).symm

/-- A curve in the exterior that is null-homologous in the complement of the core is so in the
exterior. -/
theorem IsTube.isNullHomologousCurve_exterior {X : Type} [TopologicalSpace X] [T2Space X]
    {τ : SolidTorus → X} (hτ : IsTube τ) {γ : C(Circle, knotExterior τ)}
    (h : IsNullHomologousCurve ((knotExteriorToCompl τ).comp γ)) : IsNullHomologousCurve γ := by
  let e := MulEquiv.ofBijective _ (hτ.bijective_map_knotExteriorToCompl (γ 1))
  have he : e.abelianizationCongr (Abelianization.of (curveClass γ)) = 1 := by
    show Abelianization.of (e (curveClass γ)) = 1
    exact h
  exact congrArg Additive.ofMul (e.abelianizationCongr.injective (he.trans (map_one _).symm))

end Canon
