import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.FrameParity
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# The parity of a closed curve of triples in the quaternions

A closed curve of triples of independent vectors of `ℍ` gives a closed curve of orthonormal pairs.
Whether the curve is odd, that is whether the double cover of the pairs turns once along it, does
not change under deformations, a constant curve is not odd, and a curve whose first pair member
stands still while the second makes a full turn is odd.

## Main results

* `Canon.SpinBall.HasOddTurn.of_homotopy`
* `Canon.SpinBall.not_hasOddTurn_const`
* `Canon.SpinBall.hasOddTurn_of_turn`
-/

noncomputable section

open Set Function Topology Quaternion
open scoped Quaternion Real

namespace Canon.SpinBall

/-- A closed curve of period one of triples, whose pairs turn an odd number of times. -/
def HasOddTurn (f : ℝ → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) : Prop :=
  ∃ δ : C(Circle, Pair),
    (∀ t, (δ (Circle.exp (2 * π * t))).1 = framePair (f t).1 (f t).2.1 (f t).2.2) ∧
      parity (closedCurveClass δ) = 1

/-- The pairs of a continuous family of independent triples vary continuously. -/
theorem continuous_framePair_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (hf : Continuous f)
    (h : ∀ x, LinearIndependent ℝ ![(f x).1, (f x).2.1, (f x).2.2]) :
    Continuous fun x => framePair (f x).1 (f x).2.1 (f x).2.2 := by
  have h₀ := hf.fst
  have h₁ := hf.snd.fst
  have h₂ := hf.snd.snd
  have hp : ∀ g : X → ℍ[ℝ], Continuous g → Continuous fun x => conjProd (f x).1 (g x) :=
    fun g hg => Quaternion.continuous_im.comp (h₀.star.mul hg)
  have ha : Continuous fun x => unit (conjProd (f x).1 (f x).2.1) :=
    ((hp _ h₁).norm.inv₀ fun x => norm_ne_zero_iff.2 (conjProd_ne_zero (h x))).smul (hp _ h₁)
  have hw : Continuous fun x =>
      orthPart (unit (conjProd (f x).1 (f x).2.1)) (conjProd (f x).1 (f x).2.2) :=
    (hp _ h₂).sub ((Quaternion.continuous_re.comp ((hp _ h₂).mul ha.star)).smul ha)
  exact ha.prodMk
    ((hw.norm.inv₀ fun x => norm_ne_zero_iff.2 (orthPart_ne_zero (h x))).smul hw)

/-- The pairs of a continuous family of independent triples, as a continuous map. -/
def pairFamily {X : Type*} [TopologicalSpace X] (f : X → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) (hf : Continuous f)
    (h : ∀ x, LinearIndependent ℝ ![(f x).1, (f x).2.1, (f x).2.2]) : C(X, Pair) :=
  ⟨fun x => ⟨framePair (f x).1 (f x).2.1 (f x).2.2, isPair_framePair (h x)⟩,
    (continuous_framePair_comp hf h).subtype_mk _⟩

theorem coe_pairFamily {X : Type*} [TopologicalSpace X] (f : X → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ])
    (hf : Continuous f) (h : ∀ x, LinearIndependent ℝ ![(f x).1, (f x).2.1, (f x).2.2]) (x : X) :
    (pairFamily f hf h x).1 = framePair (f x).1 (f x).2.1 (f x).2.2 := rfl

/-- A continuous function of the angle with period one descends to the circle, with parameters. -/
theorem exists_continuousMap_circle {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    (f : C(S × ℝ, Y)) (hper : ∀ s, Periodic (fun t => f (s, t)) 1) :
    ∃ g : C(S × Circle, Y), ∀ s t, g (s, Circle.exp (2 * π * t)) = f (s, t) := by
  have hq : IsOpenQuotientMap (Prod.map (id : S → S) Circle.exp) := IsOpenQuotientMap.id.prodMap
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  let F : C(S × ℝ, Y) := f.comp ⟨fun p => (p.1, p.2 / (2 * π)), by fun_prop⟩
  have hF : FactorsThrough F (Prod.map (id : S → S) Circle.exp) := by
    rintro ⟨s, a⟩ ⟨s', b⟩ h
    obtain ⟨rfl, hab⟩ : s = s' ∧ Circle.exp a = Circle.exp b := Prod.ext_iff.1 h
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hab
    show f (s, (b + n * (2 * π)) / (2 * π)) = f (s, b / (2 * π))
    rw [add_div, mul_div_assoc, div_self Real.two_pi_pos.ne']
    simpa using (hper s).int_mul n (b / (2 * π))
  let q : C(S × ℝ, S × Circle) := ⟨Prod.map id Circle.exp, hq.continuous⟩
  have hq' : IsQuotientMap q := hq.isQuotientMap
  refine ⟨hq'.lift F hF, fun s t => ?_⟩
  refine (DFunLike.congr_fun (hq'.lift_comp F hF) (s, 2 * π * t)).trans ?_
  show f (s, 2 * π * t / (2 * π)) = f (s, t)
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ Real.two_pi_pos.ne']

/-- A deformation through closed curves of independent triples keeps oddness. -/
theorem HasOddTurn.of_homotopy {F : ℝ × ℝ → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (hc : Continuous F)
    (hi : ∀ p, LinearIndependent ℝ ![(F p).1, (F p).2.1, (F p).2.2])
    (hper : ∀ s, Periodic (fun t => F (s, t)) 1) (h : HasOddTurn fun t => F (0, t)) :
    HasOddTurn fun t => F (1, t) := by
  obtain ⟨δ, hδ, hp⟩ := h
  obtain ⟨g, hg⟩ := exists_continuousMap_circle (pairFamily F hc hi) fun s t => Subtype.ext (by
    have e : F (s, t + 1) = F (s, t) := hper s t
    rw [coe_pairFamily, coe_pairFamily, e])
  let δ₁ : C(Circle, Pair) := g.comp ⟨fun z => (1, z), by fun_prop⟩
  have h0 : ∀ z, g (0, z) = δ z := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine Subtype.ext ?_
    rw [show a = 2 * π * (a / (2 * π)) by field_simp, hg, hδ, coe_pairFamily]
  let H : δ.Homotopy δ₁ :=
    { toFun := fun p => g ((p.1 : ℝ), p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simpa using h0 z
      map_one_left := fun z => by simp [δ₁] }
  refine ⟨δ₁, fun t => (congrArg Subtype.val (hg 1 t)).trans (coe_pairFamily ..), ?_⟩
  rw [← hp]
  refine congrArg parity ?_
  have e : ∀ γ : C(Circle, Pair), closedCurveClass γ =
      singularHomologyMap 1 γ (closedCurveClass (ContinuousMap.id Circle)) := fun γ => by
    rw [singularHomologyMap_closedCurveClass, ContinuousMap.comp_id]
  rw [e δ, e δ₁, Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ⟨H⟩]

/-- A constant curve is not odd. -/
theorem not_hasOddTurn_const (q : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) : ¬ HasOddTurn fun _ => q := by
  rintro ⟨δ, hδ, hp⟩
  have hc : δ = ContinuousMap.const Circle (δ 1) := ContinuousMap.ext fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine Subtype.ext ?_
    have h₁ := hδ (a / (2 * π))
    have h₀ := hδ 0
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h₁
    rw [mul_zero, Circle.exp_zero] at h₀
    exact h₁.trans h₀.symm
  rw [hc, closedCurveClass_const, map_zero] at hp
  exact zero_ne_one hp

/-- A curve whose pairs keep the first member and turn the second once around it is odd. -/
theorem hasOddTurn_of_turn {f : ℝ → ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]} (hc : Continuous f)
    (hi : ∀ t, LinearIndependent ℝ ![(f t).1, (f t).2.1, (f t).2.2]) (hper : Periodic f 1)
    {a A B : ℍ[ℝ]} (hne : ∀ t : ℝ, Real.cos t • A + Real.sin t • B ≠ 0)
    (hA : (a * star A).re = 0) (hB : (a * star B).re = 0) (hA0 : A.re = 0) (hB0 : B.re = 0)
    (h : ∀ t, framePair (f t).1 (f t).2.1 (f t).2.2 =
      (a, unit (Real.cos (2 * π * t) • A + Real.sin (2 * π * t) • B))) : HasOddTurn f := by
  obtain ⟨g, hg⟩ := exists_continuousMap_circle
    (pairFamily (fun p : Unit × ℝ => f p.2) (hc.comp continuous_snd) fun p => hi p.2)
    fun _ t => Subtype.ext (by rw [coe_pairFamily, coe_pairFamily]; simp only [hper t])
  let δ : C(Circle, Pair) := g.comp ⟨fun z => ((), z), by fun_prop⟩
  have hδ : ∀ t, (δ (Circle.exp (2 * π * t))).1 = framePair (f t).1 (f t).2.1 (f t).2.2 :=
    fun t => (congrArg Subtype.val (hg () t)).trans (coe_pairFamily ..)
  have hθ : ∀ θ : ℝ, (δ (Circle.exp θ)).1 = (a, unit (Real.cos θ • A + Real.sin θ • B)) :=
    fun θ => by
      have e := (hδ (θ / (2 * π))).trans (h _)
      rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at e
  exact ⟨δ, hδ,
    parity_eq_one_of_turn δ (a := a) (fun θ => congrArg Prod.fst (hθ θ)) hne hA hB hA0 hB0
    fun θ => congrArg Prod.snd (hθ θ)⟩

end Canon.SpinBall

end
