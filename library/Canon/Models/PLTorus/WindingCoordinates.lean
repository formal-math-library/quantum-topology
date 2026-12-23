import Canon.Models.PLTorus.Header

open CategoryTheory FirstHomology FirstHomology.Transport LagrangianTorusModel

noncomputable section

namespace PLTorusModel

section Pairing

variable {X : Type} [TopologicalSpace X]

/-- The holonomy of a cocycle on the singular chain of a concrete chain is the weighted sum of
its values on the paths. -/
theorem phi_c1 (ρ : Coc ℝ X) (z : Pth X →₀ ℝ) :
    (Pairing.Phi ℝ X ρ).hom (Singular.c1 ℝ X z) = z.sum fun γ r => r * ev ρ γ.2.2 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.sum_zero_index]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  | single p r =>
    obtain ⟨x, y, γ⟩ := p
    rw [Singular.c1, Finsupp.linearCombination_single, map_smul, Pairing.Phi_gen,
      Finsupp.sum_single_index (zero_mul _), smul_eq_mul]
    exact congrArg (r * ·) (Pairing.ev_sim1 ρ γ)

/-- The pairing of a cocycle with the class of a concrete cycle is the weighted sum of its
values on the paths of the cycle. -/
theorem pair_kap (ρ : Coc ℝ X) (z : Zc ℝ X) :
    pair ℝ ρ (Singular.kap ℝ X z) = z.1.sum fun γ r => r * ev ρ γ.2.2 := by
  rw [FirstHomology.pair_kap, phi_c1]

/-- The pairing is natural: `⟨ρ, f_* a⟩ = ⟨f^* ρ, a⟩`. -/
theorem pair_H1map {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (ρ : Coc ℝ Y) (a : H1 ℝ X) :
    pair ℝ ρ (H1map ℝ f a) = pair ℝ (pull f ρ) a := by
  have h := H1_ext ℝ (f := pair ℝ ρ ∘ₗ H1map ℝ f) (g := pair ℝ (pull f ρ)) fun x γ => by
    rw [LinearMap.comp_apply, H1map_cls, pair_cls, pair_cls, ev_pull]
  exact LinearMap.congr_fun h a

/-- On a cycle, the weighted differences of a function at the two ends of the paths add up to
zero. -/
theorem sum_bd_eq_zero (z : Pth X →₀ ℝ) (hz : z ∈ Zc ℝ X) (g : X → ℝ) :
    (z.sum fun γ r => r * (g γ.2.1 - g γ.1)) = 0 := by
  have e : (Finsupp.linearCombination ℝ g) ∘ₗ bd ℝ X =
      Finsupp.linearCombination ℝ fun γ : Pth X => g γ.2.1 - g γ.1 := by
    refine Finsupp.lhom_ext fun γ r => ?_
    rw [LinearMap.comp_apply, bd, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul]
  have h := LinearMap.congr_fun e z
  rw [LinearMap.comp_apply, (LinearMap.mem_ker).1 hz, map_zero,
    Finsupp.linearCombination_apply] at h
  exact h.symm

end Pairing

section Circle

open Real

/-- The displacement of any lift `ℓ` of a path of the circle through `Circle.exp` is `2π` times
its winding number plus the difference of the chosen angles at its ends. -/
theorem sub_eq_wn {x y : Circle} (δ : Path x y) (ℓ : unitInterval → ℝ) (hc : Continuous ℓ)
    (hℓ : ∀ t, Circle.exp (ℓ t) = δ t) :
    ℓ 1 - ℓ 0 = Winding.wn δ * (2 * π) + (Winding.ang y - Winding.ang x) :=
  Winding.sub_eq_wn δ hc hℓ

/-- The pairing of the pulled-back winding cocycle with the class of a cycle is the weighted sum
of the displacements of lifts `ℓ` of its paths through `t ↦ Circle.exp (2π t)`. -/
theorem pair_windR_kap {X : Type} [TopologicalSpace X] (p : C(X, Circle)) (z : Pth X →₀ ℝ)
    (hz : z ∈ Zc ℝ X) (ℓ : Pth X → unitInterval → ℝ) (hc : ∀ γ, Continuous (ℓ γ))
    (hℓ : ∀ γ t, Circle.exp (2 * π * ℓ γ t) = p (γ.2.2 t)) :
    pair ℝ (pull p (windR ℝ)) (Singular.kap ℝ X ⟨z, hz⟩) =
      z.sum fun γ r => r * (ℓ γ 1 - ℓ γ 0) := by
  rw [pair_kap]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hb := sum_bd_eq_zero z hz fun x => Winding.ang (p x)
  refine mul_right_cancel₀ hπ ?_
  have e : (z.sum fun γ r => r * (ℓ γ 1 - ℓ γ 0)) * (2 * π) =
      (z.sum fun γ r => r * ev (pull p (windR ℝ)) γ.2.2) * (2 * π) +
        z.sum fun γ r => r * (Winding.ang (p γ.2.1) - Winding.ang (p γ.1)) := by
    simp only [Finsupp.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hd := sub_eq_wn (γ.2.2.map p.continuous) (fun t => 2 * π * ℓ γ t)
      (continuous_const.mul (hc γ)) (hℓ γ)
    rw [ev_pull, ev_windR]
    linear_combination (z γ) * hd
  rw [e, hb, add_zero]

end Circle

section Torus

open Real

/-- The map `T² → S¹ × S¹`, `(s₁, s₂) ↦ (e^{2πis₁}, e^{2πis₂})`, inverse of `torusHomeo`. -/
def torusToCircles : C(torus2, Torus) := ⟨torusHomeo.symm, torusHomeo.symm.continuous⟩

/-- The first coordinate of a class of `T²` is the pairing with the winding cocycle of the first
angle. -/
theorem deg1_symm (h : realH1 torus2) :
    deg1 ℝ ((realH1Equiv torusHomeo).symm h) =
      pair ℝ (pull (pr1.comp torusToCircles) (windR ℝ)) h := by
  rw [deg1_apply, circleEquiv_apply, circleDeg, realH1Equiv_symm, realH1Equiv_apply',
    pair_H1map, pair_H1map]
  rfl

/-- The second coordinate of a class of `T²` is the pairing with the winding cocycle of the
second angle. -/
theorem deg2_symm (h : realH1 torus2) :
    deg2 ℝ ((realH1Equiv torusHomeo).symm h) =
      pair ℝ (pull (pr2.comp torusToCircles) (windR ℝ)) h := by
  rw [deg2_apply, circleEquiv_apply, circleDeg, realH1Equiv_symm, realH1Equiv_apply',
    pair_H1map, pair_H1map]
  rfl

/-- Every class of `T²` is `a μ + b λ`, with `a`, `b` the pairings with the winding cocycles of
the two angles. -/
theorem eq_pair_smul_add (h : realH1 torus2) :
    h = pair ℝ (pull (pr1.comp torusToCircles) (windR ℝ)) h • meridian +
      pair ℝ (pull (pr2.comp torusToCircles) (windR ℝ)) h • longitude := by
  have hdec := congrArg (realH1Equiv torusHomeo)
    (deg_decomp ℝ ((realH1Equiv torusHomeo).symm h))
  rw [map_add, map_smul, map_smul, realH1Equiv_cls, realH1Equiv_cls,
    LinearEquiv.apply_symm_apply, ← meridian_eq, ← longitude_eq, deg1_symm, deg2_symm] at hdec
  exact hdec.symm

/-- The first angle of `T²` lifts through `t ↦ e^{2πit}` along the first coordinate of a lift
to `ℝ²`. -/
theorem exp_fst {s : ℝ × ℝ} {q : torus2} (hq : (((s.1 : ℝ) : T), ((s.2 : ℝ) : T)) = (q : T × T)) :
    Circle.exp (2 * π * s.1) = (pr1.comp torusToCircles) q := by
  have h1 : ((s.1 : ℝ) : T) = (q : T × T).1 := congrArg Prod.fst hq
  change _ = AddCircle.homeomorphCircle one_ne_zero (q : T × T).1
  rw [← h1, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The second angle of `T²` lifts through `t ↦ e^{2πit}` along the second coordinate of a lift
to `ℝ²`. -/
theorem exp_snd {s : ℝ × ℝ} {q : torus2} (hq : (((s.1 : ℝ) : T), ((s.2 : ℝ) : T)) = (q : T × T)) :
    Circle.exp (2 * π * s.2) = (pr2.comp torusToCircles) q := by
  have h2 : ((s.2 : ℝ) : T) = (q : T × T).2 := congrArg Prod.snd hq
  change _ = AddCircle.homeomorphCircle one_ne_zero (q : T × T).2
  rw [← h2, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The class of a real cycle of `T²` in the basis `μ, λ`: the weighted sums of the
displacements of lifts to `ℝ²`. -/
theorem windingGoal : WindingGoal := by
  intro z hz lift hlift
  rw [eq_pair_smul_add (Singular.kap ℝ torus2 ⟨z, hz⟩),
    pair_windR_kap _ z hz (fun γ t => (lift γ t).1)
      (fun γ => continuous_fst.comp (lift γ).continuous) (fun γ t => exp_fst (hlift γ t)),
    pair_windR_kap _ z hz (fun γ t => (lift γ t).2)
      (fun γ => continuous_snd.comp (lift γ).continuous) (fun γ t => exp_snd (hlift γ t))]

end Torus

end PLTorusModel
