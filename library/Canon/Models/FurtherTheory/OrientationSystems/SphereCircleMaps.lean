/-
Maps from `S² × S¹` to the circle and the domains that they are dual to.
-/
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible

/-!
# Maps from `S² × S¹` to the circle

Every map from `S² × S¹` to the circle is a power of the projection times the exponential of a real
function.  On the diagram of genus one with two crossings the maps with the power `m` are dual to
the domains that are `m` times the difference of the bigons, up to a constant, and to no others.

## Main results

* `FurtherTheory.OrientationSystems.SphereCircle.exists_eq_pow_mul_exp`: the form of the maps.
* `FurtherTheory.OrientationSystems.SphereCircle.isDual_iff`: the domains dual to a map.
* `FurtherTheory.OrientationSystems.SphereCircle.eq_signHom`: the homomorphisms to the signs.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function HeegaardFloer FloerAnalysis Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open SphereCircleFinger (lowerCircle upperCircle outerPoint bigonPoint bigons offCircles)

noncomputable section

namespace FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **Every map to the circle is a power of the projection times an exponential.** -/
theorem exists_eq_pow_mul_exp (θ : C(Space, Circle)) :
    ∃ (m : ℤ) (G : C(Space, ℝ)), ∀ p, θ p = p.2 ^ m * Circle.exp (G p) := by
  have := Manifold3.simplyConnectedSpace_sphere_prod_real
  have := Manifold3.locallyPathConnectedSpace_sphere_prod_real
  let q : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ, Space) :=
    ⟨Prod.map id Circle.exp, continuous_id.prodMap Circle.exp.continuous⟩
  have hq : Topology.IsQuotientMap q := IsOpenMap.isQuotientMap
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap) q.continuous
    (surjective_id.prodMap Circle.exp_surjective)
  obtain ⟨a₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := inferInstance
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (θ (q a₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (θ.comp q) a₀ e₀ he₀
  replace hF : ∀ a, Circle.exp (F a) = θ (q a) := congrFun hF
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun a => F (a.1, a.2 + 2 * π)) (G := F)
    (by fun_prop) F.continuous fun a => by
      rw [hF, hF]
      exact congrArg θ (Prod.ext rfl (by
        show Circle.exp (a.2 + 2 * π) = Circle.exp a.2
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one]))
  have hper : ∀ x, Periodic (fun s => F (x, s) - m * s) (2 * π) := fun x s => by
    have := hm (x, s)
    simp only at this ⊢
    rw [this]
    ring
  let H : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ, ℝ) :=
    ⟨fun a => F a - m * a.2, by fun_prop⟩
  have hH : FactorsThrough H q := fun a b h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    have h1 : a.1 = b.1 := congrArg (fun p : Space => p.1) h
    have h2 := (hper b.1).int_mul k b.2
    rw [← hk] at h2
    have h3 : F (a.1, a.2) - m * a.2 = F (b.1, a.2) - m * a.2 := by rw [h1]
    exact h3.trans h2
  refine ⟨m, hq.lift H hH, fun p => ?_⟩
  obtain ⟨a, rfl⟩ := hq.surjective p
  have hG : hq.lift H hH (q a) = F a - m * a.2 := DFunLike.congr_fun (hq.lift_comp H hH) a
  rw [hG, Circle.exp_sub, hF, mul_div_left_comm]
  show _ = _ * (Circle.exp a.2 ^ m / _)
  rw [← Circle.exp_zsmul, zsmul_eq_mul, div_self', mul_one]

/-- The circle over a point of the sphere. -/
def fibre : C(Circle, Space) := ⟨fun u => (outerPoint.1, u), by fun_prop⟩

/-- The power is the degree on a fibre. -/
theorem degree_comp_fibre {θ : C(Space, Circle)} {m : ℤ} {G : C(Space, ℝ)}
    (h : ∀ p, θ p = p.2 ^ m * Circle.exp (G p)) : Circle.degree (θ.comp fibre) = m := by
  refine Circle.degree_eq_of_lift (F := fun t => m * t + G (fibre (Circle.exp t))) (by fun_prop)
    (fun t => ?_) (t := 0) ?_
  · rw [Circle.exp_add, Circle.exp_intCast_mul]
    exact (h (fibre (Circle.exp t))).symm
  · rw [zero_add, Circle.exp_two_pi, Circle.exp_zero]
    ring

/-- **The domains dual to a map** are the multiples of the difference of the bigons by its degree on
a fibre, up to a constant. -/
theorem isDual_iff {θ : C(Space, Circle)} {P : Space → ℤ} :
    HasChernPairing.IsDual lower upper lowerCircle upperCircle P (fun y => (θ y : ℂ)) ↔
      ∃ a : ℤ, ∀ y ∈ offCircles, P y = a + Circle.degree (θ.comp fibre) * bigons y := by
  obtain ⟨m, G, hG⟩ := exists_eq_pow_mul_exp θ
  rw [degree_comp_fibre hG]
  have hπ : ∀ x : ℝ, 2 * π * (x / (2 * π)) = x := fun x => mul_div_cancel₀ _ (by positivity)
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩
  · obtain ⟨a, n, hn⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain
      (SpinAdmissible.isPeriodicDomain_of_isDual (b := ∅) (by fun_prop)
        (fun _ => Circle.norm_coe _) h (by simp))
    obtain ⟨f, hf, he⟩ := SpinAdmissible.exists_lift_of_isDual
      (SphereCircleFinger.isPointedHeegaardDiagram SphereCircleFinger.bigons_outerPoint.1)
      (by fun_prop) (SphereCircleModel.contMDiff_circlePow n).continuous
      (fun _ => Circle.norm_coe _) (fun _ => Circle.norm_coe _) h
      (SphereCircleFinger.isDual_circlePow a n hn)
    have hmn : m = n := (degree_comp_fibre hG).symm.trans
      (degree_comp_fibre (G := ⟨fun p => 2 * π * f p, by fun_prop⟩) fun p => Circle.ext
        ((he p).trans (congrArg (_ * ·) (by
          show _ = ((Circle.exp (2 * π * f p) : Circle) : ℂ)
          rw [Circle.coe_exp]
          push_cast
          rfl))))
    exact ⟨a, hmn ▸ hn⟩
  · obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, hd⟩ :=
      SphereCircleFinger.isDual_circlePow a m ha
    refine ⟨F₁, F₂, fun y => f₁ y + G y / (2 * π), fun y => f₂ y + G y / (2 * π), hF₁, hF₂,
      hc₁.add (by fun_prop), hc₂.add (by fun_prop), fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · refine congrArg (fun z : Circle => (z : ℂ)) ?_
      rw [hG, mul_add, Circle.exp_add, hπ, show y.2 ^ m = _ from Circle.ext (e₁ y hy)]
    · refine congrArg (fun z : Circle => (z : ℂ)) ?_
      rw [hG, mul_add, Circle.exp_add, hπ, show y.2 ^ m = _ from Circle.ext (e₂ y hy)]
    · rw [add_sub_add_right_eq_sub, hd y hy]

/-- The sign `ε` to the power of the degree on a fibre, a homomorphism of the maps to the circle. -/
def signHom (ε : ℤˣ) : C(Space, Circle) →* ℤˣ where
  toFun θ := ε ^ Circle.degree (θ.comp fibre)
  map_one' := by
    rw [show (1 : C(Space, Circle)).comp fibre = ContinuousMap.const Circle 1 from rfl,
      Circle.degree_const, zpow_zero]
  map_mul' θ θ' := by
    rw [show (θ * θ').comp fibre = θ.comp fibre * θ'.comp fibre from rfl, Circle.degree_mul,
      zpow_add]

/-- The projection to the circle. -/
def projection : C(Space, Circle) := ⟨Prod.snd, continuous_snd⟩

/-- Every homomorphism of the maps to the circle to the signs is one of these. -/
theorem eq_signHom (δ : C(Space, Circle) →* ℤˣ) : δ = signHom (δ projection) := by
  refine MonoidHom.ext fun θ => ?_
  obtain ⟨m, F, h⟩ := exists_eq_pow_mul_exp θ
  let u : C(Space, Circle) := ⟨fun p => Circle.exp (F p / 2), by fun_prop⟩
  have e : θ = projection ^ m * (u * u) := ContinuousMap.ext fun p => by
    rw [h p]
    refine congrArg (p.2 ^ m * ·) ?_
    show _ = Circle.exp (F p / 2) * Circle.exp (F p / 2)
    rw [← Circle.exp_add, add_halves]
  show δ θ = δ projection ^ Circle.degree (θ.comp fibre)
  rw [degree_comp_fibre h, e, map_mul, map_mul, Int.units_mul_self, mul_one, map_zpow]

/-- The value at the projection. -/
theorem signHom_projection (ε : ℤˣ) : signHom ε projection = ε := by
  show ε ^ Circle.degree (ContinuousMap.id Circle) = ε
  rw [Circle.degree_id, zpow_one]

end FurtherTheory.OrientationSystems.SphereCircle
