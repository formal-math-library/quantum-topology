/-
Loops on the torus up to free homotopy: the class in `ℤ²` is a complete invariant, and the class
of a simple closed curve that is not null-homotopic is primitive.
-/
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# Free homotopy classes of loops on the torus

The class `Torus.loopClass c` of a loop `c` on the torus `Circle × Circle` is the pair of the
degrees of its two coordinates.

* `Torus.powerLoop a b`: the loop `ζ ↦ (ζ ^ a, ζ ^ b)`, of class `(a, b)`.
* `Torus.homotopic_of_loopClass_eq`: two loops of the same class are freely homotopic.
* `Torus.homotopic_powerLoop_iff`: a loop is freely homotopic to `ζ ↦ (ζ ^ a, ζ ^ b)` exactly
  when its class is `(a, b)`.
* `Torus.gcd_loopClass_eq_one_of_injective`: the class of a simple closed curve that is not
  null-homotopic is primitive.
* `Torus.loopClass_eq_or_eq_neg_of_range_eq`: two simple closed curves with the same image have
  the same class up to sign.
-/

open Set

namespace Torus

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` on the torus. -/
noncomputable def powerLoop (a b : ℤ) : C(Circle, Circle × Circle) :=
  ⟨fun ζ => (ζ ^ a, ζ ^ b), by fun_prop⟩

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` at a point. -/
theorem powerLoop_apply (a b : ℤ) (ζ : Circle) : powerLoop a b ζ = (ζ ^ a, ζ ^ b) := rfl

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` has the class `(a, b)`. -/
theorem loopClass_powerLoop (a b : ℤ) : loopClass (powerLoop a b) = ![a, b] := by
  have h1 : ContinuousMap.fst.comp (powerLoop a b) = ⟨fun z : Circle => z ^ a, continuous_zpow a⟩ :=
    rfl
  have h2 : ContinuousMap.snd.comp (powerLoop a b) = ⟨fun z : Circle => z ^ b, continuous_zpow b⟩ :=
    rfl
  unfold loopClass
  rw [h1, h2, Circle.degree_zpow, Circle.degree_zpow]

/-- Two self-maps of the circle of the same degree differ by the exponential of a real
function. -/
theorem exists_eq_mul_exp {f g : C(Circle, Circle)} (h : Circle.degree f = Circle.degree g) :
    ∃ φ : C(Circle, ℝ), ∀ z, f z = g z * Circle.exp (φ z) := by
  have hd := Circle.degree_zpow_mul_zpow f g 1 (-1)
  rw [h] at hd
  have hd0 : Circle.degree ⟨fun z => f z ^ (1 : ℤ) * g z ^ (-1 : ℤ),
      ((continuous_zpow 1).comp f.continuous).mul ((continuous_zpow (-1)).comp g.continuous)⟩ =
      0 := by
    rw [hd]
    ring
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hd0
  refine ⟨φ, fun z => ?_⟩
  have h1 := hφ z
  simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg] at h1
  rw [← h1, mul_comm (f z), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Two loops on the torus of the same class are freely homotopic. -/
theorem homotopic_of_loopClass_eq {c c' : C(Circle, Circle × Circle)}
    (h : loopClass c = loopClass c') : c.Homotopic c' := by
  have h0 : Circle.degree (ContinuousMap.fst.comp c) = Circle.degree (ContinuousMap.fst.comp c') :=
    congrFun h 0
  have h1 : Circle.degree (ContinuousMap.snd.comp c) = Circle.degree (ContinuousMap.snd.comp c') :=
    congrFun h 1
  obtain ⟨φ₁, hφ₁⟩ := exists_eq_mul_exp h0
  obtain ⟨φ₂, hφ₂⟩ := exists_eq_mul_exp h1
  refine ⟨{
    toFun := fun p => ((c' p.2).1 * Circle.exp ((1 - (p.1 : ℝ)) * φ₁ p.2),
      (c' p.2).2 * Circle.exp ((1 - (p.1 : ℝ)) * φ₂ p.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun ζ => ?_
    map_one_left := fun ζ => ?_ }⟩
  · show ((c' ζ).1 * Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * φ₁ ζ),
      (c' ζ).2 * Circle.exp ((1 - ((0 : unitInterval) : ℝ)) * φ₂ ζ)) = c ζ
    rw [Set.Icc.coe_zero, sub_zero, one_mul, one_mul]
    exact Prod.ext (hφ₁ ζ).symm (hφ₂ ζ).symm
  · show ((c' ζ).1 * Circle.exp ((1 - ((1 : unitInterval) : ℝ)) * φ₁ ζ),
      (c' ζ).2 * Circle.exp ((1 - ((1 : unitInterval) : ℝ)) * φ₂ ζ)) = c' ζ
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul, Circle.exp_zero, mul_one, mul_one]

/-- A loop on the torus is freely homotopic to the loop `ζ ↦ (ζ ^ a, ζ ^ b)` exactly when its
class is `(a, b)`. -/
theorem homotopic_powerLoop_iff {c : C(Circle, Circle × Circle)} {a b : ℤ} :
    c.Homotopic (powerLoop a b) ↔ loopClass c = ![a, b] := by
  constructor
  · intro h
    rw [loopClass_eq_of_homotopic h, loopClass_powerLoop]
  · intro h
    exact homotopic_of_loopClass_eq (by rw [h, loopClass_powerLoop])

/-- Running `d` times around a loop multiplies its class by `d`. -/
theorem loopClass_comp_zpow (c : C(Circle, Circle × Circle)) (d : ℤ) (i : Fin 2) :
    loopClass (c.comp ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩) i = loopClass c i * d := by
  have h1 : Circle.degree (ContinuousMap.fst.comp
      (c.comp ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩)) =
      Circle.degree (ContinuousMap.fst.comp c) * d := by
    have h := Circle.degree_comp (ContinuousMap.fst.comp c)
      ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩
    rw [Circle.degree_zpow d] at h
    exact h
  have h2 : Circle.degree (ContinuousMap.snd.comp
      (c.comp ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩)) =
      Circle.degree (ContinuousMap.snd.comp c) * d := by
    have h := Circle.degree_comp (ContinuousMap.snd.comp c)
      ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩
    rw [Circle.degree_zpow d] at h
    exact h
  fin_cases i
  · exact h1
  · exact h2

/-- **Simple closed curves on the torus are primitive.**  The class `(a, b)` of a simple closed
curve on the torus that is not null-homotopic has coprime entries. -/
theorem gcd_loopClass_eq_one_of_injective {c : C(Circle, Circle × Circle)}
    (hinj : Function.Injective c) (hne : loopClass c ≠ 0) :
    Int.gcd (loopClass c 0) (loopClass c 1) = 1 := by
  have hess : ¬ (⟨c, c.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hnull =>
    hne (loopClass_eq_zero_iff.2 hnull)
  obtain ⟨h, hh⟩ := Jordan.exists_homeomorph_torus_meridian c.continuous hinj hess
  set d : ℤ := ((Int.gcd (loopClass c 0) (loopClass c 1) : ℕ) : ℤ) with hd
  obtain ⟨p, hp⟩ : (d : ℤ) ∣ loopClass c 0 := Int.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ loopClass c 1 := Int.gcd_dvd_right _ _
  -- the loop is homotopic to a loop that runs `d` times around another loop
  have hc : c.Homotopic ((powerLoop p q).comp ⟨fun ζ : Circle => ζ ^ d, continuous_zpow d⟩) := by
    refine homotopic_of_loopClass_eq ?_
    ext i
    rw [loopClass_comp_zpow, loopClass_powerLoop]
    fin_cases i
    · simpa [mul_comm] using hp
    · simpa [mul_comm] using hq
  -- apply the inverse of the change of coordinates
  have h1 : (h.symm : C(Circle × Circle, Circle × Circle)).comp c = loopFst := by
    ext1 ζ
    show h.symm (c ζ) = (ζ, 1)
    rw [← hh ζ, h.symm_apply_apply]
  have h2 := loopClass_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl (h.symm : C(Circle × Circle, Circle × Circle))).comp hc)
  rw [h1, loopClass_loopFst, ← ContinuousMap.comp_assoc] at h2
  have h3 := congrFun h2 0
  rw [loopClass_comp_zpow] at h3
  have h4 : IsUnit d := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h3.symm)
  have h5 : (0 : ℤ) ≤ d := by rw [hd]; positivity
  rcases Int.isUnit_iff.1 h4 with h6 | h6
  · rw [hd] at h6
    exact_mod_cast h6
  · omega

/-- **A simple closed curve determines its class up to sign.**  Two injective loops on the torus
with the same image have the same class or opposite classes: each is the other one run through a
homeomorphism of the circle. -/
theorem loopClass_eq_or_eq_neg_of_range_eq {c c' : C(Circle, Circle × Circle)}
    (hc : Function.Injective c) (hc' : Function.Injective c') (hr : range c = range c') :
    loopClass c' = loopClass c ∨ loopClass c' = -loopClass c := by
  let e : Circle ≃ₜ range c :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective c hc)
      (c.continuous.subtype_mk _)
  let e' : Circle ≃ₜ range c' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective c' hc')
      (c'.continuous.subtype_mk _)
  let s : Circle ≃ₜ Circle := e'.trans ((Homeomorph.setCongr hr.symm).trans e.symm)
  have he : ∀ y : range c, c (e.symm y) = y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  have hs : c' = c.comp (s : C(Circle, Circle)) := by
    ext1 ζ
    exact (he (Homeomorph.setCongr hr.symm (e' ζ))).symm
  rw [hs]
  exact loopClass_comp_homeomorph c s

end Torus
