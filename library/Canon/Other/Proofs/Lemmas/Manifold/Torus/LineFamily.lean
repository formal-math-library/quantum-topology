import Canon.Other.Proofs.Manifold.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The level sets of the characters of the torus

For coprime `A`, `B` and `g > 0` the level sets of `(a, b) ↦ (a^A b^B)^g` are `g` parallel copies
of the curve `A μ - B λ`, carried to horizontal circles by a change of coordinates.

## Main results

* `Canon.TorusLineFamily.exists_coordinates`
* `Canon.TorusLineFamily.isRepresentedBy_component`
* `Canon.TorusLineFamily.natCard_connectedComponents`
-/

noncomputable section

open Set Topology unitInterval

namespace Canon.TorusLineFamily

/-- The level set of a character of the torus. -/
def level (A B : ℤ) (v : Circle) : Set Torus := {x | x.1 ^ A * x.2 ^ B = v}

/-- Coordinates of the torus in which the first is a given primitive character. -/
theorem exists_coordinates {A B : ℤ} (h : IsCoprime A B) :
    ∃ e : Torus ≃ₜ Torus, (∀ x, (e x).1 = x.1 ^ A * x.2 ^ B) ∧
      ∀ a y, e.symm (a, y) = e.symm (a, 1) * torusCurve A (-B) y := by
  obtain ⟨c, d, hcd⟩ := h
  refine ⟨{ toFun := fun x => (x.1 ^ A * x.2 ^ B, x.1 ^ (-d) * x.2 ^ c)
            invFun := fun x => (x.1 ^ c * x.2 ^ (-B), x.1 ^ d * x.2 ^ A)
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun _ => rfl, fun a y => ?_⟩
  · simp only [mul_zpow, ← zpow_mul]
    refine Prod.ext ?_ ?_ <;> simp only
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show A * c + -d * -B = 1 by linarith,
        show B * c + c * -B = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show A * d + -d * A = 0 by ring,
        show B * d + c * A = 1 by linarith, zpow_one, zpow_zero, one_mul]
  · simp only [mul_zpow, ← zpow_mul]
    refine Prod.ext ?_ ?_ <;> simp only
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show c * A + d * B = 1 by linarith,
        show -B * A + A * B = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, show c * -d + d * c = 0 by ring,
        show -B * -d + A * c = 1 by linarith, zpow_one, zpow_zero, one_mul]
  · simp [torusCurve, Homeomorph.symm]

/-- A translate of a set of the torus is isotopic to it. -/
theorem areAmbientIsotopic_mulLeft (x : Torus) (C : Set Torus) :
    AreAmbientIsotopic C ((fun y => x * y) '' C) := by
  set a := Complex.arg x.1
  set b := Complex.arg x.2
  let r : I → Torus := fun t => (Circle.exp (t * a), Circle.exp (t * b))
  have hr : Continuous r := by fun_prop
  have hr0 : r 0 = 1 := by simp [r, Prod.ext_iff]
  have hr1 : r 1 = x := by simp [r, a, b, Circle.exp_arg]
  refine ⟨Homeomorph.mulLeft x, ⟨{
    toFun := fun z => (z.1, r z.1 * z.2)
    invFun := fun z => (z.1, (r z.1)⁻¹ * z.2)
    left_inv := fun z => by simp
    right_inv := fun z => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, fun z => rfl, fun y => by simp [hr0], fun y => by
      simp [hr1]⟩, rfl⟩

/-- The roots of a point of the circle, in order. -/
theorem exists_roots_equiv {g : ℕ} (hg : 0 < g) (v : Circle) :
    Nonempty (Fin g ≃ {x : Circle // x ^ g = v}) := by
  set θ := Complex.arg v
  have hpow : ∀ j : ℝ, Circle.exp ((θ + j * (2 * Real.pi)) / g) ^ g =
      Circle.exp θ * Circle.exp (j * (2 * Real.pi)) := fun j => by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by positivity), Circle.exp_add]
  let f : Fin g → {x : Circle // x ^ g = v} := fun j =>
    ⟨Circle.exp ((θ + (j : ℤ) * (2 * Real.pi)) / g), by
      rw [hpow, Circle.exp_arg, Circle.exp_eq_one.2 ⟨j, rfl⟩, mul_one]⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun x => ?_⟩⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Subtype.val hij)
    have h : ((i : ℤ) : ℝ) = (j : ℤ) + m * g := by
      have hg' : (g : ℝ) ≠ 0 := by positivity
      field_simp at hm
      have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      refine mul_right_cancel₀ hpi.ne' ?_
      linarith
    have h' : (i : ℤ) = j + m * g := by exact_mod_cast h
    have hm0 : m = 0 := by
      have hi := i.2
      have hj := j.2
      nlinarith
    exact Fin.ext (by simpa [hm0] using h')
  · obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (g * t) = Circle.exp θ by
      rw [Circle.exp_natCast_mul, ht, x.2, Circle.exp_arg])
    have hmod : 0 ≤ m % g ∧ m % g < g :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    refine ⟨⟨(m % g).toNat, by omega⟩, Subtype.ext ?_⟩
    show Circle.exp _ = x.1
    rw [← ht, Circle.exp_eq_exp]
    refine ⟨-(m / g), ?_⟩
    rw [Int.toNat_of_nonneg hmod.1]
    have hg' : (g : ℝ) ≠ 0 := by positivity
    field_simp
    have h : ((m % g : ℤ) : ℝ) = m - g * (m / g : ℤ) := by
      exact_mod_cast (Int.emod_def m g)
    rw [h]
    push_cast
    linarith

variable {A B : ℤ} {g : ℕ} {v : Circle} (h : IsCoprime A B) (hg : 0 < g)

include h in
/-- The level set is the product of the roots and a circle. -/
theorem exists_homeomorph :
    Nonempty (level (g * A) (g * B) v ≃ₜ {x : Circle // x ^ g = v} × Circle) := by
  obtain ⟨e, he, -⟩ := exists_coordinates h
  have key : ∀ x : Torus, x ∈ level (g * A) (g * B) v ↔ (e x).1 ^ g = v := fun x => by
    rw [he, mul_pow, ← zpow_natCast, ← zpow_natCast (x.2 ^ B), ← zpow_mul, ← zpow_mul,
      mul_comm A, mul_comm B]
    rfl
  exact ⟨(e.subtype (q := fun y : Torus => y.1 ^ g = v) key).trans
    { toFun := fun y => (⟨y.1.1, y.2⟩, y.1.2)
      invFun := fun y => ⟨(y.1.1, y.2), y.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

include h hg in
/-- The level set has `g` components. -/
theorem natCard_connectedComponents :
    Nat.card (ConnectedComponents (level (g * A) (g * B) v)) = g := by
  obtain ⟨φ⟩ := exists_homeomorph (g := g) (v := v) h
  obtain ⟨r⟩ := exists_roots_equiv hg v
  have : Finite {x : Circle // x ^ g = v} := Finite.of_equiv _ r
  let π : C(level (g * A) (g * B) v, {x : Circle // x ^ g = v}) :=
    ⟨fun x => (φ x).1, by fun_prop⟩
  let ψ : ConnectedComponents (level (g * A) (g * B) v) ≃ {x : Circle // x ^ g = v} :=
    { toFun := π.continuous.connectedComponentsLift
      invFun := fun x => ConnectedComponents.mk (φ.symm (x, 1))
      left_inv := fun x => by
        induction x using ConnectedComponents.surjective_coe.forall.2 with | _ x => ?_
        rw [Continuous.connectedComponentsLift_apply_coe]
        refine ConnectedComponents.coe_eq_coe'.2 ?_
        have hc : IsPreconnected (range fun y : Circle => φ.symm ((φ x).1, y)) :=
          isPreconnected_range (by fun_prop)
        exact hc.subset_connectedComponent ⟨(φ x).2, by simp⟩ ⟨1, rfl⟩
      right_inv := fun x => by simp [π] }
  rw [Nat.card_congr (ψ.trans r.symm), Nat.card_fin]

include h hg in
/-- Each component of the level set has the slope of `A μ - B λ`. -/
theorem isRepresentedBy_component {x : Torus} (hx : x ∈ level (g * A) (g * B) v) :
    (Slope.ofCoprime A (-B) h.neg_right).IsRepresentedBy
      (connectedComponentIn (level (g * A) (g * B) v) x) := by
  obtain ⟨e, he, hes⟩ := exists_coordinates h
  set a := (e x).1
  set c := e.symm (a, 1)
  have key : ∀ y : Torus, y ∈ level (g * A) (g * B) v ↔ (e y).1 ^ g = v := fun y => by
    rw [he, mul_pow, ← zpow_natCast, ← zpow_natCast (y.2 ^ B), ← zpow_mul, ← zpow_mul,
      mul_comm A, mul_comm B]
    rfl
  have heq : connectedComponentIn (level (g * A) (g * B) v) x =
      (fun y => c * y) '' range (torusCurve A (-B)) := by
    have hr : (fun y => c * y) '' range (torusCurve A (-B)) = {y | (e y).1 = a} := by
      rw [← range_comp]
      ext y
      refine ⟨fun ⟨t, ht⟩ => ?_, fun hy => ⟨(e y).2, ?_⟩⟩
      · rw [← ht]
        show (e (c * torusCurve A (-B) t)).1 = a
        rw [← hes, e.apply_symm_apply]
      · show c * torusCurve A (-B) (e y).2 = y
        rw [← hes, show (a, (e y).2) = e y from Prod.ext hy.symm rfl, e.symm_apply_apply]
    rw [hr]
    refine (IsPreconnected.subset_connectedComponentIn (s := {y : Torus | (e y).1 = a}) ?_
      (show (e x).1 = a from rfl)
      fun y hy => (key y).2 (by rw [show (e y).1 = a from hy]; exact (key x).1 hx)).antisymm'
      fun y hy => ?_
    · rw [← hr]
      exact ((isPreconnected_range (torusCurve A (-B)).continuous).image _ (by fun_prop))
    · obtain ⟨r⟩ := exists_roots_equiv hg v
      refine (isPreconnected_connectedComponentIn (F := level (g * A) (g * B) v) (x := x)
        ).constant_of_mapsTo (T := {z : Circle | z ^ g = v})
        (Set.finite_coe_iff.1 (Finite.of_equiv _ r)).isDiscrete (f := fun y => (e y).1)
          (by fun_prop)
        (fun z hz => (key z).1 (connectedComponentIn_subset _ _ hz :))
        hy (mem_connectedComponentIn hx)
  have hiso := areAmbientIsotopic_mulLeft c (range (torusCurve A (-B)))
  have hn : IsNontrivialSimpleClosedCurve ((fun y => c * y) '' range (torusCurve A (-B))) := by
    obtain ⟨f, hf, hfr, hfn⟩ := isNontrivialSimpleClosedCurve_range_torusCurve h.neg_right
    refine ⟨(⟨fun y => c * y, by fun_prop⟩ : C(Torus, Torus)).comp f,
      (Homeomorph.mulLeft c).isEmbedding.comp hf, by rw [← hfr, ← range_comp]; rfl, fun hn => ?_⟩
    refine hfn ?_
    have := hn.comp_right (⟨fun y => c⁻¹ * y, by fun_prop⟩ : C(Torus, Torus))
    rwa [← ContinuousMap.comp_assoc, show ((⟨fun y => c⁻¹ * y, by fun_prop⟩ : C(Torus, Torus)).comp
      ⟨fun y => c * y, by fun_prop⟩) = ContinuousMap.id Torus from
        ContinuousMap.ext fun y => inv_mul_cancel_left c y, ContinuousMap.id_comp] at this
  refine ⟨heq ▸ hn, ?_⟩
  refine Quotient.sound ?_
  show AreAmbientIsotopic _ _
  simp only [heq]
  exact hiso.symm

end Canon.TorusLineFamily

end
