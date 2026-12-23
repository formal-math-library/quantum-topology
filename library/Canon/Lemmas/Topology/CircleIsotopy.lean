/-
Homeomorphisms of the circle are isotopic to the identity or to the inversion.
-/
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Homeomorphisms of the circle up to isotopy

The convex combination of the strictly increasing lift of a homeomorphism of degree one and the
identity is strictly increasing and commutes with the deck translations, so it gives a family of
bijections of the circle.  A homeomorphism of degree minus one is one of degree one after the
inversion.

## Main result

* `Circle.exists_isotopy_zpow`
-/

open Topology Set

namespace Circle

/-- A homeomorphism of degree one is joined to the identity through bijections. -/
theorem exists_isotopy_id (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ G : unitInterval → Circle → Circle, Continuous (fun p : unitInterval × Circle => G p.1 p.2) ∧
      (∀ r, Function.Bijective (G r)) ∧ (∀ z, G 0 z = θ z) ∧ ∀ z, G 1 z = z := by
  obtain ⟨F, hFc, hFm, hF, hshift⟩ := exists_strictMono_lift θ hθ
  set H : ℝ → ℝ → ℝ := fun r x => (1 - r) * F x + r * x with hH
  have hHshift : ∀ (r t : ℝ) (k : ℤ),
      H r (t + k * (2 * Real.pi)) = H r t + k * (2 * Real.pi) := by
    intro r t k
    simp only [hH, hshift]
    ring
  have hHm : ∀ r : unitInterval, StrictMono (H r) := by
    intro r x y hxy
    have h1 := hFm hxy
    simp only [hH]
    rcases r.2.1.lt_or_eq with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (sub_nonneg.2 h1.le),
        mul_pos h (sub_pos.2 hxy)]
    · rw [← h]
      simpa using h1
  have hexp : ∀ (r x : ℝ), exp (H r (Complex.arg (exp x : ℂ))) = exp (H r x) := by
    intro r x
    obtain ⟨m, hm⟩ := exp_eq_exp.1 (exp_arg (exp x))
    rw [hm, hHshift, exp_add, exp_int_mul_two_pi, mul_one]
  refine ⟨fun r z => exp (H r (Complex.arg (z : ℂ))), ?_, fun r => ⟨fun z w h => ?_, fun w => ?_⟩,
    fun z => ?_, fun z => ?_⟩
  · have hq : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
      (IsOpenQuotientMap.id.prodMap
        ⟨exp_surjective, exp.continuous, isCoveringMap_exp.isOpenMap⟩).isQuotientMap
    rw [hq.continuous_iff]
    refine Continuous.congr (f := fun p : unitInterval × ℝ => exp (H p.1 p.2)) ?_
      fun p => (hexp p.1 p.2).symm
    simp only [hH]
    fun_prop
  · obtain ⟨m, hm⟩ := exp_eq_exp.1 h
    rw [← hHshift] at hm
    rw [← exp_arg z, ← exp_arg w, (hHm r).injective hm, exp_add, exp_int_mul_two_pi, mul_one]
  · obtain ⟨y, rfl⟩ := exp_surjective w
    obtain ⟨x, hx⟩ := surjective_of_add_int_mul_two_pi (G := H r) (by simp only [hH]; fun_prop)
      (hHshift r) y
    exact ⟨exp x, by simp only [hexp, hx]⟩
  · simp [hH, hF, exp_arg]
  · simp [hH, exp_arg]

/-- **Isotopy classes of circle homeomorphisms.**  Every homeomorphism of the circle is joined
through bijections to the identity or to the inversion. -/
theorem exists_isotopy_zpow (θ : Circle ≃ₜ Circle) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ G : unitInterval → Circle → Circle,
      Continuous (fun p : unitInterval × Circle => G p.1 p.2) ∧ (∀ r, Function.Bijective (G r)) ∧
        (∀ z, G 0 z = θ z) ∧ ∀ z, G 1 z = z ^ ε := by
  rcases degree_homeomorph θ with h | h
  · obtain ⟨G, hc, hb, h0, h1⟩ := exists_isotopy_id θ h
    exact ⟨1, Or.inl rfl, G, hc, hb, h0, fun z => by rw [h1, zpow_one]⟩
  · have hdeg : degree (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) :
        C(Circle, Circle)) = 1 := by
      have e : (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
          (θ : C(Circle, Circle)).comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ := by
        ext z
        simp
      rw [e, degree_comp, h, degree_zpow]
      norm_num
    obtain ⟨G, hc, hb, h0, h1⟩ := exists_isotopy_id _ hdeg
    refine ⟨-1, Or.inr rfl, fun r z => G r z⁻¹, ?_, fun r => (hb r).comp (inv_involutive.bijective),
      fun z => ?_, fun z => ?_⟩
    · exact hc.comp (continuous_fst.prodMk continuous_snd.inv)
    · show G 0 z⁻¹ = θ z
      rw [h0]; simp
    · show G 1 z⁻¹ = z ^ (-1 : ℤ)
      rw [h1, zpow_neg_one]

end Circle
