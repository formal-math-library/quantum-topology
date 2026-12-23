import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotSeifert
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Peripheral

/-!
# Tubes about the torus knots `T(2, b)`

For odd `b` with `|b| ≥ 3` a homeomorphism of the sphere carries `T(2, b)` onto the model knot, so
the group of its complement has a central element and is not commutative, and the boundary torus
of a tube about it is π₁-injective.
-/

noncomputable section

open Set Topology Function
open scoped ComplexConjugate

namespace Canon

open SphereThree

namespace TwoStrandTorusKnot

/-- The knot is the orbit of `(√3 / 2, 1 / 2)`. -/
theorem weightedOrbit_eq_knot (n : ℕ) {x₀ : SphereThree}
    (h₁ : firstCoord x₀ = ((√3 / 2 : ℝ) : ℂ)) (h₂ : secondCoord x₀ = ((1 / 2 : ℝ) : ℂ)) :
    weightedOrbit (2 * n + 1 : ℕ) 2 x₀ = knot n := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hx₀ : x₀ ∈ knot n := by
    have hQ : knotForm n x₀ = (((1 / 2) ^ 2 * (√3 / 2) ^ (2 * n + 1) : ℝ) : ℂ) := by
      rw [knotForm, h₁, h₂, Complex.conj_ofReal]
      push_cast
      ring
    have hr : radius * ‖firstCoord x₀‖ = ‖secondCoord x₀‖ := by
      rw [h₁, h₂, Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity),
        radius]
      field_simp
    refine ⟨⟨?_, ?_, hr.le⟩, ?_, ?_, hr.ge⟩ <;>
      first | rw [hQ, Complex.ofReal_im] | (rw [hQ, Complex.ofReal_re]; positivity)
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨u, rfl⟩
    exact (weightedRotation_mem_knot_iff u x₀).2 hx₀
  obtain ⟨⟨him, hre, hle⟩, -, -, hge⟩ := hy
  have hwz : ‖secondCoord y‖ = radius * ‖firstCoord y‖ := le_antisymm hge hle
  have hsum := normSq_firstCoord_add y
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hwz, radius] at hsum
  have hz : ‖firstCoord y‖ = √3 / 2 := by
    field_simp at hsum
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), norm_nonneg (firstCoord y)]
  have hw : ‖secondCoord y‖ = 1 / 2 := by
    rw [hwz, hz, radius]; field_simp
  set s := circlePart (firstCoord y)
  set v := circlePart (secondCoord y)
  have hfz : firstCoord y = ((√3 / 2 : ℝ) : ℂ) * (s : ℂ) := by
    rw [← hz, norm_mul_circlePart]
  have hsw : secondCoord y = ((1 / 2 : ℝ) : ℂ) * (v : ℂ) := by
    rw [← hw, norm_mul_circlePart]
  -- `v ^ 2 = s ^ (2n + 1)`
  have hc : v ^ 2 = s ^ (2 * n + 1) := by
    set c : Circle := v ^ 2 * (s ^ (2 * n + 1))⁻¹
    set r : ℝ := (1 / 2) ^ 2 * (√3 / 2) ^ (2 * n + 1)
    have hr : 0 < r := by positivity
    have hQ : knotForm n y = (r : ℂ) * (c : ℂ) := by
      simp only [knotForm, hfz, hsw, map_mul, Complex.conj_ofReal, mul_pow, c, r, Circle.coe_mul,
        Circle.coe_pow, Circle.coe_inv_eq_conj, Complex.ofReal_mul, Complex.ofReal_pow, map_pow]
      ring
    rw [hQ, Complex.im_ofReal_mul] at him
    rw [hQ, Complex.re_ofReal_mul] at hre
    have hci : (c : ℂ).im = 0 := (mul_eq_zero.1 him).resolve_left hr.ne'
    have hcr : 0 ≤ (c : ℂ).re := nonneg_of_mul_nonneg_right hre hr
    have hn := Circle.normSq_coe c
    rw [Complex.normSq_apply, hci, mul_zero, add_zero] at hn
    have hc1 : c = 1 := by
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [Circle.coe_one, Complex.one_re]
        nlinarith
      · rw [Circle.coe_one, Complex.one_im]
        exact hci
    exact mul_inv_eq_one.1 hc1
  have hu2 : (v * (s ^ n)⁻¹) ^ 2 = s := by
    rw [mul_pow, inv_pow, hc, ← pow_mul, mul_comm n 2, pow_succ', mul_inv_cancel_right]
  refine mem_weightedOrbit.2 ⟨v * (s ^ n)⁻¹, ?_, ?_⟩
  · rw [h₁, hfz, hu2]; exact mul_comm _ _
  · rw [h₂, hsw, zpow_natCast, pow_succ, pow_mul, hu2, mul_left_comm, mul_inv_cancel, mul_one]
    exact mul_comm _ _

/-- A homeomorphism of the sphere carries `T(2, b)` onto the model knot. -/
theorem exists_homeomorph_image_torusLink {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|)
    (h : IsCoprime 2 b) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ Ψ : SphereThree ≃ₜ SphereThree,
      Ψ '' (Link.torusLink 2 b).sphereImage = knot n := by
  let x₀ : SphereThree := ofCoords ((√3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) (by
    rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  have h₁ : firstCoord x₀ = ((√3 / 2 : ℝ) : ℂ) := firstCoord_ofCoords ..
  have h₂ : secondCoord x₀ = ((1 / 2 : ℝ) : ℂ) := secondCoord_ofCoords ..
  obtain ⟨Ψ, hΨ⟩ := Link.exists_homeomorph_image_torusLink (p := 2) two_pos h h₁ h₂
  replace hΨ : Ψ '' (Link.torusLink 2 b).sphereImage = weightedOrbit b 2 x₀ := hΨ
  obtain ⟨k, hk⟩ := hb
  rcases le_total 0 b with h0 | h0
  · rw [abs_of_nonneg h0] at hb'
    refine ⟨k.toNat, by omega, Ψ, hΨ.trans ?_⟩
    rw [show b = ((2 * k.toNat + 1 : ℕ) : ℤ) by omega]
    exact weightedOrbit_eq_knot _ h₁ h₂
  · rw [abs_of_nonpos h0] at hb'
    have hf : conjSecond x₀ = x₀ := ext_coord (by simp [conjSecond])
      (by simp [conjSecond, h₂, Complex.conj_ofNat])
    refine ⟨(-k - 1).toNat, by omega, Ψ.trans conjSecond, ?_⟩
    show ⇑conjSecond ∘ ⇑Ψ '' _ = _
    rw [image_comp, hΨ, conjSecond_image_weightedOrbit, hf,
      show -b = ((2 * (-k - 1).toNat + 1 : ℕ) : ℤ) by omega]
    exact weightedOrbit_eq_knot _ h₁ h₂

/-- The boundary torus of a tube about `T(2, b)` is π₁-injective, and the group of the complement
has a central element other than `1` and two elements that do not commute. -/
theorem peripheral_torusKnot {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|) (h : IsCoprime 2 b)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hc : tubeCore τ = (torusKnot 2 b h).1.sphereImage) :
    (∀ p, Injective (FundamentalGroup.map hτ.torusInCompl p)) ∧
      ∃ (x : ↥(tubeCore τ)ᶜ) (z g k : FundamentalGroup ↥(tubeCore τ)ᶜ x),
        z ≠ 1 ∧ Commute z g ∧ Commute z k ∧ ¬Commute g k := by
  obtain ⟨n, hn, Ψ, hΨ⟩ := exists_homeomorph_image_torusLink hb hb' h
  have hc' : tubeCore (Ψ ∘ τ) = knot n := by
    rw [tubeCore_homeomorph_comp, hc]; exact hΨ
  have hmem : ∀ y : ↥(tubeCore τ)ᶜ, Ψ y ∈ (tubeCore (Ψ ∘ τ))ᶜ := fun y => by
    rw [tubeCore_homeomorph_comp]
    exact fun hy => y.2 (Ψ.injective.mem_set_image.1 hy)
  have hmem' : ∀ y : Complement n, Ψ.symm y ∈ (tubeCore τ)ᶜ := fun y hy => y.2 (hc'.subset (by
    rw [tubeCore_homeomorph_comp]
    exact ⟨_, hy, Ψ.apply_symm_apply y.1⟩))
  let E : C(↥(tubeCore τ)ᶜ, ↥(tubeCore (Ψ ∘ τ))ᶜ) :=
    ⟨fun y => ⟨Ψ y, hmem y⟩, (Ψ.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  let G : C(Complement n, ↥(tubeCore τ)ᶜ) :=
    ⟨fun y => ⟨Ψ.symm y, hmem' y⟩,
      (Ψ.symm.continuous.comp continuous_subtype_val).subtype_mk hmem'⟩
  refine ⟨fun p => ?_, ?_⟩
  · refine fundamentalGroup_map_injective_of_comp (g := E) ?_
    exact injective_map_torusInCompl hn (hτ.homeomorph_comp Ψ) hc' p
  · obtain ⟨x, z, g, k, hz, hzg, hzk, hgk⟩ := exists_central_nonabelian hn
    have hG : Injective (FundamentalGroup.map G x) :=
      fundamentalGroup_map_injective_of_leftInverse (f := G) ((ofTube hc').comp E)
        (ContinuousMap.ext fun y => Subtype.ext (Ψ.apply_symm_apply y.1)) x
    exact ⟨G x, FundamentalGroup.map G x z, FundamentalGroup.map G x g, FundamentalGroup.map G x k,
      fun e => hz (hG (e.trans (map_one _).symm)), hzg.map _, hzk.map _,
      fun e => hgk (hG (by rw [map_mul, map_mul]; exact e))⟩

end TwoStrandTorusKnot

end Canon

end
