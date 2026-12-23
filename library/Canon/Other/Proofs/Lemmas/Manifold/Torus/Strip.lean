import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.Slope
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The torus as a closed strip along a linear curve

For coprime `p, q` with `q > 0` the map `(u, s) ↦ (u ^ q, u ^ p e^{2 π i s / q})` wraps the band
`S¹ × [0, 1]` round the torus: the two edges go to the curve `p μ + q λ` and vertical translations
become rotations of the second factor.
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval

namespace Canon

/-- The strip coordinates along the curve `p μ + q λ`. -/
def torusStripMap (p q : ℤ) (x : Circle × ℝ) : Torus :=
  (x.1 ^ q, x.1 ^ p * Circle.exp (2 * π * x.2 / q))

variable {p q : ℤ}

lemma continuous_torusStripMap : Continuous (torusStripMap p q) := by
  unfold torusStripMap
  fun_prop

lemma torusStripMap_zero (u : Circle) : torusStripMap p q (u, 0) = torusCurve p q u := by
  simp [torusStripMap, torusCurve]

lemma torusStripMap_add (u : Circle) (s d : ℝ) :
    torusStripMap p q (u, s + d) =
      ((torusStripMap p q (u, s)).1,
        (torusStripMap p q (u, s)).2 * Circle.exp (2 * π * d / q)) := by
  simp only [torusStripMap]
  rw [mul_assoc (u ^ p), ← Circle.exp_add, mul_add, add_div]

/-- A translation by a whole strip is a rotation of the circle factor. -/
lemma exists_torusStripMap_mul (h : IsCoprime p q) (hq : 0 < q) :
    ∃ ζ : Circle, ∀ (u : Circle) (s : ℝ) (l : ℤ),
      torusStripMap p q (u * ζ ^ l, s) = torusStripMap p q (u, s + l) := by
  obtain ⟨a, b, hab⟩ := h
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq.ne'
  refine ⟨Circle.exp (2 * π * a / q), fun u s l => ?_⟩
  simp only [torusStripMap, mul_zpow, ← Circle.exp_zsmul, zsmul_eq_mul]
  refine Prod.ext ?_ ?_
  · show u ^ q * _ = u ^ q
    rw [show (q : ℝ) * ((l : ℝ) * (2 * π * a / q)) = ((l * a : ℤ) : ℝ) * (2 * π) by
      push_cast; field_simp, Circle.exp_int_mul_two_pi, mul_one]
  · show u ^ p * _ * _ = u ^ p * _
    rw [mul_assoc, ← Circle.exp_add]
    congr 1
    refine Circle.exp_eq_exp.2 ⟨-(l * b), ?_⟩
    have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
    push_cast
    field_simp
    linear_combination (l : ℝ) * hab'

/-- The strip coordinates are injective below the top edge. -/
lemma injOn_torusStripMap (h : IsCoprime p q) (hq : 0 < q) :
    InjOn (torusStripMap p q) (univ ×ˢ Ico 0 1) := by
  rintro ⟨u, s⟩ hs ⟨v, t⟩ ht e
  simp only [torusStripMap, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq.ne'
  have hst : s = t := by
    have h' := congrArg (· ^ q) e2
    simp only [mul_zpow, ← Circle.exp_zsmul, zsmul_eq_mul] at h'
    rw [← zpow_mul, ← zpow_mul, mul_comm p q, zpow_mul, zpow_mul, e1, mul_right_inj] at h'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    field_simp at hm
    have hs' : s ∈ Ico (0 : ℝ) 1 := hs.2
    have ht' : t ∈ Ico (0 : ℝ) 1 := ht.2
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [hs'.2, ht'.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [hs'.1, ht'.2, Real.pi_pos]
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    subst hm0
    simpa using hm
  subst hst
  rw [mul_left_inj] at e2
  obtain ⟨a, b, hab⟩ := h
  have key : ∀ u : Circle, u = (u ^ p) ^ a * (u ^ q) ^ b := fun u => by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add,
      show p * a + q * b = 1 by rw [← hab]; ring, zpow_one]
  rw [key u, key v, e1, e2]

/-- The strip coordinates reach every point below the top edge. -/
lemma exists_torusStripMap_eq (h : IsCoprime p q) (hq : 0 < q) (y : Torus) :
    ∃ x : Circle × ℝ, x.2 ∈ Ico (0 : ℝ) 1 ∧ torusStripMap p q x = y := by
  obtain ⟨ζ, hζ⟩ := exists_torusStripMap_mul h hq
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq.ne'
  have hπ := Real.pi_ne_zero
  obtain ⟨a, ha⟩ := Circle.exp_surjective y.1
  set u := Circle.exp (a / q)
  obtain ⟨c, hc⟩ := Circle.exp_surjective (y.2 * (u ^ p)⁻¹)
  set s := c * q / (2 * π)
  refine ⟨(u * ζ ^ ⌊s⌋, Int.fract s), ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
  rw [hζ, Int.fract_add_floor]
  refine Prod.ext ?_ ?_
  · show u ^ q = y.1
    rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hq', ha]
  · show u ^ p * Circle.exp (2 * π * s / q) = y.2
    rw [show 2 * π * s / q = c by simp only [s]; field_simp, hc, mul_comm y.2, ← mul_assoc,
      mul_inv_cancel, one_mul]

/-- The open strip misses the curve. -/
lemma torusStripMap_notMem_range_torusCurve (h : IsCoprime p q) (hq : 0 < q) {x : Circle × ℝ}
    (hx : x.2 ∈ Ioo (0 : ℝ) 1) : torusStripMap p q x ∉ range (torusCurve p q) := by
  rintro ⟨u, hu⟩
  rw [← torusStripMap_zero] at hu
  have := injOn_torusStripMap h hq ⟨trivial, le_rfl, zero_lt_one⟩ ⟨trivial, hx.1.le, hx.2⟩ hu
  exact hx.1.ne (congrArg Prod.snd this)

/-- A map into the torus that misses the curve lifts to the open strip. -/
lemma exists_torusStripLift (h : IsCoprime p q) (hq : 0 < q) {Z : Type*} [TopologicalSpace Z]
    (f : C(Z, Torus)) (hf : ∀ z, f z ∉ range (torusCurve p q)) :
    ∃ F : C(Z, Circle × ℝ), (∀ z, torusStripMap p q (F z) = f z) ∧
      ∀ z, (F z).2 ∈ Ioo (0 : ℝ) 1 := by
  choose S hS hSe using exists_torusStripMap_eq h hq
  have hSi : ∀ x : Circle × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → S (torusStripMap p q x) = x := fun x hx =>
    injOn_torusStripMap h hq ⟨trivial, hS _⟩ ⟨trivial, hx⟩ (hSe _)
  have hedge : ∀ x : Circle × ℝ, x.2 = 1 → torusStripMap p q x ∈ range (torusCurve p q) :=
    fun x hx => by
    obtain ⟨ζ, hζ⟩ := exists_torusStripMap_mul h hq
    refine ⟨x.1 * ζ ^ (1 : ℤ), ?_⟩
    rw [← torusStripMap_zero, hζ, Int.cast_one, zero_add, ← hx]
  have hSc : ContinuousOn S (range (torusCurve p q))ᶜ := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨torusStripMap p q '' ((univ ×ˢ Icc 0 1) ∩ C),
      (((isCompact_univ.prod isCompact_Icc).inter_right hC).image continuous_torusStripMap).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyl⟩
      exact ⟨⟨S y, ⟨⟨trivial, Ico_subset_Icc_self (hS y)⟩, hy⟩, hSe y⟩, hyl⟩
    · rintro ⟨⟨x, ⟨⟨-, hx⟩, hxC⟩, rfl⟩, hyl⟩
      refine ⟨?_, hyl⟩
      rw [mem_preimage, hSi x ⟨hx.1, hx.2.lt_of_ne fun e => hyl (hedge x e)⟩]
      exact hxC
  refine ⟨⟨fun z => S (f z), hSc.comp_continuous f.continuous fun z => hf z⟩,
    fun z => hSe _, fun z => ⟨(hS _).1.lt_of_ne fun e => hf z ?_, (hS _).2⟩⟩
  refine ⟨(S (f z)).1, ?_⟩
  rw [← torusStripMap_zero, show ((S (f z)).1, (0 : ℝ)) = S (f z) from Prod.ext rfl e, hSe]

/-- A rotation of the second factor of the torus by an amount depending on the first is isotopic to
the identity. -/
lemma exists_fibreRotation (h : C(Circle, ℝ)) :
    ∃ V : Torus ≃ₜ Torus, AreIsotopic (Homeomorph.refl Torus) V ∧
      ∀ z, V z = (z.1, z.2 * Circle.exp (h z.1)) := by
  let V : Torus ≃ₜ Torus :=
    { toFun := fun z => (z.1, z.2 * Circle.exp (h z.1))
      invFun := fun z => (z.1, z.2 * Circle.exp (-h z.1))
      left_inv := fun z => by simp [mul_assoc]
      right_inv := fun z => by simp [mul_assoc] }
  refine ⟨V, ⟨{
    toFun := fun p => (p.1, p.2.1, p.2.2 * Circle.exp ((p.1 : ℝ) * h p.2.1))
    invFun := fun p => (p.1, p.2.1, p.2.2 * Circle.exp (-((p.1 : ℝ) * h p.2.1)))
    left_inv := fun p => by simp [mul_assoc]
    right_inv := fun p => by simp [mul_assoc] }, fun p => rfl, fun z => ?_, fun z => ?_⟩,
    fun z => rfl⟩
  · show ((0 : I), z.1, z.2 * Circle.exp (((0 : I) : ℝ) * h z.1)) = _
    simp
  · show ((1 : I), z.1, z.2 * Circle.exp (((1 : I) : ℝ) * h z.1)) = _
    simp [V]

/-- A periodic function on the line is a function on the circle. -/
lemma exists_circle_lift {d : ℝ → ℝ} (hd : Continuous d) (hper : Function.Periodic d (2 * π)) :
    ∃ h : C(Circle, ℝ), ∀ x, h (Circle.exp x) = d x := by
  set g : Circle → ℝ := fun z => d (Complex.arg (z : ℂ))
  have hg : ∀ x, g (Circle.exp x) = d x := fun x => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    show d (Complex.arg (Circle.exp x : ℂ)) = d x
    rw [hm, hper.int_mul m]
  refine ⟨⟨g, ?_⟩, hg⟩
  rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
  exact hd.congr fun x => (hg x).symm

end Canon

end
