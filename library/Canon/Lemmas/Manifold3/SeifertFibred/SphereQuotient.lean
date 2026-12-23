/-
Free finite quotients of the sphere that keep the circles are Seifert fibred.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Quaternion.FreeAction
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Quotients of the sphere along circles

The unit complex numbers act on the quaternions by multiplication from the left. Let a finite
group of isometries act freely, each commuting or anticommuting with the multiplication by `i`.
Then the images of the circles in the quotient of the unit sphere form a Seifert fibration: the
elements that keep the circle of a point `x` act on the coordinates along and across the circle
by `a` and `a ^ k`, where `a` runs through the roots of unity of one order.

## Main results

* `Manifold3.nonempty_seifertFibration_of_sphere_quotient`
-/

open Set Function Metric Topology
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace Manifold3.SphereCircles

variable {M : Type*} [TopologicalSpace M]

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

theorem norm_coe_complex (c : ℂ) : ‖((c : ℂ) : ℍ[ℝ])‖ = ‖c‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.normSq_apply]
  simp
  ring

/-- A circle acts on the unit quaternions from the left. -/
def turn (θ : Circle) (x : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨((θ : ℂ) : ℍ[ℝ]) * x, by
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_eq_of_mem_sphere, mul_one,
      norm_coe_complex, Circle.norm_coe]⟩

theorem coe_turn (θ : Circle) (x : sphere (0 : ℍ[ℝ]) 1) :
    (turn θ x : ℍ[ℝ]) = ((θ : ℂ) : ℍ[ℝ]) * x := rfl

theorem turn_turn (θ η : Circle) (x : sphere (0 : ℍ[ℝ]) 1) :
    turn θ (turn η x) = turn (θ * η) x := by
  refine Subtype.ext ?_
  rw [coe_turn, coe_turn, coe_turn, Circle.coe_mul, Quaternion.coeComplex_mul, mul_assoc]

theorem turn_one (x : sphere (0 : ℍ[ℝ]) 1) : turn 1 x = x := Subtype.ext (by simp [coe_turn])

/-- The coordinate along the circle. -/
def fstPart (q : ℍ[ℝ]) : ℂ := ⟨q.re, q.imI⟩

/-- The coordinate across the circle. -/
def sndPart (q : ℍ[ℝ]) : ℂ := ⟨q.imJ, q.imK⟩

/-- The quaternion with two given coordinates. -/
def join (u v : ℂ) : ℍ[ℝ] := ⟨u.re, u.im, v.re, v.im⟩

theorem join_zero (u : ℂ) : join u 0 = (u : ℍ[ℝ]) := rfl

theorem fstPart_join (u v : ℂ) : fstPart (join u v) = u := rfl

theorem sndPart_join (u v : ℂ) : sndPart (join u v) = v := rfl

theorem join_parts (q : ℍ[ℝ]) : join (fstPart q) (sndPart q) = q := rfl

theorem fstPart_mul (c : ℂ) (q : ℍ[ℝ]) : fstPart ((c : ℍ[ℝ]) * q) = c * fstPart q := by
  apply Complex.ext <;> simp [fstPart]

theorem sndPart_mul (c : ℂ) (q : ℍ[ℝ]) : sndPart ((c : ℍ[ℝ]) * q) = c * sndPart q := by
  apply Complex.ext <;> simp [sndPart]

theorem join_eq (u v : ℂ) :
    join u v = (u : ℍ[ℝ]) + (v : ℍ[ℝ]) * join 0 1 := by
  ext <;> simp <;> simp [join]

theorem norm_sq_parts (q : ℍ[ℝ]) : ‖fstPart q‖ ^ 2 + ‖sndPart q‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Complex.normSq_apply, Complex.normSq_apply]
  simp [fstPart, sndPart]
  ring

theorem continuous_fstPart : Continuous fstPart := by
  have h : fstPart = fun q => (q.re : ℂ) + q.imI * Complex.I :=
    funext fun q => (Complex.re_add_im _).symm
  rw [h]
  have := Quaternion.continuous_re
  have := Quaternion.continuous_imI
  fun_prop

theorem continuous_sndPart : Continuous sndPart := by
  have h : sndPart = fun q => (q.imJ : ℂ) + q.imK * Complex.I :=
    funext fun q => (Complex.re_add_im _).symm
  rw [h]
  have := Quaternion.continuous_imJ
  have := Quaternion.continuous_imK
  fun_prop

/-- Isometries commuting or anticommuting with `i` are complex linear or antilinear. -/
theorem map_complex_mul {γ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {s : ℝ}
    (h : ∀ x, γ ((Complex.I : ℍ[ℝ]) * x) = s • ((Complex.I : ℍ[ℝ]) * γ x)) (c : ℂ) (x : ℍ[ℝ]) :
    γ ((c : ℍ[ℝ]) * x) = (((c.re : ℂ) + (s * c.im : ℝ) * Complex.I : ℂ) : ℍ[ℝ]) * γ x := by
  have hc : ∀ a b : ℝ, ∀ y : ℍ[ℝ], (((a : ℂ) + (b : ℂ) * Complex.I : ℂ) : ℍ[ℝ]) * y =
      a • y + b • ((Complex.I : ℍ[ℝ]) * y) := fun a b y => by
    rw [Quaternion.coeComplex_add, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe,
      Quaternion.coeComplex_coe, add_mul, mul_assoc, Quaternion.coe_mul_eq_smul,
      Quaternion.coe_mul_eq_smul]
  conv_lhs => rw [← Complex.re_add_im c]
  rw [hc, hc, map_add, map_smul, map_smul, h, smul_smul, mul_comm]

/-- A common factor does not change the fibred solid torus. -/
theorem fibredSolidTorus_mul_left {d : ℤ} (hd : d ≠ 0) (p q : ℤ) :
    fibredSolidTorus (d * p) (d * q) = fibredSolidTorus p q := by
  ext x y
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ ^ d, by rw [← zpow_mul]; exact h₁, by rw [← zpow_mul]; exact h₂⟩
  · rintro ⟨θ, h₁, h₂⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
    have he : Circle.exp (t / d) ^ d = Circle.exp t := by
      rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hd)]
    exact ⟨Circle.exp (t / d), by rw [zpow_mul, he]; exact h₁, by rw [zpow_mul, he]; exact h₂⟩

section

variable (Γ : Subgroup (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
  (hfree : ∀ γ ∈ Γ, ∀ x : ℍ[ℝ], x ≠ 0 → γ x = x → γ = 1)
  (hcirc : ∀ γ ∈ Γ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ x, γ ((Complex.I : ℍ[ℝ]) * x) = s • ((Complex.I : ℍ[ℝ]) * γ x))

include hcirc in
/-- The circles are permuted. -/
theorem exists_turn_eq {γ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hγ : γ ∈ Γ) (θ : Circle) :
    ∃ η : Circle, ∀ x : ℍ[ℝ],
      γ (((θ : ℂ) : ℍ[ℝ]) * x) = ((η : ℂ) : ℍ[ℝ]) * γ x := by
  obtain ⟨s, hs, h⟩ := hcirc γ hγ
  rcases hs with rfl | rfl
  · refine ⟨θ, fun x => (map_complex_mul h _ x).trans ?_⟩
    rw [one_mul, Complex.re_add_im]
  · refine ⟨θ⁻¹, fun x => (map_complex_mul h _ x).trans ?_⟩
    congr 2
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp

include hfree hcirc in
/-- An element keeping the circle of a unit quaternion `x₀` multiplies the coordinates about it
by two unit complex numbers. -/
theorem exists_diagonal {γ : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hγ : γ ∈ Γ) (x₀ : sphere (0 : ℍ[ℝ]) 1)
    {a : Circle} (ha : γ x₀ = ((a : ℂ) : ℍ[ℝ]) * x₀) :
    ∃ b : Circle, ∀ u v : ℂ, γ (join u v * x₀) =
      join ((a : ℂ) * u) ((b : ℂ) * v) * x₀ := by
  obtain ⟨s, hs, h⟩ := hcirc γ hγ
  have hlin : ∀ (c : ℂ) (y : ℍ[ℝ]), γ ((c : ℍ[ℝ]) * y) = (c : ℍ[ℝ]) * γ y := by
    rcases hs with rfl | rfl
    · intro c y
      rw [map_complex_mul h, one_mul, Complex.re_add_im]
    -- otherwise a point of the circle is fixed
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    have hhalf : γ (((Circle.exp (t / 2) : ℂ) : ℍ[ℝ]) * x₀) =
        ((Circle.exp (t / 2) : ℂ) : ℍ[ℝ]) * x₀ := by
      rw [map_complex_mul h, ha, ← mul_assoc, ← Quaternion.coeComplex_mul]
      congr 2
      have e : ((Circle.exp (t / 2) : ℂ).re : ℂ) +
          ((-1 * (Circle.exp (t / 2) : ℂ).im : ℝ) : ℂ) * Complex.I =
            ((Circle.exp (-(t / 2)) : Circle) : ℂ) := by
        rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
        apply Complex.ext <;> simp
      rw [e, ← Circle.coe_mul, ← Circle.exp_add]
      congr 2
      ring
    have hne : ((Circle.exp (t / 2) : ℂ) : ℍ[ℝ]) * x₀ ≠ 0 :=
      mul_ne_zero (fun h0 => by
        have h1 := congrArg norm h0
        rw [norm_coe_complex, Circle.norm_coe, norm_zero] at h1
        exact one_ne_zero h1) (ne_zero_of_mem_unit_sphere x₀)
    intro c y
    rw [hfree γ hγ _ hne hhalf]
    rfl
  set w : ℍ[ℝ] := γ (join 0 1 * x₀) * star (x₀ : ℍ[ℝ]) with hw
  have hγj : γ (join 0 1 * x₀) = w * x₀ := by
    rw [hw, mul_assoc, star_mul_sphere, mul_one]
  let Rm : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    ⟨LinearMap.mulRight ℝ (x₀ : ℍ[ℝ]), fun y => by
      rw [LinearMap.mulRight_apply, norm_mul, norm_eq_of_mem_sphere, mul_one]⟩
  have horth : ∀ c : ℂ, ⟪w, (c * a : ℂ)⟫ = 0 := fun c => by
    have h1 := Rm.inner_map_map w ((c * a : ℂ) : ℍ[ℝ])
    have h2 : ⟪γ (join 0 1 * x₀), γ ((c : ℍ[ℝ]) * x₀)⟫ =
        ⟪join 0 1 * (x₀ : ℍ[ℝ]), (c : ℍ[ℝ]) * x₀⟫ := γ.inner_map_map _ _
    have h3 := Rm.inner_map_map (join 0 1) (c : ℍ[ℝ])
    rw [hγj, hlin, ha, ← mul_assoc, ← Quaternion.coeComplex_mul] at h2
    rw [← h1]
    show ⟪w * (x₀ : ℍ[ℝ]), ((c * a : ℂ) : ℍ[ℝ]) * x₀⟫ = 0
    rw [h2]
    show ⟪join 0 1 * (x₀ : ℍ[ℝ]), (c : ℍ[ℝ]) * x₀⟫ = 0
    rw [show ⟪join 0 1 * (x₀ : ℍ[ℝ]), (c : ℍ[ℝ]) * x₀⟫ = ⟪join 0 1, (c : ℍ[ℝ])⟫ from h3,
      Quaternion.inner_def]
    simp
    simp [join]
  have hfst : fstPart w = 0 := by
    have e1 := horth (starRingEnd ℂ a)
    have e2 := horth (Complex.I * starRingEnd ℂ a)
    rw [show starRingEnd ℂ (a : ℂ) * a = 1 by
      rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]] at e1
    rw [show Complex.I * starRingEnd ℂ (a : ℂ) * a = Complex.I by
      rw [mul_assoc, mul_comm (starRingEnd ℂ (a : ℂ)), Complex.mul_conj, Circle.normSq_coe,
        Complex.ofReal_one, mul_one]] at e2
    simp [Quaternion.inner_def] at e1 e2
    apply Complex.ext <;> simp [fstPart, e1, e2]
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_mul, γ.norm_map, norm_mul, norm_star, norm_eq_of_mem_sphere, mul_one, mul_one,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_sq_parts, fstPart_join,
      sndPart_join]
    simp
  have hb : ‖sndPart w‖ = 1 := by
    have := norm_sq_parts w
    rwa [hfst, hwn, norm_zero, zero_pow two_ne_zero, zero_add, one_pow,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
  refine ⟨⟨sndPart w, mem_sphere_zero_iff_norm.2 hb⟩, fun u v => ?_⟩
  have hw' : w = (sndPart w : ℍ[ℝ]) * join 0 1 := by
    conv_lhs => rw [← join_parts w, hfst, join_eq]
    simp
  rw [join_eq, add_mul, map_add, mul_assoc, hlin, hlin, ha, hγj, join_eq, add_mul]
  congr 1
  · rw [← mul_assoc, ← Quaternion.coeComplex_mul, mul_comm u]
  · show (v : ℍ[ℝ]) * (w * x₀) = ((sndPart w * v : ℂ) : ℍ[ℝ]) * join 0 1 * x₀
    conv_lhs => rw [hw']
    rw [mul_comm (sndPart w) v, Quaternion.coeComplex_mul]
    simp only [mul_assoc]

variable [Finite Γ]

include hfree hcirc in
/-- The elements keeping the circle of `x₀`: roots of unity `a` along it and `a ^ k` across. -/
theorem exists_order_twist (x₀ : sphere (0 : ℍ[ℝ]) 1) :
    ∃ (q : ℕ) (k : ℤ), 0 < q ∧
      (∀ γ ∈ Γ, (∃ a : Circle, γ x₀ = ((a : ℂ) : ℍ[ℝ]) * x₀) →
        ∃ a : Circle, a ^ q = 1 ∧ ∀ u v : ℂ, γ (join u v * x₀) =
          join ((a : ℂ) * u) (((a ^ k : Circle) : ℂ) * v) * x₀) ∧
      ∀ a : Circle, a ^ q = 1 → ∃ γ ∈ Γ, ∀ u v : ℂ, γ (join u v * x₀) =
          join ((a : ℂ) * u) (((a ^ k : Circle) : ℂ) * v) * x₀ := by
  classical
  have hx₀ : (x₀ : ℍ[ℝ]) ≠ 0 := ne_zero_of_mem_unit_sphere x₀
  let Δ : Subgroup (Circle × Circle) :=
    { carrier := {c | ∃ γ ∈ Γ, ∀ u v : ℂ, γ (join u v * x₀) =
        join ((c.1 : ℂ) * u) ((c.2 : ℂ) * v) * x₀}
      one_mem' := ⟨1, Γ.one_mem, fun u v => by simp⟩
      mul_mem' := by
        rintro c c' ⟨γ, hγ, h⟩ ⟨γ', hγ', h'⟩
        refine ⟨γ * γ', Γ.mul_mem hγ hγ', fun u v => ?_⟩
        rw [LinearIsometryEquiv.coe_mul, comp_apply, h', h]
        simp [mul_assoc]
      inv_mem' := by
        rintro c ⟨γ, hγ, h⟩
        refine ⟨γ⁻¹, Γ.inv_mem hγ, fun u v => γ.injective ?_⟩
        rw [h, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
        simp }
  have hval : ∀ c ∈ Δ, ∀ γ ∈ Γ, (∀ u v : ℂ, γ (join u v * x₀) =
      join ((c.1 : ℂ) * u) ((c.2 : ℂ) * v) * x₀) → γ x₀ = ((c.1 : ℂ) : ℍ[ℝ]) * x₀ := by
    intro c _ γ _ h
    have := h 1 0
    rw [join_zero] at this
    simpa [join_zero] using this
  -- the first coordinate determines the element
  have hinj : Injective fun c : Δ => c.1.1 := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ (hcc : c.1 = c'.1)
    obtain ⟨γ, hγ, h⟩ := Δ.mul_mem hc (Δ.inv_mem hc')
    have h1 : γ x₀ = x₀ := by
      rw [hval _ (Δ.mul_mem hc (Δ.inv_mem hc')) γ hγ h, Prod.fst_mul, Prod.fst_inv, hcc,
        mul_inv_cancel, Circle.coe_one, Quaternion.coeComplex_one, one_mul]
    obtain rfl := hfree γ hγ _ hx₀ h1
    have h2 := congrArg (fun z => sndPart (z * star (x₀ : ℍ[ℝ]))) (h 0 1)
    simp only [LinearIsometryEquiv.coe_one, id_eq, mul_assoc, mul_star_sphere, mul_one,
      sndPart_join, Prod.snd_mul, Prod.snd_inv] at h2
    refine Subtype.ext (Prod.ext hcc ?_)
    exact eq_of_mul_inv_eq_one (Circle.ext h2.symm)
  have : Finite Δ := by
    choose g hg hgv using fun c : Δ => c.2
    refine Finite.of_injective (fun c => (⟨g c, hg c⟩ : Γ)) fun c c' h => hinj ?_
    have h1 := hval _ c.2 _ (hg c) (hgv c)
    have h2 := hval _ c'.2 _ (hg c') (hgv c')
    rw [show g c = g c' from congrArg Subtype.val h, h2] at h1
    have := mul_right_cancel₀ hx₀ h1
    exact Circle.ext (congrArg fstPart this).symm
  set q := Nat.card Δ with hq
  have hq0 : 0 < q := Nat.card_pos
  have hpow : ∀ c ∈ Δ, c.1 ^ q = 1 ∧ c.2 ^ q = 1 := fun c hc => by
    have h : (⟨c, hc⟩ : Δ) ^ q = 1 := pow_card_eq_one'
    have h' : c ^ q = 1 := congrArg Subtype.val h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  let ζ : Circle := Circle.exp (2 * Real.pi / q)
  have hprim : IsPrimitiveRoot (ζ : ℂ) q := by
    rw [show (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / q) by
      simp only [ζ, Circle.coe_exp]; congr 1; push_cast; ring]
    exact Complex.isPrimitiveRoot_exp q hq0.ne'
  have hroot : ∀ a : Circle, a ^ q = 1 → ∃ i < q, ζ ^ i = a := fun a ha => by
    obtain ⟨i, hi, he⟩ := (hprim.eq_pow_of_pow_eq_one (ξ := (a : ℂ))
      (by rw [← Circle.coe_pow, ha, Circle.coe_one]))
    exact ⟨i, hi, Circle.ext (by rw [Circle.coe_pow, he])⟩
  choose i hi hie using fun c : Δ => hroot c.1.1 (hpow _ c.2).1
  have hbij : Bijective fun c : Δ => (⟨i c, hi c⟩ : Fin q) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun c c' h => hinj ?_, by simp [hq]⟩
    show c.1.1 = c'.1.1
    rw [← hie c, ← hie c', show i c = i c' from congrArg Fin.val h]
  obtain ⟨g, hg⟩ : ∃ g : Δ, g.1.1 = ζ := by
    rcases Nat.lt_or_ge 1 q with h | h
    · obtain ⟨g, hg⟩ := hbij.2 ⟨1, h⟩
      exact ⟨g, by rw [← hie g, show i g = 1 from congrArg Fin.val hg, pow_one]⟩
    · refine ⟨1, ?_⟩
      have hq1 : q = 1 := le_antisymm h hq0
      simp only [ζ, hq1, Nat.cast_one, div_one, Circle.exp_two_pi]
      rfl
  obtain ⟨k, -, hk⟩ := hroot g.1.2 (hpow _ g.2).2
  have hgen : ∀ c : Δ, c.1.2 = c.1.1 ^ (k : ℤ) := fun c => by
    have hc : c = g ^ i c := hinj (show c.1.1 = (g ^ i c).1.1 by
      rw [SubmonoidClass.coe_pow, Prod.pow_fst, hg, hie c])
    rw [hc, SubmonoidClass.coe_pow, Prod.pow_fst, Prod.pow_snd, ← hk, hg, zpow_natCast,
      ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨q, k, hq0, fun γ hγ ⟨a, ha⟩ => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb⟩ := exists_diagonal Γ hfree hcirc hγ x₀ ha
    have hc : (a, b) ∈ Δ := ⟨γ, hγ, hb⟩
    refine ⟨a, (hpow _ hc).1, fun u v => ?_⟩
    have h2 : b = a ^ (k : ℤ) := hgen ⟨_, hc⟩
    rw [hb, h2]
  · obtain ⟨j, -, rfl⟩ := hroot a ha
    obtain ⟨γ, hγ, h⟩ := (g ^ j).2
    refine ⟨γ, hγ, fun u v => ?_⟩
    rw [h, hgen (g ^ j), show (g ^ j : Δ).1.1 = ζ ^ j by
      rw [SubmonoidClass.coe_pow, Prod.pow_fst, hg]]

end

/-- **The images of the circles in a free finite quotient of the sphere form a Seifert
fibration.** -/
theorem nonempty_seifertFibration_of_sphere_quotient [T2Space M] (hM : IsOrientableManifold M)
    (Γ : Subgroup (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) [Finite Γ]
    (hfree : ∀ γ ∈ Γ, ∀ x : ℍ[ℝ], x ≠ 0 → γ x = x → γ = 1)
    (hcirc : ∀ γ ∈ Γ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x, γ ((Complex.I : ℍ[ℝ]) * x) = s • ((Complex.I : ℍ[ℝ]) * γ x))
    {π : sphere (0 : ℍ[ℝ]) 1 → M} (hπ : Continuous π) (hopen : IsOpenMap π)
    (hsurj : Surjective π) (hfib : ∀ x y, π x = π y ↔ ∃ γ ∈ Γ, γ x = y) :
    Nonempty (SeifertFibration M) := by
  classical
  have hmove : ∀ (θ : Circle) {x y : sphere (0 : ℍ[ℝ]) 1}, π x = π y →
      ∃ η : Circle, π (turn θ x) = π (turn η y) := by
    intro θ x y hxy
    obtain ⟨γ, hγ, he⟩ := (hfib x y).1 hxy
    obtain ⟨η, hη⟩ := exists_turn_eq Γ hcirc hγ θ
    exact ⟨η, (hfib _ _).2 ⟨γ, hγ, by rw [coe_turn, coe_turn, hη, he]⟩⟩
  let r : Setoid M :=
    { r := fun a b => ∃ (x : sphere (0 : ℍ[ℝ]) 1) (θ : Circle), π x = a ∧ π (turn θ x) = b
      iseqv :=
        { refl := fun a => by
            obtain ⟨x, hx⟩ := hsurj a
            exact ⟨x, 1, hx, by rw [turn_one, hx]⟩
          symm := by
            rintro a b ⟨x, θ, hx, hy⟩
            exact ⟨turn θ x, θ⁻¹, hy, by rw [turn_turn, inv_mul_cancel, turn_one, hx]⟩
          trans := by
            rintro a b c ⟨x, θ, hx, hb⟩ ⟨y, η, hy, hc⟩
            obtain ⟨η', hη'⟩ := hmove η (hy.trans hb.symm)
            exact ⟨x, η' * θ, hx, by rw [← turn_turn, ← hη', hc]⟩ } }
  have hr : ∀ (y : sphere (0 : ℍ[ℝ]) 1) (b : M),
      r.r (π y) b ↔ ∃ θ : Circle, π (turn θ y) = b := by
    refine fun y b => ⟨?_, fun ⟨θ, h⟩ => ⟨y, θ, rfl, h⟩⟩
    rintro ⟨x, θ, hx, hb⟩
    obtain ⟨η, hη⟩ := hmove θ hx
    exact ⟨η, hη.symm.trans hb⟩
  refine ⟨SeifertFibration.ofLocalModels hM r fun m => ?_⟩
  obtain ⟨x₀, rfl⟩ := hsurj m
  obtain ⟨q, k, hq, hdiag, hroot⟩ := exists_order_twist Γ hfree hcirc x₀
  let U : sphere (0 : ℍ[ℝ]) 1 → ℂ := fun y => fstPart ((y : ℍ[ℝ]) * star (x₀ : ℍ[ℝ]))
  let V : sphere (0 : ℍ[ℝ]) 1 → ℂ := fun y => sndPart ((y : ℍ[ℝ]) * star (x₀ : ℍ[ℝ]))
  have hUc : Continuous U := continuous_fstPart.comp (by fun_prop)
  have hVc : Continuous V := continuous_sndPart.comp (by fun_prop)
  have hUV : ∀ y, join (U y) (V y) * x₀ = y := fun y => by
    rw [join_parts, mul_assoc, star_mul_sphere, mul_one]
  have hsq : ∀ y, ‖U y‖ ^ 2 + ‖V y‖ ^ 2 = 1 := fun y => by
    rw [norm_sq_parts, norm_mul, norm_star, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul,
      one_pow]
  have hUturn : ∀ θ y, U (turn θ y) = θ * U y := fun θ y => by
    simp only [U, coe_turn, mul_assoc, fstPart_mul]
  have hVturn : ∀ θ y, V (turn θ y) = θ * V y := fun θ y => by
    simp only [V, coe_turn, mul_assoc, sndPart_mul]
  have hUjoin : ∀ (y : sphere (0 : ℍ[ℝ]) 1) u v, (y : ℍ[ℝ]) = join u v * x₀ →
      U y = u ∧ V y = v := fun y u v h => by
    simp only [U, V, h, mul_assoc, mul_star_sphere, mul_one, fstPart_join, sndPart_join,
      and_self]
  -- a tube which the other elements move off itself
  have hsep : ∀ γ : Γ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y y' : sphere (0 : ℍ[ℝ]) 1, γ.1 y = y' →
      ‖V y‖ ≤ ε → ‖V y'‖ ≤ ε → ∃ a : Circle, γ.1 x₀ = ((a : ℂ) : ℍ[ℝ]) * x₀ := by
    intro γ
    by_cases hH : ∃ a : Circle, γ.1 x₀ = ((a : ℂ) : ℍ[ℝ]) * x₀
    · exact Filter.Eventually.of_forall fun ε y y' _ _ _ => hH
    let G : sphere (0 : ℍ[ℝ]) 1 → sphere (0 : ℍ[ℝ]) 1 := fun y =>
      ⟨γ.1 y, by rw [mem_sphere_zero_iff_norm, γ.1.norm_map, norm_eq_of_mem_sphere]⟩
    have hG : Continuous G := (γ.1.continuous.comp continuous_subtype_val).subtype_mk _
    have hpos : ∀ y, 0 < max ‖V y‖ ‖V (G y)‖ := fun y => by
      by_contra hle
      rw [not_lt, max_le_iff] at hle
      have h0 : ∀ z, ‖V z‖ ≤ 0 → ∃ c : Circle, z = turn c x₀ := fun z hz => by
        have hz' : V z = 0 := norm_le_zero_iff.1 hz
        have hu : ‖U z‖ = 1 := by
          have := hsq z
          rwa [hz', norm_zero, zero_pow two_ne_zero, add_zero,
            pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
        refine ⟨⟨U z, mem_sphere_zero_iff_norm.2 hu⟩, Subtype.ext ?_⟩
        show (z : ℍ[ℝ]) = ((U z : ℂ) : ℍ[ℝ]) * x₀
        conv_lhs => rw [← hUV z, hz', join_zero]
      obtain ⟨c, rfl⟩ := h0 y hle.1
      obtain ⟨c', hc'⟩ := h0 _ hle.2
      obtain ⟨η, hη⟩ := exists_turn_eq Γ hcirc γ.2 c
      refine hH ⟨η⁻¹ * c', ?_⟩
      have e : ((η : ℂ) : ℍ[ℝ]) * γ.1 x₀ = ((c' : ℂ) : ℍ[ℝ]) * x₀ := by
        rw [← hη, ← coe_turn]
        exact congrArg Subtype.val hc'
      rw [Circle.coe_mul, Quaternion.coeComplex_mul, mul_assoc, ← e, ← mul_assoc,
        ← Quaternion.coeComplex_mul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
        Quaternion.coeComplex_one, one_mul]
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y => max ‖V y‖ ‖V (G y)‖)
      ((hVc.norm.max (hVc.comp hG).norm).continuousOn)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hpos y₀))] with ε hε y y' he h1 h2
    exfalso
    obtain rfl : G y = y' := Subtype.ext he
    exact absurd ((hy₀ (mem_univ y)).trans (max_le h1 h2)) (not_le.2 hε)
  obtain ⟨ε, hkey, hε0, hε1⟩ := ((Filter.eventually_all.2 hsep).and
    ((eventually_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
  replace hε0 : 0 < ε := hε0
  replace hε1 : ε < 1 / 2 := hε1
  let T : Set (sphere (0 : ℍ[ℝ]) 1) := {y | ‖V y‖ ≤ ε}
  have : CompactSpace T :=
    isCompact_iff_compactSpace.1 (isClosed_le hVc.norm continuous_const).isCompact
  have hU0 : ∀ y : T, U y.1 ≠ 0 := fun y h => by
    have h1 := hsq y.1
    have h2 : ‖V y.1‖ ≤ ε := y.2
    rw [h, norm_zero] at h1
    nlinarith [norm_nonneg (V y.1)]
  let S : T → Circle := fun y =>
    ⟨U y.1 / (‖U y.1‖ : ℝ), by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hU0 y))]⟩
  have hSc : Continuous S := by
    refine Continuous.subtype_mk ((hUc.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (hUc.comp continuous_subtype_val).norm)
      fun y => ?_) _
    simpa using hU0 y
  have hSU : ∀ y : T, U y.1 = (‖U y.1‖ : ℝ) * (S y : ℂ) := fun y => by
    show U y.1 = _ * (U y.1 / (‖U y.1‖ : ℝ))
    rw [mul_div_cancel₀]
    simpa using hU0 y
  have hSmul : ∀ (y y' : T) (a : Circle), U y'.1 = a * U y.1 → S y' = a * S y := fun y y' a h => by
    refine Circle.ext ?_
    show U y'.1 / (‖U y'.1‖ : ℝ) = a * (U y.1 / (‖U y.1‖ : ℝ))
    rw [h, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  let F : T → closedBall (0 : ℂ) 1 × Circle := fun y =>
    (⟨((ε : ℂ))⁻¹ * (((S y ^ k)⁻¹ : Circle) : ℂ) * V y.1, by
      rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_inv, Complex.norm_real, Circle.norm_coe,
        mul_one, Real.norm_of_nonneg hε0.le, inv_mul_le_one₀ hε0]
      exact y.2⟩, S y ^ q)
  have hFc : Continuous F := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (hSc.pow q)
    exact (continuous_const.mul (continuous_subtype_val.comp ((hSc.zpow k).inv))).mul
      (hVc.comp continuous_subtype_val)
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  -- the tube over the model is the quotient by the elements keeping the circle
  have hFeq : ∀ y y' : T, F y = F y' ↔ π y.1 = π y'.1 := by
    intro y y'
    constructor
    · intro h
      have hw : S y ^ q = S y' ^ q := congrArg Prod.snd h
      set a : Circle := S y' * (S y)⁻¹ with ha
      obtain ⟨γ, hγ, hγv⟩ := hroot a (by rw [ha, mul_pow, inv_pow, hw, mul_inv_cancel])
      have hV : V y'.1 = ((a ^ k : Circle) : ℂ) * V y.1 := by
        have h1 : ((ε : ℂ))⁻¹ * (((S y ^ k)⁻¹ : Circle) : ℂ) * V y.1 =
            ((ε : ℂ))⁻¹ * (((S y' ^ k)⁻¹ : Circle) : ℂ) * V y'.1 :=
          congrArg (fun z => ((z.1 : closedBall (0 : ℂ) 1) : ℂ)) h
        rw [mul_assoc, mul_assoc] at h1
        have h2 := congrArg (((S y' ^ k : Circle) : ℂ) * ·) (mul_left_cancel₀ (inv_ne_zero hε') h1)
        simp only [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul] at h2
        rw [← h2, ha, mul_zpow, inv_zpow]
      have hn : ‖U y'.1‖ = ‖U y.1‖ := by
        have h1 := hsq y.1
        have h2 := hsq y'.1
        rw [hV, norm_mul, Circle.norm_coe, one_mul] at h2
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
      have hUa : U y'.1 = (a : ℂ) * U y.1 := by
        rw [hSU y', hSU y, hn, mul_left_comm, ← Circle.coe_mul, ha, inv_mul_cancel_right]
      refine (hfib _ _).2 ⟨γ, hγ, ?_⟩
      rw [← hUV y.1, hγv, ← hUa, ← hV, hUV]
    · intro h
      obtain ⟨γ, hγ, he⟩ := (hfib _ _).1 h
      obtain ⟨a, ha1, hv⟩ := hdiag γ hγ (hkey ⟨γ, hγ⟩ y.1 y'.1 he y.2 y'.2)
      obtain ⟨hU', hV'⟩ := hUjoin y'.1 _ _
        (by rw [← hv (U y.1) (V y.1), hUV]; exact he.symm)
      have hS := hSmul y y' a hU'
      refine Prod.ext (Subtype.ext ?_) ?_
      · show _ * (((S y ^ k)⁻¹ : Circle) : ℂ) * V y.1 = _ * (((S y' ^ k)⁻¹ : Circle) : ℂ) * V y'.1
        rw [mul_assoc, mul_assoc, hV', ← mul_assoc (((S y' ^ k)⁻¹ : Circle) : ℂ), ← Circle.coe_mul,
          hS, mul_zpow, mul_inv, inv_mul_cancel_comm]
      · show S y ^ q = S y' ^ q
        rw [hS, mul_pow, ha1, one_mul]
  have hFturn : ∀ (y : T) (θ : Circle) (hy : turn θ y.1 ∈ T), ((F ⟨_, hy⟩).1 : ℂ) =
      ((θ ^ (1 - k) : Circle) : ℂ) * ((F y).1 : ℂ) ∧
        (F ⟨_, hy⟩).2 = θ ^ (q : ℤ) * (F y).2 := by
    intro y θ hy
    have hS := hSmul y ⟨_, hy⟩ θ (hUturn θ y.1)
    refine ⟨?_, ?_⟩
    · show _ * (((S ⟨_, hy⟩ ^ k)⁻¹ : Circle) : ℂ) * V (turn θ y.1) = _
      rw [hS, hVturn, mul_zpow, mul_inv, zpow_sub, zpow_one, Circle.coe_mul, Circle.coe_mul]
      show _ = _ * (((ε : ℂ))⁻¹ * (((S y ^ k)⁻¹ : Circle) : ℂ) * V y.1)
      ring
    · show S ⟨_, hy⟩ ^ q = _
      rw [hS, mul_pow, zpow_natCast]
  have hFsurj : Surjective F := by
    rintro ⟨ζ, w⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    let s : Circle := Circle.exp (t / q)
    let v : ℂ := (ε : ℂ) * ((s ^ k : Circle) : ℂ) * ζ
    have hv : ‖v‖ ≤ ε := by
      rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.1 ζ.2)
    have hv1 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    let u : ℂ := (√(1 - ‖v‖ ^ 2) : ℝ) * (s : ℂ)
    have hu : ‖u‖ = √(1 - ‖v‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hn : ‖join u v * (x₀ : ℍ[ℝ])‖ = 1 := by
      rw [norm_mul, norm_eq_of_mem_sphere, mul_one,
        ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_sq_parts, fstPart_join,
        sndPart_join, hu, Real.sq_sqrt hv1.le]
      ring
    let y₁ : sphere (0 : ℍ[ℝ]) 1 := ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
    obtain ⟨hU₁, hV₁⟩ := hUjoin y₁ u v rfl
    refine ⟨⟨y₁, show ‖V y₁‖ ≤ ε by rw [hV₁]; exact hv⟩, ?_⟩
    have hS : S ⟨y₁, show ‖V y₁‖ ≤ ε by rw [hV₁]; exact hv⟩ = s := by
      refine Circle.ext ?_
      show U y₁ / (‖U y₁‖ : ℝ) = (s : ℂ)
      rw [hU₁, hu]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv1).ne')
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((ε : ℂ))⁻¹ * (((S _ ^ k)⁻¹ : Circle) : ℂ) * V y₁ = (ζ : ℂ)
      rw [hS, hV₁, Circle.coe_inv]
      show ((ε : ℂ))⁻¹ * ((s ^ k : Circle) : ℂ)⁻¹ * ((ε : ℂ) * ((s ^ k : Circle) : ℂ) * ζ) = _
      field_simp
    · show S _ ^ q = Circle.exp t
      rw [hS, ← Circle.exp_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne')]
  have hquot : IsQuotientMap F := hFc.isClosedMap.isQuotientMap hFc hFsurj
  let N : Set M := π '' T
  let g : closedBall (0 : ℂ) 1 × Circle → N := fun p =>
    ⟨π (surjInv hFsurj p).1, mem_image_of_mem π (surjInv hFsurj p).2⟩
  have hgF : ∀ y : T, g (F y) = ⟨π y.1, mem_image_of_mem π y.2⟩ := fun y =>
    Subtype.ext ((hFeq _ y).1 (surjInv_eq hFsurj _))
  have hg : Continuous g := by
    rw [hquot.continuous_iff, show g ∘ F = fun y : T => (⟨π y.1, mem_image_of_mem π y.2⟩ : N) from
      funext hgF]
    exact (hπ.comp continuous_subtype_val).subtype_mk _
  have hgb : Bijective g := by
    refine ⟨fun p p' h => ?_, fun n => ?_⟩
    · rw [← surjInv_eq hFsurj p, ← surjInv_eq hFsurj p']
      exact (hFeq _ _).2 (congrArg Subtype.val h)
    · obtain ⟨y, hy, hyn⟩ := n.2
      exact ⟨F ⟨y, hy⟩, (hgF _).trans (Subtype.ext hyn)⟩
  let e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg).symm
  have he : ∀ y : T, e ⟨π y.1, mem_image_of_mem π y.2⟩ = F y := fun y => by
    rw [← hgF y]
    exact Homeomorph.symm_apply_apply
      (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg) (F y)
  have hmemT : ∀ (θ : Circle) (y : T), turn θ y.1 ∈ T := fun θ y => by
    show ‖V (turn θ y.1)‖ ≤ ε
    rw [hVturn, norm_mul, Circle.norm_coe, one_mul]
    exact y.2
  set d : ℤ := ((Int.gcd (1 - k) q : ℕ) : ℤ) with hd
  have hd0 : d ≠ 0 := Int.natCast_ne_zero.2 fun h => hq.ne'
    (by exact_mod_cast (Int.gcd_eq_zero_iff.1 h).2)
  obtain ⟨p', hp'⟩ := Int.gcd_dvd_left (1 - k) (q : ℤ)
  obtain ⟨q', hq'⟩ := Int.gcd_dvd_right (1 - k) (q : ℤ)
  rw [← hd] at hp' hq'
  have hcop : IsCoprime p' q' := by
    obtain ⟨a, b, hab⟩ := exists_gcd_eq_mul_add_mul (1 - k) (q : ℤ)
    refine ⟨a, b, mul_left_cancel₀ hd0 ?_⟩
    rw [show (GCDMonoid.gcd (1 - k) (q : ℤ)) = d from Int.coe_gcd _ _ ▸ rfl, hp', hq'] at hab
    linear_combination -hab
  refine ⟨N, p', q', e, ?_, ?_, hcop, ?_, ?_⟩
  · rw [mem_nhdsSet_iff_exists]
    refine ⟨π '' {y | ‖V y‖ < ε}, hopen _ (isOpen_lt hVc.norm continuous_const),
      fun b hb => ?_, image_mono fun y hy => le_of_lt (show ‖V y‖ < ε from hy)⟩
    obtain ⟨θ, hθ⟩ := (hr x₀ b).1 (r.symm hb)
    refine ⟨turn θ x₀, ?_, hθ⟩
    show ‖V (turn θ x₀)‖ < ε
    rw [hVturn, show V x₀ = 0 by
      show sndPart ((x₀ : ℍ[ℝ]) * star (x₀ : ℍ[ℝ])) = 0
      rw [mul_star_sphere]; rfl, mul_zero, norm_zero]
    exact hε0
  · rintro _ ⟨y, hy, rfl⟩ b hb
    obtain ⟨θ, rfl⟩ := (hr y b).1 hb
    exact mem_image_of_mem π (hmemT θ ⟨y, hy⟩)
  · rintro rfl
    rw [mul_zero] at hq'
    exact hq.ne' (by exact_mod_cast hq')
  · rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩
    rw [he ⟨y, hy⟩, he ⟨y', hy'⟩, ← fibredSolidTorus_mul_left hd0, ← hp', ← hq']
    constructor
    · intro h
      obtain ⟨θ, hθ⟩ := (hr y _).1 h
      have hF := (hFeq ⟨_, hmemT θ ⟨y, hy⟩⟩ ⟨y', hy'⟩).2 hθ
      exact ⟨θ, by rw [← hF]; exact (hFturn ⟨y, hy⟩ θ _).1,
        by rw [← hF]; exact (hFturn ⟨y, hy⟩ θ _).2⟩
    · rintro ⟨θ, h1, h2⟩
      refine (hr y _).2 ⟨θ, (hFeq ⟨_, hmemT θ ⟨y, hy⟩⟩ ⟨y', hy'⟩).1 (Prod.ext (Subtype.ext ?_) ?_)⟩
      · exact (hFturn ⟨y, hy⟩ θ _).1.trans h1.symm
      · exact (hFturn ⟨y, hy⟩ θ _).2.trans h2.symm

end Manifold3.SphereCircles

end
