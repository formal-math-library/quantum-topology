/-
Untwisting a homeomorphism of the circle, and a change of coordinates of the torus.
-/
import Canon.Lemmas.Topology.CircleDegree

/-!
# Untwisting circle homeomorphisms and straightening a coordinate on the torus

Two lemmas about the circle that rest on the degree alone.

* `Circle.exists_untwist`: a homeomorphism `θ` of the circle of degree `1` is joined to the
  identity through bijections of the circle; packaged as a self-bijection of the cylinder
  `Circle × [0, 1]` that is the identity on the bottom circle and undoes `θ` on the top circle.
* `Circle.exists_homeomorph_torus_snd_eq_exp`: for every loop on the torus there is an
  automorphism of the torus after which the second coordinate of the loop lifts to the real line.
-/

open Topology Set

/-- In a commutative group, a product of powers of two monomials in `z` and `w` is again such a
monomial, with the exponents combined as for a product of integer matrices. -/
theorem mul_zpow_mul_mul_zpow {G : Type*} [CommGroup G] (z w : G) (a b c d m n : ℤ) :
    (z ^ a * w ^ b) ^ m * (z ^ c * w ^ d) ^ n = z ^ (a * m + c * n) * w ^ (b * m + d * n) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, zpow_add, zpow_add,
    mul_mul_mul_comm]

/-- For two integers `a`, `b` there is an integer matrix of determinant `1` whose second row
`(p, q)` is orthogonal to `(a, b)`. -/
theorem Int.exists_unimodular_row (a b : ℤ) :
    ∃ u v p q : ℤ, u * q - v * p = 1 ∧ p * a + q * b = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1, 0, 0, 1, by norm_num, by simp [h.1, h.2]⟩
  · have hd : (Int.gcd a b : ℤ) ≠ 0 := by
      intro h0
      have h0' : Int.gcd a b = 0 := by exact_mod_cast h0
      exact h (Int.gcd_eq_zero_iff.1 h0')
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    have hbez := Int.gcd_eq_gcd_ab a b
    refine ⟨Int.gcdA a b, Int.gcdB a b, -b', a', ?_, ?_⟩
    · have h1 : (Int.gcd a b : ℤ) * (Int.gcdA a b * a' - Int.gcdB a b * -b') =
          (Int.gcd a b : ℤ) * 1 := by
        calc (Int.gcd a b : ℤ) * (Int.gcdA a b * a' - Int.gcdB a b * -b')
            = ((Int.gcd a b : ℤ) * a') * Int.gcdA a b +
                ((Int.gcd a b : ℤ) * b') * Int.gcdB a b := by ring
          _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← ha', ← hb']
          _ = (Int.gcd a b : ℤ) * 1 := by rw [← hbez, mul_one]
      exact mul_left_cancel₀ hd h1
    · calc -b' * a + a' * b = -b' * ((Int.gcd a b : ℤ) * a') + a' * ((Int.gcd a b : ℤ) * b') := by
            rw [← ha', ← hb']
        _ = 0 := by ring

namespace Circle

/-- A homeomorphism of the circle of degree `1` has a continuous, strictly increasing lift to the
real line that commutes with the translations by the integer multiples of `2π`. -/
theorem exists_strictMono_lift (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ (∀ t, Circle.exp (F t) = θ (Circle.exp t)) ∧
      ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * Real.pi)) = F t + k * (2 * Real.pi) := by
  obtain ⟨F, hF⟩ := exists_lift (θ : C(Circle, Circle))
  have hF' : ∀ t, Circle.exp (F t) = θ (Circle.exp t) := hF
  have hshift : ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * Real.pi)) = F t + k * (2 * Real.pi) := by
    intro t k
    have := lift_add_int_mul F.continuous hF t k
    rw [hθ] at this
    simpa using this
  have hinj : Function.Injective F := by
    intro x y hxy
    have h1 : θ (Circle.exp x) = θ (Circle.exp y) := by rw [← hF', ← hF', hxy]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (θ.injective h1)
    have h2 := hshift y m
    rw [← hm, hxy] at h2
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h3 : (m : ℝ) = 0 := by
      have : (m : ℝ) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hpi.ne'
    rw [hm, h3]
    simp
  refine ⟨F, F.continuous, ?_, hF', hshift⟩
  rcases F.continuous.strictMono_of_inj hinj with h | h
  · exact h
  · exfalso
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := hshift 0 1
    have h2 : F (0 + ((1 : ℤ) : ℝ) * (2 * Real.pi)) < F 0 := h (by simpa using hpi)
    rw [h1] at h2
    simp at h2
    linarith

/-- A continuous function of the real line that commutes with the translations by the integer
multiples of `2π` is onto. -/
theorem surjective_of_add_int_mul_two_pi {G : ℝ → ℝ} (hG : Continuous G)
    (hshift : ∀ (t : ℝ) (k : ℤ), G (t + k * (2 * Real.pi)) = G t + k * (2 * Real.pi)) :
    Function.Surjective G := by
  intro y
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (|y - G 0| / (2 * Real.pi))
  have hk' : |y - G 0| < k * (2 * Real.pi) := by
    rwa [div_lt_iff₀ hpi] at hk
  have h1 := hshift 0 (k : ℤ)
  have h2 := hshift 0 (-(k : ℤ))
  simp only [zero_add, Int.cast_natCast, Int.cast_neg] at h1 h2
  have hab : -(k : ℝ) * (2 * Real.pi) ≤ k * (2 * Real.pi) := by
    have : (0 : ℝ) ≤ k * (2 * Real.pi) := by positivity
    linarith
  have hy : y ∈ Icc (G (-(k : ℝ) * (2 * Real.pi))) (G (k * (2 * Real.pi))) := by
    rw [h1, h2]
    have := abs_lt.1 hk'
    constructor <;> linarith [this.1, this.2]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hG.continuousOn hy
  exact ⟨x, hx⟩

/-- The map `(x, s) ↦ (Circle.exp x, s)` from the plane onto the cylinder is a quotient map. -/
theorem isQuotientMap_prodMap_exp_id :
    IsQuotientMap (Prod.map Circle.exp id : ℝ × ℝ → Circle × ℝ) := by
  have h1 : IsOpenMap (Prod.map Circle.exp id : ℝ × ℝ → Circle × ℝ) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  exact h1.isQuotientMap (Circle.exp.continuous.prodMap continuous_id)
    (Circle.exp_surjective.prodMap Function.surjective_id)

/-- **Untwisting a circle homeomorphism of degree one.**  Let `θ` be a homeomorphism of the circle
of degree `1`.  Then there is a map `Θ` of the cylinder `Circle × ℝ` that restricts to a continuous
bijection of the compact cylinder `Circle × [0, 1]` onto itself, is the identity on the bottom
circle `Circle × {0}`, and sends `(θ ζ, 1)` to `(ζ, 1)` on the top circle.

The map is the inverse of `(ζ, s) ↦ (θ_s ζ, s)`, where `θ_s` is covered by the convex combination
`(1 - s) x + s F x` of the identity and the strictly increasing lift `F` of `θ`. -/
theorem exists_untwist (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ Θ : Circle × ℝ → Circle × ℝ, ContinuousOn Θ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Set.InjOn Θ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      Θ '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (∀ ζ, Θ (ζ, 0) = (ζ, 0)) ∧ ∀ ζ, Θ (θ ζ, 1) = (ζ, 1) := by
  classical
  obtain ⟨F, hFc, hFm, hF, hshift⟩ := exists_strictMono_lift θ hθ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the interpolation between the identity and the lift
  set G : ℝ → ℝ → ℝ := fun s x => (1 - s) * x + s * F x with hG
  have hGshift : ∀ (s t : ℝ) (k : ℤ), G s (t + k * (2 * Real.pi)) = G s t + k * (2 * Real.pi) := by
    intro s t k
    simp only [hG, hshift]
    ring
  have hGc : ∀ s, Continuous (G s) := fun s => by
    simp only [hG]
    fun_prop
  have hGm : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (G s) := by
    intro s hs x y hxy
    have h1 := hFm hxy
    simp only [hG]
    rcases le_or_gt s (1 / 2) with h | h
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1.le), hs.1, hs.2]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hxy.le), hs.1, hs.2]
  -- the map of the cylinder and the map of the plane that covers it
  set Ψ : ℝ × ℝ → Circle × ℝ := fun p => (Circle.exp (G p.2 p.1), p.2) with hΨ
  set Φ : Circle × ℝ → Circle × ℝ :=
    fun q => (Circle.exp (G q.2 (Complex.arg (q.1 : ℂ))), q.2) with hΦ
  have hΨc : Continuous Ψ := by
    simp only [hΨ, hG]
    fun_prop
  have hΦΨ : ∀ x s : ℝ, Φ (Circle.exp x, s) = Ψ (x, s) := by
    intro x s
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp x))
    simp only [hΦ, hΨ, Prod.mk.injEq, and_true]
    rw [hm, hGshift, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hΦc : Continuous Φ := by
    rw [isQuotientMap_prodMap_exp_id.continuous_iff]
    have : Φ ∘ Prod.map Circle.exp id = Ψ := by
      funext p
      exact hΦΨ p.1 p.2
    rw [this]
    exact hΨc
  set K : Set (Circle × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hmaps : MapsTo Φ K K := by
    rintro ⟨ζ, s⟩ ⟨-, hs⟩
    exact ⟨mem_univ _, hs⟩
  have hinj : InjOn Φ K := by
    rintro ⟨ζ, s⟩ ⟨-, hs⟩ ⟨ζ', s'⟩ - h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    rw [← hGshift] at hm
    have h2 := (hGm s hs).injective hm
    have h3 : ζ = ζ' := by
      rw [← Circle.exp_arg ζ, ← Circle.exp_arg ζ', h2, Circle.exp_add,
        Circle.exp_int_mul_two_pi, mul_one]
    rw [h3]
  have hsurj : SurjOn Φ K K := by
    rintro ⟨η, s⟩ ⟨-, hs⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective η
    obtain ⟨x, hx⟩ := surjective_of_add_int_mul_two_pi (hGc s) (hGshift s) y
    refine ⟨(Circle.exp x, s), ⟨mem_univ _, hs⟩, ?_⟩
    rw [hΦΨ]
    simp only [hΨ, hx]
  have hbij : BijOn Φ K K := ⟨hmaps, hinj, hsurj⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let e : K ≃ K := hbij.equiv Φ
  have hec : Continuous e := by
    refine Continuous.subtype_mk (hΦc.comp continuous_subtype_val) _
  let E : K ≃ₜ K := hec.homeoOfEquivCompactToT2
  have hE : ∀ q : K, Φ (E.symm q : Circle × ℝ) = q := by
    intro q
    have := E.apply_symm_apply q
    exact congrArg Subtype.val this
  have hE' : ∀ (q : Circle × ℝ) (hq : q ∈ K) (hq' : Φ q ∈ K),
      (E.symm ⟨Φ q, hq'⟩ : Circle × ℝ) = q := by
    intro q hq hq'
    have : E ⟨q, hq⟩ = ⟨Φ q, hq'⟩ := rfl
    rw [← this, E.symm_apply_apply]
  refine ⟨fun p => if h : p ∈ K then (E.symm ⟨p, h⟩ : Circle × ℝ) else p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun p => if h : p ∈ K then (E.symm ⟨p, h⟩ : Circle × ℝ) else p) =
        fun q : K => (E.symm q : Circle × ℝ) := by
      funext q
      simp [Set.domRestrict, q.2]
    rw [this]
    exact continuous_subtype_val.comp E.symm.continuous
  · intro p hp p' hp' h
    simp only [dif_pos hp, dif_pos hp'] at h
    have := E.symm.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simp only [dif_pos hq]
      exact (E.symm ⟨q, hq⟩).2
    · intro hp
      refine ⟨Φ p, hmaps hp, ?_⟩
      simp only [dif_pos (hmaps hp)]
      exact hE' p hp (hmaps hp)
  · intro ζ
    have h0 : ((ζ, 0) : Circle × ℝ) ∈ K := ⟨mem_univ _, by simp⟩
    have h1 : Φ (ζ, 0) = (ζ, 0) := by
      simp [hΦ, hG, Circle.exp_arg]
    simp only [dif_pos h0]
    have := hE' (ζ, 0) h0 (hmaps h0)
    simpa [h1] using this
  · intro ζ
    have h0 : ((ζ, 1) : Circle × ℝ) ∈ K := ⟨mem_univ _, by simp⟩
    have h1 : Φ (ζ, 1) = (θ ζ, 1) := by
      simp [hΦ, hG, hF, Circle.exp_arg]
    have h2 : ((θ ζ, 1) : Circle × ℝ) ∈ K := ⟨mem_univ _, by simp⟩
    simp only [dif_pos h2]
    have := hE' (ζ, 1) h0 (hmaps h0)
    simpa [h1] using this

/-- An integer matrix of determinant `u * q - v * p = 1` gives an automorphism
`(z, w) ↦ (z ^ u * w ^ v, z ^ p * w ^ q)` of the torus. -/
theorem exists_homeomorph_torus_of_det_eq_one (u v p q : ℤ) (h : u * q - v * p = 1) :
    ∃ A : Circle × Circle ≃ₜ Circle × Circle,
      ∀ x, A x = (x.1 ^ u * x.2 ^ v, x.1 ^ p * x.2 ^ q) := by
  refine ⟨{ toFun := fun x => (x.1 ^ u * x.2 ^ v, x.1 ^ p * x.2 ^ q)
            invFun := fun x => (x.1 ^ q * x.2 ^ (-v), x.1 ^ (-p) * x.2 ^ u)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun x => rfl⟩
  · intro x
    have h1 : u * q + p * -v = 1 := by linarith
    have h2 : v * q + q * -v = 0 := by ring
    have h3 : u * -p + p * u = 0 := by ring
    have h4 : v * -p + q * u = 1 := by linarith
    ext1
    · simp only [mul_zpow_mul_mul_zpow, h1, h2, zpow_one, zpow_zero, mul_one]
    · simp only [mul_zpow_mul_mul_zpow, h3, h4, zpow_one, zpow_zero, one_mul]
  · intro x
    have h1 : q * u + -p * v = 1 := by linarith
    have h2 : -v * u + u * v = 0 := by ring
    have h3 : q * p + -p * q = 0 := by ring
    have h4 : -v * p + u * q = 1 := by linarith
    ext1
    · simp only [mul_zpow_mul_mul_zpow, h1, h2, zpow_one, zpow_zero, mul_one]
    · simp only [mul_zpow_mul_mul_zpow, h3, h4, zpow_one, zpow_zero, one_mul]

/-- **Straightening the second coordinate of a loop on the torus.**  For every continuous loop
`γ` on the torus `Circle × Circle` there is a homeomorphism `A` of the torus such that the second
coordinate of `A ∘ γ` is the exponential of a continuous real function: it has degree `0`.

The homeomorphism is the automorphism given by an integer matrix of determinant `1` whose second
row is orthogonal to the pair of degrees of the two coordinates of `γ`. -/
theorem exists_homeomorph_torus_snd_eq_exp {γ : Circle → Circle × Circle} (hγ : Continuous γ) :
    ∃ (A : Circle × Circle ≃ₜ Circle × Circle) (φ : Circle → ℝ), Continuous φ ∧
      ∀ ζ, (A (γ ζ)).2 = Circle.exp (φ ζ) := by
  let γ₁ : C(Circle, Circle) := ⟨fun ζ => (γ ζ).1, by fun_prop⟩
  let γ₂ : C(Circle, Circle) := ⟨fun ζ => (γ ζ).2, by fun_prop⟩
  obtain ⟨u, v, p, q, hdet, horth⟩ := Int.exists_unimodular_row (degree γ₁) (degree γ₂)
  have hdeg := degree_zpow_mul_zpow γ₁ γ₂ p q
  rw [horth] at hdeg
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero hdeg
  obtain ⟨A, hA⟩ := exists_homeomorph_torus_of_det_eq_one u v p q hdet
  refine ⟨A, φ, φ.continuous, fun ζ => ?_⟩
  rw [hA]
  exact hφ ζ

end Circle
