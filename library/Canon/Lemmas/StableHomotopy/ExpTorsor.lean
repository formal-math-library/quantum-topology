import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Torsors with involution and the fibres of the exponential

The fibre of `exp : ℂ → ℂˣ` over a real number `r ≠ 0` is a torsor under the group
`ℤ(1) = ker exp = 2πiℤ`, and complex conjugation is an involution of it that turns the action of
a period into the action of its negative. For `r > 0` the involution has exactly one fixed point,
the real logarithm of `r`; for `r < 0` it has none.

The lemmas here are stated for a group `K` with a homomorphism `d : K →* M` to a group `M`, a
subset `L` of `M` that is stable under left multiplication by the image of `d`, and a self-map
`θ` of `M` that preserves `L`: an isomorphism of `L` with a fibre of the exponential is an
injective homomorphism `κ : K →* Multiplicative ℂ` onto the periods together with a map
`e : M → ℂ` that is a bijection from `L` to the fibre, with `e (d a * x) = κ a + e x` and
`e (θ x) = conj (e x)`.
-/

open Complex

namespace Complex

/-- Complex conjugation negates the periods of the exponential. -/
theorem conj_eq_neg_of_exp_eq_one {ζ : ℂ} (h : exp ζ = 1) : (starRingEnd ℂ) ζ = -ζ := by
  obtain ⟨n, rfl⟩ := exp_eq_one_iff.1 h
  simp [map_ofNat]

/-- A real number whose exponential is the positive real number `r` is the logarithm of `r`:
the fibre of the exponential over `r` has exactly one real point. -/
theorem eq_log_of_conj_eq_of_exp_eq {r : ℝ} {z : ℂ} (hz : (starRingEnd ℂ) z = z)
    (hr : exp z = r) : z = Real.log r := by
  obtain ⟨t, rfl⟩ := conj_eq_iff_real.1 hz
  rw [← ofReal_exp, ofReal_inj] at hr
  rw [← hr, Real.log_exp]

/-- A fibre of the exponential over a negative real number has no real point. -/
theorem conj_ne_of_exp_eq_of_neg {r : ℝ} (hr : r < 0) {z : ℂ} (hz : exp z = r) :
    (starRingEnd ℂ) z ≠ z := fun h => by
  obtain ⟨t, rfl⟩ := conj_eq_iff_real.1 h
  rw [← ofReal_exp, ofReal_inj] at hz
  exact absurd (Real.exp_pos t) (by rw [hz]; exact not_lt.2 hr.le)

section Fixed

variable {M : Type*} {θ : M → M} {L : Set M}

/-- In a torsor with involution that is isomorphic to the fibre of the exponential over a
positive real number, with complex conjugation, the involution has exactly one fixed point. -/
theorem existsUnique_fixed_of_bijOn_exp_fiber {r : ℝ} (hr : 0 < r) {e : M → ℂ}
    (he : Set.BijOn e L {z | exp z = r})
    (hθ : ∀ x ∈ L, θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) :
    ∃! x, x ∈ L ∧ θ x = x := by
  have hlog : exp (Real.log r : ℂ) = r := by rw [← ofReal_exp, Real.exp_log hr]
  obtain ⟨x, hx, hex⟩ := he.surjOn hlog
  refine ⟨x, ⟨hx, he.injOn (hθ x hx).1 hx ?_⟩, fun y hy => he.injOn hy.1 hx ?_⟩
  · rw [(hθ x hx).2, hex, conj_ofReal]
  · have h1 : (starRingEnd ℂ) (e y) = e y := by rw [← (hθ y hy.1).2, hy.2]
    rw [hex]
    exact eq_log_of_conj_eq_of_exp_eq h1 (he.mapsTo hy.1)

/-- In a torsor with involution that is isomorphic to the fibre of the exponential over a
negative real number, with complex conjugation, the involution has no fixed point. -/
theorem ne_of_bijOn_exp_fiber_of_neg {r : ℝ} (hr : r < 0) {e : M → ℂ}
    (he : Set.MapsTo e L {z | exp z = r})
    (hθ : ∀ x ∈ L, e (θ x) = (starRingEnd ℂ) (e x)) {x : M} (hx : x ∈ L) : θ x ≠ x := fun h =>
  conj_ne_of_exp_eq_of_neg hr (he hx) (by rw [← hθ x hx, h])

end Fixed

section Torsor

variable {K M : Type*} [Group K] [Group M] (d : K →* M) (θ : M → M) (L : Set M)

/-- A torsor with a point that the involution fixes is isomorphic to the fibre of the exponential
over any positive real number, with complex conjugation: if `κ` identifies `K` with the periods
of the exponential, `K` acts freely through `d`, the set `L` is the orbit of `x₀`, and `θ` sends
`d a * x₀` to `d a⁻¹ * x₀`, then for every `r > 0` there is a bijection `e` from `L` to the
fibre over `r` that carries the action of `K` to the translations by the periods and `θ` to
complex conjugation. -/
theorem exists_bijOn_exp_fiber_of_fixed (hd : Function.Injective d)
    (κ : K →* Multiplicative ℂ) (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1}) (x₀ : M)
    (hL : ∀ x, x ∈ L ↔ ∃ a, d a * x₀ = x) (hθ : ∀ a : K, θ (d a * x₀) = d a⁻¹ * x₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ e : M → ℂ, Set.BijOn e L {z | exp z = r} ∧
      ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
        ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x := by
  classical
  have hper (a : K) : exp (Multiplicative.toAdd (κ a)) = 1 := by
    have : κ a ∈ {ζ : Multiplicative ℂ | exp (Multiplicative.toAdd ζ) = 1} := hκr ▸ ⟨a, rfl⟩
    exact this
  have hlog : exp (Real.log r : ℂ) = r := by rw [← ofReal_exp, Real.exp_log hr]
  let e : M → ℂ := fun x =>
    if h : ∃ a, d a * x₀ = x then Multiplicative.toAdd (κ h.choose) + Real.log r else 0
  have he (a : K) : e (d a * x₀) = Multiplicative.toAdd (κ a) + Real.log r := by
    have h : ∃ b, d b * x₀ = d a * x₀ := ⟨a, rfl⟩
    have hb : h.choose = a := hd (mul_right_cancel h.choose_spec)
    simp only [e, dif_pos h, hb]
  refine ⟨e, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    change exp (e (d a * x₀)) = r
    rw [he, exp_add, hper, one_mul, hlog]
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    obtain ⟨b, rfl⟩ := (hL y).1 hy
    rw [he, he, add_left_inj] at hxy
    rw [hκ (Multiplicative.toAdd.injective hxy)]
  · have h1 : exp (z - Real.log r) = 1 := by
      have hz' : exp z = r := hz
      rw [exp_sub, hz', hlog, div_self (ofReal_ne_zero.2 hr.ne')]
    obtain ⟨a, ha⟩ : Multiplicative.ofAdd (z - Real.log r) ∈ Set.range κ := by
      rw [hκr]
      exact h1
    refine ⟨d a * x₀, (hL _).2 ⟨a, rfl⟩, ?_⟩
    rw [he, ha, toAdd_ofAdd, sub_add_cancel]
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    refine ⟨⟨(hL _).2 ⟨a⁻¹, (hθ a).symm⟩, ?_⟩,
      fun b => ⟨(hL _).2 ⟨b * a, by rw [map_mul, mul_assoc]⟩, ?_⟩⟩
    · rw [hθ, he, he, map_inv, toAdd_inv, map_add, conj_eq_neg_of_exp_eq_one (hper a),
        conj_ofReal]
    · rw [← mul_assoc, ← map_mul, he, he, map_mul, toAdd_mul, add_assoc]

variable {d θ L}

/-- A group that acts on a nonempty set through `d`, compatibly with an embedding `κ` in `ℂ` and
a map `e` to `ℂ` that turns the action into the translations by the values of `κ`, acts freely:
the homomorphism `d` is injective. -/
theorem injective_of_map_mul_eq_add {κ : K →* Multiplicative ℂ} (hκ : Function.Injective κ)
    {e : M → ℂ} {x : M} (hx : ∀ a : K, e (d a * x) = Multiplicative.toAdd (κ a) + e x) :
    Function.Injective d := by
  refine (injective_iff_map_eq_one d).2 fun a ha => hκ ?_
  have h := hx a
  rw [ha, one_mul, right_eq_add] at h
  rw [map_one]
  exact Multiplicative.toAdd.injective h

/-- A torsor with involution in which the involution has no fixed point is isomorphic to the
fibre of the exponential over any negative real number, with complex conjugation: if `κ`
identifies `K` with the periods of the exponential, `K` acts freely through `d`, the set `L` is
the orbit of `x₁`, and `θ` preserves `L`, sends `d a * x₁` to `d a⁻¹ * θ x₁` and fixes no point
of `L`, then for every `r < 0` there is a bijection `e` from `L` to the fibre over `r` that
carries the action of `K` to the translations by the periods and `θ` to complex conjugation. -/
theorem exists_bijOn_exp_fiber_of_forall_ne (hd : Function.Injective d)
    (κ : K →* Multiplicative ℂ) (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1}) (x₁ : M)
    (hL : ∀ x, x ∈ L ↔ ∃ a, d a * x₁ = x) (hθL : θ x₁ ∈ L)
    (hθ : ∀ a : K, θ (d a * x₁) = d a⁻¹ * θ x₁) (hfix : ∀ x ∈ L, θ x ≠ x)
    {r : ℝ} (hr : r < 0) :
    ∃ e : M → ℂ, Set.BijOn e L {z | exp z = r} ∧
      ∀ x ∈ L, (θ x ∈ L ∧ e (θ x) = (starRingEnd ℂ) (e x)) ∧
        ∀ a : K, d a * x ∈ L ∧ e (d a * x) = Multiplicative.toAdd (κ a) + e x := by
  classical
  have hper (a : K) : exp (Multiplicative.toAdd (κ a)) = 1 := by
    have : κ a ∈ {ζ : Multiplicative ℂ | exp (Multiplicative.toAdd ζ) = 1} := hκr ▸ ⟨a, rfl⟩
    exact this
  have hsurj (z : ℂ) (hz : exp z = 1) : ∃ a, Multiplicative.toAdd (κ a) = z := by
    obtain ⟨a, ha⟩ : Multiplicative.ofAdd z ∈ Set.range κ := by
      rw [hκr]
      exact hz
    exact ⟨a, by rw [ha, toAdd_ofAdd]⟩
  obtain ⟨c, hc⟩ := (hL _).1 hθL
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (hper c)
  -- the period of `c` is an odd multiple of `2πi`: otherwise the involution has a fixed point
  have hodd : Odd n := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨m, rfl⟩
    obtain ⟨b, hb⟩ := hsurj (m * (2 * Real.pi * I)) (exp_int_mul_two_pi_mul_I m)
    have hcb : c = b * b := hκ (Multiplicative.toAdd.injective (by
      rw [map_mul, toAdd_mul, hb, hn]
      push_cast
      ring))
    refine hfix (d b * x₁) ((hL _).2 ⟨b, rfl⟩) ?_
    rw [hθ, ← hc, ← mul_assoc, ← map_mul, hcb, inv_mul_cancel_left]
  obtain ⟨m, rfl⟩ := hodd
  have hhalf : exp (Multiplicative.toAdd (κ c) / 2) = -1 := by
    have h1 : Multiplicative.toAdd (κ c) / 2 = m * (2 * Real.pi * I) + Real.pi * I := by
      rw [hn]
      push_cast
      ring
    rw [h1, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]
  have hlog : exp (Real.log (-r) : ℂ) = -r := by
    rw [← ofReal_exp, Real.exp_log (neg_pos.2 hr), ofReal_neg]
  have hconj : (starRingEnd ℂ) (Multiplicative.toAdd (κ c) / 2) =
      -(Multiplicative.toAdd (κ c) / 2) := by
    rw [map_div₀, conj_eq_neg_of_exp_eq_one (hper c), map_ofNat, neg_div]
  let e : M → ℂ := fun x =>
    if h : ∃ a, d a * x₁ = x then
      Multiplicative.toAdd (κ h.choose) - Multiplicative.toAdd (κ c) / 2 + Real.log (-r)
    else 0
  have he (a : K) : e (d a * x₁) =
      Multiplicative.toAdd (κ a) - Multiplicative.toAdd (κ c) / 2 + Real.log (-r) := by
    have h : ∃ b, d b * x₁ = d a * x₁ := ⟨a, rfl⟩
    have hb : h.choose = a := hd (mul_right_cancel h.choose_spec)
    simp only [e, dif_pos h, hb]
  refine ⟨e, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    change exp (e (d a * x₁)) = r
    rw [he, exp_add, exp_sub, hper, hhalf, hlog]
    ring
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    obtain ⟨b, rfl⟩ := (hL y).1 hy
    rw [he, he, add_left_inj, sub_left_inj] at hxy
    rw [hκ (Multiplicative.toAdd.injective hxy)]
  · have hz' : exp z = r := hz
    have h1 : exp (z + Multiplicative.toAdd (κ c) / 2 - Real.log (-r)) = 1 := by
      rw [exp_sub, exp_add, hz', hhalf, hlog]
      have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne
      field_simp
    obtain ⟨a, ha⟩ := hsurj _ h1
    refine ⟨d a * x₁, (hL _).2 ⟨a, rfl⟩, ?_⟩
    rw [he, ha]
    ring
  · obtain ⟨a, rfl⟩ := (hL x).1 hx
    have hθa : θ (d a * x₁) = d (a⁻¹ * c) * x₁ := by rw [hθ, ← hc, map_mul, mul_assoc]
    refine ⟨⟨(hL _).2 ⟨a⁻¹ * c, hθa.symm⟩, ?_⟩,
      fun b => ⟨(hL _).2 ⟨b * a, by rw [map_mul, mul_assoc]⟩, ?_⟩⟩
    · rw [hθa, he, he, map_mul, map_inv, toAdd_mul, toAdd_inv, map_add, map_sub,
        conj_eq_neg_of_exp_eq_one (hper a), hconj, conj_ofReal]
      ring
    · rw [← mul_assoc, ← map_mul, he, he, map_mul, toAdd_mul]
      ring

end Torsor

section Model

/-- The periods of the exponential, as a homomorphism from the integers: `n ↦ 2πi n`. -/
noncomputable def periodHom : Multiplicative ℤ →* Multiplicative ℂ :=
  AddMonoidHom.toMultiplicative
    ((AddMonoidHom.mulRight (2 * (Real.pi : ℂ) * I)).comp (Int.castAddHom ℂ))

/-- The value of the period homomorphism. -/
theorem toAdd_periodHom (a : Multiplicative ℤ) :
    Multiplicative.toAdd (periodHom a) = (Multiplicative.toAdd a : ℤ) * (2 * Real.pi * I) := rfl

/-- The period homomorphism is injective. -/
theorem periodHom_injective : Function.Injective periodHom := fun a b hab => by
  have h1 : ((Multiplicative.toAdd a : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) =
      ((Multiplicative.toAdd b : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := hab
  exact Multiplicative.toAdd.injective (Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero h1))

/-- The image of the period homomorphism is the kernel `ℤ(1)` of the exponential. -/
theorem range_periodHom :
    Set.range periodHom = {ζ | exp (Multiplicative.toAdd ζ) = 1} := by
  ext ζ
  constructor
  · rintro ⟨a, rfl⟩
    exact exp_eq_one_iff.2 ⟨Multiplicative.toAdd a, rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
    exact ⟨Multiplicative.ofAdd n, Multiplicative.toAdd.injective hn.symm⟩

/-- The fibre of the exponential over a real number `r`, with the translations by the periods
through an injective homomorphism `d` onto the periods and with complex conjugation, is
isomorphic to a fibre over a positive real number, compatibly with the translations and the
conjugations, if and only if `r` is positive: the fibres over the negative real numbers are
torsors with involution of the other type. -/
theorem exists_bijOn_exp_fiber_iff_pos {K : Type*} [Group K] {d : K →* Multiplicative ℂ}
    (hd : Function.Injective d)
    (hdr : Set.range d = {ζ | exp (Multiplicative.toAdd ζ) = 1}) {r : ℝ} :
    (∃ (ρ : ℝ) (κ : K →* Multiplicative ℂ) (e : Multiplicative ℂ → ℂ), 0 < ρ ∧
      Function.Injective κ ∧ Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1} ∧
      Set.BijOn e {z | exp (Multiplicative.toAdd z) = r} {z | exp z = ρ} ∧
      ∀ x ∈ {z : Multiplicative ℂ | exp (Multiplicative.toAdd z) = r},
        (Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)) ∈
            {z : Multiplicative ℂ | exp (Multiplicative.toAdd z) = r} ∧
          e (Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x))) =
            (starRingEnd ℂ) (e x)) ∧
          ∀ a : K,
            d a * x ∈ {z : Multiplicative ℂ | exp (Multiplicative.toAdd z) = r} ∧
              e (d a * x) = Multiplicative.toAdd (κ a) + e x) ↔ 0 < r := by
  have hper (a : K) : exp (Multiplicative.toAdd (d a)) = 1 :=
    (hdr ▸ Set.mem_range_self a : d a ∈ {ζ | exp (Multiplicative.toAdd ζ) = 1})
  constructor
  · rintro ⟨ρ, κ, e, hρ, -, -, he, h⟩
    obtain ⟨x, ⟨hx, hfix⟩, -⟩ := existsUnique_fixed_of_bijOn_exp_fiber
      (θ := fun x : Multiplicative ℂ =>
        Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x))) hρ he
      fun x hx => (h x hx).1
    have hreal : (starRingEnd ℂ) (Multiplicative.toAdd x) = Multiplicative.toAdd x :=
      congrArg Multiplicative.toAdd hfix
    obtain ⟨t, ht⟩ := conj_eq_iff_real.1 hreal
    have hx' : exp (Multiplicative.toAdd x) = r := hx
    rw [ht, ← ofReal_exp, ofReal_inj] at hx'
    rw [← hx']
    exact Real.exp_pos t
  · intro hr'
    have hlog : exp (Real.log r : ℂ) = r := by rw [← ofReal_exp, Real.exp_log hr']
    have hL : ∀ x : Multiplicative ℂ,
        x ∈ {z : Multiplicative ℂ | exp (Multiplicative.toAdd z) = r} ↔
          ∃ a, d a * Multiplicative.ofAdd (Real.log r : ℂ) = x := by
      intro x
      constructor
      · intro hx
        obtain ⟨a, ha⟩ : Multiplicative.ofAdd (Multiplicative.toAdd x - Real.log r) ∈
            Set.range d := by
          rw [hdr]
          change exp (Multiplicative.toAdd x - Real.log r) = 1
          rw [exp_sub, show exp (Multiplicative.toAdd x) = r from hx, hlog,
            div_self (ofReal_ne_zero.2 hr'.ne')]
        refine ⟨a, Multiplicative.toAdd.injective ?_⟩
        rw [toAdd_mul, ha, toAdd_ofAdd, toAdd_ofAdd, sub_add_cancel]
      · rintro ⟨a, rfl⟩
        change exp (Multiplicative.toAdd (d a) + Real.log r) = r
        rw [exp_add, hlog, hper, one_mul]
    have hθ : ∀ a : K,
        Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd
          (d a * Multiplicative.ofAdd (Real.log r : ℂ)))) =
          d a⁻¹ * Multiplicative.ofAdd (Real.log r : ℂ) := by
      intro a
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_ofAdd, toAdd_mul, toAdd_mul, toAdd_ofAdd, map_inv, toAdd_inv, map_add,
        conj_ofReal, conj_eq_neg_of_exp_eq_one (hper a)]
    obtain ⟨e, he, h⟩ := exists_bijOn_exp_fiber_of_fixed d
      (fun x : Multiplicative ℂ => Multiplicative.ofAdd ((starRingEnd ℂ) (Multiplicative.toAdd x)))
      {z : Multiplicative ℂ | exp (Multiplicative.toAdd z) = r} hd d hd hdr
      (Multiplicative.ofAdd (Real.log r : ℂ)) hL hθ hr'
    exact ⟨r, d, e, hr', hd, hdr, he, h⟩

end Model

end Complex
