import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Mathlib.Tactic.Abel

/-!
# Series in the legs that agree below a degree

If two associators agree below degree `n ≥ 1`, the difference of their coefficients in degree `n`
satisfies the linearised pentagon and hexagon relations, and a twist that is `1` below degree `n`
moves this coefficient by a coboundary.

## Main results

* `Canon.FiniteType.coeff_pentagon_sub`, `Canon.FiniteType.coeff_hexagon_sub`: the linearised
  relations.
* `Canon.FiniteType.coeff_twistSeries_sub`: the linearised twist.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

/-- Two series have the same coefficients in all degrees below `n`. -/
def AgreeBelow {A : Type*} [Semiring A] (n : ℕ) (x y : PowerSeries A) : Prop :=
  ∀ i < n, PowerSeries.coeff i x = PowerSeries.coeff i y

namespace AgreeBelow

variable {A B : Type*} [Ring A] [Ring B] {n : ℕ} {x x' y y' : PowerSeries A}

theorem refl (x : PowerSeries A) : AgreeBelow n x x := fun _ _ ↦ rfl

theorem symm (h : AgreeBelow n x y) : AgreeBelow n y x := fun i hi ↦ (h i hi).symm

theorem mul (hx : AgreeBelow n x x') (hy : AgreeBelow n y y') :
    AgreeBelow n (x * y) (x' * y') := fun i hi ↦ by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := Finset.mem_antidiagonal.1 hp
  rw [hx p.1 (by omega), hy p.2 (by omega)]

theorem map (f : A →+* B) (h : AgreeBelow n x y) :
    AgreeBelow n (PowerSeries.map f x) (PowerSeries.map f y) := fun i hi ↦ by
  simp only [PowerSeries.coeff_map, h i hi]

theorem units_inv {u v : (PowerSeries A)ˣ} (h : AgreeBelow n u.val v.val) :
    AgreeBelow n u⁻¹.val v⁻¹.val := by
  have := (mul (refl u⁻¹.val) (mul h.symm (refl v⁻¹.val)))
  simpa using this

theorem coeff_zero_units_inv {u : (PowerSeries A)ˣ} (h : PowerSeries.coeff 0 u.val = 1) :
    PowerSeries.coeff 0 u⁻¹.val = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
  calc PowerSeries.constantCoeff u⁻¹.val
      = PowerSeries.constantCoeff u.val * PowerSeries.constantCoeff u⁻¹.val := by rw [h, one_mul]
    _ = 1 := by rw [← map_mul, u.mul_inv, map_one]

/-- The coefficient in the first degree in which the factors differ is additive. -/
theorem coeff_mul_sub (hn : n ≠ 0) (hx : AgreeBelow n x' x) (hy : AgreeBelow n y' y)
    (hx₀ : PowerSeries.coeff 0 x = 1) (hy₀ : PowerSeries.coeff 0 y = 1) :
    PowerSeries.coeff n (x' * y') - PowerSeries.coeff n (x * y) =
      (PowerSeries.coeff n x' - PowerSeries.coeff n x) +
        (PowerSeries.coeff n y' - PowerSeries.coeff n y) := by
  simp only [PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_add_of_mem (n, 0) (0, n) (by simp) (by simp) (by simp [hn])]
  · rw [hy 0 (Nat.pos_of_ne_zero hn), hx 0 (Nat.pos_of_ne_zero hn), hx₀, hy₀]
    simp
  · rintro ⟨a, b⟩ hab ⟨h₁, h₂⟩
    simp only [Finset.mem_antidiagonal] at hab
    have ha : a < n := by
      by_contra h
      exact h₁ (by simp; omega)
    have hb : b < n := by
      by_contra h
      exact h₂ (by simp; omega)
    rw [hx a ha, hy b hb, sub_self]

theorem coeff_units_inv_sub {u v : (PowerSeries A)ˣ} (hn : n ≠ 0) (h : AgreeBelow n u.val v.val)
    (hu : PowerSeries.coeff 0 v.val = 1) :
    PowerSeries.coeff n u⁻¹.val - PowerSeries.coeff n v⁻¹.val =
      -(PowerSeries.coeff n u.val - PowerSeries.coeff n v.val) := by
  have hv := coeff_zero_units_inv hu
  have := coeff_mul_sub hn h h.units_inv hu hv
  rw [u.mul_inv, v.mul_inv, sub_self] at this
  exact eq_neg_of_add_eq_zero_right this.symm

end AgreeBelow

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}

open EnvelopingPower

theorem coeff_legMapSeries {a b : ℕ} (f : Fin b → Option (Fin a)) (i : ℕ)
    (u : PowerSeries (EnvelopingPower k g a)) :
    PowerSeries.coeff i (legMapSeries f u) = legMap f (PowerSeries.coeff i u) :=
  PowerSeries.coeff_map _ _ _

theorem coeff_zero_legMapSeries {a b : ℕ} (f : Fin b → Option (Fin a))
    {u : PowerSeries (EnvelopingPower k g a)} (h : PowerSeries.coeff 0 u = 1) :
    PowerSeries.coeff 0 (legMapSeries f u) = 1 := by
  rw [coeff_legMapSeries, h, map_one]

theorem coeff_zero_mul_eq_one {A : Type*} [Semiring A] {x y : PowerSeries A}
    (hx : PowerSeries.coeff 0 x = 1) (hy : PowerSeries.coeff 0 y = 1) :
    PowerSeries.coeff 0 (x * y) = 1 := by
  simp [PowerSeries.coeff_mul, hx, hy]

variable {Φ Φ' : PowerSeries (EnvelopingPower k g 3)}

/-- The linearised pentagon relation. -/
theorem coeff_pentagon_sub (hn : n ≠ 0) (h : AgreeBelow n Φ' Φ)
    (h₀ : PowerSeries.coeff 0 Φ = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ *
        legMapSeries ![some 0, some 1, some 2, none] Φ =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ)
    (hp' : legMapSeries ![none, some 0, some 1, some 2] Φ' *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ' *
        legMapSeries ![some 0, some 1, some 2, none] Φ' =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ' *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ') :
    legMap ![none, some 0, some 1, some 2] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) +
        legMap ![some 0, some 1, some 1, some 2] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) +
        legMap ![some 0, some 1, some 2, none] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) =
      legMap ![some 0, some 1, some 2, some 2] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) +
        legMap ![some 0, some 0, some 1, some 2]
          (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) := by
  have e := congrArg₂ (fun u v ↦ PowerSeries.coeff n u - PowerSeries.coeff n v) hp' hp
  have hm : ∀ f : Fin 4 → Option (Fin 3), AgreeBelow n (legMapSeries f Φ') (legMapSeries f Φ) :=
    fun f ↦ h.map _
  have hz : ∀ f : Fin 4 → Option (Fin 3), PowerSeries.coeff 0 (legMapSeries f Φ) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h₀
  simp only [AgreeBelow.coeff_mul_sub hn ((hm _).mul (hm _)) (hm _)
      (coeff_zero_mul_eq_one (hz _) (hz _)) (hz _),
    AgreeBelow.coeff_mul_sub hn (hm _) (hm _) (hz _) (hz _), coeff_legMapSeries,
    ← map_sub] at e
  exact e

/-- The linearised hexagon relation. -/
theorem coeff_hexagon_sub (hn : n ≠ 0) {R : PowerSeries (EnvelopingPower k g 2)}
    (hR : PowerSeries.coeff 0 R = 1) (h : AgreeBelow n Φ' Φ) (h₀ : PowerSeries.coeff 0 Φ = 1)
    (hx : legMapSeries ![some 2, some 0, some 1] Φ * legMapSeries ![some 0, some 1, some 1] R * Φ =
      legMapSeries ![some 0, none, some 1] R * legMapSeries ![some 1, some 0, some 2] Φ *
        legMapSeries ![some 0, some 1, none] R)
    (hx' : legMapSeries ![some 2, some 0, some 1] Φ' *
        legMapSeries ![some 0, some 1, some 1] R * Φ' =
      legMapSeries ![some 0, none, some 1] R * legMapSeries ![some 1, some 0, some 2] Φ' *
        legMapSeries ![some 0, some 1, none] R) :
    legMap ![some 2, some 0, some 1] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) +
        (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) =
      legMap ![some 1, some 0, some 2] (PowerSeries.coeff n Φ' - PowerSeries.coeff n Φ) := by
  have e := congrArg₂ (fun u v ↦ PowerSeries.coeff n u - PowerSeries.coeff n v) hx' hx
  have hm : ∀ f : Fin 3 → Option (Fin 3), AgreeBelow n (legMapSeries f Φ') (legMapSeries f Φ) :=
    fun f ↦ h.map _
  have hz : ∀ f : Fin 3 → Option (Fin 3), PowerSeries.coeff 0 (legMapSeries f Φ) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f h₀
  have hr : ∀ f : Fin 3 → Option (Fin 2), PowerSeries.coeff 0 (legMapSeries f R) = 1 :=
    fun f ↦ coeff_zero_legMapSeries f hR
  simp only [AgreeBelow.coeff_mul_sub hn ((hm _).mul (.refl _)) h
      (coeff_zero_mul_eq_one (hz _) (hr _)) h₀,
    AgreeBelow.coeff_mul_sub hn (hm _) (.refl _) (hz _) (hr _),
    AgreeBelow.coeff_mul_sub hn ((AgreeBelow.refl _).mul (hm _)) (.refl _)
      (coeff_zero_mul_eq_one (hr _) (hz _)) (hr _),
    AgreeBelow.coeff_mul_sub hn (.refl _) (hm _) (hr _) (hz _), coeff_legMapSeries,
    ← map_sub, sub_self, add_zero, zero_add] at e
  exact e

/-- Twists that agree below degree `n` differ in degree `n` by a coboundary. -/
theorem coeff_twistSeries_sub (hn : n ≠ 0) {F G : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (hF : AgreeBelow n F.val G.val) (hG : PowerSeries.coeff 0 G.val = 1)
    (h₀ : PowerSeries.coeff 0 Φ = 1) :
    AgreeBelow n (twistSeries F Φ) (twistSeries G Φ) ∧
    PowerSeries.coeff n (twistSeries F Φ) - PowerSeries.coeff n (twistSeries G Φ) =
      legMap ![some 0, some 0, some 1] (PowerSeries.coeff n F.val - PowerSeries.coeff n G.val) +
        legMap ![some 0, some 1, none] (PowerSeries.coeff n F.val - PowerSeries.coeff n G.val) -
        legMap ![none, some 0, some 1] (PowerSeries.coeff n F.val - PowerSeries.coeff n G.val) -
        legMap ![some 0, some 1, some 1]
          (PowerSeries.coeff n F.val - PowerSeries.coeff n G.val) := by
  have hone : ∀ f : Fin 3 → Option (Fin 2), ∀ {u v : PowerSeries (EnvelopingPower k g 2)},
      AgreeBelow n u v → AgreeBelow n (legMapSeries f u) (legMapSeries f v) :=
    fun f _ _ h ↦ h.map _
  have hG' := AgreeBelow.coeff_zero_units_inv hG
  have z : ∀ f : Fin 3 → Option (Fin 2), ∀ {u : PowerSeries (EnvelopingPower k g 2)},
      PowerSeries.coeff 0 u = 1 → PowerSeries.coeff 0 (legMapSeries f u) = 1 :=
    fun f _ ↦ coeff_zero_legMapSeries f
  have a₁ := hone ![none, some 0, some 1] hF.units_inv
  have a₂ := hone ![some 0, some 1, some 1] hF.units_inv
  have a₃ := hone ![some 0, some 0, some 1] hF
  have a₄ := hone ![some 0, some 1, none] hF
  have b₁ := a₁.mul a₂
  have b₂ := b₁.mul (AgreeBelow.refl Φ)
  have b₃ := b₂.mul a₃
  refine ⟨b₃.mul a₄, ?_⟩
  have c₁ := coeff_zero_mul_eq_one (z ![none, some 0, some 1] hG') (z ![some 0, some 1, some 1] hG')
  have c₂ := coeff_zero_mul_eq_one c₁ h₀
  have c₃ := coeff_zero_mul_eq_one c₂ (z ![some 0, some 0, some 1] hG)
  have e₄ := AgreeBelow.coeff_mul_sub hn b₃ a₄ c₃ (z _ hG)
  rw [AgreeBelow.coeff_mul_sub hn b₂ a₃ c₂ (z _ hG),
    AgreeBelow.coeff_mul_sub hn b₁ (.refl Φ) c₁ h₀,
    AgreeBelow.coeff_mul_sub hn a₁ a₂ (z _ hG') (z _ hG')] at e₄
  simp only [coeff_legMapSeries,
    eq_add_of_sub_eq (AgreeBelow.coeff_units_inv_sub hn hF hG), map_add, map_neg, map_sub] at e₄ ⊢
  rw [twistSeries, twistSeries, e₄]
  abel

end Canon.FiniteType
