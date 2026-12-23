import Canon.Published3.Seifert.Group
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# The group of the circle bundle over the Klein bottle

The fundamental group of the Seifert fibre space over the Klein bottle without exceptional fibres
and with `b = 0` is the group `ℤ² ⋊ ℤ` of the torus bundle with the monodromy `-1`
(`Published3.Seifert.nonempty_kleinBottleGroup_mulEquiv`).
-/

namespace Published3.Seifert

/-- A homomorphism that turns inversion into the conjugation by `t` turns the action of the integers
by inversion into the conjugations by the powers of `t`. -/
theorem map_inversion_zpow {A G : Type*} [CommGroup A] [Group G] (f : A →* G) {t : G}
    (ht : ∀ a, f a⁻¹ = t * f a * t⁻¹) (n : ℤ) (a : A) :
    f ((MulEquiv.inv A ^ n : MulAut A) a) = t ^ n * f a * (t ^ n)⁻¹ := by
  have h : ∀ a, f a⁻¹ = t⁻¹ * f a * t := fun a => by
    have := ht a⁻¹
    rw [inv_inv] at this
    rw [this]
    group
  induction n using Int.induction_on generalizing a with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, zpow_add_one, MulEquiv.inv_apply, ht]
    group
  | pred n ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih, zpow_sub_one,
      show (MulEquiv.inv A : MulAut A)⁻¹ a = a⁻¹ from rfl, h]
    group

/-- The images of the generators of the group over the Klein bottle. -/
def flatGen {K : Type*} [Group K] (h s t : K) : Option (Generator 2 0 false) → K
  | none => h
  | some (.v 0) => t
  | some (.v 1) => t⁻¹ * s
  | some (.a i) => i.elim0

/-- Two commuting elements that `t` conjugates to their inverses satisfy the relations. -/
theorem lift_flatGen {K : Type*} [Group K] {h s t : K} (hs : t * s * t⁻¹ = s⁻¹)
    (hh : t * h * t⁻¹ = h⁻¹) (hsh : s * h = h * s) (p : Fin 0 → ℕ × ℤ) :
    ∀ w ∈ seifertRelators false 2 0 p, FreeGroup.lift (flatGen h s t) w = 1 := by
  have hh' : t⁻¹ * h * t = h⁻¹ := by
    have : t⁻¹ * h⁻¹ * t = h := by
      rw [← hh]
      group
    calc t⁻¹ * h * t = (t⁻¹ * h⁻¹ * t)⁻¹ := by group
      _ = h⁻¹ := by rw [this]
  rintro w (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
  · suffices t ^ 2 * (t⁻¹ * s) ^ 2 = 1 by simpa [orbifoldWord, flatGen]
    calc t ^ 2 * (t⁻¹ * s) ^ 2 = t * s * t⁻¹ * s := by simp [pow_two, mul_assoc]
      _ = 1 := by rw [hs, inv_mul_cancel]
  · obtain i | j | j := x
    · exact i.elim0
    suffices (flatGen h s t (some (.v j)))⁻¹ * h * flatGen h s t (some (.v j)) * h = 1 by
      simpa [Generator.sign, flatGen] using this
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp [flatGen, hh', inv_mul_cancel]
    · simp only [flatGen]
      calc (t⁻¹ * s)⁻¹ * h * (t⁻¹ * s) * h = s⁻¹ * (t * h * t⁻¹) * (s * h) := by group
        _ = 1 := by rw [hh, hsh]; group
  · exact i.elim0

/-- **The group of the circle bundle over the Klein bottle with `b = 0`.**  It is the group of the
torus bundle over the circle whose monodromy is `-1`. -/
theorem nonempty_kleinBottleGroup_mulEquiv (p : Fin 0 → ℕ × ℤ) :
    Nonempty (SeifertGroup false 2 0 p ≃*
      (Multiplicative ℤ × Multiplicative ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ) := by
  let φ := zpowersHom _ (MulEquiv.inv (Multiplicative ℤ × Multiplicative ℤ))
  let S := (Multiplicative ℤ × Multiplicative ℤ) ⋊[φ] Multiplicative ℤ
  let h : S := SemidirectProduct.inl (Multiplicative.ofAdd 1, 1)
  let s : S := SemidirectProduct.inl (1, Multiplicative.ofAdd 1)
  let t : S := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have ht : ∀ a, t * SemidirectProduct.inl a * t⁻¹ = (SemidirectProduct.inl a)⁻¹ := by
    intro a
    have := SemidirectProduct.inl_aut (φ := φ) (Multiplicative.ofAdd 1) a
    rw [map_inv] at this
    rw [← this, ← map_inv]
    simp [φ]
  let G := SeifertGroup false 2 0 p
  let k : G := PresentedGroup.of none
  let v : Fin 2 → G := fun j => PresentedGroup.of (some (.v j))
  -- the relations of the group of the manifold
  have hv : ∀ j, (v j)⁻¹ * k * v j = k⁻¹ := fun j => by
    have := PresentedGroup.one_of_mem (rels := seifertRelators false 2 0 p)
      (Set.mem_insert_of_mem _ (Or.inl ⟨.v j, rfl⟩))
    simp [Generator.sign, mul_eq_one_iff_eq_inv] at this
    exact this
  have hvv : v 0 ^ 2 * v 1 ^ 2 = 1 := by
    have := PresentedGroup.one_of_mem (rels := seifertRelators false 2 0 p)
      (Set.mem_insert _ _)
    simp [orbifoldWord] at this
    exact this
  have hkv : Commute k (v 0 * v 1) := by
    have : (v 0 * v 1)⁻¹ * k * (v 0 * v 1) = k := by
      calc (v 0 * v 1)⁻¹ * k * (v 0 * v 1) = (v 1)⁻¹ * ((v 0)⁻¹ * k * v 0) * v 1 := by group
        _ = ((v 1)⁻¹ * k * v 1)⁻¹ := by rw [hv]; group
        _ = k := by rw [hv, inv_inv]
    calc k * (v 0 * v 1) = (v 0 * v 1) * ((v 0 * v 1)⁻¹ * k * (v 0 * v 1)) := by group
      _ = (v 0 * v 1) * k := by rw [this]
  let f₁ : Multiplicative ℤ × Multiplicative ℤ →* G :=
    (zpowersHom G k).noncommCoprod (zpowersHom G (v 0 * v 1)) fun m n =>
      (hkv.zpow_zpow m.toAdd n.toAdd)
  have hf₁ : ∀ a, f₁ a = k ^ a.1.toAdd * (v 0 * v 1) ^ a.2.toAdd := fun a => rfl
  have h₁ : ∀ a, f₁ a⁻¹ = v 0 * f₁ a * (v 0)⁻¹ := fun a => by
    have e1 : v 0 * k * (v 0)⁻¹ = k⁻¹ := by
      have : v 0 * k⁻¹ * (v 0)⁻¹ = k := by
        rw [← hv 0]
        group
      calc v 0 * k * (v 0)⁻¹ = (v 0 * k⁻¹ * (v 0)⁻¹)⁻¹ := by group
        _ = k⁻¹ := by rw [this]
    have e2 : v 0 * (v 0 * v 1) * (v 0)⁻¹ = (v 0 * v 1)⁻¹ := by
      calc v 0 * (v 0 * v 1) * (v 0)⁻¹ = v 0 ^ 2 * v 1 ^ 2 * (v 0 * v 1)⁻¹ := by
            simp only [pow_two, mul_inv_rev]
            group
        _ = (v 0 * v 1)⁻¹ := by rw [hvv, one_mul]
    calc f₁ a⁻¹ = k⁻¹ ^ a.1.toAdd * (v 0 * v 1)⁻¹ ^ a.2.toAdd := by
          rw [hf₁, inv_zpow', inv_zpow']
          rfl
      _ = v 0 * f₁ a * (v 0)⁻¹ := by
          rw [← e1, ← e2, conj_zpow, conj_zpow, hf₁]
          group
  have hsh : s * h = h * s := by simp only [s, h, ← map_mul, mul_comm]
  let F : G →* S :=
    PresentedGroup.toGroup (lift_flatGen (h := h) (s := s) (t := t) (ht _) (ht _) hsh p)
  let E : S →* G := SemidirectProduct.lift f₁ (zpowersHom G (v 0)) fun n => MonoidHom.ext fun a =>
    map_inversion_zpow f₁ h₁ n.toAdd a
  have hF : ∀ x, F (PresentedGroup.of x) = flatGen h s t x := fun x => PresentedGroup.toGroup.of _
  have hh' : E h = k := (SemidirectProduct.lift_inl _ _ _ _).trans (by simp [hf₁])
  have hs' : E s = v 0 * v 1 := (SemidirectProduct.lift_inl _ _ _ _).trans (by simp [hf₁])
  have ht' : E t = v 0 := (SemidirectProduct.lift_inr _ _ _ _).trans (by simp)
  refine ⟨F.toMulEquiv E (PresentedGroup.ext fun x => ?_) (SemidirectProduct.hom_ext ?_ ?_)⟩
  · rw [MonoidHom.comp_apply, hF]
    obtain _ | i | j | j := x
    · exact hh'
    · exact i.elim0
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ht'
      · refine (map_mul E _ _).trans ?_
        rw [map_inv, ht', hs']
        exact inv_mul_cancel_left _ _
  · refine MonoidHom.ext fun a => ?_
    have e : F (v 0 * v 1) = s := by
      rw [map_mul, hF, hF]
      exact mul_inv_cancel_left _ _
    calc F (E (SemidirectProduct.inl a)) = F (f₁ a) :=
          congrArg F (SemidirectProduct.lift_inl _ _ _ _)
      _ = h ^ a.1.toAdd * s ^ a.2.toAdd := by
        rw [hf₁, map_mul, map_zpow, map_zpow, e, hF]
        rfl
      _ = SemidirectProduct.inl a := by
        simp only [h, s, ← map_zpow, ← map_mul]
        refine congrArg _ (Prod.ext ?_ ?_) <;> simp [← ofAdd_zsmul]
  · exact MonoidHom.ext_mint ((congrArg F ht').trans (hF _))

end Published3.Seifert
