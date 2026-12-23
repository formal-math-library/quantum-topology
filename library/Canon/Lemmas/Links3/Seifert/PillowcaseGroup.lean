import Canon.Lemmas.Links3.Seifert.FlatGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The group of the flat manifold that fibres over the pillowcase

The fundamental group of the Seifert fibre space over the sphere with four exceptional fibres of the
type `(2, 1)` and `b = -2` is the group `ℤ² ⋊ ℤ` of the torus bundle with the monodromy `-1`
(`Published3.Seifert.nonempty_pillowcaseGroup_mulEquiv`), like that of the circle bundle over the
Klein bottle with `b = 0`.
-/

namespace Published3.Seifert

/-- The images of the generators of the group over the pillowcase. -/
def pillowcaseGen {K : Type*} [Group K] (x y t : K) : Option (Generator 0 4 true) → K
  | none => (t ^ 2)⁻¹
  | some (.a i) => ![t, x * t, x * y * t, y * t] i
  | some (.u j) => j.elim0
  | some (.v j) => j.elim0

/-- Two commuting elements that `t` conjugates to their inverses satisfy the relations. -/
theorem lift_pillowcaseGen {K : Type*} [Group K] {x y t : K} (hx : t * x = x⁻¹ * t)
    (hy : t * y = y⁻¹ * t) (hxy : x * y = y * x) {p : Fin 4 → ℕ × ℤ} (hp : ∀ i, p i = (2, 1)) :
    ∀ w ∈ seifertRelators true 0 (-2) p, FreeGroup.lift (pillowcaseGen x y t) w = 1 := by
  have sq {a : K} (h : t * a = a⁻¹ * t) : a * t * (a * t) = t * t := by
    rw [mul_assoc, ← mul_assoc t, h, mul_assoc, mul_inv_cancel_left]
  have hxy' : t * (x * y) = (x * y)⁻¹ * t := by
    rw [← mul_assoc, hx, mul_assoc, hy, hxy, mul_inv_rev, mul_assoc]
  have key (i : Fin 4) : t ^ 2 = (![t, x * t, x * y * t, y * t] i) ^ 2 := by
    fin_cases i
    · rfl
    · simp [pow_two, sq hx]
    · simp [pow_two, sq hxy']
    · simp [pow_two, sq hy]
  rintro w (rfl | ⟨g, rfl⟩ | ⟨i, rfl⟩)
  · suffices t * (x * t * (x * y * t * (y * t))) * ((t ^ 2) ^ 2)⁻¹ = 1 by
      simpa [orbifoldWord, pillowcaseGen, List.ofFn_succ]
    calc t * (x * t * (x * y * t * (y * t))) * ((t ^ 2) ^ 2)⁻¹ =
          t * (x * t * (x * (y * t * (y * t)))) * ((t ^ 2) ^ 2)⁻¹ := by simp only [mul_assoc]
      _ = t * (x * t * (x * t)) * t * ((t ^ 2) ^ 2)⁻¹ := by rw [sq hy]; simp only [mul_assoc]
      _ = 1 := by rw [sq hx]; group
  · obtain i | j | j := g
    · suffices (![t, x * t, x * y * t, y * t] i)⁻¹ * (t ^ 2)⁻¹ * ![t, x * t, x * y * t, y * t] i *
          t ^ 2 = 1 by simpa [pillowcaseGen, Generator.sign]
      rw [key i]
      group
    · exact j.elim0
    · exact j.elim0
  · simp [pillowcaseGen, hp, ← key]

/-- The group `ℤ² ⋊ ℤ` of the torus bundle over the circle whose monodromy is `-1`. -/
abbrev TorusBundleGroup : Type :=
  (Multiplicative ℤ × Multiplicative ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ

/-- Two commuting elements that `t` conjugates to their inverses are the images of the generators of
the group of the torus bundle. -/
theorem exists_torusBundle_hom {G : Type*} [Group G] {x y t : G} (hxy : Commute x y)
    (hx : t * x * t⁻¹ = x⁻¹) (hy : t * y * t⁻¹ = y⁻¹) :
    ∃ E : TorusBundleGroup →* G, E (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1)) = x ∧
      E (SemidirectProduct.inl (1, Multiplicative.ofAdd 1)) = y ∧
        E (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = t := by
  let f : Multiplicative ℤ × Multiplicative ℤ →* G :=
    (zpowersHom G x).noncommCoprod (zpowersHom G y) fun m n => hxy.zpow_zpow m.toAdd n.toAdd
  have hf (a) : f a = x ^ a.1.toAdd * y ^ a.2.toAdd := rfl
  have h (a) : f a⁻¹ = t * f a * t⁻¹ := by
    calc f a⁻¹ = x⁻¹ ^ a.1.toAdd * y⁻¹ ^ a.2.toAdd := by
          rw [hf, inv_zpow', inv_zpow']
          rfl
      _ = t * f a * t⁻¹ := by
        rw [← hx, ← hy, conj_zpow, conj_zpow, hf]
        group
  refine ⟨SemidirectProduct.lift f (zpowersHom G t) fun n => MonoidHom.ext fun a =>
    map_inversion_zpow f h n.toAdd a, ?_, ?_, ?_⟩
  · exact (SemidirectProduct.lift_inl _ _ _ _).trans (by simp [hf])
  · exact (SemidirectProduct.lift_inl _ _ _ _).trans (by simp [hf])
  · exact (SemidirectProduct.lift_inr _ _ _ _).trans (by simp)

/-- A homomorphism on `ℤ²` is determined by its values on the two generators. -/
theorem hom_ext_int_prod {M : Type*} [Monoid M]
    {f g : Multiplicative ℤ × Multiplicative ℤ →* M}
    (h₁ : f (Multiplicative.ofAdd 1, 1) = g (Multiplicative.ofAdd 1, 1))
    (h₂ : f (1, Multiplicative.ofAdd 1) = g (1, Multiplicative.ofAdd 1)) : f = g := by
  have e₁ : f.comp (.inl _ _) = g.comp (.inl _ _) := MonoidHom.ext_mint h₁
  have e₂ : f.comp (.inr _ _) = g.comp (.inr _ _) := MonoidHom.ext_mint h₂
  refine MonoidHom.ext fun a => ?_
  rw [← Prod.fst_mul_snd a, map_mul, map_mul]
  exact congrArg₂ _ (DFunLike.congr_fun e₁ a.1) (DFunLike.congr_fun e₂ a.2)

/-- **The group of the flat manifold over the pillowcase.**  It is the group of the torus bundle
over the circle whose monodromy is `-1`. -/
theorem nonempty_pillowcaseGroup_mulEquiv {p : Fin 4 → ℕ × ℤ} (hp : ∀ i, p i = (2, 1)) :
    Nonempty (SeifertGroup true 0 (-2) p ≃*
      (Multiplicative ℤ × Multiplicative ℤ) ⋊[zpowersHom _ (MulEquiv.inv _)] Multiplicative ℤ) := by
  let x : TorusBundleGroup := SemidirectProduct.inl (Multiplicative.ofAdd 1, 1)
  let y : TorusBundleGroup := SemidirectProduct.inl (1, Multiplicative.ofAdd 1)
  let t : TorusBundleGroup := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have ht (a) : t * SemidirectProduct.inl a = (SemidirectProduct.inl a)⁻¹ * t := by
    rw [← mul_inv_eq_iff_eq_mul, ← map_inv]
    refine (SemidirectProduct.inl_aut (Multiplicative.ofAdd 1) a).symm.trans ?_
    simp
  let G := SeifertGroup true 0 (-2) p
  let k : G := PresentedGroup.of none
  let a : Fin 4 → G := fun i => PresentedGroup.of (some (.a i))
  -- the relations of the group of the manifold
  have hk (i) : (a i)⁻¹ * k * a i * k⁻¹ = 1 := by
    simpa [a, k, PresentedGroup.of, Generator.sign] using PresentedGroup.one_of_mem
      (rels := seifertRelators true 0 (-2) p) (Set.mem_insert_of_mem _ (Or.inl ⟨.a i, rfl⟩))
  have h2 (i) : a i ^ 2 * k = 1 := by
    simpa [a, k, PresentedGroup.of, hp] using PresentedGroup.one_of_mem
      (rels := seifertRelators true 0 (-2) p) (Set.mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩))
  have hprod : a 0 * (a 1 * (a 2 * a 3)) * k ^ 2 = 1 := by
    simpa [a, k, PresentedGroup.of, orbifoldWord, List.ofFn_succ] using
      PresentedGroup.one_of_mem (rels := seifertRelators true 0 (-2) p) (Set.mem_insert _ _)
  have hk' (i) : Commute k (a i) := by
    have := hk i
    rwa [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at this
  have hinv (i) : (a i)⁻¹ = a i * k :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← pow_two, h2])
  have hx (i) : a 0 * (a i * (a 0)⁻¹) * (a 0)⁻¹ = (a i * (a 0)⁻¹)⁻¹ := by
    rw [mul_inv_rev, inv_inv, hinv i, mul_assoc, mul_assoc, ← mul_inv_rev, ← pow_two,
      inv_eq_of_mul_eq_one_right (h2 0)]
  have ha2 : a 2 = a 1 * (a 0)⁻¹ * (a 3 * (a 0)⁻¹) * a 0 := by
    have h : a 0 * (a 1 * ((a 1 * (a 0)⁻¹ * (a 3 * (a 0)⁻¹) * a 0) * a 3)) * k ^ 2 = 1 := by
      calc a 0 * (a 1 * ((a 1 * (a 0)⁻¹ * (a 3 * (a 0)⁻¹) * a 0) * a 3)) * k ^ 2 =
            a 0 * (a 1 ^ 2 * k) * k⁻¹ * (a 0)⁻¹ * (a 3 ^ 2 * k) * k := by simp [pow_two, mul_assoc]
        _ = 1 := by
          rw [h2, h2, mul_one, mul_one, (hk' 0).symm.inv_right.eq, mul_inv_cancel_right,
            inv_mul_cancel]
    rw [← h] at hprod
    simpa using hprod
  have hxy : Commute (a 1 * (a 0)⁻¹) (a 3 * (a 0)⁻¹) := by
    have hx' (i) : a 0 * (a i * (a 0)⁻¹) = (a i * (a 0)⁻¹)⁻¹ * a 0 := by
      rw [← hx, inv_mul_cancel_right]
    have h := h2 2
    rw [ha2, pow_two, mul_assoc _ (a 0), ← mul_assoc (a 0), ← mul_assoc (a 0), hx',
      mul_assoc _ (a 0), hx', ← mul_assoc, mul_assoc _ (a 0) k, ← hinv, mul_inv_eq_one,
      ← mul_assoc _ _ (a 0), ← mul_assoc _ _ (a 0), mul_eq_right, ← mul_inv_rev,
      mul_inv_eq_one] at h
    exact h
  obtain ⟨E, hEx, hEy, hEt⟩ := exists_torusBundle_hom hxy (hx 1) (hx 3)
  let F : G →* TorusBundleGroup :=
    PresentedGroup.toGroup (lift_pillowcaseGen (x := x) (y := y) (t := t) (ht _) (ht _)
      (by simp only [x, y, ← map_mul, mul_comm]) hp)
  have hF (g) : F (PresentedGroup.of g) = pillowcaseGen x y t g := PresentedGroup.toGroup.of _
  refine ⟨F.toMulEquiv E (PresentedGroup.ext fun g => ?_) (SemidirectProduct.hom_ext ?_ ?_)⟩
  · rw [MonoidHom.comp_apply, hF]
    obtain _ | i | j | j := g
    · change E (t ^ 2)⁻¹ = k
      rw [map_inv, map_pow, hEt, inv_eq_of_mul_eq_one_right (h2 0)]
    · fin_cases i
      · exact hEt
      · change E (x * t) = a 1
        rw [map_mul, hEx, hEt, inv_mul_cancel_right]
      · change E (x * y * t) = a 2
        rw [map_mul, map_mul, hEx, hEy, hEt, ha2]
      · change E (y * t) = a 3
        rw [map_mul, hEy, hEt, inv_mul_cancel_right]
    · exact j.elim0
    · exact j.elim0
  · refine hom_ext_int_prod ?_ ?_
    · refine (congrArg F hEx).trans ?_
      rw [map_mul, map_inv, hF, hF]
      exact mul_inv_cancel_right _ _
    · refine (congrArg F hEy).trans ?_
      rw [map_mul, map_inv, hF, hF]
      exact mul_inv_cancel_right _ _
  · exact MonoidHom.ext_mint ((congrArg F hEt).trans (hF _))

end Published3.Seifert
