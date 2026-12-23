import Canon.Lemmas.Subfactor.Intermediate.Projection
import Canon.Lemmas.Subfactor.Normalizer.Basic
import Canon.Lemmas.Subfactor.TowerShiftBy

/-!
# Symmetries of an inclusion from normalisers one step up

Let `T 0 ⊆ T 1 ⊆ T 2` start an algebraic Jones tower of an irreducible inclusion and let a unitary
`m` of `T 2` outside `T 1` normalise `T 1`. With `m e₁ = u e₁`, `u` a unitary of `T 1`, the map
`x ↦ u⋆ (m x m⋆) u` is an automorphism of `T 1` other than the identity that fixes `T 0`.

## Main results

* `FarTopology.Subfactor.exists_eq_smul_one_level_two`
* `FarTopology.Subfactor.exists_symmetry_of_isNormalizing`
-/

open Subfactor Subfactor.Tower Subfactor.Normalizer

namespace FarTopology.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  (h : IsAlgebraicJonesTower T e tr)
  (hirr : ∀ x ∈ T 1, (∀ n ∈ T 0, n * x = x * n) → ∃ c : ℂ, x = c • (1 : B))
include h hirr

/-- The second step of the tower of an irreducible inclusion is irreducible. -/
theorem exists_eq_smul_one_level_two {x : B} (hx : x ∈ T 2)
    (hc : ∀ y ∈ T 1, y * x = x * y) : ∃ c : ℂ, x = c • (1 : B) := by
  obtain ⟨y, hy, hxy⟩ := exists_mem_mul_e_one_eq h hx
  obtain ⟨c, hyc⟩ := hirr y hy fun n hn => by
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (mul_mem (h.mono 0 hn) hy) (mul_mem hy (h.mono 0 hn))) ?_)
    rw [sub_mul, sub_eq_zero]
    calc n * y * e 1 = n * x * e 1 := by rw [mul_assoc, ← hxy, ← mul_assoc]
      _ = x * (n * e 1) := by rw [hc n (h.mono 0 hn), mul_assoc]
      _ = x * (e 1 * n) := by rw [h.e_commute 0 hn]
      _ = y * (e 1 * n) := by rw [← mul_assoc, hxy, mul_assoc]
      _ = y * n * e 1 := by rw [h.e_commute 0 hn, mul_assoc]
  refine ⟨c, sub_eq_zero.1 (Intermediate.eq_zero_of_forall_mul_e h 0 fun z hz => ?_)⟩
  rw [sub_mul, ← hc z hz, sub_mul, mul_assoc z x, hxy, hyc, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, one_mul, one_mul, mul_smul_comm, sub_self]

/-- **A normaliser one step up gives a symmetry.** -/
theorem exists_symmetry_of_isNormalizing {m : B} (hm : IsNormalizing (fun k => T (k + 1)) m)
    (hm1 : m ∉ T 1) :
    ∃ θ : T 1 ≃⋆ₐ[ℂ] T 1, (∀ x : T 1, (x : B) ∈ T 0 → θ x = x) ∧ ∃ x, θ x ≠ x := by
  have hm' := hm.inv (isAlgebraicJonesTower_succ h) fun x hx hc =>
    exists_eq_smul_one_level_two h hirr hx hc
  have hinv : ∀ {x : B}, x ∈ T 1 → m * x * star m ∈ T 1 := fun {x} hx => by
    have := hm'.conj_mem x hx
    rwa [star_star] at this
  obtain ⟨u, hu, hue⟩ := exists_mem_mul_e_one_eq h (hm.mem : m ∈ T 2)
  have huu' : cexp T tr 0 (star u * u) = 1 := by
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (h.mono 0 (cexp_mem T tr 0 _)) (one_mem _)) ?_)
    rw [sub_mul, sub_eq_zero, ← e_mul_mul_e_eq_cexp h (mul_mem (star_mem hu) hu), one_mul]
    calc e 1 * (star u * u) * e 1 = star (u * e 1) * (u * e 1) := by
          rw [star_mul, h.star_e 0]; simp only [mul_assoc]
      _ = e 1 * (star m * m) * e 1 := by
          rw [← hue, star_mul, h.star_e 0]; simp only [mul_assoc]
      _ = e 1 := by rw [hm.isometry, mul_one, h.e_mul_self 0]
  have hint : ∀ n ∈ T 0, m * n * star m * u = u * n := fun n hn => by
    have hn1 := h.mono 0 hn
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (mul_mem (hinv hn1) hu) (mul_mem hu hn1)) ?_)
    rw [sub_mul, sub_eq_zero]
    calc m * n * star m * u * e 1 = m * n * (star m * m) * e 1 := by
          rw [mul_assoc _ u, ← hue]; simp only [mul_assoc]
      _ = m * (e 1 * n) := by rw [hm.isometry, mul_one, h.e_commute 0 hn, mul_assoc]
      _ = u * n * e 1 := by rw [← mul_assoc, hue, mul_assoc, h.e_commute 0 hn, mul_assoc]
  obtain ⟨c, hc⟩ := hirr (star u * u) (mul_mem (star_mem hu) hu) fun n hn => by
    have h1 := congrArg star (hint (star n) (star_mem hn))
    simp only [star_mul, star_star] at h1
    calc n * (star u * u) = star u * (m * (n * star m)) * u := by rw [← mul_assoc, ← h1]
      _ = star u * (m * n * star m * u) := by simp only [mul_assoc]
      _ = star u * u * n := by rw [hint n hn, mul_assoc]
  have huu : star u * u = 1 := by
    rw [hc, cexp_smul h c (one_mem _), cexp_of_mem h (one_mem (T 0))] at huu'
    rw [hc, huu']
  have huu2 : u * star u = 1 := by
    refine (sub_eq_zero.1 (h.eq_zero_of_tr_star_mul_self
      (sub_mem (one_mem _) (mul_mem hu (star_mem hu))) ?_)).symm
    have hQ : star (1 - u * star u) * (1 - u * star u) = 1 - u * star u := by
      have h1 : u * star u * (u * star u) = u * star u := by
        rw [mul_assoc, ← mul_assoc (star u), huu, one_mul]
      rw [star_sub, star_one, star_mul, star_star, sub_mul, one_mul, mul_sub, mul_one, h1,
        sub_self, sub_zero]
    rw [hQ, map_sub, h.tr_mul_comm 1 u hu _ (star_mem hu), huu, sub_self]
  let θ : T 1 ≃⋆ₐ[ℂ] T 1 :=
    { toFun := fun x => ⟨star u * (m * x * star m) * u,
        mul_mem (mul_mem (star_mem hu) (hinv x.2)) hu⟩
      invFun := fun x => ⟨star m * (u * x * star u) * m,
        hm.conj_mem _ (mul_mem (mul_mem hu x.2) (star_mem hu))⟩
      left_inv := fun x => Subtype.ext <| by
        show star m * (u * (star u * (m * x * star m) * u) * star u) * m = x
        simp only [← mul_assoc, hm.isometry, huu2, one_mul]
        simp only [mul_assoc, hm.isometry, huu2, mul_one]
      right_inv := fun x => Subtype.ext <| by
        show star u * (m * (star m * (u * x * star u) * m) * star m) * u = x
        simp only [← mul_assoc, hm.coisometry, huu, one_mul]
        simp only [mul_assoc, hm.coisometry, huu, mul_one]
      map_mul' := fun x y => Subtype.ext <| by
        show star u * (m * ((x : B) * y) * star m) * u =
          star u * (m * x * star m) * u * (star u * (m * y * star m) * u)
        simp only [mul_assoc]
        rw [← mul_assoc u (star u), huu2, one_mul, ← mul_assoc (star m) m, hm.isometry, one_mul]
      map_add' := fun x y => Subtype.ext <| by
        show star u * (m * ((x : B) + y) * star m) * u = _
        simp only [mul_add, add_mul]
        rfl
      map_star' := fun x => Subtype.ext <| by
        show star u * (m * star (x : B) * star m) * u = star (star u * (m * x * star m) * u)
        simp only [star_mul, star_star, mul_assoc]
      map_smul' := fun a x => Subtype.ext <| by
        show star u * (m * (a • (x : B)) * star m) * u = a • (star u * (m * x * star m) * u)
        simp only [mul_smul_comm, smul_mul_assoc] }
  refine ⟨θ, fun x hx => Subtype.ext ?_, ?_⟩
  · show star u * (m * x * star m) * u = x
    rw [mul_assoc (star u), hint _ hx, ← mul_assoc, huu, one_mul]
  by_contra hall
  push Not at hall
  obtain ⟨l, hl⟩ := exists_eq_smul_one_level_two h hirr
    (mul_mem (h.mono 1 (star_mem hu)) hm.mem : star u * m ∈ T 2) fun y hy => by
      have h1 : star u * (m * y * star m) * u = y := congrArg Subtype.val (hall ⟨y, hy⟩)
      nth_rewrite 1 [← h1]
      simp only [mul_assoc]
      rw [← mul_assoc u (star u), huu2, one_mul, hm.isometry, mul_one]
  refine hm1 ?_
  have h1 := congrArg (u * ·) hl
  simp only [← mul_assoc, huu2, one_mul, mul_smul_comm, mul_one] at h1
  rw [h1]
  exact (T 1).smul_mem hu l

end FarTopology.Subfactor
