/-
The correction term of two solid tori is unique.
-/
import Canon.Lemmas.Walker.LensSpace.SolidTorus
import Canon.Lemmas.Walker.Turning.Unmoved

/-!
# The correction term of two solid tori

The representations of the group of a punctured torus that extend to a solid torus are those that
come from the infinite cyclic group.  So Walker's correction term of two solid tori is unique.

## Main results

* `ComparisonTheorems.Walker.Torus.range_comp_toInt`
* `ComparisonTheorems.Walker.Torus.isCorrectionTerm_unique`
-/

open Function Matrix Set

namespace ComparisonTheorems.Walker.Torus

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- The homomorphism to the infinite cyclic group with the values `n k` at the two generators. -/
def toInt (n : Fin (2 * 1) → ℤ) : F →* Multiplicative ℤ :=
  c.lift fun k => .ofAdd (n k)

/-- If the two values are coprime, this homomorphism is surjective. -/
theorem surjective_toInt {n : Fin (2 * 1) → ℤ} (hn : IsCoprime (n 0) (n 1)) :
    Surjective (toInt c n) := by
  intro t
  obtain ⟨a, b, hab⟩ := hn
  refine ⟨c 0 ^ (a * t.toAdd) * c 1 ^ (b * t.toAdd), ?_⟩
  rw [toInt, map_mul, map_zpow, map_zpow, lift_basis, lift_basis, ← ofAdd_zsmul, ← ofAdd_zsmul,
    ← ofAdd_add]
  refine congrArg Multiplicative.ofAdd (?_ : _ = t.toAdd)
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]
  linear_combination t.toAdd * hab

/-- The representations that extend to a solid torus are those that come from the infinite cyclic
group. -/
theorem range_comp_toInt (n : Fin (2 * 1) → ℤ) :
    (range fun σ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp (toInt c n)) =
      solidTorus c n := by
  ext ρ
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ (.ofAdd 1), fun k => ?_⟩
    rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id, MonoidHom.comp_apply, toInt, lift_basis]
  · rintro ⟨C, hC⟩
    refine ⟨zpowersHom _ C, c.ext_hom _ _ fun k => ?_⟩
    rw [hC, MonoidHom.comp_apply, toInt, lift_basis, zpowersHom_apply, toAdd_ofAdd]

/-- **The correction term of two solid tori is unique.** -/
theorem isCorrectionTerm_unique {m n : Fin (2 * 1) → ℤ} (hm : IsCoprime (m 0) (m 1))
    (hn : IsCoprime (n 0) (n 1)) {χ : F →* Circle} {r r' : ℝ}
    (h : IsCorrectionTerm c (fun _ => solidTorus c m) (solidTorus c n) χ r)
    (h' : IsCorrectionTerm c (fun _ => solidTorus c m) (solidTorus c n) χ r') : r = r' := by
  have hR (n) (a b : Fin 1 → F) : toInt c n (SU2Rep.commutatorProd a b 1) = 1 :=
    (SU2Rep.map_commutatorProd _ _ _ _).trans
      (SU2Rep.commutatorProd_eq_one_of_commute _ _ (fun _ => mul_comm _ _) _)
  let x : FreeGroupBasis (Fin 1) (Multiplicative ℤ) := .ofRepr FreeGroup.mulEquivIntOfUnique.symm
  rw [← range_comp_toInt, ← range_comp_toInt] at h h'
  exact h.unique_of_range (surjective_toInt c hm) (surjective_toInt c hn) (hR m _ _) (hR n _ _) x x
    h'

end ComparisonTheorems.Walker.Torus
