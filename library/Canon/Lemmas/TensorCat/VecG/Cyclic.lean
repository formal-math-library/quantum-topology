/-
Graded vector spaces in the matrix model: the pointed modular category of the cyclic group
of order 25 and two embeddings of the trivially braided category of the cyclic group of
order 5.
-/
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.Unitary
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The pointed modular category of the cyclic group of order 25

In the matrix model of graded vector spaces over the complex numbers:

* `TensorCat.VecG.cyclic25Cocycle`: the abelian 3-cocycle with trivial associator and
  braiding `ζ ^ (a b)` on the cyclic group of order `25`, for the primitive 25th root of unity
  `TensorCat.VecG.zeta25`; its category is a unitary modular category
  (`TensorCat.VecG.isUnitaryModular_cyclic25`).
* `TensorCat.VecG.rep5To25 m`: the embedding `j ↦ 5 m j` of the trivially braided category of
  the cyclic group of order `5`. For `m = 1` and `m = 2` it is injective on degrees
  (`TensorCat.VecG.rep5To25_injective`) and the centralizer of its image is its image
  (`TensorCat.VecG.centralizer_map_mugerCenter_rep5To25`).
* `TensorCat.VecG.exists_doubleBraiding_rep5To25_one`,
  `TensorCat.VecG.not_exists_doubleBraiding_rep5To25_two`: the two embeddings are told apart
  by the double braiding scalars against the image of the line of degree `1`.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

/-- A primitive 25th root of unity, as a unit of the complex numbers. -/
noncomputable def zeta25 : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 25 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_zeta25 : IsPrimitiveRoot zeta25 25 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 25 (by norm_num))

theorem zeta25_pow : zeta25 ^ 25 = 1 := isPrimitiveRoot_zeta25.pow_eq_one

theorem orderOf_zeta25_sq : orderOf (zeta25 ^ 2) = 25 :=
  (isPrimitiveRoot_zeta25.pow_of_coprime 2 (by decide)).eq_orderOf.symm

theorem norm_zeta25 : ‖(zeta25 : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, zeta25_pow, Units.val_one]) (by norm_num : 25 ≠ 0)

/-- The abelian 3-cocycle of the pointed modular category of the cyclic group of order `25`
with braiding `ζ ^ (a b)`, for a primitive 25th root of unity `ζ`. -/
noncomputable def cyclic25Cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 25)) ℂˣ :=
  mulAbelianCocycles₃.cyclic zeta25 (by rw [pow_mul', zeta25_pow, one_pow])
    (by rw [pow_mul, zeta25_pow, one_pow])

theorem cyclic25Cocycle_assoc (a b c : Multiplicative (ZMod 25)) :
    cyclic25Cocycle.1.1 a b c = 1 :=
  cyclicAssoc_eq_one zeta25 zeta25_pow a b c

theorem cyclic25Cocycle_braid (a b : Multiplicative (ZMod 25)) :
    cyclic25Cocycle.1.2 a b = zeta25 ^ (a.toAdd.val * b.toAdd.val) := rfl

theorem cyclic25Cocycle_pairing (a b : Multiplicative (ZMod 25)) :
    cyclic25Cocycle.1.2 a b * cyclic25Cocycle.1.2 b a =
      (zeta25 ^ 2) ^ (a.toAdd.val * b.toAdd.val) :=
  cyclicBraid_mul_cyclicBraid zeta25 a b

instance isUnitaryAbelianCocycle_cyclic25Cocycle : IsUnitaryAbelianCocycle cyclic25Cocycle where
  norm_assoc_eq_one a b c := by
    rw [cyclic25Cocycle_assoc, Units.val_one, norm_one]
  norm_braid_eq_one a b := by
    rw [cyclic25Cocycle_braid, Units.val_pow_eq_pow_val, norm_pow, norm_zeta25, one_pow]

/-- The pointed category of the cyclic group of order `25` with braiding `ζ ^ (a b)` is a
unitary modular category. -/
instance isUnitaryModular_cyclic25 :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle)) :=
  isUnitaryModular ((cyclicBraid_radical_trivial_iff zeta25
    (by rw [pow_mul', zeta25_pow, one_pow])).2 orderOf_zeta25_sq)

/-- The additive map `j ↦ 5 j` from the cyclic group of order `5` to that of order `25`. -/
def fiveHom : ZMod 5 →+ ZMod 25 :=
  AddMonoidHom.mk' (fun j => 5 * (j.val : ZMod 25)) (by decide)

theorem five_dvd_val_mul_fiveHom (m : ZMod 25) (j : ZMod 5) : 5 ∣ (m * fiveHom j).val := by
  revert m j
  decide

/-- The embedding `j ↦ 5 m j` of the trivially braided category of the cyclic group of order
`5` in the pointed modular category of the cyclic group of order `25`. -/
noncomputable def rep5To25 (m : ZMod 25) :
    AbelianCocycleHom (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ)
      cyclic25Cocycle where
  toMonoidHom := AddMonoidHom.toMultiplicative ((AddMonoidHom.mulLeft m).comp fiveHom)
  map_cocycle a b c := cyclic25Cocycle_assoc _ _ _
  map_braid a b := by
    obtain ⟨s, hs⟩ := five_dvd_val_mul_fiveHom m a.toAdd
    obtain ⟨t, ht⟩ := five_dvd_val_mul_fiveHom m b.toAdd
    change zeta25 ^ ((m * fiveHom a.toAdd).val * (m * fiveHom b.toAdd).val) = 1
    rw [hs, ht, show 5 * s * (5 * t) = 25 * (s * t) by ring, pow_mul, zeta25_pow, one_pow]

theorem rep5To25_injective {m : ZMod 25} (hm : m = 1 ∨ m = 2) :
    Function.Injective (rep5To25 m).toMonoidHom := by
  intro a b h
  have h' : m * fiveHom a.toAdd = m * fiveHom b.toAdd := congrArg Multiplicative.toAdd h
  apply Multiplicative.toAdd.injective
  revert h'
  generalize a.toAdd = x
  generalize b.toAdd = y
  revert x y
  rcases hm with rfl | rfl <;> decide

theorem mem_range_rep5To25 {m : ZMod 25} (hm : m = 1 ∨ m = 2) (g : ZMod 25)
    (h : 25 ∣ g.val * (m * fiveHom 1).val) : ∃ j : ZMod 5, m * fiveHom j = g := by
  revert g
  rcases hm with rfl | rfl <;> decide

/-- The lines of degrees `5 m j`, for `m = 1` or `m = 2`, are the only ones that centralize
all of them: the centralizer of the image of the Müger centre under the embedding
`j ↦ 5 m j` is the image of the embedding. -/
theorem centralizer_map_mugerCenter_rep5To25 {m : ZMod 25} (hm : m = 1 ∨ m = 2) :
    centralizer ((mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ)))).map
        (pushforward (rep5To25 m).toCocycleHom)) =
      (pushforward (rep5To25 m).toCocycleHom).essImage := by
  refine centralizer_map_mugerCenter_eq _ (fun g => ⟨fun hg => ?_, ?_⟩)
  · have h1 := hg (Multiplicative.ofAdd 1) (fun _ => mul_one 1)
    rw [cyclic25Cocycle_pairing, ← orderOf_dvd_iff_pow_eq_one, orderOf_zeta25_sq] at h1
    obtain ⟨j, hj⟩ := mem_range_rep5To25 hm g.toAdd h1
    exact ⟨Multiplicative.ofAdd j, congrArg Multiplicative.ofAdd hj⟩
  · rintro ⟨a, rfl⟩ h -
    rw [cyclic25Cocycle_pairing, ← orderOf_dvd_iff_pow_eq_one, orderOf_zeta25_sq]
    obtain ⟨s, hs⟩ := five_dvd_val_mul_fiveHom m a.toAdd
    obtain ⟨t, ht⟩ := five_dvd_val_mul_fiveHom m h.toAdd
    change 25 ∣ (m * fiveHom a.toAdd).val * (m * fiveHom h.toAdd).val
    rw [hs, ht]
    exact ⟨s * t, by ring⟩

/-- In the pointed modular category of the cyclic group of order `25`, the line `X` of degree
`1` has double braiding `ζ ^ 2` with itself and `ζ ^ 10` with the image of the line of degree
`1` under the embedding `j ↦ 5 j`. -/
theorem exists_doubleBraiding_rep5To25_one :
    ∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle), 𝟙 X ≠ 0 ∧
      (β_ X X).hom ≫ (β_ X X).hom = ((zeta25 ^ 2 : ℂˣ) : ℂ) • 𝟙 (X ⊗ X) ∧
      (β_ X ((pushforward (rep5To25 1).toCocycleHom).obj
            (single ℂ _ (Multiplicative.ofAdd 1)))).hom ≫
          (β_ ((pushforward (rep5To25 1).toCocycleHom).obj
            (single ℂ _ (Multiplicative.ofAdd 1))) X).hom =
        ((zeta25 ^ 10 : ℂˣ) : ℂ) • 𝟙 (X ⊗ (pushforward (rep5To25 1).toCocycleHom).obj
          (single ℂ _ (Multiplicative.ofAdd 1))) := by
  refine ⟨single ℂ _ (Multiplicative.ofAdd 1), id_single_ne_zero _, ?_, ?_⟩
  · have h := double_braiding_single (k := ℂ) (ζ := cyclic25Cocycle) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)
    rw [cyclic25Cocycle_pairing, show (Multiplicative.toAdd (Multiplicative.ofAdd
      (1 : ZMod 25))).val * (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 25))).val = 1
      from by decide, pow_one] at h
    exact h
  · have h := double_braiding_single (k := ℂ) (ζ := cyclic25Cocycle) (Multiplicative.ofAdd 1)
      ((rep5To25 1).toMonoidHom (Multiplicative.ofAdd 1))
    rw [cyclic25Cocycle_pairing, show (Multiplicative.toAdd (Multiplicative.ofAdd
      (1 : ZMod 25))).val * (Multiplicative.toAdd ((rep5To25 1).toMonoidHom
      (Multiplicative.ofAdd 1))).val = 5 from by decide, ← pow_mul] at h
    exact h

theorem not_modEq_rep5To25 (u : ZMod 25)
    (h1 : u.val * ((2 : ZMod 25) * fiveHom 1).val ≡ 5 [MOD 25])
    (h2 : u.val * u.val ≡ 1 [MOD 25]) : False := by
  revert u
  decide

/-- In the pointed modular category of the cyclic group of order `25`, no non-zero object
has double braiding `ζ ^ 2` with itself and `ζ ^ 10` with the image of the line of degree `1`
under the embedding `j ↦ 10 j`: its basis vectors would have degrees `u` with `u ^ 2 = 1` and
`10 u = 5` modulo `25`. -/
theorem not_exists_doubleBraiding_rep5To25_two :
    ¬ ∃ X : VecG ℂ (mulAbelianCocycles₃.toCocycle cyclic25Cocycle), 𝟙 X ≠ 0 ∧
      (β_ X X).hom ≫ (β_ X X).hom = ((zeta25 ^ 2 : ℂˣ) : ℂ) • 𝟙 (X ⊗ X) ∧
      (β_ X ((pushforward (rep5To25 2).toCocycleHom).obj
            (single ℂ _ (Multiplicative.ofAdd 1)))).hom ≫
          (β_ ((pushforward (rep5To25 2).toCocycleHom).obj
            (single ℂ _ (Multiplicative.ofAdd 1))) X).hom =
        ((zeta25 ^ 10 : ℂˣ) : ℂ) • 𝟙 (X ⊗ (pushforward (rep5To25 2).toCocycleHom).obj
          (single ℂ _ (Multiplicative.ofAdd 1))) := by
  rintro ⟨X, hX, h1, h2⟩
  have hne : Nonempty X.ι := by
    by_contra hemp
    exact hX (hom_ext fun i _ => absurd ⟨i⟩ hemp)
  obtain ⟨i⟩ := hne
  have p1 := Units.ext (pairing_eq_of_double_braiding_eq_smul _ _ h1 i i)
  have p2 := Units.ext (pairing_eq_of_double_braiding_eq_smul _ _ h2 i PUnit.unit)
  rw [cyclic25Cocycle_pairing, ← pow_one (zeta25 ^ 2), ← pow_mul, pow_eq_pow_iff_modEq,
    orderOf_zeta25_sq] at p1
  rw [cyclic25Cocycle_pairing, show zeta25 ^ 10 = (zeta25 ^ 2) ^ 5 by rw [← pow_mul],
    pow_eq_pow_iff_modEq, orderOf_zeta25_sq] at p2
  exact not_modEq_rep5To25 _ p2 (by simpa using p1)

end VecG

end TensorCat
