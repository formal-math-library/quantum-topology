/-
The linear lifts of a projective representation of the modular group.
-/
import Canon.Lemmas.ModularGroup.Presentation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The twelve linear lifts of a projective representation of `SL(2, ℤ)`

Over an algebraically closed field every projective representation of the modular group on
`k ^ n` comes from a linear one, and two linear lifts differ by a homomorphism from `SL(2, ℤ)` to
the non-zero scalars.  In characteristic zero there are twelve such homomorphisms, so that a
projective representation on a non-zero space has exactly twelve linear lifts.

* `ModularGroup.exists_mk_comp_eq`: a linear lift exists.
* `ModularGroup.mk_comp_eq_iff`: the lifts are the twists of one of them by characters.
* `ModularGroup.characterEquiv`, `ModularGroup.natCard_character`: the characters are the twelfth
  roots of unity.
* `ModularGroup.natCard_mk_comp_eq`: there are twelve lifts.
-/

open Matrix MatrixGroups

namespace ModularGroup

/-- In a commutative group the first relation of the modular group says `s t³ = 1`. -/
theorem mul_pow_three_eq_one {A : Type*} [CommGroup A] {s t : A} (h : (s * t) ^ 3 = s ^ 2) :
    s * t ^ 3 = 1 := by
  have h' : s ^ 2 * (s * t ^ 3) = s ^ 2 := by rw [← mul_assoc, ← pow_succ, ← mul_pow, h]
  exact mul_eq_left.1 h'

section Character

variable {k : Type*} [Field k]

/-- The homomorphisms from `SL(2, ℤ)` to the non-zero scalars are given by the twelfth roots of
unity, the images of `T`. -/
noncomputable def characterEquiv : (SL(2, ℤ) →* kˣ) ≃ rootsOfUnity 12 k where
  toFun χ := ⟨χ T, by
    obtain ⟨h₁, h₂⟩ := map_relations χ
    rw [mem_rootsOfUnity]
    calc χ T ^ 12 = χ S ^ 4 * (χ T ^ 3) ^ 4 := by rw [h₂, one_mul, ← pow_mul]
      _ = 1 := by rw [← mul_pow, mul_pow_three_eq_one h₁, one_pow]⟩
  invFun y := lift ((y : kˣ) ^ 3)⁻¹ y (by group) (by
    rw [inv_pow, ← pow_mul, (mem_rootsOfUnity 12 (y : kˣ)).1 y.2, inv_one])
  left_inv χ := monoidHom_ext
    ((lift_S _ _ _ _).trans
      (eq_inv_of_mul_eq_one_left (mul_pow_three_eq_one (map_relations χ).1)).symm)
    (lift_T _ _ _ _)
  right_inv _ := Subtype.ext (lift_T _ _ _ _)

/-- Over an algebraically closed field of characteristic zero the modular group has exactly
twelve homomorphisms to the non-zero scalars. -/
theorem natCard_character [IsAlgClosed k] [CharZero k] : Nat.card (SL(2, ℤ) →* kˣ) = 12 := by
  rw [Nat.card_congr characterEquiv]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity k 12

/-- A non-zero element of an algebraically closed field has a non-zero root of every positive
order. -/
theorem exists_units_pow_eq [IsAlgClosed k] (a : kˣ) {m : ℕ} (hm : 0 < m) :
    ∃ x : kˣ, x ^ m = a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
  refine ⟨Units.mk0 x ?_, Units.ext hx⟩
  rintro rfl
  exact a.ne_zero (by rw [← hx, zero_pow hm.ne'])

end Character

section Lift

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- The scalar matrices are central among the invertible ones. -/
theorem scalar_commute (x : kˣ) (A : GL n k) : Commute (GeneralLinearGroup.scalar n x) A :=
  (Subgroup.mem_center_iff.1
    (GeneralLinearGroup.center_eq_range_scalar (n := n) (R := k) ▸ ⟨x, rfl⟩) A).symm

/-- Over an algebraically closed field every projective representation of the modular group comes
from a linear one. -/
theorem exists_mk_comp_eq [IsAlgClosed k] (φ : SL(2, ℤ) →* ProjGenLinGroup n k) :
    ∃ ρ : SL(2, ℤ) →* GL n k, ProjGenLinGroup.mk.comp ρ = φ := by
  obtain ⟨A, hA⟩ := ProjGenLinGroup.mk_surjective (φ S)
  obtain ⟨B, hB⟩ := ProjGenLinGroup.mk_surjective (φ T)
  obtain ⟨h₁, h₂⟩ := map_relations φ
  rw [← hA, ← hB, ← map_mul, ← map_pow, ← map_pow, eq_comm, ProjGenLinGroup.mk_eq_mk_iff] at h₁
  rw [← hA, ← map_pow, ← map_one ProjGenLinGroup.mk, eq_comm, ProjGenLinGroup.mk_eq_mk_iff] at h₂
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  rw [one_mul] at hb
  obtain ⟨x, hx⟩ := exists_units_pow_eq b⁻¹ (m := 4) (by norm_num)
  obtain ⟨y, hy⟩ := exists_units_pow_eq (x * a)⁻¹ (m := 3) (by norm_num)
  refine ⟨lift (GeneralLinearGroup.scalar n x * A) (GeneralLinearGroup.scalar n y * B) ?_ ?_,
    monoidHom_ext ?_ ?_⟩
  · have h : GeneralLinearGroup.scalar n x * A * (GeneralLinearGroup.scalar n y * B) =
        GeneralLinearGroup.scalar n (x * y) * (A * B) := by
      rw [map_mul, (scalar_commute y A).symm.mul_mul_mul_comm]
    rw [h, (scalar_commute _ _).mul_pow, ← ha, (scalar_commute _ _).mul_pow,
      ← (scalar_commute a _).eq, ← mul_assoc, ← map_pow, ← map_mul, ← map_pow]
    congr 2
    rw [mul_pow, hy, mul_inv]
    group
  · rw [(scalar_commute _ _).mul_pow, ← hb, ← map_pow, ← map_mul, hx, inv_mul_cancel, map_one]
  · rw [MonoidHom.comp_apply, lift_S, map_mul, ProjGenLinGroup.mk_scalar, one_mul, hA]
  · rw [MonoidHom.comp_apply, lift_T, map_mul, ProjGenLinGroup.mk_scalar, one_mul, hB]

/-- Multiplication by a scalar is multiplication by the scalar matrix. -/
theorem units_smul_eq (x : kˣ) (A : GL n k) : x • A = GeneralLinearGroup.scalar n x * A := by
  ext i j
  simp [Units.smul_def]

/-- The twist of a linear representation of the modular group by a homomorphism to the non-zero
scalars. -/
def twist (χ : SL(2, ℤ) →* kˣ) (ρ : SL(2, ℤ) →* GL n k) : SL(2, ℤ) →* GL n k where
  toFun g := χ g • ρ g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g h := by
    simp only [units_smul_eq, map_mul]
    rw [(scalar_commute (χ h) (ρ g)).symm.mul_mul_mul_comm]

/-- A twist has the same projective representation. -/
theorem mk_comp_twist (χ : SL(2, ℤ) →* kˣ) (ρ : SL(2, ℤ) →* GL n k) :
    ProjGenLinGroup.mk.comp (twist χ ρ) = ProjGenLinGroup.mk.comp ρ := by
  ext1 g
  change ProjGenLinGroup.mk (χ g • ρ g) = ProjGenLinGroup.mk (ρ g)
  rw [units_smul_eq, map_mul, ProjGenLinGroup.mk_scalar, one_mul]

variable [Nonempty n]

/-- An invertible matrix determines the scalar by which it is multiplied. -/
theorem units_smul_left_injective (A : GL n k) : Function.Injective fun x : kˣ => x • A := by
  intro x y h
  have h' : GeneralLinearGroup.scalar n x = GeneralLinearGroup.scalar n y := by
    simpa only [units_smul_eq, mul_left_inj] using h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrArg (fun B : GL n k => (B : Matrix n n k) i i) h'
  simpa [Units.ext_iff] using this

/-- Two linear representations of the modular group on a non-zero space with the same projective
representation differ by exactly one homomorphism to the non-zero scalars. -/
theorem exists_twist_eq {ρ ρ' : SL(2, ℤ) →* GL n k}
    (h : ProjGenLinGroup.mk.comp ρ' = ProjGenLinGroup.mk.comp ρ) :
    ∃ χ : SL(2, ℤ) →* kˣ, twist χ ρ = ρ' := by
  have hu (g : SL(2, ℤ)) : ∃ u : kˣ, u • ρ g = ρ' g := by
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 (DFunLike.congr_fun h.symm g)
    exact ⟨u, by rw [units_smul_eq, (scalar_commute _ _).eq, hu]⟩
  choose u hu using hu
  refine ⟨MonoidHom.mk' u fun g g' => units_smul_left_injective (ρ (g * g')) ?_,
    MonoidHom.ext hu⟩
  simp only [hu]
  rw [map_mul, ← hu g, ← hu g', map_mul]
  simp only [units_smul_eq, map_mul]
  rw [(scalar_commute (u g') (ρ g)).symm.mul_mul_mul_comm]

/-- The linear lifts of a projective representation of the modular group on a non-zero space are
the twists of one of them by homomorphisms to the non-zero scalars. -/
theorem mk_comp_eq_iff {φ : SL(2, ℤ) →* ProjGenLinGroup n k} {ρ : SL(2, ℤ) →* GL n k}
    (hρ : ProjGenLinGroup.mk.comp ρ = φ) (ρ' : SL(2, ℤ) →* GL n k) :
    ProjGenLinGroup.mk.comp ρ' = φ ↔ ∃ χ : SL(2, ℤ) →* kˣ, ∀ g, ρ' g = χ g • ρ g := by
  subst hρ
  constructor
  · intro h
    obtain ⟨χ, rfl⟩ := exists_twist_eq h
    exact ⟨χ, fun _ => rfl⟩
  · rintro ⟨χ, h⟩
    rw [show ρ' = twist χ ρ from MonoidHom.ext h, mk_comp_twist]

/-- A projective representation of the modular group on a non-zero space over an algebraically
closed field of characteristic zero has exactly twelve linear lifts. -/
theorem natCard_mk_comp_eq [IsAlgClosed k] [CharZero k] (φ : SL(2, ℤ) →* ProjGenLinGroup n k) :
    Nat.card {ρ : SL(2, ℤ) →* GL n k // ProjGenLinGroup.mk.comp ρ = φ} = 12 := by
  obtain ⟨ρ, rfl⟩ := exists_mk_comp_eq φ
  rw [← natCard_character (k := k)]
  let f (χ : SL(2, ℤ) →* kˣ) : {ρ' : SL(2, ℤ) →* GL n k //
      ProjGenLinGroup.mk.comp ρ' = ProjGenLinGroup.mk.comp ρ} := ⟨twist χ ρ, mk_comp_twist χ ρ⟩
  refine (Nat.card_eq_of_bijective f ⟨fun χ χ' h => ?_, fun ρ' => ?_⟩).symm
  · exact MonoidHom.ext fun g => units_smul_left_injective (ρ g)
      (DFunLike.congr_fun (congrArg Subtype.val h) g)
  · obtain ⟨χ, hχ⟩ := exists_twist_eq ρ'.2
    exact ⟨χ, Subtype.ext hχ⟩

end Lift

end ModularGroup
