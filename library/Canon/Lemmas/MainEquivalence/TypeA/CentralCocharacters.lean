import Canon.Lemmas.MainEquivalence.Groups.FundamentalWeights
import Canon.Lemmas.MainEquivalence.TypeA.FaithfulClasses

/-!
# Cocharacters that end at the centre

Let `G` be simply connected of type `A`, so `G = SL (m + 1)`.  For each simple root there is a
cocharacter that takes it to `m + 1` and the other simple roots to zero.  Its value at a primitive
root of unity of order `m + 1` is a point of the centre, and a faithful character of the centre is
not trivial there.

## Main results

* `SatakeTheory.MainEquivalence.exists_centralRotation`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra LanglandsStatement MonoidalCategory
open _root_.MainEquivalence (IsTypeA exists_basis_isCoroot)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

/-- **Cocharacters that end at central points** of `SL (m + 1)`. -/
theorem exists_centralRotation (hG : IsReductive k H) {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤)
    {χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
      hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))) →* kˣ}
    (hχ : Function.Injective χ) (i : Fin m) :
    ∃ (l : Λ →+ ℤ) (ζ : kˣ) (z : 𝟙_ _ ⟶ _) (p : ℤ),
      (∀ j, l (α j) = if i = j then (m : ℤ) + 1 else 0) ∧
      (∀ β : Λ, pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z = ζ ^ l β) ∧
      IsPrimitiveRoot ζ (m + 1) ∧ χ z = ζ ^ p ∧ ¬ (m : ℤ) + 1 ∣ p := by
  obtain ⟨ω, hω⟩ := exists_basis_isCoroot hG hP hα.injective hα.range_eq
  let l : Λ →+ ℤ := ∑ j : Fin m, (min ((j : ℤ) + 1) (i + 1) *
    (m + 1 - max ((j : ℤ) + 1) (i + 1))) • (ω.coord j).toAddMonoidHom
  have hl (j : Fin m) : l (α j) = if i = j then (m : ℤ) + 1 else 0 := by
    rw [← sum_min_mul_cartanMatrix_A, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidHom.zsmul_apply, hα.coroot_apply j s _ (hω s), smul_eq_mul]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : kˣ, IsPrimitiveRoot ζ (m + 1) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (m + 1)
    exact ⟨_, hζ.isUnit_unit m.succ_ne_zero⟩
  have hζl : AddSubgroup.closure P.simpleRoots ≤
      ((zmultiplesHom (Additive kˣ) (.ofMul ζ)).comp l).ker := by
    rw [← hα.range_eq, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    change ζ ^ l (α j) = 1
    rw [hl]
    split_ifs
    · exact_mod_cast hζ.pow_eq_one
    · exact zpow_zero ζ
  obtain ⟨z, hz⟩ := exists_pointCharacter_eq (AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift _ ((zmultiplesHom (Additive kˣ) (.ofMul ζ)).comp l) hζl))
  have hz' (β : Λ) : pointCharacter (β : Λ ⧸ AddSubgroup.closure P.simpleRoots) z = ζ ^ l β := hz β
  have hzm : z ^ (m + 1) = 1 := eq_of_pointCharacter_eq fun β => by
    obtain ⟨β, rfl⟩ := QuotientAddGroup.mk_surjective β
    rw [map_pow, map_one, hz', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  obtain ⟨p, -, hp⟩ : ∃ p < m + 1, (ζ : k) ^ p = χ z :=
    (IsPrimitiveRoot.coe_units_iff.2 hζ).eq_pow_of_pow_eq_one
      (by rw [← Units.val_pow_eq_pow_val, ← map_pow, hzm, map_one, Units.val_one])
  have hp' : χ z = ζ ^ (p : ℤ) := Units.ext (by exact_mod_cast hp.symm)
  refine ⟨l, ζ, z, p, hl, hz', hζ, hp', fun h => ?_⟩
  obtain rfl : z = 1 := hχ (hp'.trans ((hζ.zpow_eq_one_iff_dvd _).2 (by exact_mod_cast h)) |>.trans
    (map_one χ).symm)
  have h₁ := (hζ.zpow_eq_one_iff_dvd _).1 ((hz' (ω ⟨0, i.pos⟩)).symm.trans (map_one _))
  have h₂ : l (ω ⟨0, i.pos⟩) = m - i := by
    rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single ⟨0, i.pos⟩]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
  have := i.2
  rw [h₂] at h₁
  have := Int.le_of_dvd (by omega) h₁
  omega

end SatakeTheory.MainEquivalence
