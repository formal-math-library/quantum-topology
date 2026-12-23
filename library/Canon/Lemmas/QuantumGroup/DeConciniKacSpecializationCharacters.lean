/-
The characters of the specialisation of the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationAntipode

/-!
# Characters of the specialised De Concini–Kac form

When no `ζ_i = ζ ^ d_i` is `1` or `-1`, an algebra map from the specialisation to the ground
field kills the `E_i` and the `F_i` and sends each `K_i` to `1` or `-1`. With the sign characters
(`exists_signCharacter`) this gives `2 ^ r` characters when `2 ≠ 0`.

## Main results

* `QuantumGroup.Uq.deConciniKacSpecialization.character_generators`: the values of a character.
* `QuantumGroup.Uq.deConciniKacSpecialization.characterEquiv`: the characters are these choices.
-/

noncomputable section

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The root lattice pairing of a simple root with itself. -/
private theorem pairing_single_self (i : I) :
    (RootDatum.rootLattice C).pairing i (Finsupp.single i 1) = (C.d i : ℤ) * 2 := by
  rw [show (Finsupp.single i 1 : I →₀ ℤ) = (RootDatum.rootLattice C).root i from rfl,
    LatticeDatum.pairing_root, C.cartan_diag]

/-- When `ζ_i ^ 2 ≠ 1`, a character kills `E_i` and `F_i` and sends `K_i` to `1` or `-1`. -/
theorem character_generators (χ : deConciniKacSpecialization k C ζ →ₐ[k] k) (i : I)
    (hi : (ζ ^ C.d i) ^ 2 ≠ 1) :
    χ (E k C ζ i) = 0 ∧ χ (F k C ζ i) = 0 ∧
      (χ (K k C ζ (Finsupp.single i 1)) = 1 ∨ χ (K k C ζ (Finsupp.single i 1)) = -1) := by
  obtain ⟨hK0, hKmul⟩ := K_relations k C ζ
  have hinv : χ (K k C ζ (Finsupp.single i 1)) * χ (K k C ζ (-Finsupp.single i 1)) = 1 := by
    rw [← map_mul, hKmul, add_neg_cancel, hK0, map_one]
  have hne0 : χ (K k C ζ (Finsupp.single i 1)) ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have hq : ζ ^ ((C.d i : ℤ) * 2) ≠ 1 := by
    intro h
    refine hi ?_
    rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact h
  have hE : χ (E k C ζ i) = 0 := by
    have h := congrArg χ (K_mul_E k C ζ (Finsupp.single i 1) i)
    rw [map_mul, map_smul, map_mul, pairing_single_self, smul_eq_mul] at h
    by_contra hne
    refine hq (Units.ext (mul_right_cancel₀ (mul_ne_zero hne hne0) ?_))
    rw [Units.val_one, one_mul, ← h, mul_comm]
  have hF : χ (F k C ζ i) = 0 := by
    have h := congrArg χ (K_mul_F k C ζ (Finsupp.single i 1) i)
    rw [map_mul, map_smul, map_mul, pairing_single_self, smul_eq_mul] at h
    by_contra hne
    refine hq (inv_eq_one.mp ?_)
    rw [← zpow_neg]
    refine Units.ext (mul_right_cancel₀ (mul_ne_zero hne hne0) ?_)
    rw [Units.val_one, one_mul, ← h, mul_comm]
  refine ⟨hE, hF, mul_self_eq_one_iff.mp ?_⟩
  have h := congrArg χ (E_mul_F_sub k C ζ i)
  rw [map_sub, map_smul, map_sub, map_mul, map_mul, hE, zero_mul, mul_zero, sub_zero, smul_zero,
    sub_eq_zero] at h
  rw [← hinv]
  exact congrArg _ h

variable {k C ζ}

/-- Two characters with the same values on the `E_i`, the `F_i` and the `K_i` are equal. -/
theorem algHom_ext_generators {A : Type*} [Ring A] [Algebra k A]
    {χ ψ : deConciniKacSpecialization k C ζ →ₐ[k] A}
    (hE : ∀ i, χ (E k C ζ i) = ψ (E k C ζ i)) (hF : ∀ i, χ (F k C ζ i) = ψ (F k C ζ i))
    (hK : ∀ i, χ (K k C ζ (Finsupp.single i 1)) = ψ (K k C ζ (Finsupp.single i 1))) :
    χ = ψ := by
  obtain ⟨hK0, hKmul⟩ := K_relations k C ζ
  let toHom : (deConciniKacSpecialization k C ζ →ₐ[k] A) → Multiplicative (I →₀ ℤ) →* A :=
    fun φ =>
      { toFun := fun μ => φ (K k C ζ μ.toAdd)
        map_one' := by rw [toAdd_one, hK0, map_one]
        map_mul' := fun μ ν => by rw [toAdd_mul, ← map_mul, hKmul] }
  have hgen : toHom χ = toHom ψ :=
    MonoidHom.toAdditiveRight.injective (Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int (hK i))
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top k C ζ) ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact hE i
  · exact hF i
  · exact DFunLike.congr_fun hgen (Multiplicative.ofAdd μ)

open Classical in
/-- When `2 ≠ 0` and no `ζ_i` squares to `1`, the characters of the specialisation correspond to
the choices of a sign at each simple root: the truth values of `χ (K_i) = 1`. -/
def characterEquiv (hζ : ∀ i, (ζ ^ C.d i) ^ 2 ≠ 1) (h2 : (2 : k) ≠ 0) :
    (deConciniKacSpecialization k C ζ →ₐ[k] k) ≃ (I → Bool) where
  toFun χ i := decide (χ (K k C ζ (Finsupp.single i 1)) = 1)
  invFun b := (exists_signCharacter k C ζ fun i => if b i then 1 else -1).choose
  left_inv χ := by
    have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination (-1 : k) * h)
    obtain ⟨hE, hF, hK⟩ := (exists_signCharacter k C ζ fun i =>
      if decide (χ (K k C ζ (Finsupp.single i 1)) = 1) then 1 else -1).choose_spec
    refine algHom_ext_generators (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [hE, (character_generators k C ζ χ i (hζ i)).1]
    · rw [hF, (character_generators k C ζ χ i (hζ i)).2.1]
    · rw [hK]
      rcases (character_generators k C ζ χ i (hζ i)).2.2 with h | h <;> simp [h, hne]
  right_inv b := by
    funext i
    have hne : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination (-1 : k) * h)
    obtain ⟨-, -, hK⟩ := (exists_signCharacter k C ζ fun i => if b i then 1 else -1).choose_spec
    simp only [hK]
    cases b i <;> simp [hne]

/-- There are `2 ^ r` characters. -/
theorem card_character [Fintype I] (hζ : ∀ i, (ζ ^ C.d i) ^ 2 ≠ 1) (h2 : (2 : k) ≠ 0) :
    Nat.card (deConciniKacSpecialization k C ζ →ₐ[k] k) = 2 ^ Fintype.card I := by
  rw [Nat.card_congr (characterEquiv hζ h2), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool]

end QuantumGroup.Uq.deConciniKacSpecialization

end
