/-
The characters of the simply connected De Concini–Kac algebra.
-/
import Canon.Lemmas.QuantumGroup.SimplyConnectedSpecialization
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Characters of the simply connected De Concini–Kac algebra

A character of the weight lattice that takes the values `1` and `-1` at the simple roots extends to
the algebra `U_ζ` by `0` on the `E_i` and the `F_i`.  In type `A₁` over the complex numbers there
are no others: the four characters are the values `1, -1, i, -i` at the generator of the fundamental
weight.

## Main results

* `QuantumGroup.Uq.simplyConnectedSpecialization.exists_character`: the extension.
* `QuantumGroup.Uq.simplyConnectedSpecialization.card_character_typeA_one`: the number in type `A₁`.
-/

noncomputable section

namespace QuantumGroup.Uq.simplyConnectedSpecialization

open Multiplicative (ofAdd)

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)
  (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- A character of the weight lattice with the values `1` and `-1` at the simple roots extends to
the algebra by `0` on the `E_i` and the `F_i`. -/
theorem exists_character (χ : Multiplicative (I → ℤ) →* kˣ)
    (hχ : ∀ i, χ (ofAdd (C.weightDatum.root i)) ^ 2 = 1) :
    ∃ φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k, (∀ i, φ (E k C ζ hζ i) = 0) ∧
      (∀ i, φ (F k C ζ hζ i) = 0) ∧ ∀ x, φ (K k C ζ hζ x) = χ (ofAdd x) := by
  let ψ : Uq (RatFunc k) (genericParameter k) C.weightDatum →ₐ[RatFunc k] RatFunc k :=
    Uq.lift (fun _ => 0) (fun _ => 0) (fun x => algebraMap k _ (χ (ofAdd x))) (by simp)
      (fun x y => by rw [← map_mul, ← Units.val_mul, ← map_mul]; rfl) (by simp) (by simp)
      (fun i => by
        have h : χ (ofAdd (-C.weightDatum.root i)) = χ (ofAdd (C.weightDatum.root i)) := by
          rw [ofAdd_neg, map_inv, inv_eq_iff_mul_eq_one, ← sq, hχ]
        rw [h, mul_zero, sub_self, sub_self, smul_zero])
      (fun _ _ _ => rfl) (by simp [qSerre]) (by simp [qSerre])
  let ev := deConciniKacSpecialization.evalAt k ζ
  let φ : deConciniKacFormBase k C.weightDatum →ₐ[k] k :=
    ev.comp (((ψ.restrictScalars k).comp (deConciniKacFormBase k C.weightDatum).val).codRestrict
      (laurentSubalgebra k k) fun x => algHom_mem_of_mem_adjoin k k _ ψ (by
        rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
        · simp [ψ, zero_mem]
        · simp [ψ, zero_mem]
        · simp only [ψ, lift_K]
          exact (laurentSubalgebra k k).algebraMap_mem _)
        ((Subalgebra.mem_restrictScalars k).mp x.2))
  obtain ⟨g, hg, -⟩ := existsUnique_lift k C ζ hζ φ
    ((congrArg ev (Subtype.ext (ψ.commutes RatFunc.X))).trans
      (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ))
  refine ⟨g, fun i => (DFunLike.congr_fun hg _).trans ?_,
    fun i => (DFunLike.congr_fun hg _).trans ?_, fun x => (DFunLike.congr_fun hg _).trans ?_⟩
  · exact (congrArg ev (Subtype.ext (lift_E _ _ _ _ _ _ _ _ _ _ _ i))).trans (map_zero ev)
  · exact (congrArg ev (Subtype.ext (lift_F _ _ _ _ _ _ _ _ _ _ _ i))).trans (map_zero ev)
  · exact (congrArg ev (Subtype.ext (lift_K _ _ _ _ _ _ _ _ _ _ _ x))).trans (ev.commutes _)

/-- The values of a character at the `K_λ` form a character of the weight lattice. -/
def torusCharacter {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
    {hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}
    (φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k) : Multiplicative (I → ℤ) →* kˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x => φ (K k C ζ hζ x.toAdd)
      map_one' := by rw [toAdd_one, (K_relations k C ζ hζ).1, map_one]
      map_mul' := fun x y => by rw [toAdd_mul, ← map_mul, (K_relations k C ζ hζ).2] }

/-- The value at `K_λ`. -/
theorem torusCharacter_apply {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
    {hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}
    (φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k) (x : I → ℤ) :
    (torusCharacter φ (ofAdd x) : k) = φ (K k C ζ hζ x) :=
  rfl

/-- A character takes the value `1` or `-1` at the simple roots. -/
theorem torusCharacter_root_sq {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
    {hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}
    (φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k) (i : I) :
    torusCharacter φ (ofAdd (C.weightDatum.root i)) ^ 2 = 1 := by
  have h := congrArg φ (E_mul_F_sub k C ζ hζ i)
  rw [map_sub, map_smul, map_sub, map_mul, map_mul, mul_comm (φ (E k C ζ hζ i)), sub_self,
    smul_zero, sub_eq_zero, ← torusCharacter_apply, ← torusCharacter_apply, ofAdd_neg, map_inv] at h
  rw [sq, ← eq_inv_iff_mul_eq_one]
  exact Units.ext h

/-- A character kills `E_i` and `F_i` if some weight `λ` has `ζ ^ (λ, α_i) ≠ 1`. -/
theorem character_E_F {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
    {hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}
    (φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k) (i : I) (x : I → ℤ)
    (hx : ζ ^ C.weightDatum.pairing i x ≠ 1) : φ (E k C ζ hζ i) = 0 ∧ φ (F k C ζ hζ i) = 0 := by
  have hK : φ (K k C ζ hζ x) ≠ 0 := (torusCharacter φ (ofAdd x)).ne_zero
  constructor
  · have h := congrArg φ (K_mul_E k C ζ hζ x i)
    rw [map_mul, map_smul, map_mul, smul_eq_mul] at h
    by_contra hne
    refine hx (Units.ext (mul_right_cancel₀ (mul_ne_zero hne hK) ?_))
    rw [Units.val_one, one_mul, ← h, mul_comm]
  · have h := congrArg φ (K_mul_F k C ζ hζ x i)
    rw [map_mul, map_smul, map_mul, smul_eq_mul] at h
    by_contra hne
    refine hx (inv_eq_one.mp ?_)
    rw [← zpow_neg]
    refine Units.ext (mul_right_cancel₀ (mul_ne_zero hne hK) ?_)
    rw [Units.val_one, one_mul, ← h, mul_comm]

/-- **The characters at a parameter that is not too special**: if for every `i` some weight `λ` has
`ζ ^ (λ, α_i) ≠ 1`, they correspond to the characters of the weight lattice with the values `1` and
`-1` at the simple roots. -/
theorem torusCharacter_bijective {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
    {hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1}
    (h : ∀ i, ∃ x, ζ ^ C.weightDatum.pairing i x ≠ 1) :
    Function.Bijective fun φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k =>
      (⟨torusCharacter φ, torusCharacter_root_sq φ⟩ : {χ : Multiplicative (I → ℤ) →* kˣ //
        ∀ i, χ (ofAdd (C.weightDatum.root i)) ^ 2 = 1}) := by
  refine ⟨fun φ ψ e => ?_, fun χ => ?_⟩
  · refine AlgHom.ext_of_adjoin_eq_top (adjoin_eq_top k C ζ hζ) ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
    · obtain ⟨x, hx⟩ := h i
      rw [(character_E_F φ i x hx).1, (character_E_F ψ i x hx).1]
    · obtain ⟨x, hx⟩ := h i
      rw [(character_E_F φ i x hx).2, (character_E_F ψ i x hx).2]
    · exact congrArg Units.val (DFunLike.congr_fun (congrArg Subtype.val e) (ofAdd x))
  · obtain ⟨φ, -, -, hφ⟩ := exists_character k C ζ hζ χ.1 χ.2
    exact ⟨φ, Subtype.ext (MonoidHom.ext fun x => Units.ext (hφ x.toAdd))⟩

/-- **In type `A₁` over the complex numbers there are four characters**: the value at the generator
of the fundamental weight is `1`, `-1`, `i` or `-i`. -/
theorem card_character_typeA_one {ζ : ℂˣ}
    (hζ : ∀ i n, 0 < n → n ≤ (CartanDatum.typeA 1).d i → ζ ^ (2 * n) ≠ 1) :
    Nat.card (simplyConnectedSpecialization ℂ (CartanDatum.typeA 1) ζ hζ →ₐ[ℂ] ℂ) = 4 := by
  have h1 : ζ ≠ 1 := fun h => hζ 0 1 one_pos ((CartanDatum.typeA 1).d_pos 0) (by rw [h, one_pow])
  have hx : ∀ x : Fin 1 → ℤ, ofAdd x = ofAdd (fun _ => 1 : Fin 1 → ℤ) ^ x 0 := fun x => by
    rw [← ofAdd_zsmul]
    exact congrArg ofAdd (funext fun i => by simp [Subsingleton.elim i 0])
  have hr : ∀ i, ofAdd ((CartanDatum.typeA 1).weightDatum.root i) =
      ofAdd (fun _ => 1 : Fin 1 → ℤ) ^ (2 : ℤ) := fun i => by
    rw [hx]
    congr 1
    fin_cases i
    decide
  rw [Nat.card_congr (Equiv.ofBijective _ (torusCharacter_bijective fun i =>
    ⟨fun _ => 1, by
      have hd : (CartanDatum.typeA 1).weightDatum.pairing i (fun _ => 1) = 1 := by
        fin_cases i
        decide
      rwa [hd, zpow_one]⟩))]
  refine (Nat.card_congr (Equiv.ofBijective (β := rootsOfUnity 4 ℂ)
    (fun χ => ⟨χ.1 (ofAdd fun _ => 1), ?_⟩) ⟨?_, ?_⟩)).trans ?_
  · have h := χ.2 0
    rw [hr, map_zpow, ← zpow_natCast, ← zpow_mul] at h
    rw [mem_rootsOfUnity]
    exact_mod_cast h
  · intro χ ψ h
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    have h' : χ.1 (ofAdd fun _ => 1) = ψ.1 (ofAdd fun _ => 1) := congrArg Subtype.val h
    show χ.1 (ofAdd x.toAdd) = ψ.1 (ofAdd x.toAdd)
    rw [hx, map_zpow, map_zpow, h']
  · rintro ⟨t, ht⟩
    refine ⟨⟨(zpowersHom ℂˣ t).comp (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ 0)),
      fun i => ?_⟩, Subtype.ext (by simp)⟩
    rw [hr, map_zpow, ← zpow_natCast, ← zpow_mul]
    rw [mem_rootsOfUnity] at ht
    simpa using ht
  · exact Complex.card_rootsOfUnity 4

end QuantumGroup.Uq.simplyConnectedSpecialization

end
