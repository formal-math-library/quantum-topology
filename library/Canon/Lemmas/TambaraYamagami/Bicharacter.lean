/-
Symmetric non-degenerate bicharacters on finite abelian groups: existence over an algebraically
closed field of characteristic zero, the identification of the group with its character group,
and the two square roots of the inverse of the order.
-/
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace TambaraYamagami

section Existence

variable (A : Type*) [CommGroup A] [Finite A] (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field of characteristic zero every finite abelian group carries
a symmetric bicharacter `χ : A × A → kˣ` that is non-degenerate, in the sense that
`a ↦ χ(a, ·)` is injective. -/
theorem exists_symm_injective_bicharacter :
    ∃ χ : A →* A →* kˣ, (∀ a b, χ a b = χ b a) ∧ Function.Injective χ := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hne : ∀ i, NeZero (n i) := fun i => ⟨(lt_trans Nat.zero_lt_one (hn i)).ne'⟩
  have hprim : ∀ i, ∃ ζ : kˣ, IsPrimitiveRoot ζ (n i) := by
    intro i
    have : NeZero ((n i : ℕ) : k) := ⟨by exact_mod_cast (hne i).ne⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (n i)
    exact ⟨(hζ.isUnit (hne i).ne).unit, IsPrimitiveRoot.coe_units_iff.mp (by simpa using hζ)⟩
  choose ζ hζ using hprim
  let ψ : ∀ i, AddChar (ZMod (n i)) kˣ := fun i => AddChar.zmodChar (n i) (hζ i).pow_eq_one
  have hψ : ∀ i a, ψ i a = 1 ↔ a = 0 := fun i a =>
    (AddChar.zmodChar_primitive_of_primitive_root (n i) (hζ i)).zmod_char_eq_one_iff (n i) a
  let χ₀ : A → A → kˣ := fun a b => ∏ i, ψ i ((e a i).toAdd * (e b i).toAdd)
  have hmulr : ∀ a b c, χ₀ a (b * c) = χ₀ a b * χ₀ a c := by
    intro a b c
    simp only [χ₀, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [e.map_mul, Pi.mul_apply, toAdd_mul, mul_add, AddChar.map_add_eq_mul]
  have hsymm : ∀ a b, χ₀ a b = χ₀ b a := by
    intro a b
    simp only [χ₀]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [mul_comm]
  let χ₁ : A → A →* kˣ := fun a => MonoidHom.mk' (χ₀ a) (hmulr a)
  have hmull : ∀ a b, χ₁ (a * b) = χ₁ a * χ₁ b := by
    intro a b
    ext c
    simp only [χ₁, MonoidHom.mk'_apply, MonoidHom.mul_apply]
    rw [hsymm (a * b) c, hmulr, hsymm c a, hsymm c b]
  refine ⟨MonoidHom.mk' χ₁ hmull, hsymm, ?_⟩
  rw [injective_iff_map_eq_one]
  intro a ha
  rw [← e.map_eq_one_iff]
  funext i
  have h1 : χ₀ a (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) = 1 := by
    have := DFunLike.congr_fun ha (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)))
    simpa [χ₁] using this
  have h2 : χ₀ a (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) = ψ i (e a i).toAdd := by
    simp only [χ₀, MulEquiv.apply_symm_apply]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj]
      simp
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h2, hψ] at h1
  exact h1

end Existence

section Dual

variable {A : Type*} [CommGroup A] [Finite A] {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- A non-degenerate bicharacter of a finite abelian group with values in an algebraically
closed field of characteristic zero is a bijection from the group onto its character group:
injectivity suffices, because the character group has as many elements as the group. -/
theorem bijective_of_injective_bicharacter (χ : A →* A →* kˣ) (h : Function.Injective χ) :
    Function.Bijective χ := by
  have : NeZero ((Monoid.exponent A : ℕ) : k) :=
    ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  exact (Nat.bijective_iff_injective_and_card χ).mpr
    ⟨h, (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A k).symm⟩

/-- Symmetric non-degenerate bicharacters `χ` of a finite abelian group `A` correspond to the
symmetric isomorphisms `φ` of `A` onto its character group, by `φ(a)(b) = χ(a, b)`. -/
noncomputable def symmBicharacterEquiv :
    {χ : A →* A →* kˣ // (∀ a b, χ a b = χ b a) ∧ Function.Injective χ} ≃
      {φ : A ≃* (A →* kˣ) // ∀ a b, φ a b = φ b a} where
  toFun χ := ⟨MulEquiv.ofBijective χ.1 (bijective_of_injective_bicharacter χ.1 χ.2.2), χ.2.1⟩
  invFun φ :=
    ⟨(φ.1 : A →* A →* kˣ), ⟨fun a b => by simpa using φ.2 a b, by simpa using φ.1.injective⟩⟩
  left_inv χ := by
    ext a b
    rfl
  right_inv φ := by
    ext a b
    rfl

end Dual

section Sign

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- In an algebraically closed field of characteristic zero a non-zero element `c` has exactly
two inverse square roots, that is solutions of `τ ^ 2 * c = 1`: they correspond to the two
signs. -/
theorem nonempty_sqrtInv_equiv_signs {c : k} (hc : c ≠ 0) :
    Nonempty ({τ : k // τ ^ 2 * c = 1} ≃ ℤˣ) := by
  obtain ⟨τ₀, hτ₀⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by norm_num)
  have h0 : τ₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hτ₀
    exact inv_ne_zero hc hτ₀.symm
  have hmem : ∀ τ : k, τ ^ 2 * c = 1 ↔ τ = τ₀ ∨ τ = -τ₀ := by
    intro τ
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hτ₀, mul_eq_one_iff_eq_inv₀ hc]
  have hne : τ₀ ≠ -τ₀ := by
    intro h
    have h2 : (2 : k) * τ₀ = 0 := by
      rw [two_mul]
      nth_rewrite 1 [h]
      exact neg_add_cancel τ₀
    rcases mul_eq_zero.mp h2 with h | h
    · exact two_ne_zero h
    · exact h0 h
  classical
  refine ⟨Equiv.symm (Equiv.ofBijective
    (fun ε : ℤˣ => (⟨((ε : ℤ) : k) * τ₀, (hmem _).mpr ?_⟩ : {τ : k // τ ^ 2 * c = 1})) ⟨?_, ?_⟩)⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · intro ε ε' h
    have h' : ((ε : ℤ) : k) * τ₀ = ((ε' : ℤ) : k) * τ₀ := congrArg Subtype.val h
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · rfl
    · exact absurd (by simpa using h') hne
    · exact absurd (by simpa using h'.symm) hne
    · rfl
  · rintro ⟨τ, hτ⟩
    rcases (hmem τ).mp hτ with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

end Sign

section Parameters

variable {A : Type*} [CommGroup A] {k : Type*} [Field k]

/-- A bicharacter `χ` is injective as a map from the group to its characters exactly when only
the unit element pairs trivially with every element. -/
theorem injective_iff_forall_eq_one (χ : A →* A →* kˣ) :
    Function.Injective χ ↔ ∀ a, (∀ b, χ a b = 1) → a = 1 := by
  rw [injective_iff_map_eq_one]
  exact forall_congr' fun a =>
    ⟨fun h hb => h (MonoidHom.ext hb), fun h ha => h fun b => by rw [ha]; rfl⟩

variable [Finite A] [IsAlgClosed k] [CharZero k]

/-- Over an algebraically closed field of characteristic zero, the pairs `(χ, τ)` of a symmetric
non-degenerate bicharacter `χ` of a finite abelian group `A` and a solution `τ` of `τ² c = 1`,
for a non-zero scalar `c`, correspond to the pairs of a symmetric isomorphism of `A` onto its
character group and a sign. -/
theorem nonempty_parameters_equiv {c : k} (hc : c ≠ 0) :
    Nonempty ({p : (A →* A →* kˣ) × k // (∀ a b, p.1 a b = p.1 b a) ∧
        (∀ a, (∀ b, p.1 a b = 1) → a = 1) ∧ p.2 ^ 2 * c = 1} ≃
      {φ : A ≃* (A →* kˣ) // ∀ a b, φ a b = φ b a} × ℤˣ) := by
  obtain ⟨e⟩ := nonempty_sqrtInv_equiv_signs hc
  exact ⟨(Equiv.subtypeEquivRight fun p => by
      rw [← injective_iff_forall_eq_one, and_assoc]).trans
    ((Equiv.subtypeProdEquivProd (p := fun χ : A →* A →* kˣ =>
      (∀ a b, χ a b = χ b a) ∧ Function.Injective χ) (q := fun τ : k => τ ^ 2 * c = 1)).trans
      (Equiv.prodCongr symmBicharacterEquiv e))⟩

end Parameters

section Form

variable {k : Type*} [Field k]

/-- The bicharacter `(a, b) ↦ ψ (β a b)` of the multiplicative copy of an additive group `V`, for
a biadditive form `β` on `V` with values in `W` and an additive character `ψ` of `W`. -/
def formBicharacter {V W : Type*} [AddCommGroup V] [AddCommGroup W] (β : V → V → W)
    (hl : ∀ x x' y, β (x + x') y = β x y + β x' y) (hr : ∀ x y y', β x (y + y') = β x y + β x y')
    (ψ : AddChar W kˣ) : Multiplicative V →* Multiplicative V →* kˣ :=
  MonoidHom.mk'
    (fun a => MonoidHom.mk' (fun b => ψ (β a.toAdd b.toAdd))
      (fun b c => by rw [toAdd_mul, hr, AddChar.map_add_eq_mul]))
    (fun a a' => MonoidHom.ext fun b => by
      change ψ (β (a * a').toAdd b.toAdd) = ψ (β a.toAdd b.toAdd) * ψ (β a'.toAdd b.toAdd)
      rw [toAdd_mul, hl, AddChar.map_add_eq_mul])

/-- The additive character of the integers modulo two with the value `-1` at `1`. -/
def signChar (k : Type*) [Field k] : AddChar (ZMod 2) kˣ :=
  AddChar.zmodChar 2 (ζ := (-1 : kˣ)) (by simp)

/-- The character `signChar` takes the value `-1` at `1`. -/
theorem signChar_one : signChar k 1 = -1 := by
  rw [signChar, AddChar.zmodChar_apply]
  simp [ZMod.val_one]

/-- Where `2 ≠ 0`, the character `signChar` is trivial only at `0`. -/
theorem signChar_eq_one_iff (h2 : (2 : k) ≠ 0) (x : ZMod 2) : signChar k x = 1 ↔ x = 0 := by
  have hne : (-1 : kˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : k) = 1 := by simpa using congrArg Units.val h
    exact h2 (by linear_combination -h1)
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · simp
  · rw [signChar_one]
    exact ⟨fun h => absurd h hne, fun h => absurd h (by decide)⟩

/-- The bicharacter `χ(x, y) = (-1) ^ (x₁ y₁ + c x₁ y₂ + x₂ y₂)` of the Klein four-group,
written as the multiplicative copy of pairs of integers modulo two. It is symmetric for `c = 0`
and not for `c = 1`. -/
def kleinBicharacter (k : Type*) [Field k] (c : ZMod 2) :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) →* kˣ :=
  formBicharacter (fun x y => x.1 * y.1 + c * x.1 * y.2 + x.2 * y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring) (signChar k)

/-- The values of `kleinBicharacter`. -/
theorem kleinBicharacter_apply (c : ZMod 2) (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinBicharacter k c a b =
      signChar k (a.toAdd.1 * b.toAdd.1 + c * a.toAdd.1 * b.toAdd.2 + a.toAdd.2 * b.toAdd.2) :=
  rfl

/-- Where `2 ≠ 0`, the bicharacter `kleinBicharacter k c` is non-degenerate. -/
theorem kleinBicharacter_nondegenerate (h2 : (2 : k) ≠ 0) (c : ZMod 2)
    (a : Multiplicative (ZMod 2 × ZMod 2)) (ha : ∀ b, kleinBicharacter k c a b = 1) : a = 1 := by
  have h1 := ha (Multiplicative.ofAdd (1, 0))
  have h3 := ha (Multiplicative.ofAdd (0, 1))
  rw [kleinBicharacter_apply, signChar_eq_one_iff h2] at h1 h3
  simp only [toAdd_ofAdd, mul_one, mul_zero, add_zero, zero_add] at h1 h3
  rw [h1, mul_zero, zero_add] at h3
  exact Multiplicative.toAdd.injective (Prod.ext h1 h3)

/-- The bicharacter `kleinBicharacter k 0` is symmetric. -/
theorem kleinBicharacter_zero_symm (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinBicharacter k 0 a b = kleinBicharacter k 0 b a := by
  rw [kleinBicharacter_apply, kleinBicharacter_apply]
  congr 1
  ring

end Form

end TambaraYamagami
