import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterTable
import Mathlib.Data.Finite.Perm
import Mathlib.FieldTheory.Galois.Basic

/-!
# The Galois action on the simple classes of a modular category

When the S-matrix is invertible the absolute Galois group of `ℚ` permutes the characters of the
fusion rules, hence the simple classes, and the formal codegrees `dim C / d X ^ 2` with them. Its
permutations commute on the values of the characters, which generate a field of degree at most the
factorial of the rank over `ℚ`.
-/

open CategoryTheory MonoidalCategory Module

universe w v u

noncomputable section

namespace Canon

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

/-- The algebraic numbers of an algebraically closed field of characteristic zero are an algebraic
closure of `ℚ`. -/
theorem isAlgClosure_algebraicNumbers : IsAlgClosure ℚ (algebraicClosure ℚ k) :=
  algebraicClosure.isAlgClosure ℚ k

attribute [local instance] isAlgClosure_algebraicNumbers

/-- The class whose character is the conjugate of that of a given class. -/
def galoisIndex (hS : IsUnit (sMatrix k C))
    (σ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X : SimpleClass C) : SimpleClass C :=
  (existsUnique_comp_algebraicChar hS (RingHom.id _)
    ((σ : algebraicClosure ℚ k →+* algebraicClosure ℚ k).comp (algebraicChar X))).choose

/-- A Galois automorphism carries the character of a class to that of the permuted class. -/
theorem algebraicChar_galoisIndex (hS : IsUnit (sMatrix k C))
    (σ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X : SimpleClass C)
    (a : GrothendieckRing k C) : algebraicChar (galoisIndex hS σ X) a = σ (algebraicChar X a) :=
  DFunLike.congr_fun (existsUnique_comp_algebraicChar hS (RingHom.id _)
    ((σ : algebraicClosure ℚ k →+* algebraicClosure ℚ k).comp
      (algebraicChar X))).choose_spec.1 a

/-- The action of the absolute Galois group of `ℚ` on the simple classes. -/
def galoisPerm (hS : IsUnit (sMatrix k C)) :
    (algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) →* Equiv.Perm (SimpleClass C) where
  toFun σ :=
    { toFun := galoisIndex hS σ
      invFun := galoisIndex hS σ.symm
      left_inv := fun X => algebraicChar_injective hS (RingHom.ext fun a => by
        rw [algebraicChar_galoisIndex, algebraicChar_galoisIndex, AlgEquiv.symm_apply_apply])
      right_inv := fun X => algebraicChar_injective hS (RingHom.ext fun a => by
        rw [algebraicChar_galoisIndex, algebraicChar_galoisIndex, AlgEquiv.apply_symm_apply]) }
  map_one' := Equiv.ext fun X => algebraicChar_injective hS (RingHom.ext fun a =>
    algebraicChar_galoisIndex hS 1 X a)
  map_mul' σ τ := Equiv.ext fun X => algebraicChar_injective hS (RingHom.ext fun a => by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply, algebraicChar_galoisIndex,
      AlgEquiv.mul_apply])

/-- The defining property of the Galois action. -/
theorem algebraicChar_galoisPerm (hS : IsUnit (sMatrix k C))
    (σ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X : SimpleClass C)
    (a : GrothendieckRing k C) : algebraicChar (galoisPerm hS σ X) a = σ (algebraicChar X a) :=
  algebraicChar_galoisIndex hS σ X a

/-- The Galois action commutes with duality. -/
theorem galoisPerm_dualClass (hS : IsUnit (sMatrix k C))
    (σ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X : SimpleClass C) :
    galoisPerm hS σ (GrothendieckRing.dualClass k X) =
      GrothendieckRing.dualClass k (galoisPerm hS σ X) := by
  by_contra hne
  have h0 : σ (rowCodegree X) = 0 := by
    rw [rowCodegree, map_sum]
    simp only [map_mul, ← algebraicChar_galoisPerm hS σ]
    exact Subtype.ext (by
      rw [coe_sum_algebraicChar_mul hS, if_neg (Ne.symm hne), ZeroMemClass.coe_zero])
  exact rowCodegree_ne_zero hS X ((map_eq_zero σ).1 h0)

/-- A Galois automorphism carries `dim C / d X ^ 2` to the same quotient at the permuted class. -/
theorem map_rowCodegree (hS : IsUnit (sMatrix k C))
    (σ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X : SimpleClass C) :
    σ (rowCodegree X) = rowCodegree (galoisPerm hS σ X) := by
  rw [rowCodegree, map_sum, rowCodegree, ← galoisPerm_dualClass]
  exact Finset.sum_congr rfl fun Y _ => by
    rw [map_mul, algebraicChar_galoisPerm, algebraicChar_galoisPerm]

/-- Two Galois automorphisms act on the values of the characters in either order alike. -/
theorem algEquiv_comm_algebraicChar (hS : IsUnit (sMatrix k C))
    (σ τ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) (X Y : SimpleClass C) :
    σ (τ (algebraicChar X (GrothendieckRing.basis k C Y))) =
      τ (σ (algebraicChar X (GrothendieckRing.basis k C Y))) := by
  set b := GrothendieckRing.basis k C
  set e := unitClass k C
  have : IsAlgClosed (algebraicClosure ℚ k) := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (rowCodegree (k := k) e)
  let c : SimpleClass C → algebraicClosure ℚ k := fun Z => algebraicChar e (b Z) / δ
  let t : SimpleClass C → SimpleClass C → algebraicClosure ℚ k := fun Z W =>
    algebraicChar Z (b W) * c Z
  have ht : ∀ Z W, t Z W = t W Z := fun Z W => by
    refine Subtype.ext ?_
    simp only [t, c, b, e]
    push_cast
    simp only [coe_algebraicChar_unitClass]
    simp only [coe_algebraicChar_basis, mul_div_assoc']
    rw [div_mul_cancel₀ _ (qdim_simple_ne_zero Z.rep),
      div_mul_cancel₀ _ (qdim_simple_ne_zero W.rep), sMatrix_comm]
  have hc2 : ∀ Z, c Z ^ 2 = (rowCodegree (k := k) Z)⁻¹ := fun Z => by
    have h : rowCodegree (k := k) e = algebraicChar e (b Z) ^ 2 * rowCodegree Z := Subtype.ext (by
      push_cast
      rw [coe_rowCodegree hS, coe_rowCodegree hS, coe_algebraicChar_unitClass, qdim_unitClass,
        one_pow, div_one, mul_div_cancel₀ _ (pow_ne_zero 2 (qdim_simple_ne_zero Z.rep))])
    have hd : algebraicChar e (b Z) ≠ 0 := fun h0 => qdim_simple_ne_zero (k := k) Z.rep (by
      rw [← coe_algebraicChar_unitClass Z, h0, ZeroMemClass.coe_zero])
    rw [div_pow, sq δ, ← hδ, h, mul_comm, div_mul_cancel_right₀ (pow_ne_zero 2 hd)]
  have hc0 : ∀ Z, c Z ≠ 0 := fun Z h0 => by
    exact rowCodegree_ne_zero hS Z (by simpa [h0, eq_comm] using hc2 Z)
  have hsign : ∀ (ρ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k) Z,
      ∃ ε : algebraicClosure ℚ k, (∀ ρ' : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k,
        ρ' ε = ε) ∧ ρ (c Z) = ε * c (galoisPerm hS ρ Z) := by
    intro ρ Z
    have h : ρ (c Z) ^ 2 = c (galoisPerm hS ρ Z) ^ 2 := by
      rw [← map_pow, hc2, map_inv₀, map_rowCodegree hS, hc2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact ⟨1, fun ρ' => map_one ρ', by rw [h, one_mul]⟩
    · exact ⟨-1, fun ρ' => by rw [map_neg, map_one], by rw [h, neg_one_mul]⟩
  choose ε hε hcε using hsign
  have hrow : ∀ ρ Z W, ρ (t Z W) = ε ρ Z * t (galoisPerm hS ρ Z) W := fun ρ Z W => by
    simp only [t, map_mul, ← algebraicChar_galoisPerm hS, hcε]
    ring
  have hcol : ∀ ρ Z W, ρ (t Z W) = ε ρ W * t Z (galoisPerm hS ρ W) := fun ρ Z W => by
    rw [ht Z W, hrow, ht]
  have hcomm : ∀ Z W, σ (τ (t Z W)) = τ (σ (t Z W)) := fun Z W => by
    rw [hrow τ, map_mul, hε τ Z σ, hcol σ, hcol σ, map_mul, hε σ W τ, hrow τ]
    ring
  have he : algebraicChar X (b Y) = t X Y / t X e := by
    have h1 : algebraicChar X (b e) = 1 :=
      Subtype.ext ((coe_algebraicChar_basis X e).trans (sMatrix_div_unitClass X))
    simp only [t, h1, one_mul]
    rw [mul_div_cancel_right₀ _ (hc0 X)]
  rw [he]
  simp only [map_div₀, hcomm]

variable (k C) in
/-- The field generated by the values of the characters of the fusion rules. -/
def charField : IntermediateField ℚ (algebraicClosure ℚ k) :=
  IntermediateField.adjoin ℚ (Set.range fun p : SimpleClass C × SimpleClass C =>
    algebraicChar p.1 (GrothendieckRing.basis k C p.2))

/-- The values of the characters lie in their field. -/
theorem algebraicChar_mem_charField (X Y : SimpleClass C) :
    algebraicChar X (GrothendieckRing.basis k C Y) ∈ charField k C :=
  IntermediateField.subset_adjoin ℚ _ ⟨(X, Y), rfl⟩

/-- The formal codegrees of the rows lie in the field of the values of the characters. -/
theorem rowCodegree_mem_charField (X : SimpleClass C) : rowCodegree X ∈ charField k C :=
  sum_mem fun _ _ => mul_mem (algebraicChar_mem_charField _ _) (algebraicChar_mem_charField _ _)

/-- The field of the values of the characters is finite over `ℚ`. -/
theorem finiteDimensional_charField : FiniteDimensional ℚ (charField k C) :=
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral

/-- The field of the values of the characters is Galois over `ℚ`. -/
theorem isGalois_charField (hS : IsUnit (sMatrix k C)) : IsGalois ℚ (charField k C) := by
  have := algebraicClosure.isAlgebraic ℚ k
  have : IsAlgClosed (algebraicClosure ℚ k) := IsAlgClosure.isAlgClosed ℚ
  have : Normal ℚ (algebraicClosure ℚ k) := IsAlgClosure.normal ℚ _
  have : Algebra.IsAlgebraic ℚ (charField k C) :=
    have := finiteDimensional_charField (k := k) (C := C)
    Algebra.IsAlgebraic.of_finite ℚ _
  have hn : Normal ℚ (charField k C) := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ => ?_
    rw [charField, IntermediateField.adjoin_map]
    refine IntermediateField.adjoin.mono ℚ _ _ ?_
    rintro _ ⟨_, ⟨⟨X, Y⟩, rfl⟩, rfl⟩
    exact ⟨(galoisPerm hS σ X, Y), algebraicChar_galoisPerm hS σ X _⟩
  exact { }

/-- The field of the values of the characters has degree at most the factorial of the rank. -/
theorem finrank_charField_le (hS : IsUnit (sMatrix k C)) :
    finrank ℚ (charField k C) ≤ (Nat.card (SimpleClass C)).factorial := by
  classical
  have := isGalois_charField hS
  have : Normal ℚ (charField k C) := IsGalois.to_normal
  have := finiteDimensional_charField (k := k) (C := C)
  have := algebraicClosure.isAlgebraic ℚ k
  have : IsAlgClosed (algebraicClosure ℚ k) := IsAlgClosure.isAlgClosed ℚ
  have : Normal ℚ (algebraicClosure ℚ k) := IsAlgClosure.normal ℚ _
  let lift := fun g : charField k C ≃ₐ[ℚ] charField k C => g.liftNormal (algebraicClosure ℚ k)
  have hlift : ∀ g (x : charField k C), lift g (x : algebraicClosure ℚ k) =
      (g x : algebraicClosure ℚ k) :=
    fun g x => AlgEquiv.liftNormal_commutes g (algebraicClosure ℚ k) x
  have hinj : Function.Injective fun g => galoisPerm hS (lift g) := by
    intro g g' hg
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    rw [← hlift g x, ← hlift g' x]
    obtain ⟨x, hx⟩ := x
    change lift g x = lift g' x
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨X, Y⟩, rfl⟩ := hy
      simp only [← algebraicChar_galoisPerm hS, hg]
    | algebraMap q => rw [AlgEquiv.commutes, AlgEquiv.commutes]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
    | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_perm]
  exact Nat.card_le_card_of_injective _ hinj

end Canon

end
