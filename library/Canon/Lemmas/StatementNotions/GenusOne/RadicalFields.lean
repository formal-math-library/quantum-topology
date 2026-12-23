import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension

/-!
# Fields of radicals

Let `L` contain the `l`-th roots of unity.  For a homomorphism `τ` of a finitely generated group to
the units of `L` the `l`-th roots of its values generate a finite normal extension, on which the
Galois group acts by characters.

* `StatementNotions.GenusOne.exists_intermediateField_of_pow`: for two homomorphisms that are
  independent modulo `l`-th powers the two fields meet in `L`, and their degrees are large.
-/

open Module Multiplicative IntermediateField

namespace StatementNotions.GenusOne

section Radicals

variable {L Λ : Type*} [Field L] [AddCommGroup Λ]

/-- The `l`-th roots of the values of a homomorphism to the units of a field. -/
private def radicals (l : ℕ) (τ : Multiplicative Λ →* Lˣ) : Submonoid (AlgebraicClosure L) where
  carrier := {z | ∃ x, z ^ l = algebraMap L _ (τ x)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro z w ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [mul_pow, hx, hy, map_mul, Units.val_mul, map_mul]⟩

variable {l : ℕ} [NeZero l] {τ : Multiplicative Λ →* Lˣ}

/-- Radicals are not zero. -/
private theorem ne_zero_of_mem_radicals {z : AlgebraicClosure L} (hz : z ∈ radicals l τ) :
    z ≠ 0 := by
  obtain ⟨x, hx⟩ := hz
  rintro rfl
  rw [zero_pow (NeZero.ne l)] at hx
  exact (τ x).ne_zero ((map_eq_zero _).1 hx.symm)

/-- The roots of unity of a field that has them all. -/
private theorem exists_algebraMap_eq {ζ : L} (hζ : IsPrimitiveRoot ζ l) {z : AlgebraicClosure L}
    {u : L} (h : z ^ l = algebraMap L _ u ^ l) : ∃ v : L, algebraMap L _ v = z := by
  obtain rfl | hu := eq_or_ne u 0
  · rw [map_zero, zero_pow (NeZero.ne l), pow_eq_zero_iff (NeZero.ne l)] at h
    exact ⟨0, by rw [h, map_zero]⟩
  have hu' : algebraMap L (AlgebraicClosure L) u ≠ 0 := (map_ne_zero _).2 hu
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective
    (algebraMap L (AlgebraicClosure L)).injective).eq_pow_of_pow_eq_one
      (ξ := z / algebraMap L _ u) (by rw [div_pow, h, div_self (pow_ne_zero l hu')])
  exact ⟨ζ ^ i * u, by rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hu']⟩

/-- A radical spans a line that the Galois group keeps. -/
private theorem exists_character {ζ : L} (hζ : IsPrimitiveRoot ζ l) {z : AlgebraicClosure L}
    (hz : z ∈ radicals l τ) :
    ∃ χ : Gal(AlgebraicClosure L/L) →* AlgebraicClosure L, ∀ g, g z = χ g * z := by
  have h0 := ne_zero_of_mem_radicals hz
  obtain ⟨x, hx⟩ := hz
  have h (g : Gal(AlgebraicClosure L/L)) : ∃ v : L, algebraMap L _ v = g z / z :=
    exists_algebraMap_eq hζ (u := 1) (by
      rw [map_one, one_pow, div_pow, ← map_pow, hx, AlgEquiv.commutes, div_self]
      exact (map_ne_zero _).2 (τ x).ne_zero)
  exact ⟨{
    toFun g := g z / z
    map_one' := div_self h0
    map_mul' g g' := by
      obtain ⟨v, hv⟩ := h g'
      have hg : g' z = algebraMap L _ v * z := by rw [hv, div_mul_cancel₀ _ h0]
      change g (g' z) / z = g z / z * (g' z / z)
      rw [hg, map_mul, AlgEquiv.commutes, mul_div_assoc, mul_div_cancel_right₀ _ h0, mul_comm] },
    fun g => (div_mul_cancel₀ _ h0).symm⟩

variable (l τ) in
/-- The field that the radicals generate. -/
private noncomputable def radicalField : IntermediateField L (AlgebraicClosure L) :=
  adjoin L (radicals l τ : Set (AlgebraicClosure L))

omit [NeZero l] in
/-- The field of the radicals is normal. -/
private theorem normal_radicalField : Normal L (radicalField l τ) := by
  refine normal_iff_forall_map_le.2 fun σ => ?_
  rw [radicalField, adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, ⟨x, hx⟩, rfl⟩
  exact subset_adjoin _ _ ⟨x, by rw [← map_pow, hx, AlgHom.commutes]⟩

/-- The field of the radicals embeds in every field that has these radicals. -/
private theorem nonempty_algHom_radicalField {ζ : L} (hζ : IsPrimitiveRoot ζ l) (F : Type*)
    [Field F] [Algebra L F] (h : ∀ x, ∃ z : F, z ^ l = algebraMap L F (τ x)) :
    Nonempty (radicalField l τ →ₐ[L] F) := by
  refine nonempty_algHom_adjoin_of_splits fun z hz => ⟨Algebra.IsIntegral.isIntegral z, ?_⟩
  obtain ⟨x, hx⟩ := hz
  obtain ⟨w, hw⟩ := h x
  have h1 := X_pow_sub_C_splits_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap L F).injective) hw
  have h2 : minpoly L z ∣ Polynomial.X ^ l - Polynomial.C (τ x : L) :=
    minpoly.dvd _ _ (by simp [hx])
  exact h1.of_dvd (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (NeZero.ne l)) _)
    (by simpa using Polynomial.map_dvd (algebraMap L F) h2)

omit [NeZero l] in
/-- The field that the radicals generate is spanned by them. -/
private theorem mem_span_radicals {a : AlgebraicClosure L} (ha : a ∈ radicalField l τ) :
    a ∈ Submodule.span L (radicals l τ : Set (AlgebraicClosure L)) := by
  rw [← IntermediateField.mem_toSubalgebra, radicalField, adjoin_toSubalgebra,
    ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at ha
  exact ha

/-- The field of the radicals has finite degree. -/
private theorem finiteDimensional_radicalField [Module.Finite ℤ Λ] :
    FiniteDimensional L (radicalField l τ) := by
  have := Module.Finite.iff_addGroup_fg.1 ‹Module.Finite ℤ Λ›
  obtain ⟨s, hs⟩ := AddMonoid.FG.fg_top (M := Λ)
  let T : Set (AlgebraicClosure L) :=
    {z | ∃ x ∈ insert 0 (s : Set Λ), z ^ l = algebraMap L _ (τ (ofAdd x))}
  have hT : T.Finite := by
    have h : T = ⋃ x ∈ insert 0 (s : Set Λ), {z | z ^ l = algebraMap L _ (τ (ofAdd x))} := by
      ext; simp [T]
    rw [h]
    exact (s.finite_toSet.insert 0).biUnion fun x _ =>
      (Polynomial.nthRoots l _).finite_toSet.subset fun z hz =>
        (Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (NeZero.ne l))).2 hz
  have h (x : Λ) : ∀ z : AlgebraicClosure L, z ^ l = algebraMap L _ (τ (ofAdd x)) →
      z ∈ adjoin L T := by
    have hx : x ∈ AddSubmonoid.closure (s : Set Λ) := hs ▸ trivial
    induction hx using AddSubmonoid.closure_induction with
    | zero => exact fun z hz => subset_adjoin _ _ ⟨0, by simp, hz⟩
    | mem x hx => exact fun z hz => subset_adjoin _ _ ⟨x, by simp [hx], hz⟩
    | add x y _ _ hx hy =>
      intro z hz
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L)
        (τ (ofAdd x))) (Nat.pos_of_ne_zero (NeZero.ne l))
      have hw0 : w ≠ 0 := ne_zero_of_mem_radicals (l := l) (τ := τ) ⟨_, hw⟩
      rw [← mul_div_cancel₀ z hw0]
      refine mul_mem (hx w hw) (hy _ ?_)
      rw [div_pow, hw, hz, ofAdd_add, map_mul, Units.val_mul, map_mul, mul_div_cancel_left₀]
      rw [← hw]
      exact pow_ne_zero l hw0
  have := hT.to_subtype
  have := finiteDimensional_adjoin (K := L) (S := T) fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : radicalField l τ ≤ adjoin L T := adjoin_le_iff.2 fun z hz => hz.elim fun x => h x z
  exact .of_injective (inclusion hle).toLinearMap (inclusion_injective hle)

/-- The action of the Galois group on the field of the radicals by characters. -/
private theorem exists_linearCombination_eq {ζ : L} (hζ : IsPrimitiveRoot ζ l)
    {a : AlgebraicClosure L} (ha : a ∈ radicalField l τ) :
    ∃ c : (Gal(AlgebraicClosure L/L) →* AlgebraicClosure L) →₀ AlgebraicClosure L,
      (∀ χ, c χ ≠ 0 → ∃ z ∈ radicals l τ, ∀ g, g z = χ g * z) ∧
      Finsupp.linearCombination (AlgebraicClosure L) (fun χ g => χ g) c = fun g => g a := by
  replace ha := mem_span_radicals ha
  induction ha using Submodule.span_induction with
  | zero => exact ⟨0, fun _ h => absurd rfl h, by ext; simp⟩
  | mem z hz =>
    obtain ⟨χ, hχ⟩ := exists_character hζ hz
    refine ⟨.single χ z, fun χ' h => ⟨z, hz, ?_⟩, ?_⟩
    · obtain rfl : χ = χ' := by_contra fun h' => h (Finsupp.single_eq_of_ne' h')
      exact hχ
    · ext g
      rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, hχ, mul_comm]
  | add a b _ _ h h' =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨c', hc', h'⟩ := h'
    refine ⟨c + c', fun χ hχ => ?_, by ext; simp [h, h']⟩
    obtain h0 | h0 := eq_or_ne (c χ) 0
    · exact hc' χ fun h0' => hχ (by rw [Finsupp.add_apply, h0, h0', add_zero])
    · exact hc χ h0
  | smul r a _ h =>
    obtain ⟨c, hc, h⟩ := h
    refine ⟨algebraMap L (AlgebraicClosure L) r • c, fun χ hχ => hc χ fun h0 => hχ ?_, ?_⟩
    · rw [Finsupp.smul_apply, h0, smul_zero]
    · ext g
      rw [map_smul, h, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, AlgEquiv.commutes]

/-- Vectors with distinct characters are linearly independent. -/
private theorem linearIndependent_of_characters {E : Type*} {z : E → AlgebraicClosure L}
    (hz : ∀ e, z e ≠ 0) {χ : E → Gal(AlgebraicClosure L/L) →* AlgebraicClosure L}
    (h : ∀ e g, g (z e) = χ e g * z e) (hχ : Function.Injective χ) : LinearIndependent L z := by
  refine linearIndependent_iff'.2 fun s a ha e he => ?_
  have h1 := linearIndependent_iff'.1
    ((linearIndependent_monoidHom _ (AlgebraicClosure L)).comp χ hχ) s
    (fun e => algebraMap L _ (a e) * z e) (funext fun g => by
      have h2 := congrArg g ha
      rw [map_sum, map_zero] at h2
      rw [Finset.sum_apply, Pi.zero_apply, ← h2]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul, AlgEquiv.commutes, h, mul_assoc,
        mul_comm (z e)]
      rfl) e he
  exact (map_eq_zero _).1 ((mul_eq_zero_iff_right (hz e)).1 h1)

/-- The quotient of two vectors with one character lies in the ground field. -/
private theorem exists_algebraMap_eq_div [CharZero L] {z w : AlgebraicClosure L} (hz : z ≠ 0)
    {χ : Gal(AlgebraicClosure L/L) →* AlgebraicClosure L}
    (h : ∀ g, g z = χ g * z) (h' : ∀ g, g w = χ g * w) : ∃ u : L, algebraMap L _ u = z / w := by
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) _).2 fun g => ?_
  rw [map_div₀, h, h', mul_div_mul_left]
  intro h0
  exact (map_ne_zero g).2 hz (by rw [h, h0, zero_mul])

/-- The degree of the field of the radicals. -/
private theorem pow_finrank_le [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ l) [Module.Finite ℤ Λ]
    {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {p : Λ →+ X} (hp : Function.Surjective p)
    (h : ∀ x, (∃ u : L, u ^ l = τ (ofAdd x)) → ∃ a, p x = l • a) :
    l ^ finrank ℤ X ≤ finrank L (radicalField l τ) := by
  have := finiteDimensional_radicalField (l := l) (τ := τ)
  have : Module.Finite ℤ X := .of_surjective p.toIntLinearMap hp
  let b := Module.Free.chooseBasis ℤ X
  choose x hx using fun i => hp (b i)
  let y (e : Module.Free.ChooseBasisIndex ℤ X → Fin l) : Λ := ∑ i, (e i : ℕ) • x i
  choose z hz using fun e => IsAlgClosed.exists_pow_nat_eq
    (algebraMap L (AlgebraicClosure L) (τ (ofAdd (y e)))) (Nat.pos_of_ne_zero (NeZero.ne l))
  have hz' (e) : z e ∈ radicals l τ := ⟨_, hz e⟩
  choose χ hχ using fun e => exists_character hζ (hz' e)
  have hinj : Function.Injective χ := fun e e' he => by
    obtain ⟨u, hu⟩ := exists_algebraMap_eq_div (ne_zero_of_mem_radicals (hz' e)) (hχ e)
      (he ▸ hχ e' : ∀ g, g (z e') = χ e g * z e')
    obtain ⟨a, ha⟩ := h (y e - y e') ⟨u, (algebraMap L (AlgebraicClosure L)).injective (by
      rw [map_pow, hu, div_pow, hz, hz, ofAdd_sub, map_div, Units.val_div_eq_div_val, map_div₀])⟩
    refine funext fun i => Fin.ext ?_
    have h1 : ((e i : ℕ) : ℤ) - (e' i : ℕ) = l * b.repr a i := by
      simpa [y, hx, Finsupp.single_apply] using congrArg (fun v => b.repr v i) ha
    exact ((Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 ⟨_, h1⟩)).eq_of_lt_of_lt (e' i).2
      (e i).2).symm
  have h1 : LinearIndependent L fun e => (⟨z e, subset_adjoin _ _ (hz' e)⟩ : radicalField l τ) :=
    .of_comp (radicalField l τ).val.toLinearMap
      (linearIndependent_of_characters (fun e => ne_zero_of_mem_radicals (hz' e)) hχ hinj)
  simpa [finrank_eq_card_chooseBasisIndex] using h1.fintype_card_le_finrank

end Radicals

/-- The fields of the radicals of two homomorphisms that are independent modulo powers. -/
theorem exists_intermediateField_of_pow {L Λ X₁ X₂ : Type*} [Field L] [CharZero L] {l : ℕ}
    [NeZero l] {ζ : L} (hζ : IsPrimitiveRoot ζ l) [AddCommGroup Λ] [Module.Finite ℤ Λ]
    [AddCommGroup X₁] [Module.Free ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
    {τ₁ τ₂ : Multiplicative Λ →* Lˣ} {p₁ : Λ →+ X₁} {p₂ : Λ →+ X₂}
    (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    (h : ∀ x y, (∃ u : L, u ^ l = τ₁ (ofAdd x) * τ₂ (ofAdd y)) ↔
      (∃ a, p₁ x = l • a) ∧ ∃ b, p₂ y = l • b) :
    ∃ K₁ K₂ : IntermediateField L (AlgebraicClosure L), Normal L K₁ ∧ K₁ ⊓ K₂ = ⊥ ∧
      l ^ finrank ℤ X₁ ≤ finrank L K₁ ∧ l ^ finrank ℤ X₂ ≤ finrank L K₂ ∧
      (∀ (F : Type*) [Field F] [Algebra L F],
        (∀ x, ∃ z : F, z ^ l = algebraMap L F (τ₁ x)) → Nonempty (K₁ →ₐ[L] F)) ∧
      ∀ (F : Type*) [Field F] [Algebra L F],
        (∀ x, ∃ z : F, z ^ l = algebraMap L F (τ₂ x)) → Nonempty (K₂ →ₐ[L] F) := by
  refine ⟨radicalField l τ₁, radicalField l τ₂, normal_radicalField, eq_bot_iff.2 fun a ha => ?_,
    pow_finrank_le hζ hp₁ fun x hx => ?_, pow_finrank_le hζ hp₂ fun x hx => ?_,
    fun F _ _ => nonempty_algHom_radicalField hζ F, fun F _ _ => nonempty_algHom_radicalField hζ F⟩
  · obtain ⟨c, hc, h1⟩ := exists_linearCombination_eq hζ ha.1
    obtain ⟨c', hc', h2⟩ := exists_linearCombination_eq hζ ha.2
    obtain rfl : c = c' := linearIndependent_monoidHom _ _ (h1.trans h2.symm)
    -- only the trivial character occurs
    have h3 (χ) (h0 : c χ ≠ 0) : χ = 1 := by
      obtain ⟨z, hz, hzχ⟩ := hc χ h0
      obtain ⟨w, hw, hwχ⟩ := hc' χ h0
      have hz0 := ne_zero_of_mem_radicals hz
      obtain ⟨u, hu⟩ := exists_algebraMap_eq_div hz0 hzχ hwχ
      obtain ⟨x, hx⟩ := hz
      obtain ⟨y, hy⟩ := hw
      obtain ⟨h4, -⟩ := (h x.toAdd (-y.toAdd)).1 ⟨u,
        (algebraMap L (AlgebraicClosure L)).injective (by
          rw [map_pow, hu, div_pow, hx, hy, map_mul, ofAdd_neg, ofAdd_toAdd, ofAdd_toAdd, map_inv,
            Units.val_inv_eq_inv_val, map_inv₀, div_eq_mul_inv])⟩
      obtain ⟨v, hv⟩ := (h x.toAdd 0).2 ⟨h4, 0, by rw [map_zero, smul_zero]⟩
      obtain ⟨v', hv'⟩ := exists_algebraMap_eq hζ (z := z) (u := v) (by
        rw [hx, ← map_pow, hv, ofAdd_toAdd, ofAdd_zero, map_one, Units.val_one, mul_one])
      refine MonoidHom.ext fun g => mul_right_cancel₀ hz0 ?_
      rw [← hzχ, ← hv', AlgEquiv.commutes, MonoidHom.one_apply, one_mul]
    refine (InfiniteGalois.mem_bot_iff_fixed a).2 fun g => ?_
    have h4 := congrFun h1 1
    rw [AlgEquiv.one_apply] at h4
    rw [← congrFun h1 g, ← h4, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    obtain rfl := h3 χ (Finsupp.mem_support_iff.1 hχ)
    rfl
  · exact ((h x 0).1 (by simpa using hx)).1
  · exact ((h 0 x).1 (by simpa using hx)).2

end StatementNotions.GenusOne
