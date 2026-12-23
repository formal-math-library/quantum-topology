/-
Finitely many twists on a braided fusion category.
-/
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# A braided fusion category has finitely many twists

Let `C` be a braided fusion category over an algebraically closed field `k`, of rank `n`, and
write `θ_a` for the scalar of an automorphism `θ` of the identity functor on the chosen simple
object of the class `a`.

* `TensorCat.natIso_id_ext_of_twistScalar_out`: `θ` is determined by the scalars `θ_a`.
* `TensorCat.IsTwist.twistScalar_mul_eq_of_fusionCoeff_ne_zero`: for two twists `θ`, `θ'` and a
  class `c` that occurs in the product of the classes `a` and `b`,
  `θ_c θ'_a θ'_b = θ'_c θ_a θ_b`: both sides of `θ_c / (θ_a θ_b) = θ'_c / (θ'_a θ'_b)` are the
  scalar of the double braiding of `a` and `b` on that constituent.
* `TensorCat.IsTwist.twistScalar_pow_factorial_eq`: hence `θ_a ^ n! = θ'_a ^ n!` for every
  class `a`: the quotient `φ = θ / θ'` is multiplicative along constituents, the classes
  `Y_0 = 𝟙`, `Y_1`, …, `Y_n`, each a constituent of the product of the next one with `a`, have
  `φ(Y_m) φ_a ^ m = 1`, and two of them coincide.
* `TensorCat.finite_setOf_isTwist_and_ncard_le`: there are at most `(n!) ^ n` twists.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Ext

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- In a semisimple locally finite category over an algebraically closed field an automorphism
of the identity functor is determined by its scalars on the chosen simple objects. -/
theorem natIso_id_ext_of_twistScalar_out {θ θ' : 𝟭 C ≅ 𝟭 C}
    (h : ∀ a : SimpleClass C, twistScalar k θ a.out = twistScalar k θ' a.out) : θ = θ' := by
  refine natIso_id_ext_of_simple fun S hS => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
  have hb := IsLocallyFinite.bijective_algebraMap_end k (SimpleClass.mk S).out
  have key : ∀ ζ : 𝟭 C ≅ 𝟭 C, ζ.hom.app S =
      e.inv ≫ (twistScalar k ζ (SimpleClass.mk S).out • 𝟙 _) ≫ e.hom := by
    intro ζ
    have h1 := ζ.hom.naturality e.hom
    simp only [Functor.id_obj, Functor.id_map] at h1
    rw [twistScalar_smul_id k ζ hb, ← h1, Iso.inv_hom_id_assoc]
  rw [key θ, key θ', h]

end Ext

section Twist

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [BraidedCategory C]

/-- For a twist `θ` on a braided fusion category and a morphism `f` from a simple object `Z`
to the product of two simple objects `X`, `Y`: the twist of `Z` times `f` is the product of
the twists of `X` and `Y` times the composite of `f` with the double braiding. -/
theorem IsTwist.twistScalar_smul_eq_smul_comp_doubleBraiding {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    {X Y Z : C} [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) :
    twistScalar k θ Z • f =
      (twistScalar k θ X * twistScalar k θ Y) • (f ≫ (β_ X Y).hom ≫ (β_ Y X).hom) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hX := IsLocallyFinite.bijective_algebraMap_end k X
  have hY := IsLocallyFinite.bijective_algebraMap_end k Y
  have hZ := IsLocallyFinite.bijective_algebraMap_end k Z
  have h1 : (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (twistScalar k θ X * twistScalar k θ Y) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [← twistScalar_smul_id k θ hX, ← twistScalar_smul_id k θ hY]
    simp [tensorHom_def, smul_smul, mul_comm]
  have h2 := θ.hom.naturality f
  simp only [Functor.id_obj, Functor.id_map] at h2
  rw [hθ X Y, h1, ← twistScalar_smul_id k θ hZ, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul] at h2
  exact h2.symm

/-- For two twists `θ`, `θ'` on a braided fusion category and a class `c` of simple objects
that occurs in the product of the classes `a` and `b`: `θ_c θ'_a θ'_b = θ'_c θ_a θ_b`. -/
theorem IsTwist.twistScalar_mul_eq_of_fusionCoeff_ne_zero {θ θ' : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hθ' : IsTwist θ') {a b c : SimpleClass C} (h : fusionCoeff k a.out b.out c.out ≠ 0) :
    twistScalar k θ c.out * (twistScalar k θ' a.out * twistScalar k θ' b.out) =
      twistScalar k θ' c.out * (twistScalar k θ a.out * twistScalar k θ b.out) := by
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : c.out ⟶ a.out ⊗ b.out)
  have h1 := hθ.twistScalar_smul_eq_smul_comp_doubleBraiding k f
  have h2 := hθ'.twistScalar_smul_eq_smul_comp_doubleBraiding k f
  have h3 : (twistScalar k θ c.out * (twistScalar k θ' a.out * twistScalar k θ' b.out)) • f =
      (twistScalar k θ' c.out * (twistScalar k θ a.out * twistScalar k θ b.out)) • f := by
    rw [mul_comm, mul_smul, h1, smul_comm, ← h2, smul_smul, mul_comm]
  exact smul_left_injective k hf h3

/-- Two twists on a braided fusion category of rank `n` have the same `n!`-th powers on
every class of simple objects. -/
theorem IsTwist.twistScalar_pow_factorial_eq {θ θ' : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ)
    (hθ' : IsTwist θ') (a : SimpleClass C) :
    twistScalar k θ a.out ^ (rank C).factorial = twistScalar k θ' a.out ^ (rank C).factorial := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hne : ∀ (ζ : 𝟭 C ≅ 𝟭 C) (x : SimpleClass C), twistScalar k ζ x.out ≠ 0 :=
    fun ζ x => twistScalar_out_ne_zero k ζ x
  -- the quotient of the two twists is multiplicative along constituents
  let φ : SimpleClass C → k := fun x => twistScalar k θ x.out / twistScalar k θ' x.out
  have hmul : ∀ {x y z : SimpleClass C}, fusionCoeff k x.out y.out z.out ≠ 0 →
      φ z = φ x * φ y := by
    intro x y z h
    have h1 := hθ.twistScalar_mul_eq_of_fusionCoeff_ne_zero k hθ' h
    have hx := hne θ' x
    have hy := hne θ' y
    have hz := hne θ' z
    simp only [φ]
    field_simp
    linear_combination h1
  -- a chain of classes from the unit class, each a constituent of the next one times `a`
  choose next hnext using fun c : SimpleClass C => exists_fusionCoeff_ne_zero k a c
  let Y : ℕ → SimpleClass C := fun m => next^[m] (SimpleClass.unit k C)
  have hY : ∀ m, φ (Y m) * φ a ^ m = 1 := by
    intro m
    induction m with
    | zero =>
      simp [Y, φ, hθ.twistScalar_unit_out k, hθ'.twistScalar_unit_out k]
    | succ m ih =>
      have h1 : φ (Y m) = φ (Y (m + 1)) * φ a := by
        have h2 := hmul (hnext (Y m))
        simpa only [Y, Function.iterate_succ_apply'] using h2
      rw [pow_succ', ← mul_assoc, ← h1, ih]
  have hφa : φ a ≠ 0 := div_ne_zero (hne θ a) (hne θ' a)
  -- two members of the chain coincide
  have hkey : ∀ m₁ m₂ : ℕ, m₁ < m₂ → m₂ ≤ rank C → Y m₁ = Y m₂ →
      φ a ^ (rank C).factorial = 1 := by
    intro m₁ m₂ h12 h2 hYm
    have h3 : φ (Y m₁) * φ a ^ m₁ = φ (Y m₁) * φ a ^ m₂ := by
      rw [hY m₁, hYm, hY m₂]
    have h4 : φ (Y m₁) ≠ 0 := fun h0 => by
      have := hY m₁
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have h5 : φ a ^ (m₂ - m₁) = 1 := by
      have h6 := mul_left_cancel₀ h4 h3
      have h7 : φ a ^ m₂ = φ a ^ m₁ * φ a ^ (m₂ - m₁) := by
        rw [← pow_add, Nat.add_sub_cancel' h12.le]
      rw [h7] at h6
      exact (mul_right_eq_self₀.1 h6.symm).resolve_right (pow_ne_zero _ hφa)
    obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt h12)
      ((Nat.sub_le _ _).trans h2)
    rw [hd, pow_mul, h5, one_pow]
  have hpig : ∃ i j : Fin (rank C + 1), i ≠ j ∧ Y i = Y j := by
    refine Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (rank C + 1) => Y i) ?_
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _
  have hone : φ a ^ (rank C).factorial = 1 := by
    obtain ⟨i, j, hij, hYij⟩ := hpig
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · exact hkey i j h (Nat.lt_succ_iff.1 j.2) hYij
    · exact hkey j i h (Nat.lt_succ_iff.1 i.2) hYij.symm
  simp only [φ] at hone
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hne θ' a))] at hone
  exact hone

end Twist

/-- A braided fusion category over an algebraically closed field has finitely many twists, at
most `((rank C)!) ^ rank C`: a twist is determined by its scalars on the classes of simple
objects, and the `(rank C)!`-th powers of these scalars are the same for all twists. -/
theorem finite_setOf_isTwist_and_ncard_le (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] [BraidedCategory C] :
    {θ : 𝟭 C ≅ 𝟭 C | IsTwist θ}.Finite ∧
      {θ : 𝟭 C ≅ 𝟭 C | IsTwist θ}.ncard ≤ (rank C).factorial ^ rank C := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rcases Set.eq_empty_or_nonempty {θ : 𝟭 C ≅ 𝟭 C | IsTwist θ} with h0 | ⟨θ₀, hθ₀⟩
  · rw [h0]
    exact ⟨Set.finite_empty, by simp⟩
  · -- the scalars of a twist lie in a finite set of functions on the classes
    let g : (𝟭 C ≅ 𝟭 C) → SimpleClass C → k := fun θ a => twistScalar k θ a.out
    have hg : Function.Injective g := fun θ θ' h =>
      natIso_id_ext_of_twistScalar_out k fun a => congrFun h a
    let T : Finset (SimpleClass C → k) := Fintype.piFinset fun a =>
      (Polynomial.nthRoots (rank C).factorial
        (twistScalar k θ₀ a.out ^ (rank C).factorial)).toFinset
    have hsub : g '' {θ : 𝟭 C ≅ 𝟭 C | IsTwist θ} ⊆ (T : Set (SimpleClass C → k)) := by
      rintro _ ⟨θ, hθ, rfl⟩
      simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Multiset.mem_toFinset]
      intro a
      rw [Polynomial.mem_nthRoots (Nat.factorial_pos _)]
      exact IsTwist.twistScalar_pow_factorial_eq k hθ hθ₀ a
    have hT : T.card ≤ (rank C).factorial ^ rank C := by
      rw [Fintype.card_piFinset]
      calc ∏ a : SimpleClass C, (Polynomial.nthRoots (rank C).factorial
              (twistScalar k θ₀ a.out ^ (rank C).factorial)).toFinset.card
          ≤ ∏ _a : SimpleClass C, (rank C).factorial :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun a _ =>
              (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
        _ = (rank C).factorial ^ rank C := by
            rw [Finset.prod_const, Finset.card_univ, rank, Nat.card_eq_fintype_card]
    refine ⟨(T.finite_toSet.subset hsub).of_finite_image hg.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective _ hg]
    calc (g '' {θ : 𝟭 C ≅ 𝟭 C | IsTwist θ}).ncard
        ≤ (T : Set (SimpleClass C → k)).ncard := Set.ncard_le_ncard hsub T.finite_toSet
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ (rank C).factorial ^ rank C := hT

end TensorCat
