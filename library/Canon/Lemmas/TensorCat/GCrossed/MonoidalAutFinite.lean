/-
The monoidal natural endomorphisms of a tensor functor between fusion categories are finitely
many.
-/
import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# Monoidal natural endomorphisms of a tensor functor are finitely many

Let `C` and `D` be fusion categories over an algebraically closed field `k` and `T : C ⥤ D` a
faithful additive monoidal functor that sends the simple objects of `C` to simple objects, for
example a tensor equivalence.  A natural transformation `θ : T ⟶ T` acts on the image of a
simple object `x` by a scalar `a_x`.  If `θ` is monoidal, then `a_𝟙 = 1` and
`a_z = a_x * a_y` whenever `z` occurs in `x ⊗ y`.  Following a constituent of each power of `x`
gives classes `s_0, s_1, …` with `a_{s_n} = a_x ^ n`; two of the first `r + 1` of them agree,
`r` being the rank of `C`, so `a_x ^ j = a_x ^ i` for some `i < j ≤ r`.  Only finitely many
elements of `k` satisfy one of these equations, and `θ` is determined by the scalars `a_x`.

* `TensorCat.finite_monoidal_natTrans`: the monoidal natural transformations `T ⟶ T` are
  finitely many;
* `TensorCat.finite_monoidal_natIso`: the monoidal natural isomorphisms `T ≅ T'` from such a
  functor to a monoidal functor are finitely many;
* `TensorCat.finite_monoidal_natIso_of_isEquivalence`: the same for an additive monoidal
  equivalence `T`;
* `TensorCat.finite_setOf_isMonoidal_iso`: between two monoidal endofunctors of a fusion
  category, the second an additive equivalence, the monoidal natural isomorphisms are finitely
  many.

This is a step in counting the actions of a group on a fixed fusion category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

section Roots

variable (k : Type w) [Field k]

/-- For a natural number `r`, only finitely many elements `z` of a field satisfy an equation
`z ^ j = z ^ i` with `i < j ≤ r`. -/
theorem finite_setOf_pow_eq_pow (r : ℕ) :
    {z : k | ∃ i j : ℕ, i < j ∧ j ≤ r ∧ z ^ j = z ^ i}.Finite := by
  have hsub : {z : k | ∃ i j : ℕ, i < j ∧ j ≤ r ∧ z ^ j = z ^ i} ⊆
      ⋃ j ∈ Finset.range (r + 1), ⋃ i ∈ Finset.range j,
        {z : k | (Polynomial.X ^ j - Polynomial.X ^ i : Polynomial k).IsRoot z} := by
    rintro z ⟨i, j, hij, hj, hz⟩
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨j, Nat.lt_succ_of_le hj, i, hij, ?_⟩
    change (Polynomial.X ^ j - Polynomial.X ^ i : Polynomial k).IsRoot z
    simp [Polynomial.IsRoot, hz]
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => ?_
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
  refine Polynomial.finite_setOfPred_isRoot ?_
  intro h0
  have hi' : i < j := Finset.mem_range.1 hi
  have h1 : (Polynomial.X ^ j : Polynomial k) = Polynomial.X ^ i := sub_eq_zero.1 h0
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at h2
  omega

end Roots

section Scalars

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]
  (T : C ⥤ D) [T.Monoidal]

omit [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [Preadditive C] [Linear k C] [Preadditive D]
  [Linear k D] in
/-- A monoidal natural endomorphism of a monoidal functor is the identity at the unit
object. -/
theorem app_unit_of_isMonoidal (θ : T ⟶ T) [NatTrans.IsMonoidal θ] :
    θ.app (𝟙_ C) = 𝟙 (T.obj (𝟙_ C)) := by
  have h := NatTrans.IsMonoidal.unit (τ := θ)
  have h' : ε T ≫ θ.app (𝟙_ C) = ε T ≫ 𝟙 _ := by rw [h, Category.comp_id]
  exact (cancel_epi (ε T)).1 h'

omit [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [Preadditive C] [Linear k C] in
/-- A monoidal natural endomorphism of a monoidal functor that is a scalar at two objects is
the product of the scalars at their tensor product. -/
theorem app_tensor_of_isMonoidal [MonoidalPreadditive D] [MonoidalLinear k D] (θ : T ⟶ T)
    [NatTrans.IsMonoidal θ] {X Y : C} {a b : k} (hX : θ.app X = a • 𝟙 (T.obj X))
    (hY : θ.app Y = b • 𝟙 (T.obj Y)) : θ.app (X ⊗ Y) = (a * b) • 𝟙 (T.obj (X ⊗ Y)) := by
  have h := NatTrans.IsMonoidal.tensor (τ := θ) X Y
  have h1 : (θ.app X ⊗ₘ θ.app Y) = (a * b) • 𝟙 (T.obj X ⊗ T.obj Y) := by
    rw [hX, hY, tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      smul_smul]
  rw [h1, Linear.smul_comp, Category.id_comp] at h
  have h2 : μ T X Y ≫ θ.app (X ⊗ Y) = μ T X Y ≫ ((a * b) • 𝟙 (T.obj (X ⊗ Y))) := by
    rw [h, Linear.comp_smul, Category.comp_id]
  exact (cancel_epi (μ T X Y)).1 h2

variable [T.Additive] [T.Faithful]

omit [IsAlgClosed k] [IsFusion k C] [Linear k C] in
/-- If a monoidal natural endomorphism `θ` of a faithful additive monoidal functor `T` is the
scalar `a` at `X`, `b` at `Y` and `c` at `Z`, and there is a non-zero morphism `Z ⟶ X ⊗ Y`, then
`c = a * b`. -/
theorem scalar_eq_mul_of_isMonoidal (θ : T ⟶ T) [NatTrans.IsMonoidal θ] {X Y Z : C}
    {a b c : k} (hX : θ.app X = a • 𝟙 (T.obj X)) (hY : θ.app Y = b • 𝟙 (T.obj Y))
    (hZ : θ.app Z = c • 𝟙 (T.obj Z)) {f : Z ⟶ X ⊗ Y} (hf : f ≠ 0) : c = a * b := by
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  have hTf : T.map f ≠ 0 := fun h0 => hf (T.map_injective (by rw [h0, T.map_zero]))
  have h := θ.naturality f
  rw [app_tensor_of_isMonoidal k T θ hX hY, hZ, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at h
  have h1 : (a * b - c) • T.map f = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · exact absurd h2 hTf

end Scalars

section Finite

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]
  (T : C ⥤ D) [T.Monoidal] [T.Additive] [T.Faithful]

/-- A monoidal natural endomorphism `θ` of a faithful additive monoidal functor `T` between
fusion categories that sends simple objects to simple objects acts on the image of the
representative of every class of simple objects by a scalar `a` with `a ^ j = a ^ i` for some
`i < j ≤ rank C`. -/
theorem exists_scalar_pow_eq_pow (hT : ∀ a : SimpleClass C, Simple (T.obj a.out))
    (θ : T ⟶ T) [NatTrans.IsMonoidal θ] (x : SimpleClass C) :
    ∃ a : k, θ.app x.out = a • 𝟙 (T.obj x.out) ∧
      ∃ i j : ℕ, i < j ∧ j ≤ rank C ∧ a ^ j = a ^ i := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  -- the scalars of `θ`
  have hA : ∀ y : SimpleClass C, ∃ a : k, θ.app y.out = a • 𝟙 (T.obj y.out) := fun y =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k (T.obj y.out) (hT y) (θ.app y.out)
  choose A hA using hA
  -- the scalar of the unit class is one
  have hone : A (SimpleClass.unit k C) = 1 := by
    obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    have h1 := θ.naturality u.hom
    rw [app_unit_of_isMonoidal T θ, Category.comp_id, hA, Linear.smul_comp,
      Category.id_comp] at h1
    have h2 : (1 - A (SimpleClass.unit k C)) • T.map u.hom = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    have h3 : T.map u.hom ≠ 0 := fun h0 =>
      (Simple.not_isZero (SimpleClass.unit k C).out) ((IsZero.iff_id_eq_zero _).2
        (T.map_injective (by
          rw [← u.hom_inv_id, T.map_comp, h0, zero_comp, T.map_zero])))
    rcases smul_eq_zero.1 h2 with h4 | h4
    · exact (sub_eq_zero.1 h4).symm
    · exact absurd h4 h3
  -- a constituent of the product of `x` with a class
  have hnext : ∀ s : SimpleClass C, ∃ c : SimpleClass C,
      finrank k (c.out ⟶ x.out ⊗ s.out) ≠ 0 := fun s =>
    exists_finrank_out_ne_zero k (not_isZero_tensor_of_isFusion k (Simple.not_isZero x.out)
      (Simple.not_isZero s.out))
  choose next hnext using hnext
  let s : ℕ → SimpleClass C := fun n => Nat.rec (SimpleClass.unit k C) (fun _ c => next c) n
  have hs : ∀ n, A (s n) = A x ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (hnext (s n)))
      obtain ⟨f, hf⟩ := exists_ne (0 : (next (s n)).out ⟶ x.out ⊗ (s n).out)
      have h1 : A (s (n + 1)) = A x * A (s n) :=
        scalar_eq_mul_of_isMonoidal k T θ (hA x) (hA (s n)) (hA (next (s n))) hf
      rw [h1, ih, pow_succ, mul_comm]
  -- two of the first `rank C + 1` classes agree
  have hcard : Fintype.card (SimpleClass C) < Fintype.card (Fin (rank C + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _
  obtain ⟨p, q, hpq, hsame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (rank C + 1) => s i) hcard
  have hpow : A x ^ (p : ℕ) = A x ^ (q : ℕ) := by
    rw [← hs, ← hs]
    exact congrArg A hsame
  refine ⟨A x, hA x, ?_⟩
  rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h) : (p : ℕ) ≠ q) with h | h
  · exact ⟨p, q, h, Nat.lt_succ_iff.1 q.2, hpow.symm⟩
  · exact ⟨q, p, h, Nat.lt_succ_iff.1 p.2, hpow⟩

include k in
/-- **The monoidal natural endomorphisms of a tensor functor are finitely many.**  Let `T` be
a faithful additive monoidal functor between fusion categories over an algebraically closed
field that sends simple objects to simple objects.  The natural transformations `T ⟶ T` that
are monoidal are finitely many. -/
theorem finite_monoidal_natTrans (hT : ∀ a : SimpleClass C, Simple (T.obj a.out)) :
    Finite {θ : T ⟶ T // NatTrans.IsMonoidal θ} := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hR : Finite {z : k | ∃ i j : ℕ, i < j ∧ j ≤ rank C ∧ z ^ j = z ^ i} :=
    (finite_setOf_pow_eq_pow k (rank C)).to_subtype
  have hex : ∀ (θ : {θ : T ⟶ T // NatTrans.IsMonoidal θ}) (x : SimpleClass C),
      ∃ a : {z : k | ∃ i j : ℕ, i < j ∧ j ≤ rank C ∧ z ^ j = z ^ i},
        θ.1.app x.out = (a : k) • 𝟙 (T.obj x.out) := fun θ x => by
    have := θ.2
    obtain ⟨a, ha, hroot⟩ := exists_scalar_pow_eq_pow k T hT θ.1 x
    exact ⟨⟨a, hroot⟩, ha⟩
  choose A hA using hex
  refine Finite.of_injective A fun θ θ' h => Subtype.ext ?_
  refine Ocneanu.natTrans_ext_of_app_out k fun x => ?_
  rw [hA θ x, hA θ' x, h]

include k in
/-- **The monoidal natural isomorphisms between two tensor functors are finitely many.**  Let
`T` and `T'` be monoidal functors between fusion categories over an algebraically closed
field, `T` being faithful, additive and sending simple objects to simple objects.  The natural
isomorphisms `T ≅ T'` that are monoidal are finitely many. -/
theorem finite_monoidal_natIso (hT : ∀ a : SimpleClass C, Simple (T.obj a.out))
    (T' : C ⥤ D) [T'.Monoidal] : Finite {θ : T ≅ T' // NatTrans.IsMonoidal θ.hom} := by
  by_cases hne : Nonempty {θ : T ≅ T' // NatTrans.IsMonoidal θ.hom}
  · obtain ⟨θ₀, hθ₀⟩ := hne
    have := finite_monoidal_natTrans k T hT
    have hinv : NatTrans.IsMonoidal θ₀.inv := by
      have : NatTrans.IsMonoidal θ₀.hom := hθ₀
      infer_instance
    refine Finite.of_injective
      (fun θ : {θ : T ≅ T' // NatTrans.IsMonoidal θ.hom} =>
        (⟨θ.1.hom ≫ θ₀.inv, by
          have := θ.2
          infer_instance⟩ : {θ : T ⟶ T // NatTrans.IsMonoidal θ})) fun θ θ' h => ?_
    have h1 : θ.1.hom ≫ θ₀.inv = θ'.1.hom ≫ θ₀.inv := congrArg Subtype.val h
    exact Subtype.ext (Iso.ext ((cancel_mono θ₀.inv).1 h1))
  · have := not_nonempty_iff.1 hne
    infer_instance

end Finite

section Equivalence

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]
  (T : C ⥤ D) [T.Monoidal] [T.Additive] [T.IsEquivalence]

include k in
/-- The monoidal natural isomorphisms from an additive monoidal equivalence between fusion
categories over an algebraically closed field to a monoidal functor are finitely many. -/
theorem finite_monoidal_natIso_of_isEquivalence (T' : C ⥤ D) [T'.Monoidal] :
    Finite {θ : T ≅ T' // NatTrans.IsMonoidal θ.hom} :=
  finite_monoidal_natIso k T (fun a => simple_obj T a.out) T'

end Equivalence

section Endofunctors

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

include k in
/-- Between two monoidal endofunctors of a fusion category over an algebraically closed field,
the second an additive equivalence, there are only finitely many monoidal natural
isomorphisms. -/
theorem finite_setOf_isMonoidal_iso (T T' : C ⥤ C) [T.Monoidal] [T'.Monoidal]
    [T'.IsEquivalence] [T'.Additive] :
    {e : T ≅ T' | NatTrans.IsMonoidal e.hom}.Finite := by
  have := finite_monoidal_natIso_of_isEquivalence k T' T
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun e : {e : T ≅ T' | NatTrans.IsMonoidal e.hom} =>
      (⟨e.1.symm, by
        have : NatTrans.IsMonoidal e.1.hom := e.2
        change NatTrans.IsMonoidal e.1.inv
        infer_instance⟩ : {θ : T' ≅ T // NatTrans.IsMonoidal θ.hom})) fun e e' h => ?_)
  have h1 : e.1.symm = e'.1.symm := congrArg Subtype.val h
  exact Subtype.ext (Iso.symm_bijective.1 h1)

end Endofunctors

end TensorCat
