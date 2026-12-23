/-
A faithful grading of a fusion category from a natural family of automorphisms of its objects
that is compatible with the tensor product.
-/
import Canon.Lemmas.DrinfeldCenter.GradingOfCharacter
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# The grading given by a natural family of automorphisms compatible with the tensor product

Let `T` be a family of automorphisms `T U : U ⟶ U` of the objects of a fusion category over an
algebraically closed field of characteristic zero that is natural in `U` and satisfies
`T (U ⊗ V) = T U ▷ V ≫ U ◁ T V`. On a simple object `X` it is a scalar `χ X`, which is not
zero. The scalar `χ X ^ n` is the value of `T` on a non-zero object, the tensor product of `n`
copies of `X`, hence on a simple direct summand of it; as there are finitely many classes of
simple objects, `χ X` is a root of unity.

Let `N` be the least positive integer with `χ X ^ N = 1` for all simple `X`. If `T` is not the
identity then `N > 1`. For a prime `l` dividing `N` the powers `T U ^ (N / l)` form a family of
the same kind whose scalars are `l`-th roots of unity, not all equal to `1`, and the objects on
which this family is a given root of unity are the components of a faithful grading by a cyclic
group with `l` elements.

## Main results

* `TensorCat.pow_comp_eq_comp_pow`, `TensorCat.pow_tensor_eq`, `TensorCat.pow_eq_smul_id`:
  the powers of a natural family of endomorphisms compatible with the tensor product.
* `TensorCat.exists_pow_eq_one_of_eq_smul_id`: the scalar of such a family of automorphisms on
  a simple object of a fusion category is a root of unity.
* `TensorCat.exists_grading_of_twist`: a family of this kind that is not the identity gives a
  faithful grading by a group of prime order.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Pow

variable {C : Type u} [Category.{v} C]

/-- The powers of a natural family of endomorphisms are natural. -/
theorem pow_comp_eq_comp_pow (T : ∀ U : C, U ⟶ U)
    (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V) (n : ℕ) {U V : C} (f : U ⟶ V) :
    End.asHom (End.of (T U) ^ n) ≫ f = f ≫ End.asHom (End.of (T V) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def]
    change (T U ≫ End.asHom (End.of (T U) ^ n)) ≫ f = f ≫ T V ≫ End.asHom (End.of (T V) ^ n)
    rw [Category.assoc, ih, ← Category.assoc, hnat, Category.assoc]

/-- The powers of a family of endomorphisms compatible with the tensor product are compatible
with the tensor product. -/
theorem pow_tensor_eq [MonoidalCategory C] (T : ∀ U : C, U ⟶ U)
    (htens : ∀ U V : C, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) (n : ℕ) (U V : C) :
    End.asHom (End.of (T (U ⊗ V)) ^ n) =
      End.asHom (End.of (T U) ^ n) ▷ V ≫ U ◁ End.asHom (End.of (T V) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, End.mul_def, End.mul_def, End.mul_def]
    change T (U ⊗ V) ≫ End.asHom (End.of (T (U ⊗ V)) ^ n) =
      (T U ≫ End.asHom (End.of (T U) ^ n)) ▷ V ≫ U ◁ (T V ≫ End.asHom (End.of (T V) ^ n))
    rw [ih, htens, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, whisker_exchange_assoc]

/-- A power of a scalar multiple of the identity is the multiple by the power of the scalar. -/
theorem pow_eq_smul_id {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {X : C}
    {f : X ⟶ X} {c : k} (h : f = c • 𝟙 X) (n : ℕ) :
    End.asHom (End.of f ^ n) = c ^ n • 𝟙 X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, End.mul_def]
    change f ≫ End.asHom (End.of f ^ n) = c ^ (n + 1) • 𝟙 X
    rw [ih, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, pow_succ']

/-- A natural family of endomorphisms that is a scalar on an object is the same scalar on
every retract of the object. -/
theorem eq_smul_id_of_retract {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    (T : ∀ U : C, U ⟶ U) (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V) {X Z : C}
    (i : X ⟶ Z) (r : Z ⟶ X) (hir : i ≫ r = 𝟙 X) {c : k} (hZ : T Z = c • 𝟙 Z) :
    T X = c • 𝟙 X := by
  calc T X = T X ≫ i ≫ r := by rw [hir, Category.comp_id]
    _ = i ≫ T Z ≫ r := by rw [← Category.assoc, hnat, Category.assoc]
    _ = c • 𝟙 X := by rw [hZ, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hir]

end Pow

section Fusion

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [IsFusion k E]

include k in
/-- If a family of endomorphisms compatible with the tensor product is the scalar `c` on a
non-zero object of a fusion category, then every positive power of `c` is its scalar on some
non-zero object. -/
theorem exists_not_isZero_eq_pow_smul_id (T : ∀ U : E, U ⟶ U)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) {X : E} (hX : ¬ IsZero X) {c : k}
    (hc : T X = c • 𝟙 X) (n : ℕ) : ∃ Z : E, ¬ IsZero Z ∧ T Z = c ^ (n + 1) • 𝟙 Z := by
  have hadd := IsMultitensor.monoidalPreadditiveB k (C := E)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := E)
  induction n with
  | zero => exact ⟨X, hX, by rw [zero_add, pow_one, hc]⟩
  | succ n ih =>
    obtain ⟨Z, hZ, hZc⟩ := ih
    refine ⟨X ⊗ Z, not_isZero_tensor_of_isFusion k hX hZ, ?_⟩
    rw [htens, hc, hZc, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ' c (n + 1)]
    simp

include k in
/-- If a natural family of endomorphisms compatible with the tensor product is the scalar `c`
on a non-zero object of a fusion category, then every positive power of `c` is its scalar on
some simple object. -/
theorem exists_simple_eq_pow_smul_id (T : ∀ U : E, U ⟶ U)
    (hnat : ∀ {U V : E} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) {X : E} (hX : ¬ IsZero X) {c : k}
    (hc : T X = c • 𝟙 X) (n : ℕ) : ∃ S : E, Simple S ∧ T S = c ^ (n + 1) • 𝟙 S := by
  obtain ⟨Z, hZ, hZc⟩ := exists_not_isZero_eq_pow_smul_id k T htens hX hc n
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    apply hZ
    refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) i
    rw [← IsBilimit.total hb]
    simp
  · refine ⟨S ⟨0, hm⟩, hS _, ?_⟩
    exact eq_smul_id_of_retract T hnat (b.ι ⟨0, hm⟩ ≫ i.inv) (i.hom ≫ b.π ⟨0, hm⟩)
      (by simp) hZc

include k in
/-- The scalar of a natural family of automorphisms compatible with the tensor product on a
simple object of a fusion category is a root of unity: its powers are scalars of the family
on simple objects, and there are finitely many classes of simple objects. -/
theorem exists_pow_eq_one_of_eq_smul_id (T : ∀ U : E, U ⟶ U)
    (hnat : ∀ {U V : E} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) (hiso : ∀ U : E, IsIso (T U)) {X : E}
    (hX : Simple X) {c : k} (hc : T X = c • 𝟙 X) : ∃ n : ℕ, 0 < n ∧ c ^ n = 1 := by
  have hfin : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := hiso X
    rw [zero_smul] at hc
    exact id_nonzero X (by
      calc 𝟙 X = inv (T X) ≫ T X := (IsIso.inv_hom_id (T X)).symm
        _ = inv (T X) ≫ 0 := congrArg (inv (T X) ≫ ·) hc
        _ = 0 := comp_zero)
  choose S hS hSc using exists_simple_eq_pow_smul_id k T hnat htens (Simple.not_isZero X) hc
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n : ℕ => @SimpleClass.mk E _ _ (S n) (hS n)
  have key : ∀ m n : ℕ, m < n → @SimpleClass.mk E _ _ (S m) (hS m) =
      @SimpleClass.mk E _ _ (S n) (hS n) → ∃ d : ℕ, 0 < d ∧ c ^ d = 1 := by
    intro m n hlt h
    have := hS m
    have := hS n
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff (S m) (S n)).1 h
    have h1 : T (S m) = c ^ (n + 1) • 𝟙 (S m) :=
      eq_smul_id_of_retract T hnat e.hom e.inv e.hom_inv_id (hSc n)
    have h2 : (c ^ (n + 1) - c ^ (m + 1)) • 𝟙 (S m) = 0 := by
      rw [sub_smul, ← h1, ← hSc m, sub_self]
    have h3 : c ^ (n + 1) = c ^ (m + 1) := by
      rcases smul_eq_zero.1 h2 with h4 | h4
      · exact sub_eq_zero.1 h4
      · exact absurd h4 (id_nonzero (S m))
    refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have h5 : c ^ (m + 1) * c ^ (n - m) = c ^ (m + 1) * 1 := by
      rw [← pow_add, mul_one, ← h3]
      congr 1
      omega
    exact mul_left_cancel₀ (pow_ne_zero _ hc0) h5
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · exact key m n hlt h
  · exact key n m hlt h.symm

include k in
/-- For a natural family of automorphisms of the objects of a fusion category that is
compatible with the tensor product there is a positive integer `N` such that the `N`-th power
of its scalar on every simple object is `1`. -/
theorem exists_pos_forall_simple_pow_eq_one [IsAlgClosed k] (T : ∀ U : E, U ⟶ U)
    (hnat : ∀ {U V : E} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V) (hiso : ∀ U : E, IsIso (T U)) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : E, Simple X → ∀ c : k, T X = c • 𝟙 X → c ^ N = 1 := by
  have hfin : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
  let _ : Fintype (SimpleClass E) := Fintype.ofFinite _
  have h1 : ∀ a : SimpleClass E, ∃ n : ℕ, 0 < n ∧ ∀ c : k, T a.out = c • 𝟙 a.out → c ^ n = 1 := by
    intro a
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance (T a.out)
    obtain ⟨n, hn, hcn⟩ := exists_pow_eq_one_of_eq_smul_id k T hnat htens hiso inferInstance hc
    refine ⟨n, hn, fun c' hc' => ?_⟩
    have h2 : (c' - c) • 𝟙 a.out = 0 := by rw [sub_smul, ← hc, ← hc', sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [sub_eq_zero.1 h3, hcn]
    · exact absurd h3 (id_nonzero a.out)
  choose n hn hcn using h1
  refine ⟨∏ a, n a, Finset.prod_pos fun a _ => hn a, fun X hX c hc => ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ (SimpleClass.mk X))
  rw [hd, pow_mul,
    hcn _ c (eq_smul_id_of_retract T hnat e.hom e.inv e.hom_inv_id hc), one_pow]

end Fusion

section Main

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [IsFusion k E]

include k in
/-- A natural family of automorphisms of the objects of a fusion category that is compatible
with the tensor product and is not the identity gives a faithful grading by a group of prime
order `l`: a suitable power of the family acts on the simple objects by `l`-th roots of unity,
not all equal to `1`, and the objects on which it is a given root are the components. -/
theorem exists_grading_of_twist (T : ∀ U : E, U ⟶ U)
    (hnat : ∀ {U V : E} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : E, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V)
    (hiso : ∀ U : E, IsIso (T U)) (hne : ∃ U : E, T U ≠ 𝟙 U) :
    ∃ (l : ℕ) (_ : l.Prime) (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G E),
      γ.IsFaithful ∧ Nat.card G = l := by
  classical
  have hadd := IsMultitensor.monoidalPreadditiveB k (C := E)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := E)
  have hex := exists_pos_forall_simple_pow_eq_one k T hnat htens hiso
  obtain ⟨hN0, hN⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  generalize Nat.find hex = N at hN0 hN hmin
  have hN1 : N ≠ 1 := by
    rintro rfl
    obtain ⟨U, hU⟩ := hne
    apply hU
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k U
    have h1 : T b.pt = (1 : k) • 𝟙 b.pt := by
      refine eq_smul_id_of_isBilimit T hnat 1 b hb fun j => ?_
      obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (S j) (hS j) (T (S j))
      rw [hc, ← pow_one c, hN (S j) (hS j) c hc]
    have h2 := eq_smul_id_of_retract T hnat i.hom i.inv i.hom_inv_id h1
    rw [h2, one_smul]
  have hl : (N.minFac).Prime := Nat.minFac_prime hN1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd N
  generalize N.minFac = l at hl hm
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [mul_zero] at hm
      omega
    · exact h
  have hmN : m < N := by
    rw [hm]
    exact lt_mul_of_one_lt_left hm0 hl.one_lt
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let e : Multiplicative (ZMod l) →* k := (AddChar.zmodChar l hζ.pow_eq_one).toMonoidHom
  have he_apply : ∀ j : Multiplicative (ZMod l), e j = ζ ^ (Multiplicative.toAdd j).val :=
    fun j => AddChar.zmodChar_apply hζ.pow_eq_one _
  have he : Function.Injective e := by
    intro i j hij
    rw [he_apply, he_apply] at hij
    exact Multiplicative.toAdd.injective (ZMod.val_injective l
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hij))
  let T' : ∀ U : E, U ⟶ U := fun U => End.asHom (End.of (T U) ^ m)
  have hsimple : ∀ X : E, Simple X → ∃ j : Multiplicative (ZMod l), T' X = e j • 𝟙 X := by
    intro X hX
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k X hX (T X)
    have hcl : (c ^ m) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hm, hN X hX c hc]
    obtain ⟨i, hi, hic⟩ := hζ.eq_pow_of_pow_eq_one hcl
    refine ⟨Multiplicative.ofAdd (i : ZMod l), ?_⟩
    rw [he_apply, toAdd_ofAdd, ZMod.val_cast_of_lt hi, hic]
    exact pow_eq_smul_id hc m
  let γ : Grading (Multiplicative (ZMod l)) E :=
    Grading.ofTwist k e he T' (fun f => pow_comp_eq_comp_pow T hnat m f)
      (fun U V => pow_tensor_eq T htens m U V) hsimple
  have hex' : ∃ X : E, Simple X ∧ ∃ c : k, T X = c • 𝟙 X ∧ c ^ m ≠ 1 := by
    by_contra hall
    refine hmin m hmN ⟨hm0, fun X hX c hc => ?_⟩
    by_contra hcm
    exact hall ⟨X, hX, c, hc, hcm⟩
  obtain ⟨X, hX, c, hc, hcm⟩ := hex'
  obtain ⟨j, hj⟩ := hsimple X hX
  have hj1 : j ≠ 1 := by
    rintro rfl
    apply hcm
    have h1 : T' X = c ^ m • 𝟙 X := pow_eq_smul_id hc m
    have h2 : (c ^ m - 1) • 𝟙 X = 0 := by
      rw [sub_smul, ← h1, hj, map_one, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exact absurd h3 (id_nonzero X)
  have hcard : Nat.card (Multiplicative (ZMod l)) = l :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l)
  exact ⟨l, hl, Multiplicative (ZMod l), inferInstance, inferInstance, γ,
    Grading.isFaithful_of_prime_card k hl hcard γ hj1 hj (Simple.not_isZero X), hcard⟩

end Main

end TensorCat
