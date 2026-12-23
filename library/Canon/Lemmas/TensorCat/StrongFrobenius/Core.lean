/-
Decompositions of semisimple module categories into two module subcategories.
-/
import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Simple.Bicone
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Decompositions of a module category

A decomposition of a module category `M` over `C` is a pair of classes `P`, `Q` of objects of
`M`, each carried into itself by the action, such that every object is the direct sum of an
object of `P` and an object of `Q` and all morphisms between an object of `P` and an object of
`Q` vanish. It is trivial when all objects of `P`, or all objects of `Q`, are zero objects.
The lemmas of this file are stated for such pairs of classes.

* `exists_bicone_simple_of_hom_ne_zero`: in a semisimple locally finite category, a simple
  object with a non-zero morphism to an object `y` is isomorphic to a summand of a
  decomposition of `y` into simple objects.
* `dvd_of_isIntegral_intCast_div`, `not_isIntegral_one_div_two`: a quotient of two integers
  that is an algebraic integer is an integer; `1 / 2` is not an algebraic integer.
* `FPdimCat_pos`, `FPdim_pos_of_simple`, `FPdim_bicone`: the Frobenius–Perron dimension of a
  fusion category is positive, that of a simple object is positive, and that of objects is
  additive on finite direct sums.
* `isZero_or_isZero_of_regular_decomposition`: every decomposition of the regular module
  category of a fusion category is trivial.
* `exists_binaryBicone_of_bicone`: a finite direct sum splits along a property of its index.
* `exists_bicone_fin_two_of_binaryBicone`: a binary direct sum is the direct sum of a family of
  two objects.
* `exists_hom_ne_zero_of_forall_decomposition`: if every decomposition of a semisimple module
  category over a multitensor category is trivial, then any two simple objects `m`, `n` are
  connected by the action: some `X ⊙ₗ m` receives a non-zero morphism from `n`.
* `isZero_or_isZero_of_exists_hom_ne_zero`: conversely, if any two simple objects are connected
  by the action, every decomposition is trivial.
* `ActionLinear.finset_sum_actionHomLeft`, `exists_simple_hom_ne_zero`: a bilinear action
  commutes with finite sums, and a non-zero morphism `n ⟶ X ⊙ₗ m` has a non-zero component
  `n ⟶ S ⊙ₗ m` for a simple summand `S` of `X`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- An object with an isomorphism to another object that is the zero morphism is a zero
object, and so is the other object. -/
theorem isZero_of_iso_hom_eq_zero {D : Type*} [Category D] [HasZeroMorphisms D] {X Y : D}
    (e : X ≅ Y) (h : e.hom = 0) : IsZero X ∧ IsZero Y := by
  have hX : 𝟙 X = 0 := by rw [← e.hom_inv_id, h, zero_comp]
  have hY : 𝟙 Y = 0 := by rw [← e.inv_hom_id, h, comp_zero]
  exact ⟨(IsZero.iff_id_eq_zero X).2 hX, (IsZero.iff_id_eq_zero Y).2 hY⟩

/-- A real number that is a quotient of two integers and is an algebraic integer is an
integer: the denominator divides the numerator. -/
theorem dvd_of_isIntegral_intCast_div {n d : ℤ} (hd : d ≠ 0)
    (h : _root_.IsIntegral ℤ ((n : ℝ) / d)) : d ∣ n := by
  have h' : _root_.IsIntegral ℤ (algebraMap ℚ ℝ ((n : ℚ) / d)) := by simpa using h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp h')
  refine ⟨m, ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have : (n : ℚ) = d * m := by
    rw [eq_div_iff hd'] at hm
    simp only [eq_intCast] at hm
    rw [← hm]; ring
  exact_mod_cast this

/-- The real number `1 / 2` is not an algebraic integer. -/
theorem not_isIntegral_one_div_two : ¬ _root_.IsIntegral ℤ ((1 : ℝ) / 2) := fun h => by
  have h2 : (2 : ℤ) ∣ 1 := dvd_of_isIntegral_intCast_div (n := 1) (d := 2) (by norm_num)
    (by simpa using h)
  omega

section Summand

variable (k : Type w) [Field k] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [IsLocallyFinite k M] [IsSemisimple M]

include k in
/-- In a semisimple locally finite category, a simple object `s` with a non-zero morphism to
an object `y` is isomorphic to one of the summands of a decomposition of `y` as a direct sum
of finitely many simple objects. -/
theorem exists_bicone_simple_of_hom_ne_zero {s y : M} [Simple s] (f : s ⟶ y) (hf : f ≠ 0) :
    ∃ (n : ℕ) (S : Fin n → M) (b : Bicone S) (i : Fin n),
      (∀ j, Simple (S j)) ∧ Nonempty b.IsBilimit ∧ Nonempty (y ≅ b.pt) ∧ Nonempty (s ≅ S i) := by
  have := IsLocallyFinite.hasKernels k M
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k y
  have hex : ∃ i, f ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra hne
    have hne' : ∀ j, f ≫ e.hom ≫ b.π j = 0 := fun j => by
      by_contra hj
      exact hne ⟨j, hj⟩
    apply hf
    have h1 : f ≫ e.hom = 0 :=
      calc f ≫ e.hom = (f ≫ e.hom) ≫ ∑ j, b.π j ≫ b.ι j := by
            rw [IsBilimit.total hb, Category.comp_id]
        _ = ∑ j, (f ≫ e.hom ≫ b.π j) ≫ b.ι j := by
            rw [Preadditive.comp_sum]
            exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hne' j, zero_comp]
    have : f = (f ≫ e.hom) ≫ e.inv := by simp
    rw [this, h1, zero_comp]
  obtain ⟨i, hi⟩ := hex
  have := hS i
  have hiso : IsIso (f ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hi
  exact ⟨n, S, b, i, hS, ⟨hb⟩, ⟨e⟩, ⟨asIso (f ≫ e.hom ≫ b.π i)⟩⟩

end Summand

section Fusion

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The Frobenius–Perron dimension of a fusion category is positive: it is at least the
square of the dimension of the unit object. -/
theorem FPdimCat_pos [IsAlgClosed k] : 0 < FPdimCat k C := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  unfold FPdimCat
  rw [finsum_eq_sum_of_fintype]
  have hle : FPdim (SimpleClass.mk (𝟙_ C)).out ^ 2 ≤ ∑ a : SimpleClass C, FPdim a.out ^ 2 :=
    Finset.single_le_sum (f := fun a : SimpleClass C => FPdim a.out ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ _)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  rw [FrobeniusPerron.FPdim_eq_of_iso e, FrobeniusPerron.FPdim_unit k, one_pow] at hle
  exact lt_of_lt_of_le one_pos hle

variable {C} in
include k in
/-- In a fusion category the Frobenius–Perron dimension of a simple object is positive. -/
theorem FPdim_pos_of_simple (X : C) (hX : Simple X) : 0 < FPdim X :=
  lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k X (@Simple.not_isZero _ _ _ X hX))

variable {C} in
include k in
/-- In a fusion category the Frobenius–Perron dimension of a direct sum of finitely many
objects is the sum of the dimensions of the summands. -/
theorem FPdim_bicone {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit) :
    FPdim b.pt = ∑ i, FPdim (S i) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  exact AdditiveOnShortExact.map_bicone (FPdim : C → ℝ)
    (fun _ hS => FrobeniusPerron.FPdim_shortExact k hS) b hb

include k in
/-- Every decomposition of the regular module category of a fusion category is trivial: the
simple unit object lies, up to isomorphism, in one of the two classes, and then so does
every object, being its own product with the unit object. Only the decomposition of the unit
object is used. -/
theorem isZero_or_isZero_of_regular_decomposition (P Q : ObjectProperty C)
    (hP : ∀ X m : C, P m → P (X ⊗ m)) (hQ : ∀ X m : C, Q m → Q (X ⊗ m))
    (hdec : ∃ (p q : C) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    (hPQ : ∀ p q : C, P p → Q q → ∀ f : p ⟶ q, f = 0)
    (hQP : ∀ p q : C, P p → Q q → ∀ f : q ⟶ p, f = 0) :
    (∀ m : C, P m → IsZero m) ∨ ∀ m : C, Q m → IsZero m := by
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨e⟩⟩ := hdec
  have hpt : Simple b.pt := Simple.of_iso e.symm
  have htot := IsBilimit.binary_total hb
  rcases BinaryBicone.id_eq_zero_of_simple_pt b hpt with h0 | h0
  · -- `p` is zero, so the unit object is isomorphic to `q`
    left
    have h1 : b.snd ≫ b.inr = 𝟙 b.pt := by
      have : b.fst ≫ b.inl = 0 := by
        rw [← Category.comp_id b.fst, h0, comp_zero, zero_comp]
      rw [this, zero_add] at htot
      exact htot
    let eq : 𝟙_ C ≅ q := e ≪≫ ⟨b.snd, b.inr, h1, b.inr_snd⟩
    intro x hx
    exact (isZero_of_iso_hom_eq_zero ((ρ_ x).symm ≪≫ whiskerLeftIso x eq)
      (hPQ x (x ⊗ q) hx (hQ x q hq) _)).1
  · -- `q` is zero, so the unit object is isomorphic to `p`
    right
    have h1 : b.fst ≫ b.inl = 𝟙 b.pt := by
      have : b.snd ≫ b.inr = 0 := by
        rw [← Category.comp_id b.snd, h0, comp_zero, zero_comp]
      rw [this, add_zero] at htot
      exact htot
    let ep : 𝟙_ C ≅ p := e ≪≫ ⟨b.fst, b.inl, h1, b.inl_fst⟩
    intro x hx
    exact (isZero_of_iso_hom_eq_zero ((ρ_ x).symm ≪≫ whiskerLeftIso x ep)
      (hQP (x ⊗ p) x (hP x p hp) hx _)).1

end Fusion

section Split

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [HasFiniteBiproducts M]

/-- A finite direct sum, given as a bilimit bicone, is the direct sum of two partial sums: the
sum of the summands whose index has a given property and the sum of the other summands. -/
theorem exists_binaryBicone_of_bicone {n : ℕ} {S : Fin n → M} (b : Bicone S) (hb : b.IsBilimit)
    (I : Fin n → Prop) [DecidablePred I] :
    ∃ c : BinaryBicone (⨁ fun i : {i // I i} => S i) (⨁ fun i : {i // ¬ I i} => S i),
      c.pt = b.pt ∧ Nonempty c.IsBilimit := by
  let c : BinaryBicone (⨁ fun i : {i // I i} => S i) (⨁ fun i : {i // ¬ I i} => S i) :=
    { pt := b.pt
      fst := biproduct.lift fun i => b.π i.1
      snd := biproduct.lift fun i => b.π i.1
      inl := biproduct.desc fun i => b.ι i.1
      inr := biproduct.desc fun i => b.ι i.1
      inl_fst := by
        ext i j
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
        rw [b.ι_π, biproduct.ι_π]
        by_cases hij : j = i
        · subst hij; simp
        · have : j.1 ≠ i.1 := fun h => hij (Subtype.ext h)
          rw [dif_neg this, dif_neg hij]
      inl_snd := by
        ext i j
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, zero_comp,
          comp_zero]
        have : j.1 ≠ i.1 := fun h => i.2 (h ▸ j.2)
        rw [b.ι_π, dif_neg this]
      inr_fst := by
        ext i j
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, zero_comp,
          comp_zero]
        have : j.1 ≠ i.1 := fun h => j.2 (h ▸ i.2)
        rw [b.ι_π, dif_neg this]
      inr_snd := by
        ext i j
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
        rw [b.ι_π, biproduct.ι_π]
        by_cases hij : j = i
        · subst hij; simp
        · have : j.1 ≠ i.1 := fun h => hij (Subtype.ext h)
          rw [dif_neg this, dif_neg hij] }
  refine ⟨c, rfl, ⟨isBinaryBilimitOfTotal c ?_⟩⟩
  change biproduct.lift (fun i : {i // I i} => b.π i.1) ≫ biproduct.desc (fun i => b.ι i.1) +
    biproduct.lift (fun i : {i // ¬ I i} => b.π i.1) ≫ biproduct.desc (fun i => b.ι i.1) =
      𝟙 b.pt
  rw [biproduct.lift_desc, biproduct.lift_desc, ← IsBilimit.total hb]
  exact Fintype.sum_subtype_add_sum_subtype I fun i => b.π i ≫ b.ι i

/-- A binary direct sum, given as a bilimit binary bicone, is the direct sum of the family of
its two summands indexed by `Fin 2`. -/
theorem exists_bicone_fin_two_of_binaryBicone {M : Type u₂} [Category.{v₂} M] [Preadditive M]
    {p q : M} (b : BinaryBicone p q) (hb : b.IsBilimit) :
    ∃ c : Bicone (Fin.cases p fun _ => q : Fin 2 → M), c.pt = b.pt ∧ Nonempty c.IsBilimit := by
  let c : Bicone (Fin.cases p fun _ => q : Fin 2 → M) :=
    { pt := b.pt
      π := Fin.cases b.fst fun _ => b.snd
      ι := Fin.cases b.inl fun _ => b.inr
      ι_π := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · change b.inl ≫ b.fst = _
          rw [b.inl_fst, dif_pos rfl]; rfl
        · change b.inl ≫ b.snd = _
          rw [b.inl_snd, dif_neg (Fin.succ_ne_zero j').symm]; rfl
        · change b.inr ≫ b.fst = _
          rw [b.inr_fst, dif_neg (Fin.succ_ne_zero i')]; rfl
        · change b.inr ≫ b.snd = _
          have : i' = j' := Subsingleton.elim _ _
          subst this
          rw [b.inr_snd, dif_pos rfl]; rfl }
  refine ⟨c, rfl, ⟨isBilimitOfTotal c ?_⟩⟩
  rw [Fin.sum_univ_two]
  exact IsBilimit.binary_total hb

end Split

section Connected

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsSemisimple M]

omit [IsMultitensor k C] [IsSemisimple M] in
include k in
/-- A morphism `Y ⊙ₗ x ⟶ y` vanishes as soon as its transpose `x ⟶ Z ⊙ₗ y` under the
adjunction given by a left dual `Z` of `Y` vanishes. -/
theorem eq_zero_of_homEquiv_eq_zero (Z Y : C) [ExactPairing Z Y] {x y : M} (f : Y ⊙ₗ x ⟶ y)
    (h : (actionLeftAdjunction M Z Y).homEquiv x y f = 0) : f = 0 := by
  have h0 : (actionLeftAdjunction M Z Y).homEquiv x y (0 : (actionLeft M Y).obj x ⟶ y) = 0 := by
    have hz : (actionLeft M Z).map (0 : (actionLeft M Y).obj x ⟶ y) = 0 :=
      ActionLinear.actionHomRight_zero k Z (Y ⊙ₗ x) y
    rw [Adjunction.homEquiv_unit, hz, comp_zero]
  exact ((actionLeftAdjunction M Z Y).homEquiv x y).injective (h.trans h0.symm)

include k in
/-- If every decomposition of a semisimple module category `M` over a multitensor category
is trivial, then any two simple objects of `M` are connected by the action: for simple
objects `m` and `n` there are an object `X` of the acting category and a non-zero morphism
`n ⟶ X ⊙ₗ m`. Otherwise the objects without non-zero morphisms to the objects `X ⊙ₗ m`, and
the objects without non-zero morphisms to those, would form a decomposition that is not
trivial. -/
theorem exists_hom_ne_zero_of_forall_decomposition
    (h : ∀ P Q : ObjectProperty M,
      (∀ (X : C) (m : M), P m → P (X ⊙ₗ m)) →
      (∀ (X : C) (m : M), Q m → Q (X ⊙ₗ m)) →
      (∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
        P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt)) →
      (∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0) →
      (∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0) →
      (∀ m : M, P m → IsZero m) ∨ ∀ m : M, Q m → IsZero m)
    (m n : M) [Simple m] [Simple n] : ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 := by
  classical
  have := IsLocallyFinite.hasKernels k M
  have := IsLocallyFinite.hasFiniteBiproducts k M
  let P : ObjectProperty M := fun x => ∀ (X : C) (f : x ⟶ X ⊙ₗ m), f = 0
  let Q : ObjectProperty M := fun x => ∀ y, P y → ∀ f : x ⟶ y, f = 0
  have hPact : ∀ (Y : C) (x : M), P x → P (Y ⊙ₗ x) := by
    intro Y x hx X f
    obtain ⟨Z, ⟨hZ⟩⟩ := IsMultitensor.exists_leftDual k Y
    apply eq_zero_of_homEquiv_eq_zero k Z Y
    have h0 := hx (Z ⊗ X) ((actionLeftAdjunction M Z Y).homEquiv x (X ⊙ₗ m) f ≫ (αₗ Z X m).inv)
    exact (cancel_mono (αₗ Z X m).inv).1 (h0.trans zero_comp.symm)
  have hQact : ∀ (Y : C) (x : M), Q x → Q (Y ⊙ₗ x) := by
    intro Y x hx y hy f
    obtain ⟨Z, ⟨hZ⟩⟩ := IsMultitensor.exists_leftDual k Y
    exact eq_zero_of_homEquiv_eq_zero k Z Y f (hx (Z ⊙ₗ y) (hPact Z y hy) _)
  have hQsimple : ∀ s : M, Simple s → ¬ P s → Q s := by
    intro s hs hsP y hy f
    by_contra hf
    obtain ⟨g, hg⟩ := exists_comp_comp_eq_of_isSemisimple k f
    have hfg : f ≫ g ≠ 0 := fun h0 => hf (by rw [← hg, ← Category.assoc, h0, zero_comp])
    have hiso : IsIso (f ≫ g) := isIso_of_hom_simple hfg
    apply hsP
    intro X t
    have h0 : g ≫ t = 0 := hy X _
    have h1 : (f ≫ g) ≫ t = (f ≫ g) ≫ 0 := by rw [Category.assoc, h0, comp_zero, comp_zero]
    exact (cancel_epi (f ≫ g)).1 h1
  have hPQ : ∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0 := by
    intro p q hp hq f
    obtain ⟨g, hg⟩ := exists_comp_comp_eq_of_isSemisimple k f
    rw [← hg, hq p hp g, zero_comp, comp_zero]
  have hQP : ∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0 := fun p q hp hq f => hq p hp f
  have hdec : ∀ x : M, ∃ (p q : M) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (x ≅ b.pt) := by
    intro x
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k x
    obtain ⟨c, hc, hc'⟩ := exists_binaryBicone_of_bicone b hb fun i => P (S i)
    refine ⟨_, _, c, ?_, ?_, hc', ⟨e ≪≫ eqToIso hc.symm⟩⟩
    · intro X f
      ext j
      rw [comp_zero]
      exact j.2 X _
    · intro y hy f
      ext j
      rw [comp_zero]
      exact hQsimple (S j.1) (hS j.1) j.2 y hy _
  rcases h P Q hPact hQact hdec hPQ hQP with hzero | hzero
  · by_contra hne
    exact Simple.not_isZero n (hzero n fun X f => by
      by_contra hf
      exact hne ⟨X, f, hf⟩)
  · exfalso
    have hmP : ¬ P m := fun hm =>
      Simple.not_isZero m (isZero_of_iso_hom_eq_zero (λₗ[C] m).symm (hm (𝟙_ C) _)).1
    exact Simple.not_isZero m (hzero m (hQsimple m inferInstance hmP))

omit [Preadditive C] [Linear k C] [IsMultitensor k C] [Linear k M] [IsModuleCategory k C M] in
/-- If any two simple objects of a semisimple module category are connected by the action,
then every decomposition of the module category is trivial: a simple object lies, up to
isomorphism, in one of the two classes, and a non-zero object of the other class would have
a simple summand with a non-zero morphism to an object of the first class. -/
theorem isZero_or_isZero_of_exists_hom_ne_zero
    (hconn : ∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0)
    (P Q : ObjectProperty M)
    (hP : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m)) (hQ : ∀ (X : C) (m : M), Q m → Q (X ⊙ₗ m))
    (hdec : ∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt))
    (hPQ : ∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0)
    (hQP : ∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0) :
    (∀ m : M, P m → IsZero m) ∨ ∀ m : M, Q m → IsZero m := by
  by_cases hs : ∃ s : M, Simple s
  · obtain ⟨s, hs⟩ := hs
    obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨e⟩⟩ := hdec s
    have hpt : Simple b.pt := Simple.of_iso e.symm
    have htot := IsBilimit.binary_total hb
    rcases BinaryBicone.id_eq_zero_of_simple_pt b hpt with h0 | h0
    · -- `p` is zero, so `s` is isomorphic to `q`
      left
      have h1 : b.snd ≫ b.inr = 𝟙 b.pt := by
        have : b.fst ≫ b.inl = 0 := by
          rw [← Category.comp_id b.fst, h0, comp_zero, zero_comp]
        rw [this, zero_add] at htot
        exact htot
      let eq : s ≅ q := e ≪≫ ⟨b.snd, b.inr, h1, b.inr_snd⟩
      intro x hx
      by_contra hx0
      obtain ⟨n, hn, i, r, hir⟩ := (IsSemisimple.isSemisimpleObject x).exists_simple_retract hx0
      obtain ⟨X, f, hf⟩ := hconn s n hs hn
      have hg : r ≫ f ≫ X ⊴ₗ eq.hom = 0 := hPQ x (X ⊙ₗ q) hx (hQ X q hq) _
      have hf0 : f ≫ X ⊴ₗ eq.hom = 0 := by
        have := congrArg (i ≫ ·) hg
        simpa [← Category.assoc, hir] using this
      apply hf
      have h2 := congrArg (· ≫ X ⊴ₗ eq.inv) hf0
      simpa [← actionHomRight_comp] using h2
    · -- `q` is zero, so `s` is isomorphic to `p`
      right
      have h1 : b.fst ≫ b.inl = 𝟙 b.pt := by
        have : b.snd ≫ b.inr = 0 := by
          rw [← Category.comp_id b.snd, h0, comp_zero, zero_comp]
        rw [this, add_zero] at htot
        exact htot
      let ep : s ≅ p := e ≪≫ ⟨b.fst, b.inl, h1, b.inl_fst⟩
      intro x hx
      by_contra hx0
      obtain ⟨n, hn, i, r, hir⟩ := (IsSemisimple.isSemisimpleObject x).exists_simple_retract hx0
      obtain ⟨X, f, hf⟩ := hconn s n hs hn
      have hg : r ≫ f ≫ X ⊴ₗ ep.hom = 0 := hQP (X ⊙ₗ p) x (hP X p hp) hx _
      have hf0 : f ≫ X ⊴ₗ ep.hom = 0 := by
        have := congrArg (i ≫ ·) hg
        simpa [← Category.assoc, hir] using this
      apply hf
      have h2 := congrArg (· ≫ X ⊴ₗ ep.inv) hf0
      simpa [← actionHomRight_comp] using h2
  · left
    intro x _
    exact (IsSemisimple.isSemisimpleObject x).isZero_of_forall_not_simple fun S hS => hs ⟨S, hS⟩

end Connected

section Sum

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- A bilinear action commutes with finite sums of morphisms of the acting category. -/
theorem ActionLinear.finset_sum_actionHomLeft {ι : Type*} (s : Finset ι) {c c' : C}
    (f : ι → (c ⟶ c')) (m : M) : (∑ i ∈ s, f i) ⊵ₗ m = ∑ i ∈ s, f i ⊵ₗ m := by
  have : (actionRight C m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact (actionRight C m).map_sum f s

include k in
/-- If the acting category is semisimple and locally finite, a non-zero morphism
`n ⟶ X ⊙ₗ m` has a non-zero component `n ⟶ S ⊙ₗ m` for some simple object `S`, a summand of
`X`. -/
theorem exists_simple_hom_ne_zero [IsLocallyFinite k C] [IsSemisimple C] {X : C} {m n : M}
    (f : n ⟶ X ⊙ₗ m) (hf : f ≠ 0) : ∃ (S : C) (_ : Simple S) (g : n ⟶ S ⊙ₗ m), g ≠ 0 := by
  obtain ⟨r, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  by_contra hne
  have hne' : ∀ j, f ≫ (e.hom ≫ b.π j) ⊵ₗ m = 0 := fun j => by
    by_contra hj
    exact hne ⟨S j, hS j, _, hj⟩
  apply hf
  have hid : 𝟙 X = ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) := by
    have h1 : ∑ j, (e.hom ≫ b.π j) ≫ (b.ι j ≫ e.inv) = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
    rw [h1, IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  calc f = f ≫ (𝟙 X) ⊵ₗ m := by rw [id_actionHomLeft, Category.comp_id]
    _ = ∑ j, (f ≫ (e.hom ≫ b.π j) ⊵ₗ m) ≫ (b.ι j ≫ e.inv) ⊵ₗ m := by
        rw [hid, ActionLinear.finset_sum_actionHomLeft k, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [comp_actionHomLeft, Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hne' j, zero_comp]

end Sum

end TensorCat
