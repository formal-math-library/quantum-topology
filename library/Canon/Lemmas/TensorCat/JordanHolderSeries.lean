/-
Lemmas on Jordan–Hölder series given as chains of subobjects.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.JordanHolder
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.TensorCat.JordanHolderSeries
import Mathlib.Order.OrderIsoNat

/-!
# Jordan–Hölder series as chains of subobjects

`TensorCat.JordanHolderSeries X` is a chain `0 = X₀ ≤ X₁ ≤ ⋯ ≤ Xₙ = X` of subobjects with simple
quotients. This file compares it with the inductive form of a series used by
`TensorCat.HasFiniteLength` and `TensorCat.CompositionValue`.

## Main results

* `TensorCat.JordanHolderSeries.compositionValue`: a chain gives a series in inductive form whose
  weight, for a function `φ` on objects, is the sum of the values of `φ` on the quotients of the
  chain.
* `TensorCat.nonempty_jordanHolderSeries_iff_hasFiniteLength`: an object has a chain exactly when
  it has finite length.
* `TensorCat.JordanHolderSeries.length_eq`, `TensorCat.JordanHolderSeries.sum_eq`: the
  Jordan–Hölder theorem for chains.
* `TensorCat.simple_cokernel_ofLE_of_covBy`: the quotient of a subobject by a subobject that it
  covers is simple.
* `TensorCat.JordanHolderSeries.ofSimple`, `TensorCat.JordanHolderSeries.ofExtension`: the chains
  `0 ⊂ X` of a simple object and `0 ⊂ S ⊂ X` of an extension of a simple object by a simple
  object.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- The underlying object of the zero subobject is a zero object. -/
theorem isZero_underlying_bot (X : C) : IsZero ((⊥ : Subobject X) : C) :=
  IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero

/-- The underlying object of the subobject `X` of `X` is `X`. -/
noncomputable def underlyingTopIso (X : C) : ((⊤ : Subobject X) : C) ≅ X :=
  haveI : IsIso (⊤ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 rfl
  asIso (⊤ : Subobject X).arrow

omit [Abelian C] in
/-- The isomorphism from the underlying object of the top subobject of `X` to `X` is the arrow of
that subobject. -/
@[simp]
theorem underlyingTopIso_hom (X : C) : (underlyingTopIso X).hom = (⊤ : Subobject X).arrow :=
  rfl

/-- The quotient `B / A` of two subobjects can be computed from any monomorphism that
represents the inclusion of `A` in `B`. -/
theorem simple_cokernel_ofLE_of_iso {A B : Subobject X} (h : A ≤ B) {A' B' : C}
    (e₁ : (A : C) ≅ A') (e₂ : (B : C) ≅ B') (g : A' ⟶ B')
    (w : Subobject.ofLE A B h ≫ e₂.hom = e₁.hom ≫ g) [Simple (cokernel g)] :
    Simple (cokernel (Subobject.ofLE A B h)) :=
  Simple.of_iso (cokernel.mapIso _ g e₁ e₂ w)

/-- If the subobject `B` covers the subobject `A`, the quotient `B / A` is simple. -/
theorem simple_cokernel_ofLE_of_covBy {A B : Subobject X} (h : A ⋖ B) :
    Simple (cokernel (Subobject.ofLE A B h.le)) := by
  have hmapf : (Subobject.map B.arrow).obj (Subobject.mk (Subobject.ofLE A B h.le)) = A := by
    rw [Subobject.map_mk]
    exact (Subobject.eq_mk_of_comm _ (Iso.refl _) (by simp)).symm
  have hmaptop : (Subobject.map B.arrow).obj ⊤ = B := by
    rw [Subobject.map_top, Subobject.mk_arrow]
  have hco : IsCoatom (Subobject.mk (Subobject.ofLE A B h.le)) := by
    refine ⟨fun htop => ?_, fun N hN => ?_⟩
    · have : IsIso (Subobject.ofLE A B h.le) := (Subobject.isIso_iff_mk_eq_top _).2 htop
      exact h.lt.not_ge (Subobject.le_of_comm (inv (Subobject.ofLE A B h.le))
        (by rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow]))
    · have h1 : A < (Subobject.map B.arrow).obj N :=
        lt_of_le_of_ne (hmapf ▸ (Subobject.map B.arrow).monotone hN.le)
          (fun e => hN.ne (Subobject.map_obj_injective B.arrow (hmapf.trans e)))
      have h2 : (Subobject.map B.arrow).obj N ≤ B := by
        have := (Subobject.map B.arrow).monotone (le_top : N ≤ ⊤)
        rwa [hmaptop] at this
      have h3 : (Subobject.map B.arrow).obj N = B := by
        by_contra hne
        exact h.2 h1 (lt_of_le_of_ne h2 hne)
      exact Subobject.map_obj_injective B.arrow (h3.trans hmaptop.symm)
  have := simple_cokernel_of_isCoatom _ hco
  exact Simple.of_iso (cokernel.mapIso (Subobject.ofLE A B h.le)
    (Subobject.mk (Subobject.ofLE A B h.le)).arrow (Subobject.underlyingIso _).symm (Iso.refl _)
    (by simp [Subobject.underlyingIso_arrow]))

/-- If the quotient `B / A` of two subobjects is simple, then `A` is strictly contained in
`B`. -/
theorem lt_of_simple_cokernel_ofLE {A B : Subobject X} (h : A ≤ B)
    (hs : Simple (cokernel (Subobject.ofLE A B h))) : A < B := by
  refine lt_of_le_not_ge h fun h' => ?_
  have h1 : Subobject.ofLE B A h' ≫ Subobject.ofLE A B h = 𝟙 _ := by
    rw [← cancel_mono B.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.ofLE_arrow,
      Category.id_comp]
  have : Epi (Subobject.ofLE A B h) := epi_of_epi_fac h1
  exact id_nonzero (cokernel (Subobject.ofLE A B h))
    ((cancel_epi (cokernel.π (Subobject.ofLE A B h))).1
      (by rw [cokernel.π_of_epi, zero_comp, zero_comp]))

namespace JordanHolderSeries

/-- The subobjects of a Jordan–Hölder series increase strictly. -/
theorem sub_lt_succ (s : JordanHolderSeries X) (i : Fin s.length) :
    s.sub i.castSucc < s.sub i.succ :=
  lt_of_simple_cokernel_ofLE (s.le_succ i) (s.simple_cokernel i)

/-- A chain of subobjects with simple quotients is a Jordan–Hölder series in inductive form.
Its weight, for a function `φ` on objects with values in a commutative monoid, is the sum of the
values of `φ` on the quotients of the chain. -/
theorem compositionValue {A : Type w} [AddCommMonoid A] (φ : C → A) (s : JordanHolderSeries X) :
    CompositionValue φ X
      (∑ i : Fin s.length, φ (cokernel (Subobject.ofLE _ _ (s.le_succ i)))) := by
  have key : ∀ i : Fin (s.length + 1), CompositionValue φ ((s.sub i : Subobject X) : C)
      (∑ j ∈ Finset.univ.filter (fun j : Fin s.length => j.castSucc < i),
        φ (cokernel (Subobject.ofLE _ _ (s.le_succ j)))) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      have h0 : Finset.univ.filter (fun j : Fin s.length => j.castSucc < 0) = ∅ :=
        Finset.filter_false_of_mem fun j _ => Fin.not_lt_zero _
      rw [h0, Finset.sum_empty, s.sub_zero]
      exact .zero _ (isZero_underlying_bot X)
    | succ i ih =>
      have h1 : Finset.univ.filter (fun j : Fin s.length => j.castSucc < i.succ) =
          insert i (Finset.univ.filter (fun j : Fin s.length => j.castSucc < i.castSucc)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
        exact le_iff_eq_or_lt
      rw [h1, Finset.sum_insert (by simp), add_comm]
      exact .step (Subobject.ofLE _ _ (s.le_succ i)) (cokernel.π _) (cokernel.condition _)
        inferInstance ⟨cokernelIsCokernel _⟩ ih (s.simple_cokernel i)
  have hlast := key (Fin.last s.length)
  have h2 : Finset.univ.filter (fun j : Fin s.length => j.castSucc < Fin.last s.length) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => Fin.castSucc_lt_last j
  rw [h2, s.sub_last] at hlast
  exact hlast.of_iso (underlyingTopIso X)

/-- An object with a Jordan–Hölder series has finite length. -/
theorem hasFiniteLength (s : JordanHolderSeries X) : HasFiniteLength X :=
  (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).2
    ⟨_, s.compositionValue _⟩

/-- **The Jordan–Hölder theorem** for chains of subobjects: if `φ` takes the same value on
isomorphic simple objects, the sum of the values of `φ` on the quotients is the same for any two
Jordan–Hölder series of an object. -/
theorem sum_eq {A : Type w} [AddCommMonoid A] (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T)
    (s t : JordanHolderSeries X) :
    ∑ i : Fin s.length, φ (cokernel (Subobject.ofLE _ _ (s.le_succ i))) =
      ∑ i : Fin t.length, φ (cokernel (Subobject.ofLE _ _ (t.le_succ i))) :=
  CompositionValue.unique (fun hS hT e => hφ _ _ hS hT ⟨e⟩) (s.compositionValue φ)
    (t.compositionValue φ)

/-- Any two Jordan–Hölder series of an object have the same length. -/
theorem length_eq (s t : JordanHolderSeries X) : s.length = t.length := by
  simpa using sum_eq (fun _ : C => (1 : ℕ)) (fun _ _ _ _ _ => rfl) s t

/-- The series of a zero object, of length zero. -/
noncomputable def ofIsZero (h : IsZero X) : JordanHolderSeries X where
  length := 0
  sub _ := ⊥
  sub_zero := rfl
  sub_last :=
    haveI : IsIso (⊥ : Subobject X).arrow :=
      ⟨⟨0, (isZero_underlying_bot X).eq_of_src _ _, h.eq_of_src _ _⟩⟩
    Subobject.eq_top_of_isIso_arrow _
  le_succ i := i.elim0
  simple_cokernel i := i.elim0

open ZeroObject in
/-- The series `0 ⊂ X` of a simple object, of length one. -/
noncomputable def ofSimple (X : C) [Simple X] : JordanHolderSeries X where
  length := 1
  sub := ![⊥, ⊤]
  sub_zero := rfl
  sub_last := rfl
  le_succ i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact bot_le
  simple_cokernel i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have : Simple (cokernel (0 : (0 : C) ⟶ X)) := Simple.of_iso cokernelZeroIsoTarget
    exact simple_cokernel_ofLE_of_iso (A := ⊥) (B := ⊤) bot_le
      (isZero_underlying_bot X).isoZero (underlyingTopIso X) 0
      ((isZero_underlying_bot X).eq_of_src _ _)

open ZeroObject in
/-- The series `0 ⊂ S ⊂ X` of an object `X` with a simple subobject `S` whose quotient `X / S`
is simple; `S` is given by a monomorphism `i : S ⟶ X`. It has length two. -/
noncomputable def ofExtension {S : C} (i : S ⟶ X) [Mono i] [Simple S] [Simple (cokernel i)] :
    JordanHolderSeries X where
  length := 2
  sub := ![⊥, Subobject.mk i, ⊤]
  sub_zero := rfl
  sub_last := rfl
  le_succ j :=
    match j with
    | ⟨0, _⟩ => bot_le (a := Subobject.mk i)
    | ⟨1, _⟩ => le_top (a := Subobject.mk i)
  simple_cokernel j :=
    match j with
    | ⟨0, _⟩ => by
      have : Simple (cokernel (0 : (0 : C) ⟶ S)) := Simple.of_iso cokernelZeroIsoTarget
      exact simple_cokernel_ofLE_of_iso (A := ⊥) (B := Subobject.mk i) bot_le
        (isZero_underlying_bot X).isoZero (Subobject.underlyingIso i) 0
        ((isZero_underlying_bot X).eq_of_src _ _)
    | ⟨1, _⟩ =>
      simple_cokernel_ofLE_of_iso (A := Subobject.mk i) (B := ⊤) le_top
        (Subobject.underlyingIso i) (underlyingTopIso X) i (by simp)

open ZeroObject in
/-- The two quotients of the series `0 ⊂ S ⊂ X` are `S` and `X / S`. -/
theorem ofExtension_factor {S : C} (i : S ⟶ X) [Mono i] [Simple S] [Simple (cokernel i)]
    (j : Fin (ofExtension i).length) :
    Nonempty (cokernel (Subobject.ofLE _ _ ((ofExtension i).le_succ j)) ≅ S) ∨
      Nonempty (cokernel (Subobject.ofLE _ _ ((ofExtension i).le_succ j)) ≅ cokernel i) :=
  match j with
  | ⟨0, _⟩ => .inl ⟨cokernel.mapIso
      (Subobject.ofLE (⊥ : Subobject X) (Subobject.mk i) bot_le) (0 : (0 : C) ⟶ S)
      (isZero_underlying_bot X).isoZero (Subobject.underlyingIso i)
      ((isZero_underlying_bot X).eq_of_src _ _) ≪≫ cokernelZeroIsoTarget⟩
  | ⟨1, _⟩ => .inr ⟨cokernel.mapIso
      (Subobject.ofLE (Subobject.mk i) (⊤ : Subobject X) le_top) i
      (Subobject.underlyingIso i) (underlyingTopIso X) (by simp)⟩

/-- The length of a Jordan–Hölder series is the length of a series in inductive form. -/
theorem compositionValue_length (s : JordanHolderSeries X) :
    CompositionValue (fun _ : C => (1 : ℕ)) X s.length := by
  simpa using s.compositionValue (fun _ : C => (1 : ℕ))

end JordanHolderSeries

/-- An object has a Jordan–Hölder series, as a chain of subobjects, exactly when it has finite
length. -/
theorem nonempty_jordanHolderSeries_iff_hasFiniteLength (X : C) :
    Nonempty (JordanHolderSeries X) ↔ HasFiniteLength X := by
  refine ⟨fun ⟨s⟩ => s.hasFiniteLength, fun h => ?_⟩
  obtain ⟨_, _⟩ := (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 h
  obtain ⟨a, ha0, n, han, hcov⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject X)
  exact ⟨{
    length := n
    sub := fun i => a i
    sub_zero := ha0.eq_bot
    sub_last := han.eq_top
    le_succ := fun i => (hcov i i.2).le
    simple_cokernel := fun i => simple_cokernel_ofLE_of_covBy (hcov i i.2) }⟩

/-- An object has a Jordan–Hölder series of length zero exactly when it is a zero object. -/
theorem exists_jordanHolderSeries_length_eq_zero_iff (X : C) :
    (∃ s : JordanHolderSeries X, s.length = 0) ↔ IsZero X := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ⟨JordanHolderSeries.ofIsZero h, rfl⟩⟩
  have := s.compositionValue_length
  rw [hs] at this
  exact CompositionValue.length_zero_iff.1 this

/-- An object has a Jordan–Hölder series of length one exactly when it is simple. -/
theorem exists_jordanHolderSeries_length_eq_one_iff (X : C) :
    (∃ s : JordanHolderSeries X, s.length = 1) ↔ Simple X := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun h => ⟨@JordanHolderSeries.ofSimple _ _ _ X h, rfl⟩⟩
  have := s.compositionValue_length
  rw [hs] at this
  exact CompositionValue.length_one_iff.1 this

/-- In the category of modules over a ring, an object with a Jordan–Hölder series in inductive
form of length `m` is a module of length `m`. -/
theorem moduleCat_length_eq_of_compositionValue {R : Type u} [Ring R] {N : ModuleCat.{v} R}
    {m : ℕ} (h : CompositionValue (fun _ : ModuleCat.{v} R => (1 : ℕ)) N m) :
    Module.length R N = m := by
  induction h with
  | zero X hX =>
    have := ModuleCat.subsingleton_of_isZero hX
    simp [Module.length_eq_zero]
  | step i p w hi hp _ hZ ih =>
    rw [moduleCat_length_of_simple_cokernel i p w hi hp hZ, ih]
    simp

/-- The length of a Jordan–Hölder series of a module is the length of the module. -/
theorem JordanHolderSeries.moduleCat_length {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (s : JordanHolderSeries M) : Module.length R M = s.length :=
  moduleCat_length_eq_of_compositionValue s.compositionValue_length

end TensorCat
