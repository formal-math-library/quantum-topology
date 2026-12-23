import Canon.Lemmas.InfinityCat.Operators.InertFactorisation
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Tensor products of arrows of a class

An arrow of tuples in a symmetric monoidal category, given by its operators, has a component at each
position and an arrow of products.  If one component belongs to a class and the others to a class by
which its arrows may be multiplied, then the arrow of products belongs to the first class.

## Main results

* `SatakeTheory.property_of_productArrow`: all components in one class.
* `SatakeTheory.property_of_productArrow_of_ne`: one component in another class.
-/

universe v w u

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators

namespace SatakeTheory

/-- The selection of one more point. -/
theorem selectSet_insert {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    selectSet (m := FinPtd.of.{w} n) (insert i S) = union (FinPtd.rho n i) (selectSet S) :=
  funext fun k => by
    change (if k ∈ insert i S then some (0 : Fin 1) else none) = Option.or
      (if k = i then some (0 : Fin 1) else none) (if k ∈ S then some (0 : Fin 1) else none)
    grind

/-- The selection of a point outside a set is disjoint from the selection of the set. -/
theorem disjoint_rho_selectSet {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    InfinityCat.Operators.Disjoint (FinPtd.rho.{w} n i) (selectSet S) := fun k => by
  change (if k = i then some (0 : Fin 1) else none) = none ∨
    (if k ∈ S then some (0 : Fin 1) else none) = none
  grind

/-- The selection of all points. -/
theorem selectSet_univ {n : ℕ} : selectSet (m := FinPtd.of.{w} n) Finset.univ = FinPtd.fold n :=
  funext fun k => if_pos (Finset.mem_univ k)

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P) {n : ℕ}
  {a a' : E} (ha : P.obj a = FinPtd.of n) (ha' : P.obj a' = FinPtd.of n) {ξ : a ⟶ a'}
  {x x' : Fin n → Colours hP} {π : ∀ i, a ⟶ (x i).1} {π' : ∀ i, a' ⟶ (x' i).1}
  (hπ : ∀ i, IsUniversalArrow P (π i)) (hπ' : ∀ i, IsUniversalArrow P (π' i))
  (hs : ∀ i, selection (π i) = eqToHom ha ≫ FinPtd.rho.{w} n i)
  (hs' : ∀ i, selection (π' i) = eqToHom ha' ≫ FinPtd.rho.{w} n i)
  {g : ∀ i, x i ⟶ x' i} (hg : ∀ i, ξ ≫ π' i = π i ≫ (g i).1)
  {𝒢 : MorphismProperty (Colours hP)} (h₁ : 𝒢 (𝟙 (𝟙_ _)))
  (h₂ : ∀ {x x' y y' : Colours hP} (u : x ⟶ x') (v : y ⟶ y'), 𝒢 u → 𝒢 v → 𝒢 (u ⊗ₘ v))

include hπ hπ' hs hs' hg in
/-- The product of one more arrow with an arrow of products. -/
theorem combine_productArrow {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) {T T' : Colours hP}
    {f : a ⟶ T.1} {f' : a' ⟶ T'.1} {γ : T ⟶ T'} (hf : IsUniversalArrow P f)
    (hf' : IsUniversalArrow P f') (hsf : selection f = eqToHom ha ≫ selectSet S)
    (hsf' : selection f' = eqToHom ha' ≫ selectSet S) (hγ : ξ ≫ f' = f ≫ γ.1) :
    ∃ (q : a ⟶ (x i ⊗ T).1) (q' : a' ⟶ (x' i ⊗ T').1), IsUniversalArrow P q ∧
      IsUniversalArrow P q' ∧ selection q = eqToHom ha ≫ selectSet (insert i S) ∧
        selection q' = eqToHom ha' ≫ selectSet (insert i S) ∧ ξ ≫ q' = q ≫ (g i ⊗ₘ γ).1 := by
  have H : InfinityCat.Operators.Disjoint (selection (π i)) (selection f) := by
    rw [hs, hsf]
    exact (disjoint_rho_selectSet hi).comp _
  have H' : InfinityCat.Operators.Disjoint (selection (π' i)) (selection f') := by
    rw [hs', hsf']
    exact (disjoint_rho_selectSet hi).comp _
  refine ⟨combine hP (π i) f H, combine hP (π' i) f' H', isUniversalArrow_combine hP H (hπ i) hf,
    isUniversalArrow_combine hP H' (hπ' i) hf', ?_, ?_, ?_⟩
  · rw [selectSet_insert, comp_union, ← hs, ← hsf]
    exact selection_combine hP _ _ H
  · rw [selectSet_insert, comp_union, ← hs', ← hsf']
    exact selection_combine hP _ _ H'
  · exact (comp_combine hP ξ _ _ H').trans ((combine_congr hP (hg i) hγ _).trans
      (combine_tensorMap hP _ _ H _ _).symm)

include hπ hπ' hs hs' hg h₁ h₂ in
/-- **Arrows of tensor products**: an arrow of tuples whose components belong to a class closed
under tensor products gives such an arrow of their products. -/
theorem exists_productArrow (S : Finset (Fin n)) (hS : ∀ i ∈ S, 𝒢 (g i)) :
    ∃ (T T' : Colours hP) (f : a ⟶ T.1) (f' : a' ⟶ T'.1) (γ : T ⟶ T'), IsUniversalArrow P f ∧
      IsUniversalArrow P f' ∧ selection f = eqToHom ha ≫ selectSet S ∧
        selection f' = eqToHom ha' ≫ selectSet S ∧ ξ ≫ f' = f ≫ γ.1 ∧ 𝒢 γ := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨unitColour hP, unitColour hP, unitOp hP a, unitOp hP a', 𝟙 (𝟙_ (Colours hP)),
      isUniversalArrow_unitOp hP a, isUniversalArrow_unitOp hP a', ?_, ?_, ?_, h₁⟩
    · rw [selection_unitOp]
      funext k
      change (none : Option (Fin 1)) = (eqToHom ha k).bind fun j =>
        if j ∈ (∅ : Finset (Fin n)) then some 0 else none
      simp
    · rw [selection_unitOp]
      funext k
      change (none : Option (Fin 1)) = (eqToHom ha' k).bind fun j =>
        if j ∈ (∅ : Finset (Fin n)) then some 0 else none
      simp
    · exact (comp_unitOp hP ξ).trans (Category.comp_id _).symm
  | @insert i S hi ih =>
    obtain ⟨T, T', f, f', γ, hf, hf', hsf, hsf', hγ, h⟩ := ih fun j hj =>
      hS j (Finset.mem_insert_of_mem hj)
    obtain ⟨q, q', hq⟩ := combine_productArrow hP ha ha' hπ hπ' hs hs' hg hi hf hf' hsf hsf' hγ
    exact ⟨_, _, q, q', _, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2,
      h₂ _ _ (hS i (Finset.mem_insert_self i S)) h⟩

variable {b b' : Colours hP} {t : a ⟶ b.1} {t' : a' ⟶ b'.1} (ht : IsUniversalArrow P t)
  (ht' : IsUniversalArrow P t') (hst : selection t = eqToHom ha ≫ FinPtd.fold.{w} n)
  (hst' : selection t' = eqToHom ha' ≫ FinPtd.fold.{w} n) {β : b ⟶ b'} (hβ : ξ ≫ t' = t ≫ β.1)

include ht ht' hst hst' hβ in
/-- Two arrows of products of the same arrow of tuples are isomorphic. -/
theorem nonempty_arrow_iso {T T' : Colours hP} {f : a ⟶ T.1} {f' : a' ⟶ T'.1} {γ : T ⟶ T'}
    (hf : IsUniversalArrow P f) (hf' : IsUniversalArrow P f')
    (hsf : selection f = eqToHom ha ≫ selectSet Finset.univ)
    (hsf' : selection f' = eqToHom ha' ≫ selectSet Finset.univ) (hγ : ξ ≫ f' = f ≫ γ.1) :
    Nonempty (Arrow.mk γ ≅ Arrow.mk β) := by
  rw [selectSet_univ] at hsf hsf'
  let i : T ≅ b := descIso hf ht (hsf.trans hst.symm)
  let i' : T' ≅ b' := descIso hf' ht' (hsf'.trans hst'.symm)
  refine ⟨Arrow.isoMk i i' ?_⟩
  refine colourHom_ext hf (x := T) (y := b') (u := i.hom ≫ β) (v := γ ≫ i'.hom) ?_
  have e₁ : f ≫ i.hom.1 = t := fac_descIso
  have e₂ : f' ≫ i'.hom.1 = t' := fac_descIso
  change f ≫ i.hom.1 ≫ β.1 = f ≫ γ.1 ≫ i'.hom.1
  rw [← Category.assoc, e₁, ← hβ, ← Category.assoc, ← hγ, Category.assoc, e₂]

include hπ hπ' hs hs' hg h₁ h₂ ht ht' hst hst' hβ in
/-- **The tensor product of arrows of a class** that is closed under tensor products. -/
theorem property_of_productArrow [𝒢.RespectsIso] (hG : ∀ i, 𝒢 (g i)) : 𝒢 β := by
  obtain ⟨T, T', f, f', γ, hf, hf', hsf, hsf', hγ, h⟩ :=
    exists_productArrow hP ha ha' hπ hπ' hs hs' hg h₁ h₂ Finset.univ fun i _ => hG i
  obtain ⟨e⟩ := nonempty_arrow_iso hP ha ha' ht ht' hst hst' hβ hf hf' hsf hsf' hγ
  exact (𝒢.arrow_mk_iso_iff e).1 h

include hπ hπ' hs hs' hg h₁ h₂ ht ht' hst hst' hβ in
/-- **The tensor product of one arrow of a class** with arrows of a class by which it may be
multiplied. -/
theorem property_of_productArrow_of_ne {𝒞 : MorphismProperty (Colours hP)} [𝒞.RespectsIso]
    (h₃ : ∀ {x x' y y' : Colours hP} (u : x ⟶ x') (v : y ⟶ y'), 𝒞 u → 𝒢 v → 𝒞 (u ⊗ₘ v))
    {i : Fin n} (hi : 𝒞 (g i)) (hG : ∀ j, j ≠ i → 𝒢 (g j)) : 𝒞 β := by
  obtain ⟨T, T', f, f', γ, hf, hf', hsf, hsf', hγ, h⟩ :=
    exists_productArrow hP ha ha' hπ hπ' hs hs' hg h₁ h₂ (Finset.univ.erase i) fun j hj =>
      hG j (Finset.ne_of_mem_erase hj)
  obtain ⟨q, q', hq, hq', hsq, hsq', hqγ⟩ := combine_productArrow hP ha ha' hπ hπ' hs hs' hg
    (Finset.notMem_erase i _) hf hf' hsf hsf' hγ
  rw [Finset.insert_erase (Finset.mem_univ i)] at hsq hsq'
  obtain ⟨e⟩ := nonempty_arrow_iso hP ha ha' ht ht' hst hst' hβ hq hq' hsq hsq' hqγ
  exact (𝒞.arrow_mk_iso_iff e).1 (h₃ _ _ hi h)

end SatakeTheory
