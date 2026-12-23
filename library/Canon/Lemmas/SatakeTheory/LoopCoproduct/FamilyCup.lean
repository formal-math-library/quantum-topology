/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Cup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PullbackClass

/-!
# Cup products with families of classes

A class of degree `a` on a closed subset acts on families with a class in every degree. The action
is additive, and inverse images along exact functors, followed by any family of classes, respect it.

## Main definitions

* `SatakeTheory.IsFamilyCup`: a family is the cup product of a class with a family.

## Main results

* `SatakeTheory.IsFamilyCup.eq`, `SatakeTheory.IsFamilyCup.add_class`
* `SatakeTheory.IsFamilyCup.inverseImage`: inverse images of cup products.
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian Finset LanglandsSatake
open scoped DirectSum

namespace SatakeTheory

section Class

variable {D : Type*} [Category* D] [HasShift D ℤ] {O K N : D} {t : O ⟶ K} {a i j : ℤ}
  {y : ShiftedHom O K a} {z : ShiftedHom O N i} {z' : ShiftedHom O N j}

section Functor

variable {E : Type*} [Category* E] [HasShift E ℤ] (F : D ⥤ E) [F.CommShift ℤ] {O' K' M : E}
  {ε : O' ⟶ F.obj O} {t' : O' ⟶ K'} {r : F.obj K ⟶ K'} {y' : ShiftedHom O' K' a}

/-- **Inverse images of cup products.** -/
theorem IsClassCup.map_comp {h : i + a = j} (H : IsClassCup t y z z' h)
    (ht : (ε ≫ F.map t) ≫ r = t') (hy : ε ≫ y.map F ≫ r⟦a⟧' = y') {m l n : ℤ}
    (ψ : ShiftedHom (F.obj N) M m) (hl : m + i = l) (hn : m + j = n)
    (hext : ∀ z : ShiftedHom O' M l, ∃ g : ShiftedHom K' M l, t' ≫ g = z)
    (huniq : Function.Injective fun g : ShiftedHom (F.obj K) M l => (ε ≫ F.map t) ≫ g) :
    IsClassCup t' y' (ε ≫ (z.map F).comp ψ hl) (ε ≫ (z'.map F).comp ψ hn)
      (by rw [← hl, ← hn, ← h, add_assoc]) := by
  obtain ⟨g, rfl, rfl⟩ := H
  obtain ⟨g', hg'⟩ := hext (ε ≫ (ShiftedHom.map (t ≫ g) F).comp ψ hl)
  have hr : r ≫ g' = (g.map F).comp ψ hl := huniq (by
    change (ε ≫ F.map t) ≫ r ≫ g' = (ε ≫ F.map t) ≫ (g.map F).comp ψ hl
    rw [← Category.assoc, ht, hg']
    simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc])
  refine ⟨g', hg', ?_⟩
  rw [ShiftedHom.map_comp, ShiftedHom.comp_assoc _ _ ψ h hl (by omega), ← hr, ← hy]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]

end Functor

variable [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- The cup product with the zero class of a complex. -/
theorem IsClassCup.zero (h : i + a = j) :
    IsClassCup t y (0 : ShiftedHom O N i) (0 : ShiftedHom O N j) h :=
  ⟨0, comp_zero, ShiftedHom.comp_zero _ _ _⟩

/-- Cup products are additive in the class of the complex. -/
theorem IsClassCup.add {h : i + a = j} {z₂ : ShiftedHom O N i} {z₂' : ShiftedHom O N j}
    (H : IsClassCup t y z z' h) (H₂ : IsClassCup t y z₂ z₂' h) :
    IsClassCup t y (z + z₂) (z' + z₂') h := by
  obtain ⟨g, rfl, rfl⟩ := H
  obtain ⟨g₂, rfl, rfl⟩ := H₂
  exact ⟨g + g₂, Preadditive.comp_add _ _ _ _ _ _, ShiftedHom.comp_add _ _ _ _⟩

/-- Cup products are additive in the class of the complex, for sums. -/
theorem IsClassCup.sum {h : i + a = j} {ι : Type*} (s : Finset ι) {f : ι → ShiftedHom O N i}
    {f' : ι → ShiftedHom O N j} (H : ∀ q ∈ s, IsClassCup t y (f q) (f' q) h) :
    IsClassCup t y (∑ q ∈ s, f q) (∑ q ∈ s, f' q) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsClassCup.zero h
  | insert q s hq ih =>
    rw [sum_insert hq, sum_insert hq]
    exact (H q (mem_insert_self _ _)).add (ih fun p hp => H p (mem_insert_of_mem hp))

end Class

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {O M : C} {K : DerivedCategory C}

/-- The family `z'` of classes is the cup product of a class `y` of degree `a` with the family `z`:
in each degree, and it vanishes below the degree `a`. -/
def IsFamilyCup (t : (singleFunctor C 0).obj O ⟶ K) {a : ℕ}
    (y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)) (z z' : ∀ n, Ext.{w} O M n) : Prop :=
  (∀ n : ℕ, IsClassCup t y (z n).hom (z' (n + a)).hom (Nat.cast_add n a).symm) ∧
    ∀ n, n < a → z' n = 0

namespace IsFamilyCup

variable {t : (singleFunctor C 0).obj O ⟶ K} {a : ℕ}
  {y y₂ : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z z' z₂' : ∀ n, Ext.{w} O M n}

/-- Cup products are unique where extensions are. -/
theorem eq (H : IsFamilyCup t y z z') (H₂ : IsFamilyCup t y z z₂')
    (ht : ∀ n : ℕ, Function.Injective
      fun g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ) => t ≫ g) : z' = z₂' := by
  funext n
  by_cases hn : n < a
  · rw [H.2 n hn, H₂.2 n hn]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    exact Ext.ext ((H.1 m).eq (H₂.1 m) (ht m))

/-- Cup products are additive in the class of the closed subset. -/
theorem add_class (H : IsFamilyCup t y z z') (H₂ : IsFamilyCup t y₂ z z₂')
    (ht : ∀ n : ℕ, Function.Injective
      fun g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ) => t ≫ g) :
    IsFamilyCup t (y + y₂) z (z' + z₂') := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := H.1 n
    obtain ⟨g₂, hg₂, hg₂'⟩ := H₂.1 n
    obtain rfl := ht n (hg.trans hg₂.symm)
    refine ⟨g, hg, ?_⟩
    rw [ShiftedHom.add_comp, hg', hg₂', Pi.add_apply, Ext.add_hom]
  · rw [Pi.add_apply, H.2 n hn, H₂.2 n hn, add_zero]

/-- The cup product with the zero family. -/
theorem zero : IsFamilyCup t y (0 : ∀ n, Ext.{w} O M n) 0 :=
  ⟨fun n => by
    rw [Pi.zero_apply, Pi.zero_apply, Ext.zero_hom, Ext.zero_hom]
    exact IsClassCup.zero _, fun _ _ => rfl⟩

/-- Cup products are additive in the family. -/
theorem add {z₂ : ∀ n, Ext.{w} O M n} (H : IsFamilyCup t y z z') (H₂ : IsFamilyCup t y z₂ z₂') :
    IsFamilyCup t y (z + z₂) (z' + z₂') :=
  ⟨fun n => by
    rw [Pi.add_apply, Pi.add_apply, Ext.add_hom, Ext.add_hom]
    exact (H.1 n).add (H₂.1 n), fun n hn => by rw [Pi.add_apply, H.2 n hn, H₂.2 n hn, add_zero]⟩

/-- A linear map that takes cup products on the summands of a direct sum takes them everywhere. -/
theorem of_lof {R : Type*} [CommRing R] [Linear R C] {ι : Type*} [DecidableEq ι] {β : ι → Type*}
    [∀ i, AddCommGroup (β i)] [∀ i, Module R (β i)] (L : (⨁ i, β i) →ₗ[R] ∀ q, Ext.{w} O M q)
    (T : (⨁ i, β i) →ₗ[R] (⨁ i, β i))
    (h : ∀ i b, IsFamilyCup t y (L (DirectSum.lof R ι β i b)) (L (T (DirectSum.lof R ι β i b))))
    (z : ⨁ i, β i) : IsFamilyCup t y (L z) (L (T z)) := by
  induction z using DirectSum.induction_on with
  | zero =>
    simp only [map_zero]
    exact IsFamilyCup.zero
  | of i b => exact h i b
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂

section InverseImage

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C']
  [HasDerivedCategory.{t'} C'] (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {O' N : C'} {K' : DerivedCategory C'} {ε : O' ⟶ F.obj O}

/-- **Inverse images of cup products**, followed by a family of classes. -/
theorem inverseImage {t' : (singleFunctor C' 0).obj O' ⟶ K'}
    {y' : ShiftedHom ((singleFunctor C' 0).obj O') K' (a : ℤ)} (H : IsFamilyCup t y z z')
    (hy : IsPullbackClass F ε t y t' y')
    (ψ : ∀ n, Ext.{w'} (F.obj M) N n)
    (hext : ∀ (n : ℤ) (z : ShiftedHom ((singleFunctor C' 0).obj O') ((singleFunctor C' 0).obj N) n),
      ∃ g : ShiftedHom K' ((singleFunctor C' 0).obj N) n, t' ≫ g = z)
    (huniq : ∀ n : ℤ, Function.Injective
      fun g : ShiftedHom (F.mapDerivedCategory.obj K) ((singleFunctor C' 0).obj N) n =>
        pullbackClass F ε t ≫ g) :
    IsFamilyCup t' y' (gradedPre ε (gradedComp (gradedMap F z) ψ))
      (gradedPre ε (gradedComp (gradedMap F z') ψ)) := by
  obtain ⟨r, ht, hy⟩ := hy
  let G := F.mapDerivedCategory
  let ι := F.mapDerivedCategorySingleFunctor 0
  let ε' : (singleFunctor C' 0).obj O' ⟶ G.obj ((singleFunctor C 0).obj O) :=
    (singleFunctor C' 0).map ε ≫ ι.inv.app O
  let ψ' : ∀ q : ℕ, ShiftedHom (G.obj ((singleFunctor C 0).obj M))
    ((singleFunctor C' 0).obj N) (q : ℤ) := fun q => ι.hom.app M ≫ (ψ q).hom
  have hε : pullbackClass F ε t = ε' ≫ G.map t := (Category.assoc _ _ _).symm
  rw [hε] at ht huniq
  have hy' : ε' ≫ y.map G ≫ r⟦(a : ℤ)⟧' = y' := by
    rw [← hy]
    simp only [pullbackClass, ShiftedHom.map, Category.assoc, ε', ι, G]
  have hU : ∀ (x : ∀ n, Ext.{w} O M n) (m : ℕ),
      (gradedPre ε (gradedComp (gradedMap F x) ψ) m).hom =
        ∑ q ∈ (antidiagonal m).attach, ε' ≫ ((x q.1.1).hom.map G).comp (ψ' q.1.2)
          (show (q.1.2 : ℤ) + q.1.1 = m by have := mem_antidiagonal.1 q.2; omega) := by
    intro x m
    rw [gradedPre, gradedComp, comp_finset_sum, ← Ext.homAddEquiv_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Ext.homAddEquiv_apply, Ext.comp_hom, Ext.comp_hom, gradedMap, Ext.mapExactFunctor_hom,
      Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    simp [ShiftedHom.comp, ι, G, ε', ψ']
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · have hsum : (gradedPre ε (gradedComp (gradedMap F z') ψ) (m + a)).hom =
        ∑ q ∈ (antidiagonal m).attach, ε' ≫ ((z' (q.1.1 + a)).hom.map G).comp (ψ' q.1.2)
          (show (q.1.2 : ℤ) + (q.1.1 + a : ℕ) = (m + a : ℕ) by
            have := mem_antidiagonal.1 q.2; omega) := by
      rw [hU]
      refine (Finset.sum_of_injOn (fun q => ⟨(q.1.1 + a, q.1.2), by
        have := mem_antidiagonal.1 q.2; rw [mem_antidiagonal]; omega⟩) ?_ ?_ ?_ ?_).symm
      · rintro ⟨⟨i, j⟩, hi⟩ _ ⟨⟨i', j'⟩, hi'⟩ _ h
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at h ⊢
        omega
      · exact fun q _ => mem_attach _ _
      · rintro ⟨⟨i, j⟩, hi⟩ _ h
        have hia : i < a := by
          by_contra hia
          refine h ⟨⟨(i - a, j), ?_⟩, mem_attach _ _, ?_⟩
          · rw [mem_antidiagonal] at hi ⊢; omega
          · exact Subtype.ext (Prod.ext (by change i - a + a = i; omega) rfl)
        rw [H.2 i hia, Ext.zero_hom, ShiftedHom.map_zero, ShiftedHom.zero_comp, comp_zero]
      · exact fun q _ => rfl
    rw [hU, hsum]
    exact IsClassCup.sum _ fun q _ =>
      (H.1 q.1.1).map_comp G ht hy' (ψ' q.1.2) _ _ (hext _) (huniq _)
  · rw [gradedPre, gradedComp, comp_finset_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [gradedMap, H.2 _ (by have := mem_antidiagonal.1 q.2; omega), Ext.mapExactFunctor_zero,
      Ext.zero_comp, Ext.comp_zero]

end InverseImage

end IsFamilyCup

end SatakeTheory

end
