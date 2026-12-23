/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyCup

/-!
# Products of classes acting on families

The cup product of two classes on a closed subset acts on families of classes as the second class,
followed by the first. A sum of classes of different degrees acts, in each degree, as the sum of the
classes of that degree.

## Main results

* `SatakeTheory.IsClassCup.map_class`, `SatakeTheory.IsClassCup.restrict`: inverse images of cup
  products of classes on closed subsets.
* `SatakeTheory.IsFamilyCup.comp_class`, `SatakeTheory.IsFamilyCup.sum_single`
-/

noncomputable section

universe w t v u

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian

namespace SatakeTheory

section Map

variable {D : Type*} [Category* D] [HasShift D ℤ] {O K : D} {t : O ⟶ K} {p q n : ℤ}
  {y : ShiftedHom O K p} {y' : ShiftedHom O K q} {z : ShiftedHom O K n} {h : q + p = n}

/-- Cup products of classes along a functor. -/
theorem IsClassCup.map_class {E : Type*} [Category* E] [HasShift E ℤ] (F : D ⥤ E) [F.CommShift ℤ]
    {O' : E} (ε : O' ⟶ F.obj O) (H : IsClassCup t y y' z h) :
    IsClassCup (ε ≫ F.map t) (ε ≫ y.map F) (ε ≫ y'.map F) (ε ≫ z.map F) h := by
  obtain ⟨g, rfl, rfl⟩ := H
  refine ⟨g.map F, ?_, ?_⟩
  · simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  · rw [ShiftedHom.map_comp]
    simp only [ShiftedHom.comp, Category.assoc]

/-- **Cup products restrict** from a closed subset to a smaller one. -/
theorem IsClassCup.restrict {K' : D} (H : IsClassCup t y y' z h) (r : K ⟶ K')
    (hext : ∀ z : ShiftedHom O K' q, ∃ g : ShiftedHom K' K' q, (t ≫ r) ≫ g = z)
    (huniq : Function.Injective fun g : ShiftedHom K K' q => t ≫ g) :
    IsClassCup (t ≫ r) (y ≫ r⟦p⟧' ) (y' ≫ r⟦q⟧' ) (z ≫ r⟦n⟧' ) h := by
  obtain ⟨g, rfl, rfl⟩ := H
  obtain ⟨g', hg'⟩ := hext (t ≫ g ≫ r⟦q⟧' )
  have hr : r ≫ g' = g ≫ r⟦q⟧' := huniq ((Category.assoc _ _ _).symm.trans hg')
  refine ⟨g', hg'.trans (Category.assoc _ _ _).symm, ?_⟩
  have hs := (shiftFunctorAdd' D q p n h).inv.naturality r
  have hp := congrArg (shiftFunctor D p).map hr
  rw [Functor.map_comp, Functor.map_comp] at hp
  simp only [ShiftedHom.comp, Category.assoc, ← hs, Functor.comp_map, reassoc_of% hp]

end Map

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {O M : C} {K : DerivedCategory C} {t : (singleFunctor C 0).obj O ⟶ K}

namespace IsFamilyCup

variable {w w' w'' : ∀ n, Ext.{w} O M n} {p q a : ℕ}

/-- **The cup product of two classes acts as the second, followed by the first.** -/
theorem comp_class {y : ShiftedHom ((singleFunctor C 0).obj O) K (p : ℤ)}
    {y' : ShiftedHom ((singleFunctor C 0).obj O) K (q : ℤ)}
    {z : ShiftedHom ((singleFunctor C 0).obj O) K ((p + q : ℕ) : ℤ)}
    {h : (q : ℤ) + p = ((p + q : ℕ) : ℤ)} (hz : IsClassCup t y y' z h)
    (H' : IsFamilyCup t y' w w') (H : IsFamilyCup t y w' w'')
    (ht : ∀ n : ℕ, Function.Injective
      fun g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ) => t ≫ g) :
    IsFamilyCup t z w w'' := by
  have key : ∀ n m (hm : n + q + p = m), IsClassCup t z (w n).hom (w'' m).hom
      (by rw [← hm]; push_cast; ring) := by
    rintro n _ rfl
    obtain ⟨g, rfl, rfl⟩ := hz
    obtain ⟨g₁, h₁, h₁'⟩ := H'.1 n
    obtain ⟨g₂, h₂, h₂'⟩ := H.1 (n + q)
    have hg : g₂ = g.comp g₁ (Nat.cast_add n q).symm := ht _ (by
      change t ≫ g₂ = t ≫ g.comp g₁ _
      rw [h₂, ← h₁']
      simp only [ShiftedHom.comp, Category.assoc])
    refine ⟨g₁, h₁, ?_⟩
    rw [← h₂', hg]
    exact ShiftedHom.comp_assoc y g g₁ h _ (by push_cast; ring)
  refine ⟨fun n => key n _ (by ring), fun n hn => ?_⟩
  by_cases hp : n < p
  · exact H.2 n hp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hp)
    have h₁ := H.1 m
    rw [H'.2 m (by omega), Ext.zero_hom] at h₁
    exact Ext.ext (by rw [h₁.eq (IsClassCup.zero _) (ht m), Ext.zero_hom])

/-- When two classes act alike, their difference acts as zero. -/
theorem sub_class {y y' : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)}
    (H : IsFamilyCup t y w w') (H' : IsFamilyCup t y' w w')
    (ht : ∀ n : ℕ, Function.Injective
      fun g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ) => t ≫ g) :
    IsFamilyCup t (y - y') w 0 := by
  refine ⟨fun n => ?_, fun _ _ => rfl⟩
  obtain ⟨g, hg, h₁⟩ := H.1 n
  obtain ⟨g', hg', h₂⟩ := H'.1 n
  obtain rfl := ht n (hg.trans hg'.symm)
  refine ⟨g, hg, ?_⟩
  rw [sub_eq_add_neg, ShiftedHom.add_comp, ShiftedHom.neg_comp, h₁, h₂, add_neg_cancel,
    Pi.zero_apply, Ext.zero_hom]

/-- The class zero acts as zero. -/
theorem zero_class (hw : ∀ n : ℕ, ∃ g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ),
      t ≫ g = (w n).hom) :
    IsFamilyCup t (0 : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)) w 0 := by
  refine ⟨fun n => ?_, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ := hw n
  refine ⟨g, hg, ?_⟩
  rw [ShiftedHom.zero_comp, Pi.zero_apply, Ext.zero_hom]

/-- **A sum of classes of different degrees** acts in each degree as the sum of the classes of that
degree. -/
theorem sum_single {r : ℕ} {n : Fin r → ℕ}
    {z : ∀ i, ShiftedHom ((singleFunctor C 0).obj O) K (n i : ℤ)} {w' : Fin r → ∀ n, Ext.{w} O M n}
    (H : ∀ i, IsFamilyCup t (z i) w (w' i))
    (hw : ∀ n : ℕ, ∃ g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ), t ≫ g = (w n).hom)
    (ht : ∀ n : ℕ, Function.Injective
      fun g : ShiftedHom K ((singleFunctor C 0).obj M) (n : ℤ) => t ≫ g) (a : ℕ) :
    IsFamilyCup t (∑ i, Pi.single (M := fun a : ℕ => ShiftedHom _ K (a : ℤ)) (n i) (z i) a) w
      (∑ i with n i = a, w' i) := by
  rw [Finset.sum_filter]
  induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
  | empty => exact zero_class hw
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine add_class ?_ ih ht
    by_cases ha : n i = a
    · subst ha
      rw [Pi.single_eq_same, if_pos rfl]
      exact H i
    · rw [Pi.single_eq_of_ne (Ne.symm ha), if_neg ha]
      exact zero_class hw

end IsFamilyCup

end SatakeTheory

end
