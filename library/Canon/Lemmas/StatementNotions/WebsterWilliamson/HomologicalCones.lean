import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeStep
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Cones of homological functors

If a functor to complexes is homological in every position, so are the functors that arise from it
by the letters of a word.
-/

open CategoryTheory Limits Pretriangulated

namespace StatementNotions.WebsterWilliamson

universe v u w w'

section Sum

variable {C : Type u} [Category.{v} C] {k : Type w} [Ring k] {F G H : C ⥤ ModuleCat.{w'} k}
  (i : F ⟶ H) (j : G ⟶ H)
  (h : ∀ X, Function.Bijective fun m : F.obj X × G.obj X => i.app X m.1 + j.app X m.2)

/-- The values of a functor as sums of the values of two others. -/
noncomputable def sumEquiv (X : C) : (F.obj X × G.obj X) ≃ₗ[k] H.obj X :=
  LinearEquiv.ofBijective ((i.app X).hom.coprod (j.app X).hom) (h X)

theorem map_sumEquiv {X Y : C} (f : X ⟶ Y) (m : F.obj X × G.obj X) :
    H.map f (sumEquiv i j h X m) = sumEquiv i j h Y (F.map f m.1, G.map f m.2) := by
  refine (map_add (H.map f).hom _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (ConcreteCategory.congr_hom (i.naturality f) m.1).symm
  · exact (ConcreteCategory.congr_hom (j.naturality f) m.2).symm

variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

include h in
/-- A functor whose values are sums of those of two homological functors is homological. -/
theorem isHomological_of_bijective [F.IsHomological] [G.IsHomological] : H.IsHomological := by
  have hz : H.PreservesZeroMorphisms := ⟨fun X Y => by
    ext x
    obtain ⟨m, rfl⟩ := (sumEquiv i j h X).surjective x
    rw [map_sumEquiv, F.map_zero, G.map_zero]
    exact map_zero (sumEquiv i j h Y)⟩
  refine ⟨fun T hT => (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_⟩
  obtain ⟨m, rfl⟩ := (sumEquiv i j h _).surjective x
  have h1 : sumEquiv i j h _ (F.map T.mor₂ m.1, G.map T.mor₂ m.2) = 0 :=
    (map_sumEquiv i j h T.mor₂ m).symm.trans hx
  have h2 := Prod.ext_iff.1 ((map_eq_zero_iff _ (sumEquiv i j h _).injective).1 h1)
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 (F.map_distinguished_exact T hT) _ h2.1
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 (G.map_distinguished_exact T hT) _ h2.2
  exact ⟨sumEquiv i j h _ (a, b), (map_sumEquiv i j h T.mor₁ (a, b)).trans
    (congrArg (sumEquiv i j h _) (Prod.ext ha hb))⟩

end Sum

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {k : Type} [Field k]
  {N F : C ⥤ CochainComplex (ModuleCat.{w'} k) ℤ}
  [∀ c, (F ⋙ HomologicalComplex.eval _ _ c).IsHomological] {Γ : C ⥤ C} [Γ.CommShift ℤ]
  [Γ.IsTriangulated]

/-- The functor of a word with a positive first letter is homological in every position if that of
the word without this letter is. -/
theorem ConeOf.isHomological {γ : Γ ⟶ 𝟭 C} (h : ConeOf N F γ) (c : ℤ) :
    (N ⋙ HomologicalComplex.eval _ _ c).IsHomological :=
  isHomological_of_bijective (F := Γ ⋙ F ⋙ HomologicalComplex.eval _ _ (c + 1))
    (G := F ⋙ HomologicalComplex.eval _ _ c)
    { app := fun X => ModuleCat.ofHom (h.inl X rfl)
      naturality := fun X Y f => by
        ext m
        exact (h.map_inl f rfl m).symm }
    { app := fun X => ModuleCat.ofHom (h.inr X c)
      naturality := fun X Y f => by
        ext m
        exact (h.map_inr f c m).symm }
    (by exact fun X => h.bijective X rfl)

/-- The functor of a word with a negative first letter is homological in every position if that of
the word without this letter is. -/
theorem CoconeOf.isHomological {γ : 𝟭 C ⟶ Γ} (h : CoconeOf N F γ) (c : ℤ) :
    (N ⋙ HomologicalComplex.eval _ _ c).IsHomological :=
  isHomological_of_bijective (F := F ⋙ HomologicalComplex.eval _ _ c)
    (G := Γ ⋙ F ⋙ HomologicalComplex.eval _ _ (c - 1))
    { app := fun X => ModuleCat.ofHom (h.inl X c)
      naturality := fun X Y f => by
        ext m
        exact (h.map_inl f c m).symm }
    { app := fun X => ModuleCat.ofHom (h.inr X (sub_add_cancel c 1))
      naturality := fun X Y f => by
        ext m
        exact (h.map_inr f (sub_add_cancel c 1) m).symm }
    (by exact fun X => h.bijective X (sub_add_cancel c 1))

end StatementNotions.WebsterWilliamson
