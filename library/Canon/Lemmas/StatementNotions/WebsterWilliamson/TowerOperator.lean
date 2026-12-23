import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftTransformation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerGroups
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Operators from endofunctors

Let `Φ` be an exact endofunctor of a triangulated category with a t-structure, and let a tower of
triangles separate its first object `N 0` into terms in the degrees `2 j`. A morphism from the image
of `N 0` under `Φ` to `N 0` extends to the tower. Together with a transformation from a homological
functor `F` to `Φ ⋙ F` it gives an operator on the groups of the tower.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace StatementNotions.WebsterWilliamson.TriangleTower

universe v u w w'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P : ℕ → C} {d : ∀ j, P (j + 1) ⟶ P j} (T : TriangleTower d) (Φ : C ⥤ C) [Φ.CommShift ℤ]

/-- Morphisms from the image of a tower under a functor to the tower. -/
structure SelfMap where
  /-- The morphisms between the objects of the tower. -/
  N : ∀ j, Φ.obj (T.N j) ⟶ T.N j
  /-- The morphisms between the terms. -/
  P : ∀ j, Φ.obj (P j) ⟶ P j
  map_incl : ∀ j, Φ.map (T.incl j) ≫ P j = N (j + 1) ≫ T.incl j
  map_proj : ∀ j, Φ.map (T.proj j) ≫ N j = P j ≫ T.proj j
  map_bound : ∀ j, ShiftedHom.map (T.bound j) Φ ≫ (N (j + 1))⟦(1 : ℤ)⟧' = N j ≫ T.bound j

section Exists

variable [Φ.IsTriangulated] (t : TStructure C) (hP : ∀ j, t.IsLE (Φ.obj (P j)) (2 * j))
  (hN : ∀ j, t.IsGE (T.N j) (2 * j))

include hP hN

/-- A morphism from the image of the first object of the tower to that object extends to the
tower. -/
theorem exists_selfMap (β : Φ.obj (T.N 0) ⟶ T.N 0) : ∃ S : SelfMap T Φ, S.N 0 = β := by
  have h (j : ℕ) (b : Φ.obj (T.N j) ⟶ T.N j) : ∃ (p : Φ.obj (P j) ⟶ P j)
      (b' : Φ.obj (T.N (j + 1)) ⟶ T.N (j + 1)), Φ.map (T.incl j) ≫ p = b' ≫ T.incl j ∧
        Φ.map (T.proj j) ≫ b = p ≫ T.proj j ∧
          ShiftedHom.map (T.bound j) Φ ≫ b'⟦(1 : ℤ)⟧' = b ≫ T.bound j := by
    have h1 : (Φ.map (T.proj j) ≫ b) ≫ T.bound j = 0 := by
      have := hP j
      have := hN (j + 1)
      exact t.zero_of_isLE_of_isGE _ (2 * j) (2 * (j + 1 : ℕ) - 1) (by push_cast; omega) (hP j)
        (t.isGE_shift _ (2 * (j + 1 : ℕ)) 1 _)
    obtain ⟨p, hp⟩ := Triangle.coyoneda_exact₃ _ (T.distinguished j) _ h1
    obtain ⟨b', hb', hb''⟩ := complete_distinguished_triangle_morphism₁ _ _
      (Φ.map_distinguished _ (T.distinguished j)) (T.distinguished j) p b hp
    exact ⟨p, b', hb', hp, hb''⟩
  choose p b' h1 h2 h3 using h
  let b (j : ℕ) : Φ.obj (T.N j) ⟶ T.N j := Nat.rec β (fun j => b' j) j
  exact ⟨⟨b, fun j => p j (b j), fun j => h1 j _, fun j => h2 j _, fun j => h3 j _⟩, rfl⟩

end Exists

section Groups

variable {T Φ} {k : Type w} [Field k] {F : C ⥤ ModuleCat.{w'} k} [F.IsHomological]
  [F.ShiftSequence ℤ] (S : SelfMap T Φ) (θ : F ⟶ Φ ⋙ F)

/-- The operator on the groups of a tower that a transformation of functors defines. -/
noncomputable def SelfMap.operator (μ : ℤ → k) (hμ : Function.Injective μ)
    (h : ∀ j a x, pullOperator θ (S.P j) a x = μ a • x) : T.Operator F where
  op j a := (pullOperator θ (S.N j) a).hom
  μ := μ
  μ_injective := hμ
  incl_op j a x := by
    have h1 := congrArg (fun f => f.hom x) (map_pullOperator (F := F) (θ := θ) (S.map_incl j) a)
    exact h1.symm.trans (h j a _)
  op_proj j a x := by
    have h1 := congrArg (fun f => f.hom x) (map_pullOperator (F := F) (θ := θ) (S.map_proj j) a)
    refine h1.trans ?_
    refine (congrArg ((F.shift a).map (T.proj j)) (h j a x)).trans (map_smul _ _ _)
  bound_op j a a' ha x :=
    congrArg (fun f => f.hom x) (shiftMap_pullOperator (F := F) (θ := θ) (S.map_bound j)
      (by omega : 1 + a = a')).symm

end Groups

end StatementNotions.WebsterWilliamson.TriangleTower
