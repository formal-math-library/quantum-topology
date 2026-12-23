import Canon.Lemmas.StatementNotions.WebsterWilliamson.Layers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Resolution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The groups of a tower of triangles

A homological functor turns a tower of distinguished triangles into groups with long exact
sequences. If an operator on them separates the degrees, then the filtration of the groups of the
first object of the tower is described by the homology of the layers. The terms of the tower bound
the degrees of its objects.
-/

open CategoryTheory Limits Pretriangulated Triangulated

namespace StatementNotions.WebsterWilliamson.TriangleTower

universe v u w w'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P : ℕ → C} {d : ∀ j, P (j + 1) ⟶ P j} (T : TriangleTower d)

/-- The triangles of a tower. -/
abbrev triangle (j : ℕ) : Triangle C :=
  Triangle.mk (T.incl j) (T.proj j) (T.bound j)

variable {k : Type w} [Field k] (F : C ⥤ ModuleCat.{w'} k) [F.IsHomological] [F.ShiftSequence ℤ]

theorem exact_incl_proj (j : ℕ) (a : ℤ) :
    Function.Exact ((F.shift a).map (T.incl j)) ((F.shift a).map (T.proj j)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₂ _ (T.distinguished j) a)

theorem exact_proj_bound (j : ℕ) (a a' : ℤ) (h : a + 1 = a') :
    Function.Exact ((F.shift a).map (T.proj j)) (F.homologySequenceδ (T.triangle j) a a' h) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₃ _ (T.distinguished j) a a' h)

theorem exact_bound_incl (j : ℕ) (a a' : ℤ) (h : a + 1 = a') :
    Function.Exact (F.homologySequenceδ (T.triangle j) a a' h) ((F.shift a').map (T.incl j)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₁ _ (T.distinguished j) a a' h)

/-- An operator on the groups of a tower that acts through a scalar in each degree on those that
come from or go to the terms `P j`. -/
structure Operator where
  /-- The operator. -/
  op : ∀ (j : ℕ) (a : ℤ), Module.End k ((F.shift a).obj (T.N j))
  /-- The scalars. -/
  μ : ℤ → k
  μ_injective : Function.Injective μ
  incl_op : ∀ (j : ℕ) (a : ℤ) x, (F.shift a).map (T.incl j) (op (j + 1) a x) =
    μ a • (F.shift a).map (T.incl j) x
  op_proj : ∀ (j : ℕ) (a : ℤ) x, op j a ((F.shift a).map (T.proj j) x) =
    μ a • (F.shift a).map (T.proj j) x
  bound_op : ∀ (j : ℕ) (a a' : ℤ) (h) x, F.homologySequenceδ (T.triangle j) a a' h (op j a x) =
    op (j + 1) a' (F.homologySequenceδ (T.triangle j) a a' h x)

variable {F T}

/-- The groups of a tower with an operator. -/
noncomputable def Operator.layered (O : T.Operator F) (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j)) :
    LayeredTower k where
  N j a := (F.shift a).obj (T.N j)
  P j a := (F.shift a).obj (P j)
  incl j a := ((F.shift a).map (T.incl j)).hom
  proj j a := ((F.shift a).map (T.proj j)).hom
  bound j a a' h := (F.homologySequenceδ (T.triangle j) a a' h).hom
  exact_incl_proj := T.exact_incl_proj F
  exact_proj_bound := T.exact_proj_bound F
  exact_bound_incl := T.exact_bound_incl F
  exists_eq_zero := by
    obtain ⟨m, hm⟩ := hT
    exact ⟨m, fun j a x hj =>
      (ModuleCat.subsingleton_of_isZero ((F.shift a).map_isZero (hm j hj))).elim _ _⟩
  op := O.op
  μ := O.μ
  μ_injective := O.μ_injective
  incl_op := O.incl_op
  op_proj := O.op_proj
  bound_op := O.bound_op

/-- If the terms `P j` live in degrees at least `2 j`, then so do the objects `N j` of a finite
tower. -/
theorem isGE_N (t : TStructure C) (hT : ∃ m, ∀ j, m ≤ j → IsZero (T.N j))
    (hP : ∀ j, t.IsGE (P j) (2 * j)) (j : ℕ) : t.IsGE (T.N j) (2 * j) := by
  obtain ⟨m, hm⟩ := hT
  suffices h : ∀ r j, m ≤ j + r → t.IsGE (T.N j) (2 * j) from h m j (Nat.le_add_left _ _)
  clear j
  intro r
  induction r with
  | zero => exact fun j hj => t.isGE_of_isZero (hm j hj) _
  | succ r ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    refine t.isGE₂ _ (rot_of_distTriang _ (T.distinguished j)) _ (hP j) ?_
    have h2 := t.isGE_shift (T.N (j + 1)) (2 * (j + 1 : ℕ)) 1 (2 * (j + 1 : ℕ) - 1)
    exact t.isGE_of_ge ((T.N (j + 1))⟦(1 : ℤ)⟧) _ (2 * (j + 1 : ℕ) - 1)

end StatementNotions.WebsterWilliamson.TriangleTower
