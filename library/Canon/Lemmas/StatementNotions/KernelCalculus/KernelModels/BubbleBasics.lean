/-
Shifts and twists beside the transforms of the rows, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLikeKernels
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ShiftTwistHomology

/-!
# Shifts and twists beside the transforms of the rows

The shift of a dot is a shift by two and a twist by minus two, the base objects of the rows are
shifts and twists of the structure sheaf of the point, and every transform keeps shifts and
twists.  An object with cohomology in one degree has no maps to its shifts down, so none between
the two ends of a bubble.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.dotTwistShift`,
  `KernelCalculus.KhovanovStudies.KernelModels.pointObject`
* `KernelCalculus.KhovanovStudies.KernelModels.IsInOneDegree`
* `KernelCalculus.KhovanovStudies.KernelModels.kernelTransformShiftTwistIso`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.IsInOneDegree.eq_zero`
* `KernelCalculus.KhovanovStudies.KernelModels.IsInOneDegree.bubble_ends`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer KernelCalculus.CautisKamnitzer

open DerivedCategory (homologyFunctor singleFunctor)

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

attribute [local instance] wordOrder

section OneDegree

variable {P : Type} [Preorder P] {D : GradedRingDiagram P} {X Y : DerivedCategory D.Modules}

/-- The object has cohomology in one degree only. -/
def IsInOneDegree (X : DerivedCategory D.Modules) : Prop :=
  ∃ d : ℤ, X.IsLE d ∧ X.IsGE d

/-- The property passes to isomorphic objects. -/
theorem IsInOneDegree.of_iso (h : IsInOneDegree X) (e : X ≅ Y) : IsInOneDegree Y := by
  obtain ⟨d, hle, hge⟩ := h
  exact ⟨d, DerivedCategory.TStructure.t.isLE_of_iso e d,
    DerivedCategory.TStructure.t.isGE_of_iso e d⟩

/-- A sheaf in a degree has the property. -/
theorem isInOneDegree_single (M : D.Modules) (n : ℤ) :
    IsInOneDegree ((singleFunctor D.Modules n).obj M) :=
  ⟨n, inferInstance, inferInstance⟩

/-- Shifts and twists keep the property. -/
theorem IsInOneDegree.shiftTwist (h : IsInOneDegree X) (s t : ℤ) :
    IsInOneDegree ((D.shiftTwist s t).obj X) := by
  obtain ⟨d, hle, hge⟩ := h
  exact ⟨d - s, isLE_shiftTwist t (n := d) (by omega), isGE_shiftTwist t (n := d) (by omega)⟩

/-- **No maps between two shifts and twists, the second lower.** -/
theorem IsInOneDegree.eq_zero (h : IsInOneDegree X) {s t s' t' : ℤ} (hs : s' < s)
    (u : (D.shiftTwist s t).obj X ⟶ (D.shiftTwist s' t').obj X) : u = 0 := by
  obtain ⟨d, hle, hge⟩ := h
  have : ((D.shiftTwist s t).obj X).IsLE (d - s) := isLE_shiftTwist t (n := d) (by omega)
  have : ((D.shiftTwist s' t').obj X).IsGE (d - s') := isGE_shiftTwist t' (n := d) (by omega)
  exact DerivedCategory.TStructure.t.zero u (d - s) (d - s') (by omega)

/-- **No maps between the two ends of a bubble.** -/
theorem IsInOneDegree.bubble_ends (h : IsInOneDegree X) :
    (∀ u : (D.shiftTwist 1 (-1)).obj X ⟶ (D.shiftTwist (-1) 1).obj X, u = 0) ∧
      ∀ u : (shiftFunctor (DerivedCategory D.Modules) (1 : ℤ)).obj ((D.shiftTwist 1 (-1)).obj X) ⟶
        (D.shiftTwist (-1) 1).obj X, u = 0 := by
  refine ⟨h.eq_zero (by omega), fun u => ?_⟩
  let e := (((D.derivedTwist (-1)).commShiftIso (1 : ℤ)).app
      ((shiftFunctor _ (1 : ℤ)).obj X)).symm ≪≫
    (D.derivedTwist (-1)).mapIso ((shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app X).symm
  rw [← cancel_epi e.inv, comp_zero]
  exact h.eq_zero (show (-1 : ℤ) < 2 by omega) _

end OneDegree

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The shift of a dot: the twist by `-2`, which lowers weights by `2`, then the shift `[2]`. -/
@[reducible] def dotTwistShift {n : ℕ} (hn : n ≤ N) :
    DerivedCategory (chartDiagram hn 2 w).Modules ⥤ DerivedCategory (chartDiagram hn 2 w).Modules :=
  (chartDiagram hn 2 w).derivedTwist (-2) ⋙
    shiftFunctor (DerivedCategory (chartDiagram hn 2 w).Modules) (2 : ℤ)

/-- The shift of a dot is that by a shift and a twist. -/
def dotTwistShiftIso {n : ℕ} (hn : n ≤ N) :
    (chartDiagram hn 2 w).shiftTwist 2 (-2) ≅ dotTwistShift w hn :=
  ((chartDiagram hn 2 w).derivedTwist (-2)).commShiftIso (2 : ℤ)

instance isEquivalence_dotTwistShift {n : ℕ} (hn : n ≤ N) :
    (dotTwistShift w hn).IsEquivalence :=
  Functor.isEquivalence_of_iso (dotTwistShiftIso w hn)

/-- The shift of a dot keeps bounded coherent objects. -/
theorem isBoundedCoherent_dotTwistShift {n : ℕ} (hn : n ≤ N)
    {A : DerivedCategory (chartDiagram hn 2 w).Modules} (hA : isBoundedCoherent _ A) :
    isBoundedCoherent _ ((dotTwistShift w hn).obj A) :=
  isBoundedCoherent_shift (isBoundedCoherent_derivedTwist hA _) _

/-- A shift and a twist of the structure sheaf of the point. -/
@[reducible] def pointObject (N : ℕ) (s t : ℤ) :
    DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules :=
  (shiftTwist _ s t).obj (unitObject (chartDiagram (Nat.zero_le N) 2 w))

/-- A shift and a twist of the object come out of a transform. -/
def kernelTransformShiftTwistIso {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) (s t : ℤ) :
    (chartDiagram ha 2 w).shiftTwist s t ⋙ kernelTransform w K ≅
      kernelTransform w K ⋙ (chartDiagram hb 2 w).shiftTwist s t :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((fourierMukaiObjectTwistIso t _ _).app K) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((fourierMukaiObjectShiftIso s _ _).app K) _ ≪≫
    Functor.associator _ _ _

end KernelCalculus.KhovanovStudies.KernelModels

end
