import Canon.Lemmas.MainEquivalence.Lines.FreePoint
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClassPullback
import Canon.Lemmas.MainEquivalence.Lines.TensorLines

/-!
# Classes of tensor products of lines

On the prestack of lines there is one class of degree two up to a factor, and the class of a tensor
product of lines is the sum of the classes.

## Main results

* `LanglandsStatement.StackLine.exists_lineClass`: the generating class.
* `LanglandsStatement.StackLine.lineClass_tensor`: tensor products.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Opposite InfinityCat InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 MonoidalCategory
  AlgebraicGeometry ClassicalLanglands

noncomputable section

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves
  preadditive_hoSheaves hasShift_hoSheaves hasZeroObject_hoSheaves
  additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}

/-- There is a non-zero class on the prestack of lines, and it generates all. -/
theorem exists_lineClass (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) :
    ∃ c : unitSheaf (linePrestack k).deRham ⟶
        (hoPullback (toPoint (linePrestack k).deRham)).obj L,
      c ≠ 0 ∧ ∀ e, ∃ v, e = RK1.scalarEnd _ v ≫ c :=
  (exists_pointedClass (X := linePrestack k) (freeLine (CommRingCat.of k))
    (autFreeLineEquiv (k := CommRingCat.of k)) (autFreeLineEquiv_natural (k := CommRingCat.of k))
    (exists_smooth_reach_freeLine (k := CommRingCat.of k)) i).2.2

variable (c : unitSheaf (linePrestack k).deRham ⟶
    (hoPullback (toPoint (linePrestack k).deRham)).obj L) {Z : ClassicalPrestack k}

/-- The class of the tautological line. -/
theorem lineClass_tautologicalLine : (tautologicalLine k).lineClass c = c :=
  pointClassPullback_id c

/-- **The class of a tensor product** of lines is the sum of the classes. -/
theorem lineClass_tensor (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) (M N : StackLine Z) :
    (M.tensor N).lineClass c = M.lineClass c + N.lineClass c := by
  obtain ⟨c₀, hc₀, hgen, hop⟩ := exists_pointedClass_operations (X := linePrestack k)
    (freeLine (CommRingCat.of k)) (autFreeLineEquiv (k := CommRingCat.of k))
    (autFreeLineEquiv_natural (k := CommRingCat.of k))
    (exists_smooth_reach_freeLine (k := CommRingCat.of k)) i
  obtain ⟨a, b, hab⟩ := hop (tautologicalTensor k).toLines
  have key {Z : ClassicalPrestack k} (M N : StackLine Z) : (M.tensor N).lineClass c₀ =
      scalarEnd _ a ≫ M.lineClass c₀ + scalarEnd _ b ≫ N.lineClass c₀ := by
    rw [lineClass_eq_of_iso c₀ (tensorIso M N), lineClass_pullback]
    refine (congrArg (pointClassPullback _) hab).trans ?_
    rw [pointClassPullback_add, pointClassPullback_scalarEnd_comp,
      pointClassPullback_scalarEnd_comp, pointClassPullback_deRhamMap_comp,
      pointClassPullback_deRhamMap_comp]
    rfl
  have ha := key (tautologicalLine k) (trivial _)
  have hb := key (trivial _) (tautologicalLine k)
  rw [lineClass_eq_of_iso c₀ (tensorTrivialIso _), lineClass_trivial _ i, comp_zero, add_zero,
    lineClass_tautologicalLine] at ha
  rw [lineClass_eq_of_iso c₀ (trivialTensorIso _), lineClass_trivial _ i, comp_zero, zero_add,
    lineClass_tautologicalLine] at hb
  obtain ⟨v, rfl⟩ := hgen c
  have hv {Z : ClassicalPrestack k} (M : StackLine Z) :
      M.lineClass (scalarEnd _ v ≫ c₀) = scalarEnd _ v ≫ M.lineClass c₀ :=
    pointClassPullback_scalarEnd_comp _ _ _
  rw [hv, hv, hv, key, eq_id_of_scalarEnd_comp_eq hc₀ ha.symm,
    eq_id_of_scalarEnd_comp_eq hc₀ hb.symm, scalarEnd_id, Category.id_comp, Category.id_comp,
    Preadditive.comp_add]

end LanglandsStatement.StackLine

end
