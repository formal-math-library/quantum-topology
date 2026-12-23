import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Tuples

/-!
# Families of tuples with a common point

The sets of a point `x` and the entries of a tuple are a family of finite subsets that contain `x`,
indexed by the tuples.  The product of two of these families is again of this kind.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.tuples x ι`: the families, with
  `SatakeTheory.CoarseFunctor.FramedFamily.indexIso`.
* `SatakeTheory.CoarseFunctor.FramedFamily.joinTuples`: their products.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral MonoidalCategory
  LanglandsStatement
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedFamily

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) (ι κ : Type u) [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

/-- The sets of the point and the entries of tuples. -/
abbrev tuples : FramedFamily x :=
  withPoint x (.tuples X ι)

/-- The indices are the tuples. -/
def indexIso : (functorDeRham k).obj (tuples x ι).obj.index ≅ tuplesDeRham X ι :=
  let d : (tuples x ι).obj.index ⟶ (SubsetFamily.tuples X ι).index := FunctorToTypes.prod.snd
  have (R : CommAlgCat.{u} k) : IsIso (d.app R) := (isIso_iff_bijective _).2
    ⟨fun _ _ h => Prod.ext rfl h, fun y => ⟨(PUnit.unit, y), rfl⟩⟩
  have := NatIso.isIso_of_isIso_app d
  (functorDeRham k).mapIso (asIso d) ≪≫ (tuplesMarks X ι).symm

/-- Two tuples as one. -/
def joinTuples : tuples x ι ⊗ tuples x κ ⟶ tuples x (ι ⊕ κ) :=
  ObjectProperty.homMk
    { index :=
        { app R := ↾fun p => (PUnit.unit, Sum.elim p.1.2 p.2.2)
          naturality R R' f := by
            ext p
            refine Prod.ext rfl (funext fun i => ?_)
            cases i <;> rfl }
      subset_le R p := by
        rintro z (hz | ⟨i | i, rfl⟩)
        · exact Or.inl (Or.inl hz)
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, rfl⟩) }

/-- The entries are the same. -/
theorem joinTuples_subset : (joinTuples x ι κ).hom.index ≫ (tuples x (ι ⊕ κ)).obj.subset =
    (tuples x ι ⊗ tuples x κ).obj.subset := by
  ext R p
  refine Subtype.ext ((((joinTuples x ι κ).hom.subset_le R p).antisymm ?_))
  rintro z ((hz | ⟨i, rfl⟩) | hz | ⟨i, rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨.inl i, rfl⟩
  · exact Or.inl hz
  · exact Or.inr ⟨.inr i, rfl⟩

instance isIso_joinTuples_index : IsIso (joinTuples x ι κ).hom.index := by
  have (R : CommAlgCat.{u} k) : IsIso ((joinTuples x ι κ).hom.index.app R) := by
    refine (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun p =>
      ⟨((PUnit.unit, p.2 ∘ Sum.inl), PUnit.unit, p.2 ∘ Sum.inr),
        Prod.ext rfl (Sum.elim_comp_inl_inr p.2)⟩⟩
    have h' := congrArg Prod.snd h
    exact Prod.ext (Prod.ext rfl (funext fun i => congrFun h' (Sum.inl i)))
      (Prod.ext rfl (funext fun i => congrFun h' (Sum.inr i)))
  exact NatIso.isIso_of_isIso_app _

end SatakeTheory.CoarseFunctor.FramedFamily

end
