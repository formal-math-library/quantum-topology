import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Additive functors on K-projective complexes and on extensions by zero

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.quasiIso_map_of_isKProjective`: an additive functor preserves
  quasi-isomorphisms of K-projective complexes.
* `SatakeTheory.CoarseFunctor.Spencer.mapExtendIso`: it commutes with extension of complexes by zero.
-/

universe v v' u u'

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace SatakeTheory.CoarseFunctor.Spencer

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- An additive functor preserves quasi-isomorphisms of K-projective complexes. -/
theorem quasiIso_map_of_isKProjective [Abelian A] [Abelian B] (F : A ⥤ B) [F.Additive]
    {K L : CochainComplex A ℤ} [K.IsKProjective] [L.IsKProjective] (f : K ⟶ L) [h : QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).1 h
  exact homotopyEquivalences_le_quasiIso _ _ _ ⟨F.mapHomotopyEquiv e, rfl⟩

section Extend

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroObject A] [HasZeroObject B] (F : A ⥤ B)
  [F.PreservesZeroMorphisms] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex A c)

/-- The terms of an extension by zero. -/
def mapExtendXIso : ∀ i : Option ι,
    F.obj (extend.X K i) ≅ extend.X ((F.mapHomologicalComplex c).obj K) i
  | some _ => Iso.refl _
  | none => (F.map_isZero (isZero_zero A)).iso (isZero_zero B)

/-- They are compatible with the differentials. -/
theorem mapExtendXIso_comp_d : ∀ i j : Option ι, (mapExtendXIso F K i).hom ≫
    extend.d ((F.mapHomologicalComplex c).obj K) i j =
      F.map (extend.d K i j) ≫ (mapExtendXIso F K j).hom
  | some _, some _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | some _, none => (isZero_zero B).eq_of_tgt _ _
  | none, _ => (F.map_isZero (isZero_zero A)).eq_of_src _ _

/-- A functor commutes with extension of complexes by zero. -/
def mapExtendIso (e : c.Embedding c') : (F.mapHomologicalComplex c').obj (K.extend e) ≅
    ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i => mapExtendXIso F K (e.r i)) fun i j _ =>
    mapExtendXIso_comp_d F K (e.r i) (e.r j)

end Extend

end SatakeTheory.CoarseFunctor.Spencer

end
