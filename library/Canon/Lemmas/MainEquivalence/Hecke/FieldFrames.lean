import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Canon.Lemmas.MainEquivalence.Hecke.FramesAfterExtension
import Canon.MainEquivalence.FramedPoint

/-!
# Frames over algebraically closed fields

A bundle on a curve over an algebraically closed field, which may be larger than the ground field,
has frames on the discs at the points over this field.

## Main results

* `SatakeTheory.MainEquivalence.exists_frame_of_isAlgClosed`: frames.
* `SatakeTheory.MainEquivalence.exists_framedPoint_of_isAlgClosed`: framed points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor testHom_id)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {K : Type u} [Field K] [IsAlgClosed K] {A : CommAlgCat.{u} k}

/-- **Torsors over algebraically closed fields have frames on discs.** -/
theorem exists_frame_of_isAlgClosed (e : A ≃+* K)
    (L : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)) (x : testScheme A ⟶ X) :
    ∃ l : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ L.tot, l ≫ L.proj = pointDiscι x := by
  obtain ⟨W, ι, hι, hι', h⟩ :=
    LanglandsTheory.exists_section_after_smooth_cover (pointDisc x) rfl (L.pullback (pointDiscι x))
  let _ : Field A := (e.toMulEquiv.isField (Field.toIsField K)).toField
  have : IsAlgClosed A := .of_ringEquiv K A e.symm
  let _ : Algebra A W := ι.hom.toRingHom.toAlgebra
  have : Algebra.FiniteType A W :=
    RingHom.finiteType_algebraMap.1 (.of_finitePresentation hι.finitePresentation)
  have : Nontrivial W := (hι' ⊥).choose.nontrivial
  obtain ⟨f⟩ := DerivedGeometry.exists_algHom_of_isAlgClosed (k := A) (R := W)
  have hf (a : A) : f (ι.hom a) = a := f.commutes a
  obtain ⟨s, hs⟩ := h (pointDisc x) (𝟙 _) rfl (CommAlgCat.ofHom ⟨f.toRingHom, fun a ↦
    (congrArg f (ι.hom.commutes a).symm).trans (hf _)⟩) (CommAlgCat.hom_ext (AlgHom.ext hf))
  rw [CategoryTheory.Functor.map_id, testHom_id] at hs
  exact ⟨s ≫ L.pullbackFst _, by rw [Category.assoc, L.pullbackFst_proj, reassoc_of% hs]⟩

/-- Bundles over algebraically closed fields have framed points. -/
theorem exists_framedPoint_of_isAlgClosed {P : BunPoint X (hopfGroup k H)} (e : P.algebra ≃+* K)
    (x : testScheme P.algebra ⟶ X) : ∃ F : FramedPoint P, F.point = x := by
  let _ : Field P.algebra := (e.toMulEquiv.isField (Field.toIsField K)).toField
  obtain ⟨l, hl⟩ := exists_frame_of_isAlgClosed e P.torsor x
  obtain ⟨U, hU, hU', t, ht⟩ := exists_isCoordinate X.hom (x.left (⊥ : PrimeSpectrum P.algebra))
  refine ⟨⟨x, ⟨l, hl ▸ isDiscToCurve_pointDiscι x⟩, U, hU', t, ht, fun p _ ↦ ?_⟩, rfl⟩
  exact (congrArg (x.left · ∈ U) (Subsingleton.elim (α := PrimeSpectrum P.algebra) p ⊥)).mpr hU

end SatakeTheory.MainEquivalence

end
