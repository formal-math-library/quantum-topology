import Canon.Lemmas.MainEquivalence.MovingDivisors.PartMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FiniteTypePairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.Modifications

/-!
# Modifications come from algebras of finite type

Bundles on a curve over algebras over `S` come from such algebras of finite type, and so do the
modifications of a bundle at the zeros of a section.

## Main results

* `MainEquivalence.exists_finiteType_bundlesOver`: bundles over algebras over `S`.
* `MainEquivalence.SectionOfLine.exists_finiteType_modifications`: modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Limits
open ClassicalLanglands LanglandsStatement HopfAlgebra SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Points of an affine scheme of finite type come from its universal point. -/
theorem exists_finiteType_affineBase {k : Type u} [CommRing k] {S : CommAlgCat.{u} k}
    (h : Algebra.FiniteType k S) (a : (affineBase S).obj) : ∃ x : (affineBase S).obj,
      Algebra.FiniteType k ((affineBase S).p.obj x) ∧ Nonempty (x ⟶ a) :=
  ⟨basePoint S, h, ⟨⟨a.2, Category.id_comp (X := S) a.2⟩⟩⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}

set_option backward.isDefEq.respectTransparency.types false in
/-- The part where a section has no zeros is quasi-compact and quasi-separated. -/
theorem SectionOfLine.compactSpace_part (s : SectionOfLine ℓ) :
    CompactSpace s.part.left ∧ QuasiSeparatedSpace s.part.left := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have h₁ : IsAffineHom (fst X ((algSpec (.of k)).obj (op S))).left :=
    MorphismProperty.pullback_fst (P := (@IsAffineHom : MorphismProperty Scheme.{u})) _ _
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : IsAffineHom (lineUnits k).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have h₂ : IsAffineHom ℓ.proj.left := ℓ.isAffineHom_proj
  have h₃ : IsAffineHom (pullback.fst s.toFun (MonObj.one : 𝟙_ _ ⟶ lineMonoid k)).left :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback s.toFun _).map (Over.forget _)).flip
      (inferInstanceAs (IsAffineHom (Spec.map _)))
  have h : IsAffineHom s.partToCurve.left := inferInstanceAs (IsAffineHom
    ((pullback.fst s.toFun (MonObj.one : 𝟙_ _ ⟶ lineMonoid k)).left ≫ ℓ.proj.left ≫ (fst X _).left))
  exact ⟨QuasiCompact.compactSpace_of_compactSpace s.partToCurve.left,
    quasiSeparatedSpace_of_quasiSeparated s.partToCurve.left⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k S] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H)

include hH

/-- Bundles over algebras over `S` come from such algebras of finite type. -/
theorem exists_finiteType_bundlesOver
    (a : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj) :
    ∃ x : ((bunStack X (hopfGroup k H)).prod (affineBase S)).obj,
      Algebra.FiniteType k (((bunStack X (hopfGroup k H)).prod (affineBase S)).p.obj x) ∧
        Nonempty (x ⟶ a) := by
  obtain ⟨x, m, hx, -⟩ := BunG.exists_descend_bunStack X hH a.fst
  obtain ⟨y, hy, ⟨n⟩⟩ := exists_finiteType_affineBase ‹_› a.snd
  obtain ⟨d, χ, -, -, hd, -⟩ := SatakeTheory.exists_descended_prod a m hx n hy
  exact ⟨d, hd, ⟨χ⟩⟩

/-- **Modifications come from algebras of finite type.** -/
theorem SectionOfLine.exists_finiteType_modifications (s : SectionOfLine ℓ)
    (E : BunPoint X (hopfGroup k H)) (g : E.algebra ⟶ S) (a : (s.modifications E g).obj) :
    ∃ x : (s.modifications E g).obj,
      Algebra.FiniteType k ((s.modifications E g).p.obj x) ∧ Nonempty (x ⟶ a) := by
  obtain ⟨_, _⟩ := s.compactSpace_part
  exact exists_finiteType_fiberProduct (exists_finiteType_bundlesOver hH)
    (exists_finiteType_affineBase ‹_›) PartialBundle.exists_finiteType_factor a

end MainEquivalence

end
