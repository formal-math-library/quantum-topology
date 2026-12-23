import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ExtendedForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames

/-!
# Modifications over larger fields

A modification with a frame and a covector at its source extends to larger fields.

## Main results

* `SatakeTheory.HeckeSlices.IsLoopFrame.exists_map`: frames extend.
* `SatakeTheory.HeckeSlices.IsLoopFrame.exists_extension`: modifications with a frame and a covector
  extend, and so does the residue form.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open scoped LaurentSeries

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R A B : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {σ : DiscFrame hV hs hx P} {M : Modification A (oneTuple x) P}

omit [Algebra.FinitePresentation k H] in
/-- **Frames of modifications by loops extend** to larger algebras. -/
theorem IsLoopFrame.exists_map {g : LoopGroup k H A} {τ : discOver k A ⟶ M.source.tot}
    (h : IsLoopFrame σ M g τ) {M' : Modification B (oneTuple x) P} {φ : A ⟶ B}
    (hp : φ.hom.comp M.map = M'.map) (m : MapOver (X ◁ testHom φ) M'.source M.source)
    (hm : M'.off.hom ≫ m.hom = (offMap (oneTuple x) P hp).hom ≫ M.off.hom) :
    ∃ τ' : discOver k B ⟶ M'.source.tot,
      IsLoopFrame σ M' (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g) τ' ∧
        τ' ≫ m.hom = discOverMap φ ≫ τ := by
  let τ' := m.isPullback.lift (discOverMap φ ≫ τ)
    (seriesDisc hV hs (le_preimage_paramTuple hx M'.map))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.comp_proj).trans
      (seriesDisc_source (hx := hx) hp)))
  have h₁ : τ' ≫ m.hom = discOverMap φ ≫ τ := IsPullback.lift_fst _ _ _ _
  have h₂ : τ' ≫ M'.source.proj = seriesDisc hV hs (le_preimage_paramTuple hx M'.map) :=
    IsPullback.lift_snd _ _ _ _
  refine ⟨τ', ⟨h₂, m.isPullback.hom_ext ?_ ?_⟩, h₁⟩
  · refine Eq.trans ?_ (act_lift_mapOver m _ _).symm
    rw [sourceFrame_comp σ hp m hm]
    refine Eq.trans ?_ ((comp_lift_assoc _ _ _ _).trans (congrArg (lift _ · ≫ M.source.act)
      (puncturedDiscOverMap_loopSection k H φ g)))
    rw [← h.comp_eq, Category.assoc, h₁, ← Category.assoc, ← Category.assoc,
      puncturedDiscOverMap_comp]
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((sourceFrame_proj σ M').symm.trans (act_lift_proj _ _ _).symm))

omit [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [IsSmoothProjectiveCurve X.hom] in
/-- The point of the curve over a larger algebra. -/
theorem testHom_paramTuple {f : R →ₐ[k] A} {f' : R →ₐ[k] B} (φ : A ⟶ B) (h : φ.hom.comp f = f') :
    testHom φ ≫ paramTuple (oneTuple x) f ⟨⟩ = paramTuple (oneTuple x) f' ⟨⟩ :=
  (paramTuple_comp (x := oneTuple x) h PUnit.unit).symm

section Covectors

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (hA : IsField A)
  (hA' : letI := hA.toField; IsAlgClosed A)

include hH hA hA'

/-- Covectors of the stack of bundles extend to larger algebras. -/
theorem exists_isExtension_bunPoint {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint A E))
    {z : (bunStack X (hopfGroup k H)).obj} (n : bunPoint A E ⟶ z) :
    ∃ η' : Covector z, η.IsExtension n η' := by
  obtain @⟨F, i, a⟩ := A
  obtain ⟨i, rfl⟩ : ∃ i' : Field F, i'.toCommRing = i := ⟨hA.toField, rfl⟩
  have : IsAlgClosed F := @IsAlgClosed.of_ringEquiv F hA.toField F i (RingEquiv.refl F) hA'
  obtain ⟨ζ, h, hζ⟩ := exists_extensions_bunPoint (F := F) hH η
  exact ⟨_, h ▸ hζ (𝟙 _) n⟩

/-- **Modifications with a covector at the source extend** to larger algebras. -/
theorem IsLoopFrame.exists_extension {g : LoopGroup k H A} {τ : discOver k A ⟶ M.source.tot}
    (h : IsLoopFrame σ M g τ)
    (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint A M.source)) (φ : A ⟶ B) :
    ∃ (M' : Modification B (oneTuple x) P) (hp : φ.hom.comp M.map = M'.map)
      (m : MapOver (X ◁ testHom φ) M'.source M.source) (τ' : discOver k B ⟶ M'.source.tot)
      (hτ' : IsLoopFrame σ M' (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g) τ')
      (η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint B M'.source)),
      M'.off.hom ≫ m.hom = (offMap (oneTuple x) P hp).hom ≫ M.off.hom ∧
        η.IsExtension (bunHom φ m) η' ∧ ∀ v : tangentSpace k H (A : Type u)⸨X⸩,
          pointForm hV hs (le_preimage_paramTuple hx M'.map) hτ'.comp_proj η'
            (tangentBaseChange (LaurentSeries.mapCoeffAlgHom φ.hom) v) =
              φ.hom (pointForm hV hs (le_preimage_paramTuple hx M.map) h.comp_proj η v) := by
  obtain ⟨M', hM', hc⟩ := exists_modificationClass_eq σ (φ.hom.comp M.map)
    (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom) g)
  obtain ⟨hp, m, hm⟩ := isPush_of_map_modificationClass σ φ hM'.symm
    ((congrArg ((torsorGrassmannian (hopfGroup k H)).map φ) ((exists_isLoopFrame_iff σ M).1
      ⟨τ, h⟩)).trans ((OneLabel.map_loopTorsorClass φ g).trans hc.symm))
  obtain ⟨τ', hτ', h₁⟩ := h.exists_map hp m hm
  obtain ⟨η', hη'⟩ := exists_isExtension_bunPoint hH hA hA' η (bunHom φ m)
  exact ⟨M', hp, m, τ', hτ', η', hm, hη', pointForm_of_isExtension hV hs
    (le_preimage_paramTuple hx M.map) (le_preimage_paramTuple hx M'.map) m h.comp_proj
    (testHom_paramTuple φ hp) hτ'.comp_proj h₁ hη'⟩

end Covectors

end SatakeTheory.HeckeSlices

end
