import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.MainEquivalence.Slice.LeviClass

/-!
# Classes of induced bundles

Maps of torsors along a homomorphism of affine groups respect the classes of bundles.

## Main result

* `SatakeTheory.MainEquivalence.sameClass_of_torsorMapAlong`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] {φ : H →ₐc[k] H'}

/-- **Maps of torsors along a homomorphism respect classes.** -/
theorem sameClass_of_torsorMapAlong {A B : CommAlgCat.{u} k}
    (hA : Function.Bijective (algebraMap k A)) (hB : Function.Bijective (algebraMap k B))
    {T' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op A))}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
    {S' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op B))}
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op B))}
    (v : TorsorMapAlong φ T' T) (w : TorsorMapAlong φ S' S)
    (h : BunPoint.SameClass (⟨A, T'⟩ : BunPoint X (hopfGroup k H')) ⟨B, S'⟩) :
    BunPoint.SameClass (⟨A, T⟩ : BunPoint X (hopfGroup k H)) ⟨B, S⟩ := by
  have := StatementNotions.isAffineHom_asOver k H
  have := StatementNotions.locallyOfFinitePresentation_asOver k H
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  let π : hopfGroup k H' ⟶ hopfGroup k H := algHomEquivSpec (φ : H →ₐ[k] H')
  have key {C : CommAlgCat.{u} k} (hC : Function.Bijective (algebraMap k C))
      {U' : SchemeTorsor (hopfGroup k H') (X ⊗ (algSpec (.of k)).obj (op C))}
      {U : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op C))}
      (v : TorsorMapAlong φ U' U) : BunPoint.SameClass (⟨C, U⟩ : BunPoint X (hopfGroup k H))
        ((inducedFunctor X π).obj ⟨C, U'⟩) := by
    have hid : X ◁ (algSpec (.of k)).map (𝟙 C).op = 𝟙 _ := by simp
    let w : TorsorMapAlong φ U' (inducedAlong π U') :=
      ⟨toInducedAlong π U', toInducedAlong_proj π U', act_toInducedAlong π U'⟩
    let m : (⟨C, U⟩ : BunPoint X (hopfGroup k H)) ⟶ (inducedFunctor X π).obj ⟨C, U'⟩ :=
      ⟨𝟙 _, _root_.MainEquivalence.mapAlong w v (.idMap U' hid)⟩
    exact (BunPoint.joined_of_hom (E' := (inducedFunctor X π).obj ⟨C, U'⟩) hC hC m).sameClass
  exact ((key hA v).trans (h.induced π)).trans (key hB w).symm

end SatakeTheory.MainEquivalence
