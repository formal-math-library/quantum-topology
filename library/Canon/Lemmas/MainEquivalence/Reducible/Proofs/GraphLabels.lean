import Canon.Lemmas.MainEquivalence.Reducible.ImagesOfLabels
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.GraphValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PulledIntegrals

/-!
# Labels on a graph

Let `χ` be a character of a group with classifying stack `B`, and let `b` be the map that it induces
from `B` to the classifying stack of `𝔾ₘ`.  Local systems on the graph of `b` have the labels
`(W, N)` of the product as `E W ⊗ χ^* N`.  So functors that agree on labels after pullback to the
graph agree on labels that move with the character.

## Main result

* `SatakeTheory.MainEquivalence.AgreeOnLabels.of_graph`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor FDComod
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

attribute [local instance] PrTensor.sectLMonoidal

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B B₂ : Prestack k} {L : Type u} [CommRing L] [HopfAlgebra k L]
  {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲]
  {V : FDComod.{u, u} k L ⥤ sheafColours B} [V.Braided]
  {V₂ : FDComod.{u, u} k (AddMonoidAlgebra k ℤ) ⥤ sheafColours B₂} [V₂.Monoidal]
  {E : 𝒲 ⥤ FDComod.{u, u} k L} [E.Monoidal] {χ : AddMonoidAlgebra k ℤ →ₐc[k] L}

/-- Functors that agree on labels after pullback along a graph agree on the labels there. -/
theorem AgreeOnLabels.of_graph {d : B ⟶ prod B B₂} (hd : d ≫ prod.fst B B₂ = 𝟙 B) {b : B ⟶ B₂}
    (hb : d ≫ prod.snd B B₂ = b)
    (ρ : V₂ ⋙ LanglandsSpectral.colourPullback b ≅ corestrict χ.toCoalgHom ⋙ V)
    [NatTrans.IsMonoidal ρ.hom] {𝒰 : Type*} [Category* 𝒰]
    {F F' : sheafColours (localSystems X B) ⥤ 𝒰}
    (h : AgreeOnLabels (insertLabels x (exteriorValues V V₂) (E.prod (𝟭 _)))
      (LanglandsSpectral.colourPullback (localSystemsMap X d) ⋙ F)
      (LanglandsSpectral.colourPullback (localSystemsMap X d) ⋙ F')) :
    AgreeOnLabels (insertTwisted E χ x V) F F' := by
  obtain ⟨e, _⟩ := exists_exteriorValues_iso V V₂ hd hb ρ
  let u := asIso (unitProduct (𝟭 (FDComod.{u, u} k L)) (corestrict χ.toCoalgHom))
  have : NatTrans.IsMonoidal u.hom := inferInstanceAs (NatTrans.IsMonoidal (unitProduct _ _))
  obtain ⟨s, _, hs⟩ := exists_colourPullback_square (localSystemsMap_comp_evaluationAt x d)
  obtain ⟨ψ, _, hψ⟩ := exists_sectionValues_iso s e u
  let e' : E.prod (𝟭 _) ⋙ exteriorValues V V₂ ⋙ LanglandsSpectral.colourPullback d ≅
      twistedLabels E χ ⋙ V :=
    Functor.isoWhiskerLeft (E.prod (𝟭 _)) e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (valuesProductIso E (corestrict χ.toCoalgHom)) V
  have : NatTrans.IsMonoidal e'.hom := by
    dsimp only [e', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  obtain ⟨c', hc', hι, -⟩ := exists_labelIntegrals_iso (X := X) (x := x) d e'
  refine AgreeOnLabels.of_images (K := Prod.sectL _ (𝟙_ _)) (L := 𝟭 _) (ψ := ψ) (c := c') ?_ ?_ h
  · refine fun W W' => Eq.trans (congrArg (· ≫ (c'.hom.app W ⊗ₘ c'.hom.app W')) ?_) (hc' W W')
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  · refine fun W => ⟨_, .insert (W, 𝟙_ _), (hι (W, 𝟙_ _)).trans ?_⟩
    have h₁ : e'.hom.app (W, 𝟙_ _) = e.hom.app ((Prod.sectL _ (𝟙_ _)).obj (E.obj W)) := by
      simp [e', valuesProductIso]
      rfl
    have h₂ := hψ (E.obj W)
    rw [hs] at h₂
    rw [h₁]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))

end SatakeTheory.MainEquivalence

end
