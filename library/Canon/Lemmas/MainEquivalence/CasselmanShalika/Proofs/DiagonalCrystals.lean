import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Crystals on the diagonal of the affine Grassmannian

The crystal of the unit lives on the pairs of equal bundles.  So maps out of a product with it are
maps over these pairs, which are the framed chains of one bundle.

## Main results

* `SatakeTheory.IsLocusCover.bijective_colourPullback_map`: maps that are seen on a cover of a locus.
* `SatakeTheory.isLocusCover_diagonal`: the pairs of equal bundles.
* `SatakeTheory.MainEquivalence.bijective_map_diagonal`: products with the crystal of the unit.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsSpectral LanglandsStatement SatakeTheory.OneLabel SSet InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory

/-- Maps out of supported objects of the monoidal category of crystals are seen on a cover of the
locus. -/
theorem IsLocusCover.bijective_colourPullback_map {k : Type u} [Field k] [CharZero k]
    {S P : ClassicalPrestack k} {Φ : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {O : Set P.obj}
    (hΦ : IsLocusCover Φ O) {M : sheafColours P.deRham} (hM : zeroColours O M)
    (X : sheafColours P.deRham) :
    Function.Bijective ((colourPullback (deRhamMap Φ)).map : (M ⟶ X) → _) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  have : (toSheafColours P.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor P.deRham)
  have : (toSheafColours S.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor S.deRham)
  exact bijective_map_of_square (F := toSheafColours P.deRham) (F' := toSheafColours S.deRham)
    (T := crystalPullback _) (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (hΦ.bijective_crystalPullback_map hN _) e.symm
    ((toSheafColours P.deRham).objObjPreimageIso X).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The framed chains of one bundle cover the pairs of equal bundles. -/
theorem isLocusCover_diagonal (ρ : MatrixRealisation k H) :
    IsLocusCover (framedRestrict k H ![(0 : Fin 1), 0])
      (avoiding _ {P | ofLevel (lastPair k H) ρ 0 0 1 P}) where
  exists_coversLocus := by
    refine ⟨_, cutOut_ofLevel (lastPair k H) ρ 0 0 1, ⟨fun b _ => ?_, fun a ha _ p => ?_⟩⟩
    · refine hasLevel_zero_iff.2 ?_
      change (FramedChain.loop b 0)⁻¹ * FramedChain.loop b 0 ∈ _
      rw [inv_mul_cancel]
      exact one_mem _
    · obtain ⟨R, l⟩ := a
      have h : (l 0)⁻¹ * l 1 ∈ (ArcGroup.toLoopGroup k H R).range := hasLevel_zero_iff.1 ha
      let m : FramedChain.Hom ⟨R, l⟩ ⟨R, fun _ => l 0⟩ := ⟨𝟙 R, fun i => by
        rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
        revert i
        exact Fin.forall_fin_two.2 ⟨(inv_mul_cancel (l 0)).symm ▸ one_mem _, h⟩⟩
      exact ⟨(⟨R, fun _ => l 0⟩ : FramedChain k H 1), m, .id R, p, rfl⟩
  bijective_map a b := by
    refine ⟨fun f g h => FramedChain.Hom.ext (congrArg (framedChains k H 2).p.map h), fun f => ?_⟩
    have h := FramedChain.Hom.isArc (P := ⟨FramedChain.base a, FramedChain.loop a ∘ ![0, 0]⟩)
      (Q := ⟨FramedChain.base b, FramedChain.loop b ∘ ![0, 0]⟩) f 0
    exact ⟨(⟨(framedChains k H 2).p.map f, fun i => Subsingleton.elim 0 i ▸ h⟩ :
      FramedChain.Hom a b), rfl⟩

/-- **Crystals on the diagonal**: maps out of a product with the crystal of the unit are maps over
the pairs of equal bundles. -/
theorem MainEquivalence.bijective_map_diagonal [CharZero k] {ρ : MatrixRealisation k H}
    {N₀ : Crystals (loopPrestack k H (Fin 2))} (h₀ : IsUnitCrystal ρ 0 1 N₀)
    (B C : sheafColours (framedChains k H 2).deRham) :
    Function.Bijective ((colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 1), 0]))).map :
      ((colourPullback (deRhamMap (lastPair k H))).obj ((toSheafColours _).obj N₀) ⊗ B ⟶ C) →
        _) := by
  let S : Set (loopPrestack k H (Fin 2)).obj := {P | LoopChain.hasLevel ρ 0 0 1 P}
  have hS {a b : (loopPrestack k H (Fin 2)).obj} (f : a ⟶ b) (h : a ∈ S) : b ∈ S :=
    ofLevel_of_hom (ℓ := BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) f h
  have h : ZeroOver (avoiding _ {P | (lastPair k H).obj P ∈ S})
      ((crystalPullback (lastPair k H)).obj N₀) :=
    ZeroOver.pullback (lastPair k H) hS (mem_zeroCrystals_iff.1 h₀.supportedAt)
  have h' : zeroColours (avoiding _ {P | (lastPair k H).obj P ∈ S})
      ((colourPullback (deRhamMap (lastPair k H))).obj ((toSheafColours _).obj N₀)) :=
    ⟨_, h, ⟨(underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).app N₀⟩⟩
  exact (isLocusCover_diagonal ρ).bijective_colourPullback_map
    (zeroColours_tensor_left mem_avoiding_of_hom h' B) C

end SatakeTheory

end
