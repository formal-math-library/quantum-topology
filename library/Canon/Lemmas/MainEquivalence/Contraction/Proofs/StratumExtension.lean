import Canon.Lemmas.MainEquivalence.Contraction.Proofs.SmallerParts
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TwistedExtension
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.RootSlices

/-!
# Half-twisted crystals extend from strata

Let a locally closed part of a prestack in groupoids be covered by a prestack with automorphisms
added to its points.  If crystals do not see these automorphisms, then a half-twisted crystal on
the second prestack, without the automorphisms, has a direct image on the first one, and maps to
this image are those of inverse images.

## Main results

* `SatakeTheory.MainEquivalence.exists_pullHalfTwisted_iso_of_stratum`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory (areNaturallyEquivalent_underlyingPullback_deRhamMap)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory (CoversLocus)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B T V : ClassicalPrestack k}

/-- **Half-twisted crystals extend from a stratum** with automorphisms that they do not see. The
morphism `z` is a cover of the prestack where they are given. -/
theorem exists_pullHalfTwisted_iso_of_stratum {L : StackLine B} {S O S' O' : Set B.obj}
    (h : CutOut B S O) (h' : CutOut B S' O') {J : T.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {z : V.toBasedCategory ⥤ᵇ T.toBasedCategory} (hz : CoversLocus z Set.univ)
    (hz' : ∀ a b : V.obj, IsReduced (V.p.obj b) → Function.Bijective (z.map : (a ⟶ b) → _))
    {N : V.obj ⥤ GrpCat.{u}} {Φ : (withAutomorphisms N).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : (toWithAutomorphisms N).comp Φ ≅ z.comp J)
    [(pullbackCrystals (squareRootGerbeMap (toWithAutomorphisms N)
      (.refl ((L.pullback Φ).pullback (toWithAutomorphisms N))))).IsEquivalence]
    (hΦ : CoversLocus Φ (S ∩ O'))
    (hff : ∀ a b : (withAutomorphisms N).obj, IsReduced ((withAutomorphisms N).p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → _))
    (K : StableHomotopy (isStableCategory_halfTwisted (L.pullback J))) :
    ∃ A, ZeroOver {y | SquareRootPoint.point y ∈ O} ((ofHalfTwisted L).obj A) ∧
      Nonempty ((pullHalfTwisted J (.refl _)).obj A ≅ K) ∧
        ∀ A', ZeroOver {y | SquareRootPoint.point y ∈ O} ((ofHalfTwisted L).obj A') →
          Function.Bijective ((pullHalfTwisted J (.refl (L.pullback J))).map : (A' ⟶ A) → _) := by
  let s := toWithAutomorphisms N
  let e₀ := L.pullbackCompIso s Φ
  let F := pullbackCrystals (squareRootGerbeMap J (.refl (L.pullback J)))
  let G := pullbackCrystals (squareRootGerbeMap Φ (.refl (L.pullback Φ)))
  let Z := pullbackCrystals (squareRootGerbeMap z (sideIso e₀ (.refl (L.pullback J)) α.hom))
  let s' := pullbackCrystals (squareRootGerbeMap s (.refl ((L.pullback Φ).pullback s)))
  obtain ⟨i⟩ : Nonempty (F ⋙ Z ≅ G ⋙ s') := by
    have h₁ := areNaturallyEquivalent_underlyingPullback_deRhamMap
      (gerbeSquare e₀ (.refl (L.pullback Φ)) (𝟙 (s.comp Φ)))
    have h₂ := areNaturallyEquivalent_underlyingPullback_deRhamMap
      (gerbeSquare e₀ (.refl (L.pullback J)) α.hom)
    rw [sideIso_id] at h₁
    have hC := isStableCategory_qcoh (squareRootGerbe ((L.pullback Φ).pullback s)).deRham
    have := hC.quasicategory
    rw [pullbackCrystals_comp rfl, pullbackCrystals_comp rfl]
    exact StableHomotopy.nonempty_iso (h₂.symm.trans h₁)
  have : Z.IsEquivalence := isEquivalence_pullbackCrystals_of_coversLocus _ hz hz'
  have hG := coversLocus_squareRootGerbeMap (.refl (L.pullback Φ)) hΦ
  have hff' (a b : (squareRootGerbe (L.pullback Φ)).obj)
      (hb : IsReduced ((squareRootGerbe (L.pullback Φ)).p.obj b)) :=
    bijective_map_squareRootGerbeMap (.refl (L.pullback Φ)) (hff a.point b.point hb)
  have hS := h.preimage (squareRootGerbeProj L)
  have hS' := h'.preimage (squareRootGerbeProj L)
  let K' := s'.objPreimage (Z.obj ((ofHalfTwisted _).obj K))
  obtain ⟨A, hA, hA', ⟨j⟩⟩ := exists_hoPullback_iso_inter hS hS' hG hff' K'
  have hF (A') (h₁ : ZeroOver {y | SquareRootPoint.point y ∈ O} A') :
      Function.Bijective (F.map : (A' ⟶ A) → _) := by
    have h₂ := (Functor.FullyFaithful.map_bijective (.ofFullyFaithful s') _ _).comp
      (bijective_hoPullback_map_inter hS hS' hG hff' h₁ hA')
    refine (Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.map_bijective (.ofFullyFaithful Z) _ _) _).1 ?_
    exact (congrArg Function.Bijective (funext fun f => (NatIso.naturality_2 i f).symm)).mpr
      (((i.symm.app A').homCongr (i.symm.app A)).bijective.comp h₂)
  have j' : F.obj A ≅ (ofHalfTwisted _).obj K := Z.preimageIso
    (i.app A ≪≫ s'.mapIso j ≪≫ s'.objObjPreimageIso _)
  obtain ⟨A₁, ⟨j₁⟩, h₁, h₂⟩ := exists_halfTwisted_of_bijective J (.refl _) j' hA hF
  exact ⟨A₁, hA.of_iso j₁.symm, h₁, h₂⟩

end SatakeTheory.MainEquivalence
