import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.StratumImages
import Canon.Lemmas.MainEquivalence.Crystals.OpenParts
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Crystals

/-!
# Half-twisted crystals extend from open parts

A crystal on an open part of a prestack in groupoids has a direct image on the whole prestack. If it
vanishes over a second open part, so does its direct image. This also holds for half-twisted
crystals.

## Main results

* `SatakeTheory.MainEquivalence.exists_extension_of_isOpenPart`
* `SatakeTheory.MainEquivalence.exists_halfTwisted_of_bijective`
* `SatakeTheory.MainEquivalence.exists_pullHalfTwisted_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut locusPoints locusPoints_of_hom)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals extend from open parts**, and keep the property that they vanish over a second open
part. -/
theorem exists_extension_of_isOpenPart {X E : ClassicalPrestack k} {U W : ObjectProperty X.obj}
    (hU : X.IsOpenPart U) (hW : X.IsOpenPart W)
    (hX : ∀ a : X.obj, IsReduced (X.p.obj a) →
      ∃ x : X.obj, Algebra.FiniteType k (X.p.obj x) ∧ Nonempty (x ⟶ a))
    {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} (hΦ : CoversLocus Φ {a | W a})
    (hr : ∀ a, W a → a ∈ Set.range Φ.obj)
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
    {K : StableHomotopy (isStableCategory_qcoh E.deRham)} (hK : ZeroOver {e | U (Φ.obj e)} K) :
    ∃ M : StableHomotopy (isStableCategory_qcoh X.deRham), ZeroOver {a | U a} M ∧
      Nonempty ((pullbackCrystals Φ).obj M ≅ K) ∧
        ∀ A, Function.Bijective ((pullbackCrystals Φ).map : (A ⟶ M) → _) := by
  have h₀ : CutOut X Set.univ {a | Subsingleton (X.p.obj a)} := fun a _ =>
    ⟨∅, fun b φ _ => ⟨by simp, by
      rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.eq_top_iff_one, Ideal.mem_bot,
        eq_comm]
      exact subsingleton_iff_zero_eq_one.symm⟩⟩
  have h := hW.cutOut hX
  have hΦ' : CoversLocus Φ (Set.univ ∩ {a | W a}) := (Set.univ_inter _).symm ▸ hΦ
  obtain ⟨M, -, hM, ⟨i⟩⟩ := exists_hoPullback_iso_inter h₀ h hΦ' hff K
  refine ⟨M, ?_, ⟨i⟩, fun A =>
    bijective_hoPullback_map_inter h₀ h hΦ' hff zeroOver_subsingleton hM⟩
  have h₁ : ZeroOver ({a | U a} ∩ Set.range Φ.obj) M := zeroOver_pullback_iff.1 fun y hy n =>
    (forall_homologyVanishes_iff_of_hoObj_iso i y n).2 (hK y hy n)
  have hU' {a b : X.obj} (f : a ⟶ b) (_ : IsReduced (X.p.obj a)) (_ : IsReduced (X.p.obj b)) :
    a ∈ {a | U a} → b ∈ {a | U a} := hU.of_hom f
  exact (isZero_locus_iff hU').1 (isZero_of_zeroOver
    (cutOut_restrictPoints h (locusPoints {a | U a}) locusPoints_of_hom)
    ((zeroOver_locus_iff hU').2 fun y hy => hM y hy.1)
    ((zeroOver_locus_iff hU').2 fun y hy => h₁ y ⟨hy.2, hr _ hy.1⟩))

/-- **Half-twisted crystals from crystals on gerbes**, if pullback sees the maps to them. -/
theorem exists_halfTwisted_of_bijective {B T : ClassicalPrestack k} {L : StackLine B}
    {M : StackLine T} (F : T.toBasedCategory ⥤ᵇ B.toBasedCategory) (e : M.Iso (L.pullback F))
    {A : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    {K : StableHomotopy (isStableCategory_halfTwisted M)}
    (i : (pullbackCrystals (squareRootGerbeMap F e)).obj A ≅ (ofHalfTwisted M).obj K)
    {𝒪 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))}
    (hA : 𝒪 A) (h : ∀ A', 𝒪 A' →
      Function.Bijective ((pullbackCrystals (squareRootGerbeMap F e)).map : (A' ⟶ A) → _)) :
    ∃ S, Nonempty ((ofHalfTwisted L).obj S ≅ A) ∧ Nonempty ((pullHalfTwisted F e).obj S ≅ K) ∧
      ∀ A', 𝒪 ((ofHalfTwisted L).obj A') →
        Function.Bijective ((pullHalfTwisted F e).map : (A' ⟶ S) → _) := by
  obtain ⟨S, ⟨j⟩⟩ := essImage_ofHalfTwisted_of_injective F e (h A hA).1 ⟨K, ⟨i.symm⟩⟩
  let H := pullbackCrystals (squareRootGerbeMap F e)
  have hS (A') (hA' : 𝒪 A') : Function.Bijective (H.map : (A' ⟶ (ofHalfTwisted L).obj S) → _) := by
    have h₁ : (H.mapIso j).homToEquiv ∘ H.map = H.map ∘ (j.homToEquiv : (A' ⟶ _) ≃ _) :=
      funext fun f => (H.map_comp f j.hom).symm
    refine ((H.mapIso j).homToEquiv.comp_bijective _).1 ?_
    rw [h₁]
    exact (h A' hA').comp j.homToEquiv.bijective
  have h₁ := pullHalfTwisted_comp_ofHalfTwisted F e
  refine ⟨S, ⟨j⟩, ⟨(ofHalfTwisted _).preimageIso
    (eqToIso (Functor.congr_obj h₁ S) ≪≫ H.mapIso j ≪≫ i)⟩, fun A' hA' => ?_⟩
  have h₂ : Function.Bijective ((pullHalfTwisted F e ⋙ ofHalfTwisted M).map : (A' ⟶ S) → _) := by
    rw [h₁]
    exact (hS _ hA').comp
      (Functor.FullyFaithful.map_bijective (.ofFullyFaithful (ofHalfTwisted L)) A' S)
  exact (Function.Bijective.of_comp_iff' (Functor.FullyFaithful.map_bijective
    (.ofFullyFaithful (ofHalfTwisted M)) _ _) _).1 h₂

/-- **Half-twisted crystals extend from open parts**, and keep the property that they vanish over a
second open part. -/
theorem exists_pullHalfTwisted_iso {B : ClassicalPrestack k} {L : StackLine B}
    {U W : ObjectProperty B.obj} (hU : B.IsOpenPart U) (hW : B.IsOpenPart W)
    (hX : ∀ a : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj a) →
      ∃ x : (squareRootGerbe L).obj,
        Algebra.FiniteType k ((squareRootGerbe L).p.obj x) ∧ Nonempty (x ⟶ a))
    {K : StableHomotopy (isStableCategory_halfTwisted (L.pullback (restrictPointsι B W hW.of_hom)))}
    (hK : ZeroOver {y | U ((restrictPointsι B W hW.of_hom).obj (SquareRootPoint.point y))}
      ((ofHalfTwisted _).obj K)) :
    ∃ S, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj S) ∧
      Nonempty ((pullHalfTwisted (restrictPointsι B W hW.of_hom) (.refl _)).obj S ≅ K) ∧
        ∀ A, Function.Bijective ((pullHalfTwisted (restrictPointsι B W hW.of_hom)
          (.refl (L.pullback (restrictPointsι B W hW.of_hom)))).map : (A ⟶ S) → _) := by
  let ι := restrictPointsι B W hW.of_hom
  have hr (y : (squareRootGerbe L).obj) (hy : W (SquareRootPoint.point y)) :
      y ∈ Set.range (squareRootGerbeMap ι (.refl (L.pullback ι))).obj :=
    ⟨({ y with point := ⟨y.point, hy⟩ } : SquareRootPoint (L.pullback ι)), rfl⟩
  obtain ⟨M, hM, ⟨i⟩, h⟩ := exists_extension_of_isOpenPart (hU.squareRootGerbe L)
    (hW.squareRootGerbe L) hX (Φ := squareRootGerbeMap ι (.refl _))
    (coversLocus_squareRootGerbeMap (.refl _) (coversLocus_restrictPointsι _)) hr
    (fun a b _ => bijective_map_squareRootGerbeMap _
      ⟨fun _ _ h => W.hom_ext h, fun f => ⟨W.homMk f, rfl⟩⟩) hK
  obtain ⟨S, ⟨j⟩, h₁, h₂⟩ := exists_halfTwisted_of_bijective (𝒪 := ⊤) ι (.refl _) i trivial
    fun A _ => h A
  exact ⟨S, hM.of_iso j.symm, h₁, fun A => h₂ A trivial⟩

end SatakeTheory.MainEquivalence

end
