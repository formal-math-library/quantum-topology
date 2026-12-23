import Canon.Lemmas.MainEquivalence.Action.KernelParts
import Canon.Lemmas.MainEquivalence.Action.PartFunctors
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators
import Canon.Lemmas.MainEquivalence.Action.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FieldBundles
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ConstantPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main

/-!
# Fibres of half-twisted crystals at local systems over fields

A left adjoint of a Langlands functor takes the direct image of a sheaf from the spectrum of a field
to a half-twisted crystal.  At a point of the curve the values of representations on this crystal
are finite sums of copies of the crystal, and the same holds for the parts in the kernel of another
Langlands functor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hoActionAtPoint_parts_iso`: parts in the kernel of a functor
  with labels.
* `SatakeTheory.MainEquivalence.isSumOfCopies_parts`: fibres at points over fields.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral SatakeTheory.CoarseFunctor Limits CategoryTheory.Triangulated
  Preadditive
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : HopfAlgebra.IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {hS : IsSatakeMap P Pd η S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS.1 hG b) (x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X))
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hcc : SSet.PreservesSmallColimits.{u} c)
  {c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc : IsLabelledFunctor hS.1 hG c c₁)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map _ _ c)

include hH hL hGd hη hb hcc hc adj

/-- **Parts in the kernel** of a functor with labels commute with the values of dualisable
colours. -/
theorem nonempty_hoActionAtPoint_parts_iso {ℓ : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {u : 𝟭 (HoHalfTwisted L) ⟶ ℓ}
    (hu : IsLocalisation (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).kernel.leftOrthogonal u)
    {w : SheafClasses BG} (hw : w ∈ bundleClasses BG)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) w) :
    Nonempty (hoActionAtPoint b x O ⋙ ℓ ≅ ℓ ⋙ hoActionAtPoint b x O) := by
  have : Algebra.Smooth k Hd := hGd.1
  let hD := isStableCategory_halfTwisted L
  let hA := isStableCategory_qcoh (localSystems X BG)
  have hAc := (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη).2.1
  have hD₁ : SSet.IsCocomplete.{u} (halfTwisted L : SSet.{u + 1}) :=
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hH L hL).2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hA) hAc.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hA) hcc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD) (hD := hA) hD₁ hcc
  obtain ⟨-, ι, G, hGc, hG₀⟩ := StableHomotopy.hasCompactGenerators (hC := hA) hAc
  obtain ⟨_, -⟩ := StableHomotopy.hasCompactGenerators (hC := hD)
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hH L hL)
  have hF := preservesSmallColimits_actionAtPoint (hS := hS.1) x O hH hb
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hD) hF
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD) (hD := hD) hD₁ hF
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  let s := prod.lift (𝟙 (localSystems X BG)) (toPoint _ ≫ z)
  have hs : s ≫ forgetTuple X BG (Labels.{u} 0) = 𝟙 _ := prod.lift_fst _ _
  have hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z := prod.lift_snd _ _
  obtain ⟨i⟩ := hc.nonempty_hoActionAtPoint_comp_iso hH (hS := hS) hb (hz _) hs hs' O
  obtain ⟨_, -, ⟨a⟩⟩ := exists_adjunction_bundle (pullbackClass_mem_bundleClasses
    (s ≫ restrictToTuple X BG _) (hO ▸ pullbackClass_mem_bundleClasses _ hw))
  obtain ⟨-, V, A, ⟨_⟩, rfl, -⟩ := hw
  obtain ⟨j⟩ := hc.nonempty_comp_hoActionAtPoint_iso hH (hS := hS) hb (hz _) hs hs' V A hO adj
  let τ : StableHomotopy hA ⥤ StableHomotopy hA :=
    Tori.tensorClass (pullbackClass (s ≫ restrictToTuple X BG _) (sheafClass O))
  have : τ.IsLeftAdjoint := ⟨_, ⟨a⟩⟩
  exact nonempty_kernelPart_iso.{u} adj hGc hG₀ adj hu hu _ (τ := τ) i j.symm

/-- **Fibres at points over fields**: on the parts of the values of a left adjoint at direct images
from the spectrum of a field, the values of vector bundles are finite sums of copies of the
identity. -/
theorem isSumOfCopies_parts {ℓ : HoHalfTwisted L ⥤ HoHalfTwisted L} [ℓ.Additive]
    {u : 𝟭 (HoHalfTwisted L) ⟶ ℓ}
    (hu : IsLocalisation (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).kernel.leftOrthogonal u)
    {w : SheafClasses BG} (hw : w ∈ bundleClasses BG)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) w)
    {c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    {c₁' : (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X BG (Labels.{u} 0))} (hc' : IsLabelledFunctor hS.1 hG c' c₁')
    {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    [e'.Additive] (adj' : e' ⊣ StableHomotopy.map _ _ c')
    {T : Prestack k} {v : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    (hT : ∀ f : unitObject T ⟶ unitObject T, f ≠ 0 → IsIso f) {σ : T ⟶ localSystems X BG}
    {G : StableHomotopy (isStableCategory_qcoh T) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (adjσ : hoPull σ ⊣ G) :
    IsSumOfCopies ((G ⋙ e') ⋙ ℓ) (((G ⋙ e') ⋙ ℓ) ⋙ hoActionAtPoint b x O) := by
  have := adjσ.right_adjoint_additive
  obtain ⟨i⟩ := nonempty_hoActionAtPoint_parts_iso hH hL hGd hη (hS := hS) hb x hcc hc adj hu hw hO
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  let s := prod.lift (𝟙 (localSystems X BG)) (toPoint _ ≫ z)
  have hs : s ≫ forgetTuple X BG (Labels.{u} 0) = 𝟙 _ := prod.lift_fst _ _
  have hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z := prod.lift_snd _ _
  have hw' := pullbackClass_mem_bundleClasses (s ≫ restrictToTuple X BG _)
    (hO ▸ pullbackClass_mem_bundleClasses _ hw)
  obtain ⟨-, V, A, ⟨_⟩, rfl, -⟩ := hw
  obtain ⟨j⟩ := hc'.nonempty_comp_hoActionAtPoint_iso hH (hS := hS) hb (hz _) hs hs' V A hO adj'
  obtain ⟨l⟩ := nonempty_rightAdjoint_tensorClass_iso adjσ hw'
  exact (isSumOfCopies_tensorClass hv hT (pullbackClass_mem_bundleClasses σ hw')).comp_functor _
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (G ⋙ e') i.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G j ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight l e' ≪≫ Functor.associator _ _ _) ℓ ≪≫ Functor.associator _ _ _)

end SatakeTheory.MainEquivalence

end
