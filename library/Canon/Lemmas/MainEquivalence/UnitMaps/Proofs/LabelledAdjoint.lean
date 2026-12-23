import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Action.Proofs.ColourValues
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# The left adjoint of a Langlands functor with labels

The left adjoint `e` of a Langlands functor has a companion `e₁` on the stack of local systems with
labelled points of the curve.  It is compatible with the values of representations at the points,
and it carries the product of an inverse image with a crystal to a value of `e`.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelledLeftAdjoint`: this companion.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsSpectral LanglandsStatement
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

include hG hS in
/-- **The left adjoint of a Langlands functor with labels**: it is compatible with the values of
representations, and with products with crystals. -/
theorem exists_labelledLeftAdjoint (hL : IsDetLine L) (hη : IsClassifyingStack k Hd η)
    (hLS : IsPerfectArtinStack (localSystems X BG)) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c)
    (m : ℕ) :
    ∃ (c₁ : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
        QCoh (localSystemsWithTuples X BG (Labels.{u} m)))
      (e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} m))) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))))
      (_ : e₁ ⊣ StableHomotopy.map _ _ c₁),
      AreNaturallyEquivalent (halfTwistedFst L _ ≫ c₁)
        (c ≫ underlyingPullback (forgetTuple X BG (Labels.{u} m))) ∧
      (∀ (j : Labels.{u} m) (V V' : sheafColours BG) (_ : ExactPairing V V'), ∃ F,
        Nonempty (tensorClass (pullbackClass (valueAtPoint X BG j) (toSkeleton V)) ⋙ e₁ ≅
          e₁ ⋙ F)) ∧
      ∀ n : SheafClasses (tuplesDeRham X (Labels.{u} m)), ∃ F,
        Nonempty (sheafPullback (forgetTuple X BG (Labels.{u} m)) ⋙
          tensorClass (pullbackClass (withTuplesTuple X BG (Labels.{u} m)) n) ⋙ e₁ ≅ e ⋙ F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨hL', hG'⟩ := leftFibrations_chains (X := X) hG
  replace hG' := hG' L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG' hL' hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hG' hL' hA)
  obtain ⟨c₁, hc₁⟩ := exists_labelledFunctor hG hS hLS hc' (hχ := hχ) hG' m
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (rootedTuples L (m + 1)).deRham)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X BG (Labels.{u} m)))
  obtain ⟨E, hE, -⟩ := exists_exteriorPairs (L := L) (ι := Labels.{u} m) hT
  obtain ⟨e₁, adj₁, ⟨κ⟩⟩ := _root_.MainEquivalence.exists_leftAdjoint_tuples hG hL hLS hT hE hT' hc
    hc₁.preservesSmallColimits (hc₁.areNaturallyEquivalent_exterior hS.2.1 hU hL' hA hT hE hT') adj
  refine ⟨c₁, e₁, adj₁, hc₁.halfTwistedFst_comp, fun j V V' _ => ?_, fun n => ?_⟩
  · obtain ⟨O₁, hO₁⟩ := exists_sheafClass_eq (pullbackClass (entryValue X BG j) (toSkeleton V))
    obtain ⟨v, hv⟩ := exists_isSheafAction hS.1 hG' hL' hA O₁
    have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
        {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
        (hO : sheafClass O = 1) (N) := isAction_of_sheafClass_eq_one hG' hL' hG hS hA e N hO
    obtain ⟨i⟩ := hc₁.nonempty_tensorClass_comp_iso hv hG hone j V V' hO₁ adj₁
    rw [hO₁, pullbackClass_pullbackClass] at i
    exact ⟨_, ⟨i⟩⟩
  · obtain ⟨N, rfl⟩ := exists_sheafClass_eq n
    let N' := (underlyingPullback (withTuplesTuple X BG (Labels.{u} m))).app _ N
    have h := Operators.areNaturallyEquivalent_tensor_comm hT' (SSet.const N')
      (underlyingPullback (forgetTuple X BG (Labels.{u} m)))
    obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _) h
    obtain ⟨j⟩ := nonempty_twist_iso_tensorClass hm hT' N'
    have e₁ : StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (CartesianMonoidalCategory.lift (underlyingPullback (forgetTuple X BG (Labels.{u} m)))
          (SSet.const N') ≫ T') =
            sheafPullback (forgetTuple X BG (Labels.{u} m)) ⋙ twist T' N' := by
      refine Eq.trans (congrArg _ ?_) (StableHomotopy.map_comp (hD := isStableCategory_qcoh _)
        (underlyingPullback (forgetTuple X BG (Labels.{u} m)))
          (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const N') ≫ T'))
      rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    have e₂ : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (isStableCategory_qcoh _) (_root_.MainEquivalence.exteriorSheaves T')).obj (hoObj N) =
          StableHomotopy.map _ _ (CartesianMonoidalCategory.lift (SSet.const N')
            (underlyingPullback (forgetTuple X BG (Labels.{u} m))) ≫ T') := by
      refine (StableHomotopy.map₂_obj _ _).trans (congrArg _ ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T') ?_)
      rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp, Category.id_comp]
      rfl
    rw [pullbackClass_sheafClass]
    exact ⟨_, ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ j.symm ≪≫ eqToIso e₁.symm ≪≫
      i.symm ≪≫ eqToIso e₂.symm) _ ≪≫ κ.app (hoObj N)⟩⟩

end SatakeTheory.MainEquivalence
