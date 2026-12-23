import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RepresentationSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SumBounds
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FactorFibres

/-!
# Representations with simple values

A Satake functor takes the representations of the dual group to crystals on the affine Grassmannian
at a point of the curve, and sums to sums.  So a representation whose crystal at one point is the
simple one of a weight is irreducible of this highest weight.

## Main results

* `SatakeTheory.MainEquivalence.exists_representationCrystals`: the crystals at a point.
* `SatakeTheory.MainEquivalence.exists_simple_of_isSimpleOfWeightAt`: simple crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral
  ClassicalLanglands SatakeTheory.CoarseFunctor SatakeTheory.LocalHecke
open LanglandsTheory.RanTuples (Labels)

/-- If a functor takes a finite sum to an object without summands other than itself, and its
summands not to zero, then the sum has one summand. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.exists_iso {C D : Type*} [Category* C]
    [Preadditive C] [Category* D] [HasZeroMorphisms D] {J : Type*} [Finite J] {W : J → C}
    {b : Bicone W} (hb : b.IsBilimit) {K : C ⥤ D} [K.PreservesZeroMorphisms]
    (h₀ : ¬ IsZero (K.obj b.pt)) (hW : ∀ j, ¬ IsZero (K.obj (W j)))
    (h : ∀ {Y : D} (r : Retract Y (K.obj b.pt)), ¬ IsZero Y → IsIso r.i) :
    ∃ j, Nonempty (W j ≅ b.pt) := by
  have := Fintype.ofFinite J
  have hb' := IsBilimit.total hb
  obtain hJ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
  · rw [Finset.univ_eq_empty, Finset.sum_empty] at hb'
    exact (h₀ (K.map_isZero ((IsZero.iff_id_eq_zero _).2 hb'.symm))).elim
  have hj : ∀ i, i = j := fun i => by_contra fun hij => by
    have := h ⟨K.map (b.ι j), K.map (b.π j), by simp [← K.map_comp]⟩ (hW j)
    have h₁ : K.map (b.ι j) ≫ K.map (b.π i) = 0 := by
      rw [← K.map_comp, bicone_ι_π_ne b (Ne.symm hij), K.map_zero]
    have h₂ : K.map (b.π i) = 0 := (cancel_epi (K.map (b.ι j))).1 (h₁.trans comp_zero.symm)
    refine hW i ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← K.map_id, ← bicone_ι_π_self b i, K.map_comp, h₂, comp_zero]
  rw [Finset.sum_eq_single j (fun i _ hi => (hi (hj i)).elim) (by simp)] at hb'
  exact ⟨j, ⟨⟨b.ι j, b.π j, bicone_ι_π_self b j, hb'⟩⟩⟩

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- A retract of a simple perverse crystal is the whole crystal or zero. -/
theorem isIso_i_iff_of_isSimplePerverse {X : ClassicalPrestack k}
    {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (hF : IsSimplePerverse X F)
    {Y Z : StableHomotopy (isStableCategory_qcoh X.deRham)} (i : Z ≅ hoObj F) (r : Retract Y Z) :
    IsIso r.i ↔ ¬ IsZero Y := by
  have hZ : IsSimplePerverse X Z.as.as := isSimplePerverse_of_iso i hF
  exact (hZ.2 Y.as.as (isPerverse_of_retract r hZ.1) r.i fun _ _ _ _ => (cancel_mono r.i).1).trans
    (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh _)).not

include hH in
/-- **The crystals at a point of the curve of the values** on sheaves over one label, as a functor
that keeps finite sums. -/
theorem exists_valuesAt (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ Φ : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))) ⥤
        StableHomotopy (isStableCategory_qcoh (grassmannianGerbeAt (H := H) x).deRham),
      PreservesFiniteCoproducts Φ ∧ ∀ O, ∃ hM, Nonempty (Φ.obj (hoObj O) ≅
        hoObj (fibreRestriction ((S ≫ (automorphicFamily k H X).ι).app _
          ((fromSpreadSheaves X BG 0).app _ O).1) hM x)) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have := fun Z : Prestack k => (isStableCategory_qcoh Z).quasicategory
  obtain ⟨h, -, hc⟩ := hS
  let s := nerveEquiv.symm (RanTuples.wholeObj.{u} 0)
  have := quasicategory_fibre (representationFamily.proj X BG) s
  let F := fromSpreadSheaves X BG 0 ≫ fibreMap S h s ≫ fibreMap (automorphicFamily k H X).ι
    (show _ ≫ localProjection k H X = automorphicFamily.proj k H X from rfl) s
  have hF : SSet.PreservesSmallColimits.{u} F := PresentableObj.preservesSmallColimits_comp
    (isEquivalence_fromSpreadSheaves X BG 0).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp (hc s)
      (preservesSmallColimits_automorphicFamily_ι hH s))
  have hFG : SSet.PreservesSmallColimits.{u} (F ≫ fibreCrystal hL hH x) :=
    PresentableObj.preservesSmallColimits_comp hF (preservesSmallColimits_fibreCrystal hL hH x)
  refine ⟨StableHomotopy.map _ _ (F ≫ fibreCrystal hL hH x),
    preservesFiniteCoproducts_of_small (FurtherTheory.StableHomotopy.preservesCoproducts
      (isCocomplete_qcoh _) hFG), fun O => ?_⟩
  have hM := (vertex_mem_fibre_iff _ _ _).1 (F.app _ O).2
  exact ⟨hM, (nonempty_iso_fibreCrystal hL hH x (F.app _ O) hM).map Iso.symm⟩

include hH in
/-- **The crystals at a point of the curve of the values on representations**, as a functor that
keeps finite sums. -/
theorem exists_representationCrystals {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η) (hS : PreservesValuesAndColimits
      (representationFamily.proj X BG) (automorphicFamily.proj k H X) S)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ K : FDComod.{u, u} k Hd ⥤
        StableHomotopy (isStableCategory_qcoh (grassmannianGerbeAt (H := H) x).deRham),
      PreservesFiniteCoproducts K ∧ ∀ {W : FDComod.{u, u} k Hd} {c : SheafClasses BG}
        {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌},
        IsRepresentationClass η (degreeZero W) c →
          sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c → ∃ hM, Nonempty (K.obj W ≅
            hoObj (fibreRestriction ((S ≫ (automorphicFamily k H X).ι).app _
              ((fromSpreadSheaves X BG 0).app _ O).1) hM x)) := by
  obtain ⟨Ψ, _, hΨ⟩ := exists_representationSheaves hη
  obtain ⟨Φ, _, hΦ⟩ := exists_valuesAt hH hS x
  let Q := StableHomotopy.map (isStableCategory_qcoh BG)
    (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))
    (underlyingPullback (Tori.entryValue X BG ⟨0⟩))
  have : PreservesFiniteCoproducts Q := preservesFiniteCoproducts_of_small
    (FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh BG)
      (preservesSmallColimits_underlyingPullback_field _))
  have := comp_preservesFiniteCoproducts Q Φ
  refine ⟨Ψ ⋙ Q ⋙ Φ, comp_preservesFiniteCoproducts _ _, fun {W c O} hc hO => ?_⟩
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨i⟩ := hΨ W M hc
  rw [pullbackClass_sheafClass, sheafClass_eq_iff] at hO
  obtain ⟨j⟩ := hO
  obtain ⟨hM, ⟨e⟩⟩ := hΦ O
  exact ⟨hM, ⟨Φ.mapIso (Q.mapIso i ≪≫ j.symm) ≪≫ e⟩⟩

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (hHd : HopfAlgebra.IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P Pd η S)

include hH hHd hη hS in
/-- **Representations with simple values**: a representation whose crystal at one point is simple of
weight `l` is irreducible of highest weight `l`. -/
theorem exists_simple_of_isSimpleOfWeightAt (O : RepresentationSheaf X η)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} {l : Λ →+ ℤ}
    (hl : ∀ hM, IsSimpleOfWeightAt P ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM x l) :
    ∃ (V : FDComod.{u, u} k Hd) (μ : Module.Dual ℤ Λ), Simple V ∧ Pd.IsHighestWeight V μ ∧
      μ.toAddMonoidHom = l ∧ IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V)
        ((fromSpreadSheaves X BG 0).app _ O.1).1 := by
  have : Algebra.Smooth k Hd := hHd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨V, d, hd, hO⟩ := O.2
  obtain ⟨hss, hhw, -⟩ := representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hHd Pd
  obtain ⟨K, _, hK⟩ := exists_representationCrystals hH hη hS.1 x
  obtain ⟨hM, ⟨e₀⟩⟩ := hK hd hO
  obtain ⟨n, W, B, hW, ⟨hB⟩, ⟨e⟩⟩ := hss.isSemisimpleObject V
  obtain ⟨d', hd', -⟩ := exists_isRepresentationClass hη
  have hz (j : Fin n) : ¬ IsZero (K.obj (W j)) := by
    obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ := hhw (W j) (hW j)
    obtain ⟨M, hM⟩ : ∃ M : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass M = pullbackClass (Tori.entryValue X BG ⟨0⟩) (d' (degreeZero (W j))) :=
        exists_sheafClass_eq _
    obtain ⟨hM', ⟨i⟩⟩ := hK (hd' _) hM
    have h := hS.2.2.2.1 (W j) μ _ (hW j) hμ (isGivenByRepresentation_ofComodule (hd' _) hM) hM' x
    exact (isIso_i_iff_of_isSimplePerverse h.2.1 i (.refl _)).1 (.id _)
  have h₀ {Y} (r : Retract Y (K.obj B.pt)) : IsIso r.i ↔ ¬ IsZero Y :=
    isIso_i_iff_of_isSimplePerverse (hl hM).2.1 (K.mapIso e.symm ≪≫ e₀) r
  obtain ⟨j, ⟨i⟩⟩ := hB.exists_iso (K := K) ((h₀ (.refl _)).1 (.id _)) hz fun r => (h₀ r).2
  have hV : Simple V := Simple.of_iso (e ≪≫ i.symm)
  obtain ⟨-, ⟨μ, hμ, -⟩, -⟩ := hhw V hV
  have hO' := isGivenByRepresentation_ofComodule hd hO
  refine ⟨V, μ, hV, hμ, ?_, hO'⟩
  have h := hS.2.2.2.1 V μ _ hV hμ hO' hM x
  let _ := P.dominanceOrder hH
  exact le_antisymm (dominanceLE_of_valueVanishes hH h (hl hM) fun _ _ _ h => h)
    (dominanceLE_of_valueVanishes hH (hl hM) h fun _ _ _ h => h)

end SatakeTheory.MainEquivalence

end
