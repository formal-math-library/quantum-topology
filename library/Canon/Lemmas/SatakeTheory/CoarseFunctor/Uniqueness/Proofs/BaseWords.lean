import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.BaseColours

/-!
# Words of base colours

Crystals on tuples of points, as base colours, act on colours with the same labels.  After an
equivalence of the colours with the monoidal category of sheaves on the spread prestack this is the
tensor product with the pullbacks of the crystals.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_wordAction_base_iso`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet InfinityCat.Operators
  LanglandsSpectral SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

open Functor

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {hr : IsTensored q r o T} {𝒢 ℋ M : Type*} [Category* 𝒢]
  [Category* ℋ] [Category* M] [MonoidalCategory M] {w : ℋ ⥤ Word q o T} {κ : 𝒢 ⥤ M} {κ' : ℋ ⥤ M}

/-- **Words that act by tensor products** on the objects of a category do so on all objects, if each
is equivalent to one of these. -/
theorem nonempty_wordAction_tensor_iso {J : 𝒢 ⥤ (r ⋙ q).Fiber o} [J.IsEquivalence]
    {Φ : (r ⋙ q).Fiber o ⥤ M} (e : J ⋙ Φ ≅ κ) {C : Type*} [Category* C] {Q : ℋ × 𝒢 ⥤ C} {F : C ⥤ M}
    {S N : C ⥤ 𝒢} (hF : Q ⋙ F = CategoryTheory.Prod.fst _ _ ⋙ κ')
    (hS : Q ⋙ S = CategoryTheory.Prod.snd _ _) (i : (Q ⋙ N) ⋙ J ≅ wordAction hr w J)
    (j : (S ⋙ κ).prod' F ⋙ tensor M ≅ N ⋙ κ) :
    Nonempty (wordAction hr w (𝟭 _) ⋙ Φ ≅
      CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ' ⋙ tensor M) :=
  let c : J.inv ⋙ κ ≅ Φ :=
    isoWhiskerLeft J.inv e.symm ≪≫ isoWhiskerRight J.asEquivalence.counitIso Φ ≪≫ Φ.leftUnitor
  let a : Q ⋙ (S ⋙ κ).prod' F ≅ CategoryTheory.Prod.swap _ _ ⋙ κ.prod κ' :=
    eqToIso (congrArg₂ (fun F S => (S ⋙ κ).prod' F) hF hS)
  ⟨(isoWhiskerRight (isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 ℋ)) J.asEquivalence.counitIso)
      (wordAction hr w (𝟭 _))) Φ).symm ≪≫ isoWhiskerLeft ((𝟭 ℋ).prod J.inv)
        (isoWhiskerRight i.symm Φ ≪≫ isoWhiskerLeft (Q ⋙ N) e ≪≫ isoWhiskerLeft Q j.symm ≪≫
          isoWhiskerRight a (tensor M)) ≪≫ isoWhiskerLeft (CategoryTheory.Prod.swap _ _)
            (isoWhiskerRight (NatIso.prod c (Iso.refl κ')) (tensor M))⟩

end

open LabelledOperator ModuleFibre ColourEmbedding

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
    (mapHo Y.keptMap) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (SatakeTheory.withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  (ht' : ForgetsColours m (toModuleAlone (labelled (baseColour.{u + 1} m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
      (nerveEquiv.symm (labelled (SatakeTheory.withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {P' : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (relabelledProj (representationFamily.proj X B))
      (nerveEquiv.symm (labelled (baseColour m) m))}
  (hP' : P' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = crystalColour X B m ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

include hP' hJ

/-- **Words of crystals**, as base colours, act on sheaves by tensor products. -/
theorem nonempty_wordAction_base_iso [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T}
    (hT : (qcohMonoidal hm (spreadPrestack X B (Labels.{u} m))).IsTensorProduct T) :
    Nonempty ((hoPair _ _ ⋙ mapHo (lift (snd _ _) (fst _ _ ≫
        underlyingPullback (spreadProj X B (Labels.{u} m))) ≫ T)) ⋙ mapHo J ⋙ fibreHoAt _ _ _ ≅
      wordAction (o := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hten
        ((mapHo P' ⋙ fibreToFiber _ _) ⋙ fibreWord (actBase m) ht')
          (mapHo J ⋙ fibreHoAt _ _ _)) := by
  have hR := isCoCartesianFibration_representationFamily X B
  let C := (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1})
  let C' := (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})
  have : Quasicategory C := quasicategory_qcoh _
  have : Quasicategory C' := quasicategory_qcoh _
  let p := relabelledProj (representationFamily.proj X B)
  have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _) hR
  have hrp : IsCoCartesianFibration (Y.keptMap ≫ p) :=
    Y.keptMap_comp.symm ▸ .of_isPullback (.of_hasPullback _ _) hR
  obtain ⟨_, _, _, hN⟩ := exists_isPointwiseTensorOf_pair hT (areNaturallyEquivalent_refl
    (lift (snd C' C) (fst C' C ≫ underlyingPullback (spreadProj X B (Labels.{u} m))) ≫ T))
  obtain ⟨w, hw, hforget, hact⟩ := exists_actedColour Y hN.isTensorOfSheaves rfl hP' hJ
  obtain ⟨i⟩ := nonempty_wordAction_iso hp.1 hrp.1 hten ht' hw hforget hact
  exact ⟨eqToIso (congrArg (hoPair _ _ ⋙ · ⋙ fibreHoAt _ _ _) (mapHo_comp _ J).symm) ≪≫ i⟩

include hP

/-- **Colours and crystals act on colours by tensor products.** -/
theorem exists_wordAction_base_iso :
    ∃ Φ : (mapHo Y.keptMap ⋙ indexFunctor (relabelledProj (representationFamily.proj X B))).Fiber
          (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) ⥤ sheafColours (spreadPrestack X B (Labels.{u} m)),
      Φ.IsEquivalence ∧ Nonempty ((mapHo J ⋙ fibreHoAt _ _ _) ⋙ Φ ≅ toSheafColours _) ∧
        Nonempty (wordAction hten ((mapHo P ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht) (𝟭 _) ⋙ Φ ≅
            CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (toSheafColours _) ⋙ tensor _) ∧
        Nonempty (wordAction hten ((mapHo P' ⋙ fibreToFiber _ _) ⋙
          fibreWord (actBase m) ht') (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod
            (sheafPullback (spreadProj X B (Labels.{u} m)) ⋙ toSheafColours _) ⋙ tensor _) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Φ, hΦ, ⟨e⟩, ⟨β⟩⟩ := exists_wordAction_colours_iso Y hten ht hP hJ
  refine ⟨Φ, hΦ, ⟨e⟩, ⟨β⟩, ?_⟩
  let C := (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1})
  let C' := (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})
  let p := relabelledProj (representationFamily.proj X B)
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) (spreadPrestack X B (Labels.{u} m)))
  let p' := underlyingPullback (spreadProj X B (Labels.{u} m))
  obtain ⟨i⟩ := nonempty_wordAction_base_iso Y hten ht' hP' hJ hT
  obtain ⟨j⟩ := nonempty_tensor_families_iso hT (snd C' C) (fst C' C ≫ p')
  let 𝒥 : ((truncation 2).obj C).HomotopyCategory ⥤
      (mapHo Y.keptMap ⋙ indexFunctor p).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) :=
    mapHo J ⋙ fibreHoAt p Y.keptMap _
  let U := toSheafColours (spreadPrestack X B (Labels.{u} m))
  have : (𝒥 ⋙ Φ).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ e.symm (isEquivalence_underlyingToColours _)
  have : 𝒥.IsEquivalence := Functor.isEquivalence_of_comp_right 𝒥 Φ
  have hF : hoPair C' C ⋙ mapHo (fst C' C ≫ p') ⋙ U =
      CategoryTheory.Prod.fst _ _ ⋙ mapHo p' ⋙ U := by
    rw [mapHo_comp, Functor.assoc, ← Functor.assoc, hoPair_comp_fst]
  exact nonempty_wordAction_tensor_iso (J := 𝒥) (κ' := mapHo p' ⋙ U) e hF
    (hoPair_comp_snd C' C) i j

end SatakeTheory.CoarseFunctor
