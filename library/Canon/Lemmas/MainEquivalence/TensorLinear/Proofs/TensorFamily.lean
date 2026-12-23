import Canon.Lemmas.MainEquivalence.MovingDivisors.ShiftedFunctors
import Canon.Lemmas.MainEquivalence.TensorLinear.KernelTensor
import Canon.Lemmas.MainEquivalence.TensorLinear.ModuleMarks
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.ModuleKernel
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensorCouniversal
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensoredModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.PlainMaps
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Tensoring the modules of the spectral family

Tensoring with a quasi-coherent sheaf on the prestack of local systems acts on the modules of the
spectral family: it is a map of families that keeps cocartesian edges, couniversal arrows and the
colours.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensorSpectral`: the map of the spectral family.
* `SatakeTheory.MainEquivalence.exists_tensorFamily`: the map of its plain part.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory
  MonoidalCategory InfinityCat Opposite DerivedGeometry LanglandsStatement LanglandsTheory
  LanglandsTheory.FamilyTransform LanglandsStatement.HeckeActionOperad DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.SpectralFibration (dgOperations dgAlgebrasOf)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Colours

variable {W W₁ : SSet.{w}} {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{w})}
  {ω₁ : W₁ ⟶ nerve (Operation FactorisationOperad.toFinPtd.{w})}
  (α : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{w})) ω₁ ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole algebraEmbedding))

/-- The parts of operations with a colour as output do not have the module as output. -/
theorem exists_lift_keep {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{w} n) :
    ∃ l : partPoints ω₁ (σ ⋙ algebraPart) ⟶
        (sidePart outputSide (pullback.fst (nerveMap (UniversalPart.toOperation _)) ω) 1 :
          SSet.{w}),
      l ≫ (sidePart outputSide (pullback.fst _ ω) 1).ι =
        partPoints.keep algebraEmbedding α hω σ ≫ universalPoints.ofParts ω σ := by
  have ht : (partPoints.keep algebraEmbedding α hω σ ≫ universalPoints.ofParts ω σ) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫
        nerveMap (SubOperation.keep algebraEmbedding σ ⋙ UniversalPart.ofPart σ) := by
    rw [Category.assoc, universalPoints.ofParts, pullback.lift_fst, ← Category.assoc,
      partPoints.keep_fst]
    rfl
  refine ⟨SSet.Subcomplex.lift _ (range_le_fullSubcomplex _ fun x => ?_),
    SSet.Subcomplex.lift_ι _ _⟩
  refine (congrArg (fun c => outputSide.obj (nerveEquiv c)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app ht (op ⦋0⦌)) x)).trans (if_neg fun h => ?_)
  exact nomatch (slot_castAdd _).symm.trans ((slot_eq_module_iff _).2 h)

variable {B E : SSet.{w}} {β : W ⟶ B} {β₁ : W₁ ⟶ B} {U : B ⊗ NFin.{w} ⟶ E}
  (hβ : α ≫ β = pullback.snd _ _ ≫ β₁)

include hβ in
/-- A kernel that is the unit where the output is not the module is the unit at the colours. -/
theorem keep_comp_kernel {s : universalPoints ω ⟶ E}
    (hs : (sidePart outputSide (pullback.fst _ ω) 1).ι ≫ s =
      (sidePart outputSide (pullback.fst _ ω) 1).ι ≫ universalPoints.base ω β ≫ U)
    {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{w} n) :
    partPoints.keep algebraEmbedding α hω σ ≫ universalPoints.ofParts ω σ ≫ s =
      partPoints.base ω₁ β₁ (σ ⋙ algebraPart) ≫ U := by
  obtain ⟨l, hl⟩ := exists_lift_keep α hω σ
  rw [← Category.assoc, ← hl, Category.assoc, hs, reassoc_of% hl, ← partPoints.keep_base _ α hω hβ,
    ← universalPoints.ofParts_base]
  simp only [Category.assoc]

end Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Tensoring with a sheaf**, as a map of the spectral family. -/
theorem exists_tensorSpectral (A : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (Φ : spectralFamily X W ⟶ spectralFamily X W)
      (hΦ : Φ ≫ spectralFamily.proj X W = spectralFamily.proj X W),
      (∀ e, IsCoCartesianEdge (spectralFamily.proj X W) e →
        IsCoCartesianEdge (spectralFamily.proj X W) (Φ.app _ e)) ∧
      Φ ≫ spectralFamily.keepColours X W = spectralFamily.keepColours X W ∧
      ∀ (n : ℕ) {T} (_ : (qcohMonoidal hm
        (localSystemsWithTuples X W (ULift.{u} (Fin n)))).IsTensorProduct T),
        AreNaturallyEquivalent (fromTupleSheaves X W n ≫ InfinityCat.fibreMap Φ hΦ _)
          ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const
            ((underlyingPullback (forgetTuple X W (ULift.{u} (Fin n)))).app _ A)) ≫ T) ≫
              fromTupleSheaves X W n) := by
  obtain ⟨s, hs, hc, hs₁, hA⟩ := exists_moduleKernel A
  obtain ⟨τ, hτ⟩ := PointwiseTensor.exists_isUnital hm (UnitPower.section_comp_proj k)
    UnitPower.isCoCartesianEdge_section
  let K := sectionOfParts _ (dgAlgebrasOf X W) s hs fun e _ => hc e
  have hK := sectionOfParts_proj _ (dgAlgebrasOf X W) s hs fun e _ => hc e
  have hW := SpectralFibration.leftFibrations_dgPointsOver X W
  have hO := SpectralFibration.liftsAlongOutputs_localSystemPoints X W
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hm
  refine ⟨tensorSection _ _ τ hm.1 K hK, tensorSection_proj _ _ _ _ _ _,
    fun e he => isCoCartesianEdge_tensorSection τ hm.1 hs hc hW hO hpart he,
    tensorSection_keep τ hm.1 hs hc _ _ _ _ hτ (keep_comp_kernel _
      (spectralFamily.colourPoints_toOperation X W) (pullback.lift_snd _ _ _) hs₁),
    fun n T hT => equivalent_fromTupleSheaves_tensorSection τ hK (fun e => ?_) hA n hT⟩
  exact isCoCartesianEdge_of_extends hm.1 (extendsFromSpines_of_leftFibration hW hm.1 hpart)
    (extendsFromEdge_of_coCartesian hW hO hm.1 hpart (e := K.app _ e) fun x => hc _)

/-- Tensor products are pulled back to tensor products. -/
theorem equivalent_tensor_pullback {Y Z : Prestack k} (f : Y ⟶ Z) {T}
    (hT : (qcohMonoidal hm Z).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hm Y).IsTensorProduct T') {K : SSet.{u + 1}}
    (P Q : K ⟶ (QCoh Z : SSet.{u + 1})) :
    AreNaturallyEquivalent ((CartesianMonoidalCategory.lift P Q ≫ T) ≫ underlyingPullback f)
      (CartesianMonoidalCategory.lift (P ≫ underlyingPullback f) (Q ≫ underlyingPullback f) ≫
        T') := by
  obtain ⟨_, _, _, h⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (CartesianMonoidalCategory.lift P Q ≫ T))
  obtain ⟨_, _, _, h'⟩ := exists_isPointwiseTensorOf_pair hT' (areNaturallyEquivalent_refl
    (CartesianMonoidalCategory.lift (P ≫ underlyingPullback f) (Q ≫ underlyingPullback f) ≫ T'))
  have := isSymmetricMonoidal_qcohProj hm Y
  have h₁ := h.map (isSymMonFunctor_pullback hm f) (a' := ![P ≫ underlyingPullback f,
    Q ≫ underlyingPullback f]) (b' := (CartesianMonoidalCategory.lift P Q ≫ T) ≫
      underlyingPullback f) (fun i => by fin_cases i <;> rfl) rfl
  exact h₁.areNaturallyEquivalent h' fun i => areNaturallyEquivalent_refl _

attribute [local instance] quasicategory_fibre

/-- **Tensoring with a sheaf on local systems**, as a map of the family of modules. -/
theorem exists_tensorFamily [IsSmoothProjectiveCurve X.hom]
    (hX : IsPerfectArtinStack (localSystems X W))
    {j : (QCoh (localSystems X W) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X W ≫ (fibre _ _).ι) (hje : InfinityCat.IsEquivalence j)
    {T} (hT : (qcohMonoidal hm (localSystems X W)).IsTensorProduct T)
    (A : (QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (Φ : plainPart (spectralFamily.proj X W) ⟶ plainPart (spectralFamily.proj X W))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj (spectralFamily.proj X W)),
      (∀ e, IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X W)) (Φ.app _ e)) ∧
      Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X W =
        pullback.fst _ _ ≫ spectralFamily.keepColours X W ∧
      AreNaturallyEquivalent (j ≫ InfinityCat.fibreMap Φ hΦ _)
        ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const A) ≫ T) ≫ j) ∧
      KeepsCouniversalArrows hΦ := by
  obtain ⟨Θ, hΘ, hcc, hcol, hval⟩ := exists_tensorSpectral (hm := hm) A
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have sB := IsPullback.of_hasPullback (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)
  let Φ : plainPart (spectralFamily.proj X W) ⟶ plainPart (spectralFamily.proj X W) :=
    sB.lift (pullback.fst _ _ ≫ Θ) (pullback.snd _ _)
      (by rw [Category.assoc, hΘ, pullback.condition])
  have hΦ : Φ ≫ plainProj _ = plainProj _ := sB.lift_snd _ _ _
  have hΦ' : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Θ := sB.lift_fst _ _ _
  -- the modules with labels
  let D (n : ℕ) : (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      modulesOver (plainProj (spectralFamily.proj X W)) n := fromTupleSheaves X W n ≫
    (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).inv
  have hfib (n : ℕ) : InfinityCat.fibreMap Φ hΦ _ ≫
      (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).hom =
        (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).hom ≫
          InfinityCat.fibreMap Θ hΘ _ := by
    have h₁ : InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm (PlainOperator.moduleObject n)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
    have h₂ : InfinityCat.fibreMap Θ hΘ (nerveEquiv.symm (HeckeActionOperad.moduleObject n)) ≫
      (fibre _ _).ι = (fibre _ _).ι ≫ Θ := Subcomplex.lift_ι _ _
    have h₃ := plainFibreIso_hom_ι (spectralFamily.proj X W) (PlainOperator.moduleObject n)
    refine (cancel_mono (fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject n))).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hΦ').trans ?_))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Θ) h₃).symm.trans (Category.assoc _ _ _))
  have hfib' (n : ℕ) :
      (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).inv ≫
        InfinityCat.fibreMap Φ hΦ _ = InfinityCat.fibreMap Θ hΘ _ ≫
          (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).inv :=
    (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 (hfib n) |>.trans (Category.assoc _ _ _))
  have := hQ.1
  have hq : IsCoCartesianFibration (plainProj (spectralFamily.proj X W)) := hQ.of_isPullback sB
  have := hq.1
  have hM (n : ℕ) : Quasicategory (modulesOver (plainProj (spectralFamily.proj X W)) n) :=
    quasicategory_fibre _ _
  have hM₀ := hM 0
  have hD (n : ℕ) : InfinityCat.IsEquivalence (D n) := by
    have := quasicategory_fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} n).operator)
    have := (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).isIso_inv
    exact (isEquivalence_fromTupleSheaves X W n).comp (isEquivalence_of_isIso
      (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).inv)
  have hDΦ (n : ℕ) {T} (hT : (qcohMonoidal hm
      (localSystemsWithTuples X W (ULift.{u} (Fin n)))).IsTensorProduct T) :
      AreNaturallyEquivalent (D n ≫ InfinityCat.fibreMap Φ hΦ _)
        ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const
          ((underlyingPullback (forgetTuple X W (ULift.{u} (Fin n)))).app _ A)) ≫ T) ≫ D n) := by
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp ((hval n hT).comp_right
      (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject n)).inv)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hfib' n)).symm.trans
        (Category.assoc _ _ _).symm)
    · exact Category.assoc _ _ _
  -- the modules without labels
  let p₀ := underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))
  have hj₀ : j ≫ (plainFibreIso (spectralFamily.proj X W) (PlainOperator.moduleObject 0)).hom =
      p₀ ≫ fromTupleSheaves X W 0 := by
    refine ((cancel_mono (fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject 0))).ι).1 ?_).trans (fromSheaves_eq X W)
    exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (plainFibreIso_hom_ι _ _)).trans hj)
  have hjD : j = p₀ ≫ D 0 := ((Iso.eq_comp_inv _).2 hj₀).trans (Category.assoc _ _ _)
  obtain ⟨T₀, hT₀⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin 0))))
  have key : AreNaturallyEquivalent (j ≫ InfinityCat.fibreMap Φ hΦ _)
      ((CartesianMonoidalCategory.lift (𝟙 _) (SSet.const A) ≫ T) ≫ j) := by
    have h₂ := (equivalent_tensor_pullback (forgetTuple X W (ULift.{u} (Fin 0))) hT hT₀ (𝟙 _)
      (SSet.const A)).comp_right (D 0)
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp (((hDΦ 0 hT₀).comp_left p₀).trans
      ((congrArg₂ AreNaturallyEquivalent ?_ rfl).mp h₂.symm))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hjD.symm)
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hjD.symm)
    · have e (y : (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin 0))) : SSet.{u + 1}) _⦋0⦌) :
          p₀ ≫ CartesianMonoidalCategory.lift (𝟙 _) (SSet.const y) =
            CartesianMonoidalCategory.lift p₀ (SSet.const y) := by
        rw [comp_lift, Category.comp_id, SSet.comp_const]
      rw [Category.id_comp, SSet.const_comp, ← e]
      simp only [Category.assoc]
  -- adding labels
  have hp {m : ℕ} {p : modulesOver (plainProj (spectralFamily.proj X W)) 0 ⟶
      modulesOver (plainProj (spectralFamily.proj X W)) (m + 1)}
      (h : Carries (plainProj (spectralFamily.proj X W)) (x := PlainOperator.moduleObject 0)
        (y := PlainOperator.moduleObject (m + 1))
        (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0) (𝟙 _) p) :
      AreNaturallyEquivalent (j ≫ p)
        (underlyingPullback (forgetTuple X W (ULift.{u} (Fin (m + 1)))) ≫ D (m + 1)) := by
    have h₁ := h.precomp j
    rw [Category.comp_id] at h₁
    refine h₁.unique hq (.of_isPullback sB hQ (plainFibreIso_hom_ι _ _) (plainFibreIso_hom_ι _ _)
      (plainFibreIso _ _).isIso_hom ?_)
    refine (congrArg₂ (Carries (spectralFamily.proj X W) _) ?_ ?_).mp
      ((Tori.carries_fromTupleSheaves X W (PlainOperator.toHecke.map
        (X := PlainOperator.moduleObject 0) (Y := PlainOperator.moduleObject (m + 1))
          (relabelModule ⟨FinPtd.of 0, Fin.elim0⟩ Fin.elim0))).precomp p₀)
    · exact hj₀.symm
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fromTupleSheaves X W (m + 1))
        ((Prestack.underlyingPullback_comp _ _).symm.trans (congrArg underlyingPullback
          (tupleChange_forgetTuple X W _)))).trans ?_)
      refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))).symm
  refine ⟨Φ, hΦ, fun e he => ?_, by rw [reassoc_of% hΦ', hcol], key, fun m p₁ p₂ h₁ h₂ => ?_⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hQ sB _).1 ?_
    have h₂ : (pullback.fst (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke)).app _
        (Φ.app _ e) = Θ.app _ ((pullback.fst (spectralFamily.proj X W)
          (nerveMap PlainOperator.toHecke)).app _ e) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hΦ' (op ⦋1⦌)) e
    exact h₂ ▸ hcc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hQ sB e).2 he)
  · obtain ⟨T₁, hT₁⟩ := Operators.exists_tensorProduct
      (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin (m + 1)))))
    have hS (Y : Prestack k) : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
    have : (mapHo j).IsEquivalence := isEquivalence_hoFunctor_map hje
    have : (mapHo (D (m + 1))).IsEquivalence := isEquivalence_hoFunctor_map (hD (m + 1))
    have sq {B B' C C' : SSet.{u + 1}} [Quasicategory B'] [Quasicategory C] {J : B' ⟶ B}
        [(mapHo J).IsEquivalence] {D : C' ⟶ C} [(mapHo D).IsEquivalence] {P : B ⟶ C} {P' : B' ⟶ C'}
        (h : AreNaturallyEquivalent (J ≫ P) (P' ≫ D)) :
        Nonempty (mapHo P ⋙ (mapHo D).inv ≅ (mapHo J).inv ⋙ mapHo P') := by
      obtain ⟨e⟩ := h.nonempty_iso_hoFunctor
      rw [hoFunctor.map_comp, hoFunctor.map_comp] at e
      exact Functor.nonempty_square_inv (L := mapHo J) (L' := mapHo D) e
    obtain ⟨i₁⟩ := sq (hp h₁)
    obtain ⟨i₂⟩ := sq (hp h₂)
    obtain ⟨i₃⟩ := sq key
    obtain ⟨i₄⟩ := sq (hDΦ (m + 1) hT₁)
    exact (keepsCouniversal_tensor hX hT hT₁ A).of_isEquivalence _ _ _ _ i₁ i₄ i₃ i₂

end SatakeTheory.MainEquivalence
