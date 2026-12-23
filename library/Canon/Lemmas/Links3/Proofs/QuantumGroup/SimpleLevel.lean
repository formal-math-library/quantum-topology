/-
The category of a simple Lie algebra at a level.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelRoot
import Canon.Bridge.Proofs.QuantumGroup.RibbonTransfer
import Canon.Lemmas.Links3.Proofs.RootSystem.ModularOrder
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.Ribbon.Trace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.Structure
import Canon.Published3.QuantumGroup.LevelCategory

/-!
# The category of a simple Lie algebra at a level

At a level `k` the proofs take the tilting modules of Lusztig's quantum group at `exp (π i / ℓ)`,
`ℓ = m (k + h^∨)`, with the braiding and the twist of the R-matrix, modulo negligible morphisms, and
say that a ribbon category is the part of this quotient with weights in a set `Λ`.  The official
notion starts from the representations of the restricted quantum group.  The two quotients are
equivalent, with their braidings and twists, and the weights of the objects correspond, so the two
notions agree for every lattice `Λ`.

## Main results

* `Published3.Links.SimpleLevel.exists_functor`: the equivalence of the two quotients.
* `Published3.Links.SimpleLevel.isLevelCategory_iff`: the agreement.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting
open Canon (NegligibleQuotient RibbonCategory)
open Canon.LusztigSpecialisation (tiltingModules weightsIn IsRMatrixCommutor
  IsInverseRibbonAction)

namespace Published3.Links.SimpleLevel

attribute [local instance] Canon.DualClosed.rightRigidCategory

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

section Quotient

variable {s : ℂˣ} [(tiltingModules C.toOther (s ^ C.index)).IsMonoidal]
  [Canon.IsClosedUnderRightDuals (tiltingModules C.toOther (s ^ C.index))]
  [BraidedCategory (tiltingModules C.toOther (s ^ C.index)).FullSubcategory]
  [RibbonCategory (tiltingModules C.toOther (s ^ C.index)).FullSubcategory]

/-- For the braiding and the twist of the R-matrix, the quotient of the tilting modules by their
negligible morphisms is equivalent to the quotient of the proofs.  The equivalence keeps the
spaces.  The class of the tilting modules enters as a class equal to it. -/
theorem exists_functor_quotient (hd : ∃ i, C.d i = 1) {w : List I} (hw : C.IsLongestWord w)
    (hβ : ∀ X Y : (tiltingModules C.toOther (s ^ C.index)).FullSubcategory,
      IsRMatrixCommutor C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom)
    (hθ : ∀ X : (tiltingModules C.toOther (s ^ C.index)).FullSubcategory,
      IsInverseRibbonAction C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X.obj (RibbonCategory.twist X).hom.hom.hom.hom.hom)
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))))
    [P.IsMonoidal] (hP : P = isTilting C (s ^ C.index)) (J : TensorIdeal ℂ P.FullSubcategory)
    (hJ : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho) (f ≫ g).hom.1 = 0)
    [b : BraidedCategory J.Quotient] {Θ : 𝟭 J.Quotient ≅ 𝟭 J.Quotient}
    (hΘ : ∀ X Y : P.FullSubcategory,
      (∃ c : X ⊗ Y ⟶ Y ⊗ X, c.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
        (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj Y)).hom = J.quotientFunctor.map c) ∧
      ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
        Θ.hom.app (J.quotientFunctor.obj X) = J.quotientFunctor.map t) :
    ∃ (Ψ : J.Quotient ⥤
        NegligibleQuotient (tiltingModules C.toOther (s ^ C.index)).FullSubcategory)
      (_ : Ψ.Braided), Ψ.IsEquivalence ∧ Ψ.Additive ∧ Ψ.Linear ℂ ∧
      (∀ X, Ψ.map (Θ.hom.app X) = (RibbonCategory.twist (Ψ.obj X)).hom) ∧
      ∀ X : P.FullSubcategory, ∃ h, Ψ.obj (J.quotientFunctor.obj X) =
        (NegligibleQuotient.functor _).obj
          ⟨(RestrictedUq.otherFunctor C (s ^ C.index)).obj X.obj, h⟩ := by
  subst hP
  have : Fact C.IsFiniteType := ⟨hw.isFiniteType⟩
  obtain rfl := eq_negligible_of_forall_mem_iff_trace_comp_eq_zero C (s ^ C.index) J hJ
  have := isSpherical_isTilting C (s ^ C.index)
  let T := (isTilting C (s ^ C.index)).FullSubcategory
  let T' := (tiltingModules C.toOther (s ^ C.index)).FullSubcategory
  let N := TensorIdeal.negligible ℂ T
  let _ : BraidedCategory T :=
    RestrictedUq.braidedCategoryOfIsLongestWord C s (isTilting C (s ^ C.index)) (fun _ h => h.1) hw
  let θ := TensorCat.pivotalTwist T PivotalCategoryB.pivotalIso
    PivotalCategoryB.pivotalIso_naturality
  have hrib : IsRibbonStructure C s (fun X Y => β_ X Y) θ :=
    isRibbonStructure_pivotalTwist C s fun v hv X Y =>
      RestrictedUq.braiding_eq_of_isLongestWord C s X.property.1 Y.property.1 hw hv
  obtain rfl : Θ = TensorIdeal.Quotient.natIsoId N θ := by
    ext X
    obtain ⟨t, ht, e⟩ := (hΘ X.as X.as).2
    refine e.trans (congrArg N.quotientFunctor.map ?_)
    exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (ht.trans (hrib.twist_hom_val hw X.as).symm))
  obtain rfl : TensorIdeal.Quotient.braidedCategory N = b :=
    BraidedCategory.eq_of_braiding_eq _ _ fun X Y => by
      obtain ⟨c, hc, e⟩ := (hΘ X.as Y.as).1
      refine Iso.ext ((congrArg N.quotientFunctor.map ?_).trans e.symm)
      exact ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext hc.symm)
  let F₀ := RestrictedUq.otherFunctor C (s ^ C.index)
  have hT := isTilting_iff_otherFunctor C (s ^ C.index)
  let Φ : T ⥤ T' := TensorCat.restrictSubcategory F₀ hT
  let _ : Φ.Braided := TensorCat.restrictSubcategoryBraided F₀ hT fun X Y =>
    Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun t =>
      (LinearMap.congr_fun ((RestrictedUq.eq_braiding_of_isRMatrixCommutor hd hw
        (hβ (Φ.obj X) (Φ.obj Y))).trans (hrib.braiding_hom_val hw X Y).symm) t).symm))
  have : Φ.IsEquivalence := TensorCat.isEquivalence_restrictSubcategory F₀ hT
    (exists_otherFunctor_obj_iso C (s ^ C.index))
  have : Φ.Additive := TensorCat.additive_restrictSubcategory F₀ hT
  have : Φ.Linear ℂ := TensorCat.linear_restrictSubcategory F₀ hT
  have hΦ : ∀ X, Φ.map (θ.hom.app X) = (RibbonCategory.twist (Φ.obj X)).hom := fun X =>
    ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext
      ((RestrictedUq.eq_twist_of_isInverseRibbonAction hd hw (hθ (Φ.obj X))).trans
        (hrib.twist_hom_val hw X).symm).symm))
  let Q := NegligibleQuotient.functor T'
  let _ : Q.Braided :=
    { (NegligibleQuotient.functorMonoidal : Q.Monoidal) with
      braided := NegligibleQuotient.isRibbonFunctor_functor.map_braiding }
  have : Q.Linear ℂ := NegligibleQuotient.functor_linear ℂ
  have h0 {X Y : T} (f : X ⟶ Y) : (Φ ⋙ Q).map f = 0 ↔ f ∈ N.hom X Y :=
    TensorCat.map_eq_zero_iff_mem_negligible hrib.isRibbon
      (fun f => hrib.ribbonTrace_eq_leftTrace f) Φ hΦ f
  refine ⟨TensorIdeal.lift _ (Φ ⋙ Q) fun f hf => (h0 f).2 hf,
    TensorIdeal.liftBraided _ (Φ ⋙ Q) fun f hf => (h0 f).2 hf, ?_, inferInstance, inferInstance,
    fun X => congrArg Q.map (hΦ X.as), fun X => ⟨_, rfl⟩⟩
  exact TensorIdeal.lift_isEquivalence _ (Φ ⋙ Q) _ (fun f hf => (h0 f).1 hf)
    (fun g => by
      obtain ⟨g, rfl⟩ := Q.map_surjective g
      obtain ⟨f, rfl⟩ := Φ.map_surjective g
      exact ⟨f, rfl⟩)
    (fun Y => ⟨Φ.objPreimage Y.as, ⟨Q.mapIso (Φ.objObjPreimageIso Y.as)⟩⟩)

end Quotient

omit [Fintype I] [DecidableEq I] in
/-- Isomorphic modules have the same weights. -/
theorem weightSpace_ne_bot_of_iso {D : Canon.CartanDatum I} {ζ : ℂˣ}
    {X Y : Canon.FinDimModule ℂ (Canon.LusztigSpecialisation D ζ)} (e : X ≅ Y) {μ : I → ℤ}
    (h : Canon.LusztigSpecialisation.weightSpace D ζ X μ ≠ ⊥) :
    Canon.LusztigSpecialisation.weightSpace D ζ Y μ ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  refine (Submodule.ne_bot_iff _).2 ⟨e.hom.hom.hom.hom v,
    Canon.LusztigSpecialisation.hom_mem_weightSpace e.hom hv, fun h0 => hv0 ?_⟩
  have h1 : e.inv.hom.hom.hom (e.hom.hom.hom.hom v) = v :=
    congrArg (fun f : X ⟶ X => f.hom.hom.hom v) e.hom_inv_id
  rw [← h1, h0, map_zero]

omit [Fintype I] [DecidableEq I] in
/-- A representation has the weights of the module of the proofs on the same space. -/
theorem weightSpace_ne_bot_iff {ζ : ℂˣ}
    (M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ ζ)) (x : I → ℤ) :
    RestrictedUq.weightSpace M.ρ x ≠ ⊥ ↔ Canon.LusztigSpecialisation.weightSpace C.toOther ζ
      ((RestrictedUq.otherFunctor C ζ).obj M) x ≠ ⊥ := by
  rw [← RestrictedUq.otherRep_otherFunctor M]
  exact RestrictedUq.weightSpace_otherRep_ne_bot_iff C ζ ((RestrictedUq.otherFunctor C ζ).obj M) x

variable {s ζ r : ℂˣ} [(tiltingModules C.toOther ζ).IsMonoidal]
  [Canon.IsClosedUnderRightDuals (tiltingModules C.toOther ζ)]
  [BraidedCategory (tiltingModules C.toOther ζ).FullSubcategory]
  [RibbonCategory (tiltingModules C.toOther ζ).FullSubcategory]

/-- **The category of a quantum group** is equivalent to the quotient of the tilting modules of the
proofs, with the braiding and the twist of the R-matrix.  The objects isomorphic to the class of a
module with weights in a given set correspond. -/
theorem exists_functor (hζ : ζ = s ^ C.index)
    (hr : r = s ^ (C.index / C.toOther.weightDenominator)) (hd : ∃ i, C.d i = 1)
    (hβ : ∀ w : List I, C.toOther.IsLongestWord w →
      ∀ X Y : (tiltingModules C.toOther ζ).FullSubcategory,
        IsRMatrixCommutor C.toOther ζ r w X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom)
    (hθ : ∀ w : List I, C.toOther.IsLongestWord w →
      ∀ X : (tiltingModules C.toOther ζ).FullSubcategory,
        IsInverseRibbonAction C.toOther ζ r w X.obj (RibbonCategory.twist X).hom.hom.hom.hom.hom)
    [b : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C s Θ) :
    ∃ (Ψ : quantumGroupCategory C (s ^ C.index) ⥤
        NegligibleQuotient (tiltingModules C.toOther ζ).FullSubcategory)
      (_ : Ψ.Braided), Ψ.IsEquivalence ∧ Ψ.Additive ∧ Ψ.Linear ℂ ∧
      (∀ X, Ψ.map (Θ.hom.app X) = (RibbonCategory.twist (Ψ.obj X)).hom) ∧
      ∀ (Λ : Set (I → ℤ)) (X : quantumGroupCategory C (s ^ C.index)),
        (∃ Z : quantumGroupCategory C (s ^ C.index),
          (∀ x, RestrictedUq.weightSpace Z.as.obj.ρ x ≠ ⊥ → x ∈ Λ) ∧ Nonempty (X ≅ Z)) ↔
        ∃ Y, weightsIn C.toOther ζ Λ Y ∧
          Nonempty (Ψ.obj X ≅ (NegligibleQuotient.functor _).obj Y) := by
  subst hζ hr
  have hC := hΘ.isFiniteType
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hw' := C.isLongestWord_toOther hw
  obtain ⟨Ψ, hb, he, ha, hl, ht, ho⟩ := exists_functor_quotient hd hw (hβ w hw') (hθ w hw')
    (quantumGroupCategory.tilting C (s ^ C.index))
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hC)
    (quantumGroupCategory.negligible C (s ^ C.index))
    (fun _ _ f => quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C _ hC f)
    (b := b) (Θ := Θ) (hΘ.forall_isLongestWord w hw)
  refine ⟨Ψ, hb, he, ha, hl, ht, fun Λ X => ⟨?_, ?_⟩⟩
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    obtain ⟨h, hobj⟩ := ho Z.as
    exact ⟨⟨_, h⟩, fun μ hμ => hZ μ ((weightSpace_ne_bot_iff _ μ).2 hμ),
      ⟨Ψ.mapIso e ≪≫ eqToIso hobj⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    obtain ⟨M, hM, ⟨i⟩⟩ := exists_otherFunctor_obj_iso C (s ^ C.index) Y.obj Y.property
    let Z : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory :=
      ⟨M, fun _ _ hle => hle _ hM⟩
    obtain ⟨h, hobj⟩ := ho Z
    exact ⟨(quantumGroupCategory.functor C (s ^ C.index)).obj Z,
      fun x hx => hY x (weightSpace_ne_bot_of_iso i ((weightSpace_ne_bot_iff M x).1 hx)),
      ⟨Ψ.preimageIso (e ≪≫ (NegligibleQuotient.functor _).mapIso
        (ObjectProperty.isoMk _ i.symm) ≪≫ eqToIso hobj.symm)⟩⟩

universe v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalCategory 𝒞]
  [BraidedCategory 𝒞] [RightRigidCategory 𝒞] [RibbonCategory 𝒞]

/-- **The category at a level.**  A ribbon category is the category of a simple Lie algebra at the
level `k` with weights in the lattice `Λ` in the sense of the proofs, for `ℓ = m (k + h^∨)`, exactly
when it is one officially, with its braiding and its twist. -/
theorem isLevelCategory_iff (C : CartanDatum I) (k : ℕ) (Λ : AddSubgroup (I → ℤ)) :
    Canon.IsLevelCategory C.toOther
        (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) (Λ : Set (I → ℤ)) 𝒞 ↔
      IsLevelCategory C k Λ (TensorCat.otherTwist 𝒞) := by
  have hs : (C.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)) := C.levelRMatrixRoot_val k
  constructor
  · rintro ⟨hD, hd, -, hΛ, _, _, _, _, hβ, hθ, F₀, hM, hrib, hadd, hlin, hfull, hfaith, himg⟩
    have hC : C.IsSimple :=
      ⟨(ModularOrder.isSimple_toOther_iff.1 hD).1, (ModularOrder.isSimple_toOther_iff.1 hD).2, hd⟩
    obtain ⟨b, -, Θ, hΘ, -⟩ :=
      quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 (C.levelRMatrixRoot k)
    obtain ⟨Ψ, hΨb, hΨe, hΨa, hΨl, hΨt, hΨo⟩ := exists_functor
      (CartanDatum.levelRoot_toOther_pow_weightDenominator hC k hs)
      (CartanDatum.levelRoot_toOther_eq_zpow hC k hs) hd hβ hθ hΘ
    let _ : F₀.Braided := { hM with braided := hrib.map_braiding }
    let e := Ψ.asEquivalence
    let _ : e.functor.Braided := hΨb
    have : e.functor.Additive := hΨa
    have : e.functor.Linear ℂ := hΨl
    let _ : e.inverse.Braided := TensorCat.inverseBraided e
    refine ⟨hC, fun i => ?_, b, Θ, F₀ ⋙ e.inverse, inferInstance, inferInstance, hΘ,
      inferInstance, inferInstance, inferInstance, fun X => ?_, ?_⟩
    · exact zero_add (C.simpleRoot i) ▸
        hΛ 0 Λ.zero_mem (C.simpleRoot i) (AddSubgroup.subset_closure ⟨i, rfl⟩)
    · apply e.functor.map_injective
      refine (cancel_mono (e.counitIso.app (F₀.obj X)).hom).1 ?_
      refine Eq.trans ?_ ((RibbonCategory.twist_naturality
        (e.counitIso.hom.app (F₀.obj X))).trans (congrArg (· ≫ _) (hΨt _).symm))
      rw [Functor.comp_map]
      refine (e.counitIso.hom.naturality _).trans (congrArg (_ ≫ ·) ?_)
      exact hrib.map_twist X
    · ext Y
      refine Iff.trans ⟨?_, ?_⟩ ((himg (Ψ.obj Y)).trans (hΨo Λ Y).symm)
      · rintro ⟨X, ⟨i⟩⟩
        exact ⟨X, ⟨(e.counitIso.app (F₀.obj X)).symm ≪≫ Ψ.mapIso i⟩⟩
      · rintro ⟨X, ⟨i⟩⟩
        exact ⟨X, ⟨e.inverse.mapIso i ≪≫ (e.unitIso.app Y).symm⟩⟩
  · rintro ⟨hC, hΛ, b, Θ, F, hFb, hFa, hΘ, hfull, hfaith, hlin, ht, he⟩
    obtain ⟨hM, hdual, hbr, hrc, hβ, hθ⟩ :=
      Canon.LusztigSpecialisation.exists_ribbonCategory_forall_word
        (C.isFiniteType_toOther hC.1) (s := C.toOther.levelRoot
          (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber))) rfl
    obtain ⟨Ψ, hΨb, hΨe, hΨa, hΨl, hΨt, hΨo⟩ := exists_functor
      (CartanDatum.levelRoot_toOther_pow_weightDenominator hC k hs)
      (CartanDatum.levelRoot_toOther_eq_zpow hC k hs) hC.2.2 hβ hθ hΘ
    refine ⟨C.isSimple_toOther hC, hC.2.2, ?_, fun μ hμ ν hν => ?_, hM, hdual, hbr, hrc, hβ, hθ,
      F ⋙ Ψ, inferInstance, ⟨Functor.LaxBraided.braided, fun X => ?_⟩, inferInstance,
      inferInstance, inferInstance, inferInstance, fun Y => ?_⟩
    · exact (C.isSimple_toOther hC).zero_mem_fundamentalAlcove (dvd_mul_right _ _)
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    · exact Λ.add_mem hμ ((AddSubgroup.closure_le Λ).2 (Set.range_subset_iff.2 hΛ) hν)
    · exact (congrArg Ψ.map (ht X)).trans (hΨt _)
    · let i := Ψ.objObjPreimageIso Y
      refine Iff.trans ⟨?_, ?_⟩ ((iff_of_eq (congrFun he (Ψ.objPreimage Y))).trans
        ((hΨo Λ _).trans ⟨?_, ?_⟩))
      · rintro ⟨X, ⟨j⟩⟩
        exact ⟨X, ⟨Ψ.preimageIso (j ≪≫ i.symm)⟩⟩
      · rintro ⟨X, ⟨j⟩⟩
        exact ⟨X, ⟨Ψ.mapIso j ≪≫ i⟩⟩
      · rintro ⟨X, hX, ⟨j⟩⟩
        exact ⟨X, hX, ⟨i.symm ≪≫ j⟩⟩
      · rintro ⟨X, hX, ⟨j⟩⟩
        exact ⟨X, hX, ⟨i ≪≫ j⟩⟩

end Published3.Links.SimpleLevel
