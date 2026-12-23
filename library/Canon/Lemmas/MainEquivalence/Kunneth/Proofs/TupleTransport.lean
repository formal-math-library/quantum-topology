import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.SummandClasses
import Canon.Lemmas.MainEquivalence.Kunneth.PushedArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula

/-!
# Transport of sheaves over a tuple

On homotopy categories the sheaves over a tuple are a model of the fibre of the family of sheaves,
and they are families of sheaves at its positions.  Along an operator whose maps to the outputs are
universally left adjointable they are transported by pushing forward tensor products.

## Main results

* `MainEquivalence.isEquivalence_pi'_sheavesOver`: families of sheaves at the positions.
* `MainEquivalence.isFibreModel_toFamily`: models of the fibres.
* `MainEquivalence.exists_sheavesOver_transport`: transport.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory SatakeTheory
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.Sections (toParts toParts_bijective)

noncomputable section

/-- A model of a fibre and a fully faithful functor that reaches all its objects. -/
theorem CategoryTheory.Functor.IsFibreModel.comp_of_surjective {𝒳 𝒮 A A' : Type*} [Category* 𝒳]
    [Category* 𝒮] [Category* A] [Category* A'] {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳}
    (hι : π.IsFibreModel R ι) (F : A' ⥤ A) [F.Full] [F.Faithful]
    (hF : Function.Surjective F.obj) : π.IsFibreModel R (F ⋙ ι) where
  isHomLift m := hι.isHomLift (F.map m)
  exists_map_eq ψ hψ := by
    obtain ⟨m, hm⟩ := hι.exists_map_eq ψ hψ
    exact ⟨F.preimage m, (congrArg ι.map (F.map_preimage m)).trans hm⟩
  map_injective h := F.map_injective (hι.map_injective h)
  exists_obj_eq c hc := by
    obtain ⟨x, hx⟩ := hι.exists_obj_eq c hc
    obtain ⟨y, rfl⟩ := hF x
    exact ⟨y, hx⟩

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a)) (Y : O)

/-- **Sheaves over a tuple are families of sheaves at its positions**, on homotopy categories. -/
theorem isEquivalence_pi'_sheavesOver : (Functor.pi' fun i =>
    (hoFunctor.map (positionSheaf hW (.mk₀ Y) i)).toFunctor).IsEquivalence := by
  have hp := innerFibration_moduleFamilyProj k
  let A := fun i => (hoFunctor.map (valueAt (Limits.pullback.fst a (toAnimated k) ≫ ω)
    (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) i)).toFunctor
  have hA : (Functor.pi' A).IsEquivalence := LanglandsTheory.Sections.isEquivalence_pi'_restriction
    (u := vertexBase (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (ComposableArrows.mk₀ Y))
    (toParts _ _) (toParts_bijective _ _)
  let G := fun i => (hoFunctor.map (inv (ofPositionSheaf (σ₀ := .mk₀ Y) hW i))).toFunctor
  have : ∀ i, (G i).IsEquivalence := fun i =>
    have := MarkedPair.quasicategory_sectionsOver hp (LanglandsTheory.Sections.positionBase
      (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
        (ComposableArrows.mk₀ Y) i)
    have := (Prestack.isStableCategory_qcoh (positionPrestack hW (.mk₀ Y) i)).quasicategory
    isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso _)
  have e : Functor.pi' A ⋙ Functor.pi G =
      Functor.pi' fun i => (hoFunctor.map (positionSheaf hW (.mk₀ Y) i)).toFunctor :=
    Functor.pi_ext _ _ fun i => (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  have hG : (Functor.pi G).IsEquivalence := inferInstance
  exact e ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ (Functor.pi' A) (Functor.pi G) hA hG

/-- **Sheaves over a tuple are the fibre of the family**, on homotopy categories. -/
theorem isFibreModel_toFamily [hq : InnerFibration (correspondenceFamily.proj
      (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
      (moduleFamilyProj k))] :
    (indexFunctor (correspondenceFamily.proj (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k))).IsFibreModel Y
        (mapHo (toFamily _ _ _ (.mk₀ Y))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : Quasicategory (tupleFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
    (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :=
      quasicategory_fibre _ _
  have h : (mapHo (toFibre (Limits.pullback.fst a (toAnimated k) ≫ ω)
    (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y))).IsEquivalence := isEquivalence_hoFunctor_map
        (LanglandsTheory.LevelFibre.isEquivalence_toFibre _ _ (moduleFamilyProj k) _ hp)
  have hι := isFibreModel_fibreHo (p := correspondenceFamily.proj
    (Limits.pullback.fst a (toAnimated k) ≫ ω)
      (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k)) Y
  have key := @Functor.IsFibreModel.comp_of_surjective _ _ _ _ _ _ _ _ _ _ _ hι
    (mapHo (toFibre _ _ _ (.mk₀ Y))) h.full h.faithful fun x => by
        obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective x
        obtain ⟨v, rfl⟩ := exists_toFibre_eq x
        exact ⟨.mk v, rfl⟩
  have e : toFamily (Limits.pullback.fst a (toAnimated k) ≫ ω)
    (Limits.pullback.snd a (toAnimated k)) (moduleFamilyProj k) (.mk₀ Y) =
      toFibre _ _ _ _ ≫ (fibre _ _).ι := (Subcomplex.lift_ι _ _).symm
  rw [e, SegalFibration.mapHo_comp]
  exact key

variable {Y} {Z : O} {f : Y ⟶ Z}

/-- **Transport of sheaves over a tuple** pushes forward, at each output, the tensor product of the
pullbacks of the sheaves at its inputs. -/
theorem exists_sheavesOver_transport (N : ∀ c, OutputMaps hW f c)
    (hN : ∀ c, Prestack.IsUniversallyLeftAdjointable (N c).toOutput) :
    ∃ (T : sheavesOver ω a (.mk₀ Y) ⟶ sheavesOver ω a (.mk₀ Z))
      (E : sheavesOver ω a (.mk₀ Y) ⊗ Δ[1] ⟶ operationSheaves ω a),
      E ≫ correspondenceFamily.proj _ _ _ =
          snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ι₀ ≫ E = toFamily _ _ _ _ ∧ ι₁ ≫ E = T ≫ toFamily _ _ _ _ ∧
        (∀ l : (sheavesOver ω a (.mk₀ Y)) _⦋0⦌, IsUniversalEdge
          (Limits.pullback.fst a (toAnimated k) ≫ ω) (Limits.pullback.snd a (toAnimated k))
          (moduleFamilyProj k) (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ E))) ∧
        ∀ c, ∃ x pr b t l, IsPointwiseTensorOf (Prestack.qcohProj (outputPrestack hW f c))
            (fun i => positionSheaf hW (.mk₀ Y) ((N c).input i) ≫
              Prestack.underlyingPullback ((N c).toInput i)) x pr b t ∧
          Nonempty ((hoFunctor.map l).toFunctor ⊣ Prestack.sheafPullback (N c).toOutput) ∧
          T ≫ positionSheaf hW (.mk₀ Z) c = b ≫ l := by
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have := quasicategory_dgAlgebra k
  have := fun X : Prestack k =>
    Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X
  choose l hl adj using fun c => exists_isSheafPush_adjunction (hN c)
  choose x pr b t ht using fun c => exists_isPointwiseTensorOf
    (Prestack.qcohProj (outputPrestack hW f c)) fun i =>
      positionSheaf hW (.mk₀ Y) ((N c).input i) ≫ Prestack.underlyingPullback ((N c).toInput i)
  obtain ⟨T, hT⟩ := exists_hom_positionSheaf hW (σ₀ := ComposableArrows.mk₀ Z) fun c => b c ≫ l c
  obtain ⟨E, hE, hE₀, hE₁, hEu⟩ := exists_family_of_sheaves hW N (a' := 𝟙 _) (b' := T)
    fun c => by
      obtain ⟨u, hu⟩ := (hl c).exists_universal (ht c)
      exact ⟨x c, pr c, u, hT c ▸ hu⟩
  exact ⟨T, E, hE, hE₀.trans (Category.id_comp _), hE₁, hEu, fun c =>
    ⟨x c, pr c, b c, t c, l c, ht c, adj c, hT c⟩⟩

end MainEquivalence

end
