import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValueSheaves
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Universal arrows out of products of pulled back values

Let the points over animated algebras be the chains of a category cofibred in groupoids over
operations and algebras.  A universal value at an output with two inputs is a universal arrow of
sheaves to pullback along transport, out of the product of the values at the inputs.

## Main definitions

* `SatakeTheory.Tori.inputClass`, `SatakeTheory.Tori.outputPullback`: the value at an input and pullback
  from the output.

## Main results

* `SatakeTheory.Tori.exists_valueArrow`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory
open LanglandsTheory.Hecke (pulledSheaf leafPart leafHom card_leaves_eq_one partFibre partOperation
  partPoint sectionMap_pulledSheaf fibreSpaceIso fibreSpaceIso_hom_base toFibre)
open LanglandsTheory.HeckeAction

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  {r : Fin (π.obj (σ.obj 1)).card}

section Leaf

variable {Y : Prestack k} (L : ∀ i, PartTransport (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (leafHom r i))
  (f : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    partSpace (pullback.fst a (toAnimated k) ≫ ω) (startPart r))
  (hf : f ≫ partSpace.base _ (pullback.snd a (toAnimated k)) (startPart r) =
    Prestack.dgPoints.algebra Y)

/-- The value at an input, pulled back along a transport from the start, is an entry of the tuple of
values there. -/
theorem exists_leafEdge (i : Fin (startPart (π := π) r).leaves.card) :
    ∃ e : Edge ((sectionsPullback (moduleFamilyProj k) f hf).app (op ⦋0⦌)
          (SSet.yonedaEquiv (partValue (startPart r) hs)))
        (pulledSheaf hs (leafPart r i) (card_leaves_eq_one _ rfl) (f ≫ (L i).target)
          (comp_target_base f hf (L i))).1,
      IsCoCartesianEdge (Prestack.qcohProj Y) e.edge ∧
        (Prestack.qcohProj Y).app _ e.edge = (NFin.rho.{u + 1} _ i).edge := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨e, he, hp'⟩ := qcohProj_map_valueEdge hs f hf (L i) (card_leaves_eq_one _ rfl)
  refine ⟨e, (hp.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_, hp'.trans
    (mk₁_eq_of_comp_eqToHom _ (Hecke.leafHom_rho r i))⟩
  have h : IsCoCartesianEdge (moduleFamilyProj k) (evalEdge ((L i).valueEdge hs |>.map
      (sectionsPullback (moduleFamilyProj k) f hf)) v).edge := by
    rw [evalEdge_valueEdge hs (L i) f hf v]
    refine hs.2 _ ?_
    refine (congrArg SubOperation.IsLevelEdge ?_).mpr (rfl :
      SubOperation.IsLevelEdge (ComposableArrows.mk₁ (leafHom r i)))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      partsPoints (partEdge (leafHom r i)) (L i).path (L i).path_toOperation ≫ _ = _)
        (op ⦋1⦌)) _).trans ((SSet.yonedaEquiv_comp _ (partEdge (leafHom r i))).symm.trans
          ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
            (Equiv.apply_symm_apply _ _)))
  refine (congrArg (fun y => IsCoCartesianEdge (moduleFamilyProj k) ((familiesMap _ _).app _
    ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 v, y))) he).mpr ?_
  exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
    (coCartesianSectionsEval_app_one v _)).mp h

end Leaf

variable (hlift hfac)

/-- The class of the value at an input, pulled back to the chains over the start of an output. -/
abbrev inputClass (b : {b // b ∈ (startPart (π := π) r).leaves}) :
    Prestack.SheafClasses (partFibre hlift @hfac (startPart (π := π) r)).deRham :=
  partClass (hlift := hlift) (hfac := @hfac) hc hW hs
    (⟨0, 0, 0, le_rfl, le_rfl, b.1⟩ : SubOperation π σ) (card_leaves_eq_one _ rfl)
    (operationTransport p hlift @hfac ((SubOperation.toOperation σ).map
      (⟨le_rfl, le_rfl, Fin.zero_le _, SubOperation.mem_leaves.1 b.2⟩ :
        startPart (π := π) r ⟶ ⟨0, 0, 0, le_rfl, le_rfl, b.1⟩)))

/-- Pullback of sheaves along transport from the start of an output to its end. -/
abbrev outputPullback (r : Fin (π.obj (σ.obj 1)).card) :=
  Prestack.sheafPullback (ClassicalPrestack.deRhamMap
    (operationTransport p hlift @hfac ((SubOperation.toOperation σ).map (pushHom (π := π) r))))

/-- **A universal value at an output with two inputs is a universal arrow** to pullback along
transport, out of the product of the values at the inputs. -/
theorem exists_valueArrow (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    {i : Fin 2 → {b // b ∈ (startPart (π := π) r).leaves}} (hi : StrictMono i)
    (h2 : (startPart (π := π) r).leaves.card = 2) :
    ∃ (m : (Prestack.QCoh (partFibre hlift @hfac (startPart (π := π) r)).deRham :
        SSet.{u + 1}) _⦋0⦌)
      (w : (toFibre hlift @hfac hc hW (startPart (π := π) r)).obj (valueObj hs (startPart r)) ⟶
        ((toSheafColours _).obj (hoObj m)).1)
      (η : hoObj m ⟶ (outputPullback hlift @hfac r).obj
        (hoObj (fibreSheaf (hlift := hlift) (hfac := @hfac) hc hW hs (endPart r)
          (card_leaves_eq_one _ rfl)))),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) w ∧
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift ((SubOperation.toFinPtd σ).map (pushHom r))
        w ∧
      (outputPullback hlift @hfac r).IsUniversalArrowTo η ∧
      Prestack.sheafClass m =
        inputClass hlift @hfac hc hW hs (i 0) * inputClass hlift @hfac hc hW hs (i 1) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport hlift @hfac hc hW (pushHom r) (σ := σ)
  choose L hL using fun i =>
    Hecke.exists_partTransport_transport hlift @hfac hc hW (leafHom r i) (σ := σ)
  obtain ⟨x, m, n, θ, d, -, rfl, hn, -, hθp, hθ, -, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain rfl : n = fibreSheaf (hlift := hlift) (hfac := @hfac) hc hW hs (endPart r)
    (card_leaves_eq_one _ rfl) := Subtype.ext hn
  have ht : IsTensorOf (Prestack.qcohProj _)
      (fun i => (pulledSheaf hs (leafPart r i) (card_leaves_eq_one _ rfl)
        ((fibreSpaceIso hlift @hfac hc hW _).hom ≫ (L i).target)
        (comp_target_base _ (fibreSpaceIso_hom_base hlift @hfac hc hW _) (L i))).1) m.1 := by
    refine ⟨_, fun i => ?_, θ, hθ, ?_⟩
    · obtain ⟨e, he, hp⟩ := exists_leafEdge hs L _ (fibreSpaceIso_hom_base hlift @hfac hc hW _) i
      exact ⟨e, he, hp⟩
    · exact hθp.trans (mk₁_eq_of_comp_eqToHom _ (funext (Hecke.map_pushHom_apply r)))
  have hl : ∀ j (b : {b // b ∈ (startPart (π := π) r).leaves}),
      (startPart (π := π) r).leaves.orderEmbOfFin rfl j = b.1 →
        Prestack.sheafClass (pulledSheaf hs (leafPart r j) (card_leaves_eq_one _ rfl)
          ((fibreSpaceIso hlift @hfac hc hW _).hom ≫ (L j).target)
          (comp_target_base _ (fibreSpaceIso_hom_base hlift @hfac hc hW _) (L j))) =
        inputClass hlift @hfac hc hW hs b := fun j b hb => by
    obtain ⟨b, hb'⟩ := b
    obtain rfl := hb
    refine sheafClass_eq_partClass hc hW hs (leafPart r j) _
      (operationTransport p hlift @hfac ((SubOperation.toOperation σ).map (leafHom r j))) ?_
    refine (sectionMap_pulledSheaf hs (leafPart r j) _ _ _).trans ?_
    rw [hL]
  refine ⟨m, Truncated.HomotopyCategory.homMk θ.toTruncated,
    Truncated.HomotopyCategory.homMk d.toTruncated,
    Operators.isUniversalArrow_edgeClass (sheafTensor _) hθ, isHomLift_homMk _ θ _ hθp, hd, ?_⟩
  have ho : (fun j => (i (Fin.cast h2 j)).1) = (startPart (π := π) r).leaves.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun j => (i _).2) fun _ _ h => hi h
  exact (Prestack.sheafClass_eq_mul_iff.2 ((Operators.isTensorOf_pair_iff
    (C := sheafTensor _)).1 (isTensorOf_pair h2 ht))).trans (congrArg₂ (· * ·)
      (hl _ _ (congrFun ho.symm _)) (hl _ _ (congrFun ho.symm _)))

end SatakeTheory.Tori

end
