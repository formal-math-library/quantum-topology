import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneModules
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SpectralRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPresentable
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.SatakeAdjoint

/-!
# Restriction of sheaves on local systems has a right adjoint

Restriction of sheaves on local systems along a map of prestacks keeps coCartesian edges, and over a
set of labels it is the pullback of sheaves on local systems with a tuple of points.  These form a
presentable ∞-category, so restriction has a right adjoint over the sets of labels.

## Main result

* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_plainRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori MainEquivalence
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Adjoints

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- A functor that is one with a right adjoint after equivalences has a right adjoint. -/
theorem exists_rightAdjoint_of_comp_eq {C D C' D' : SSet.QCat.{u}} (F : C ⟶ D) {U : C' ⟶ D'}
    {R : D' ⟶ C'} (adj : InfinityCat.Adjunction U R) {a : C' ⟶ C} {b : D' ⟶ D}
    (ha : IsEquivalence a.hom) (hb : IsEquivalence b.hom) (e : a ≫ F = U ≫ b) :
    ∃ G : D ⟶ C, Nonempty (InfinityCat.Adjunction F G) := by
  obtain ⟨Ψ, -, ⟨p⟩, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence ha
  obtain ⟨Ψ', ⟨q⟩, -⟩ := exists_adjoints_of_isEquivalence hb
  obtain ⟨c⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory U R).1 ⟨adj⟩
  let i : Ψ ≫ U ≫ b ≅ F := Bicategory.whiskerLeftIso Ψ (eqToIso e.symm) ≪≫
    (Bicategory.associator Ψ a F).symm ≪≫ Bicategory.whiskerRightIso ε F ≪≫ Bicategory.leftUnitor F
  obtain ⟨d⟩ := (p.comp (c.comp q)).nonempty_of_isoLeft i
  exact ⟨_, (InfinityCat.Adjunction.nonempty_iff_bicategory F _).2 ⟨d⟩⟩

end Adjoints

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W W' : Prestack k} (r : W ⟶ W')

variable (X) in
/-- **Restriction of sheaves on local systems has a right adjoint** over the sets of new labels. -/
theorem exists_rightAdjoint_plainRestriction (hW : IsPerfectArtinStack (localSystems X W))
    (hW' : IsPerfectArtinStack (localSystems X W')) :
    ∃ (h' : Quasicategory (aloneModules (plainProj (spectralFamily.proj X W'))))
      (h : Quasicategory (aloneModules (plainProj (spectralFamily.proj X W))))
      (G : (⟨_, h⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h'⟩) (adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) _)) G),
      adj.IsOver (pullback.snd _ _) (pullback.snd _ _) := by
  let g := nerveMap (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙
    LabelledOperator.relabel)
  have hp := isCoCartesianFibration_spectralFamily X W'
  have hq := isCoCartesianFibration_spectralFamily X W
  have sp := isPullback_aloneModules X W'
  have sq := isPullback_aloneModules X W
  have hp' := hp.of_isPullback sp
  have hq' := hq.of_isPullback sq
  have := hp'.1
  have := hq'.1
  have h₁ := quasicategory_of_innerFibration (pullback.snd (plainProj (spectralFamily.proj X W')) g)
  have h₂ := quasicategory_of_innerFibration (pullback.snd (plainProj (spectralFamily.proj X W)) g)
  let F := pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) g
  have hF : F ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hF' : F ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pullback.fst _ _ ≫ pullback.fst _ _) ≫ spectralRestriction X r :=
    (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))
  have hFe (e) (he : IsCoCartesianEdge (pullback.snd (plainProj (spectralFamily.proj X W')) g) e) :
      IsCoCartesianEdge (pullback.snd (plainProj (spectralFamily.proj X W)) g) (F.app _ e) := by
    have h := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sp e).2 he
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF' _) e).symm ▸
      isCoCartesianEdge_spectralRestriction X r h
  have hfib (s) : ∃ (h₁ : Quasicategory (fibre
        (pullback.snd (plainProj (spectralFamily.proj X W')) g) s : SSet.{u + 1}))
      (h₂ : Quasicategory (fibre (pullback.snd (plainProj (spectralFamily.proj X W)) g) s :
        SSet.{u + 1}))
      (G : (⟨_, h₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h₁⟩), Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (InfinityCat.fibreMap F hF s)) G) := by
    let ι := ULift.{u} (Fin ((nerveEquiv s).card + 1))
    obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
    obtain ⟨i₁, hC⟩ := RankOne.DerivedGeometry.Prestack.exists_isPresentable_qcoh_prod hW' hT
    obtain ⟨i₂, hD⟩ := RankOne.DerivedGeometry.Prestack.exists_isPresentable_qcoh_prod hW hT
    obtain ⟨R, ⟨adj⟩⟩ := exists_rightAdjoint_of_preservesSmallColimits hC
      (hasSmallFillers_of_locallySmall hD.2.1) (isEquivalence_of_isIso (𝟙 _))
      (preservesSmallColimits_underlyingPullback_field (localSystemsWithTuplesMap X r ι))
    obtain ⟨E', hE', he'⟩ := exists_isEquivalence_aloneModules X W' s
    obtain ⟨E, hE, he⟩ := exists_isEquivalence_aloneModules X W s
    have c₁ := quasicategory_fibre (pullback.snd (plainProj (spectralFamily.proj X W')) g) s
    have c₂ := quasicategory_fibre (pullback.snd (plainProj (spectralFamily.proj X W)) g) s
    let U := underlyingPullback (localSystemsWithTuplesMap X r ι)
    have hι : InfinityCat.fibreMap F hF s ≫ (fibre _ s).ι = (fibre _ s).ι ≫ F :=
      Straightening.fibreMap_ι _ _ _
    have h₃ : InfinityCat.fibreMap F hF s ≫ (fibre _ s).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        ((fibre _ s).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ spectralRestriction X r :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _ ≫ pullback.fst _ _)
        hι).trans ((Category.assoc _ _ _).trans ((congrArg ((fibre _ s).ι ≫ ·) hF').trans
          (Category.assoc _ _ _).symm)))
    have h₄ : E' ≫ InfinityCat.fibreMap F hF s ≫ (fibre _ s).ι ≫ pullback.fst _ _ ≫
        pullback.fst _ _ = U ≫ E ≫ (fibre _ s).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ :=
      (congrArg (E' ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ spectralRestriction X r) he').trans ((Category.assoc _ _ _).trans
          ((fromTupleSheaves_spectralRestriction X r _).trans (congrArg (U ≫ ·) he.symm)))))
    refine ⟨c₁, c₂, exists_rightAdjoint_of_comp_eq _ adj (a := ObjectProperty.homMk E')
      (b := ObjectProperty.homMk E) hE' hE (ObjectProperty.hom_ext _
        ((cancel_mono (fibre _ _).ι).1 (sq.hom_ext ?_ ?_)))⟩
    · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (h₄.trans
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))).symm
  obtain ⟨P, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (M := ⟨_, h₁⟩) (N := ⟨_, h₂⟩)
    (r := pullback.snd _ _) (ρ := 𝟙 _) (ObjectProperty.homMk F) (Category.comp_id _) hF
    (hF ▸ isIsofibration_of_isCoCartesianFibration hp') hp' hq' hFe fun s => by
      obtain ⟨h₁, h₂, G, ⟨a⟩⟩ := hfib s
      refine ⟨h₁, h₂, G, a, fun y => isInvertibleEdge_of_edge_eq (f := Edge.id _)
        (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp _ _) _)
          _).symm) (isInvertibleEdge_id s)⟩
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve AloneLabels.{u + 1}).map θ.op s)
        (Subsingleton.elim _ _)
  exact ⟨h₁, h₂, P, adj, hF ▸ hadj⟩

end SatakeTheory.CoarseFunctor

end
