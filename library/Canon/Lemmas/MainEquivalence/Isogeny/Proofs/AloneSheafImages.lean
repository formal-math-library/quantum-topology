import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneSheafValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.DirectImageSquares
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SpectralRestriction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VertexBaseChange
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers

/-!
# Direct images of sheaves on local systems with new labels alone

For a map of prestacks `W ⟶ W'`, direct images of sheaves along the map of stacks of local systems
commute with pullback to the local systems with tuples of points, for all sets of new labels.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_counit_of_isUniversallyLeftAdjointable`: change of base.
* `SatakeTheory.CoarseFunctor.equivalent_aloneSheaves_rightAdjoint`: all sets of new labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori MainEquivalence Opposite
open InfinityCat.SegalFibration (mapHo homotopyHo)
open LanglandsTheory.ModuleLabels (fromTupleSheaves)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The value of a transformation to the identity after a map. -/
theorem eqToHom_comp_map_component {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {c : X ⊗ Δ[1] ⟶ X} {f : X ⟶ X} (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = 𝟙 X) {φ : X ⟶ Y} {f' : X ⟶ Y}
    (H₀ : ι₀ ≫ c ≫ φ = f') (H₁ : ι₁ ≫ c ≫ φ = φ) (x : X _⦋0⦌) (p) :
    eqToHom p ≫ (mapHo φ).map (HomotopyCategory.homMk (MapEdge.component c c₀ c₁ x).toTruncated) =
      (homotopyHo (c ≫ φ) H₀ H₁).app (HomotopyCategory.mk x) :=
  (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans (TwoCells.eqToHom_homMk_eqToHom
    ((MapEdge.component c c₀ c₁ x).map φ).toTruncated
    (MapEdge.component (c ≫ φ) H₀ H₁ x).toTruncated rfl p rfl)

/-- **The counit of a direct image stays universal** along a universally left adjointable map. -/
theorem bijective_counit_of_isUniversallyLeftAdjointable {k : Type u} [Field k] [CharZero k]
    {S T S' T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T} {a' : S' ⟶ T'} {w : T' ⟶ T}
    (hw : IsUniversallyLeftAdjointable w) (hw' : SSet.leftFibrations (Hom.points w))
    (sq : IsPullback (Hom.points v) (Hom.points a') (Hom.points a) (Hom.points w))
    (h : v ≫ a = a' ≫ w) [Quasicategory (QCoh S' : SSet.{u + 1})]
    {hT : Quasicategory (QCoh T : SSet.{u + 1})} {hS : Quasicategory (QCoh S : SSet.{u + 1})}
    {q : (⟨_, hS⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hT⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback a)) q)
    (H₀ : ι₀ ≫ adj.counit ≫ underlyingPullback v =
      (q.hom ≫ underlyingPullback w) ≫ underlyingPullback a')
    (H₁ : ι₁ ≫ adj.counit ≫ underlyingPullback v = underlyingPullback v)
    (M : (QCoh S : SSet.{u + 1}) _⦋0⦌) (K) :
    Function.Bijective fun g : K ⟶ (mapHo (q.hom ≫ underlyingPullback w)).obj
        (HomotopyCategory.mk M) =>
      (mapHo (underlyingPullback a')).map g ≫
        (homotopyHo (adj.counit ≫ underlyingPullback v) H₀ H₁).app (HomotopyCategory.mk M) := by
  refine (congrArg Function.Bijective (funext fun g => congrArg (_ ≫ ·) ?_)).mp
    (couniversal_of_isUniversallyLeftAdjointable hw hw' sq h
      (ε := adj.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk M))
      (fun K => (adj.homotopyCategoryAdjunction.homEquiv K _).symm.bijective) K)
  exact eqToHom_comp_map_component adj.ι₀_counit adj.ι₁_counit H₀ H₁ M _

/-- **Local systems with a tuple** are a base change of local systems. -/
theorem isPullback_localSystemsWithTuplesMap {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k} (r : W ⟶ W') (ι : Type u) :
    IsPullback (Hom.points (forgetTuple X W ι)) (Hom.points (localSystemsWithTuplesMap X r ι))
      (Hom.points (localSystemsMap X r)) (Hom.points (forgetTuple X W' ι)) := by
  have h := IsPullback.of_hasPullback (localSystems X W).proj (tuplesDeRham X ι).proj
  have h' := IsPullback.of_hasPullback (localSystems X W').proj (tuplesDeRham X ι).proj
  have e : Hom.points (localSystemsWithTuplesMap X r ι) ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have e' : Hom.points (localSystemsMap X r) ≫ (localSystems X W').proj = (localSystems X W).proj :=
    Hom.points_proj _
  have h₁ : IsPullback (Hom.points (localSystemsWithTuplesMap X r ι) ≫ pullback.snd _ _)
      (Hom.points (forgetTuple X W ι)) (tuplesDeRham X ι).proj
        (Hom.points (localSystemsMap X r) ≫ (localSystems X W').proj) := by
    rw [e, e']
    exact h.flip
  exact (IsPullback.of_right h₁ (pullback.lift_fst _ _ _) h'.flip).flip

/-- Over one set of labels the pullbacks to new labels are those to local systems with tuples. -/
theorem exists_isEquivalence_aloneSheaves {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (J : AloneLabels.{u + 1}) :
    ∃ E : (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin (J.card + 1)))) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (plainProj (spectralFamily.proj X W)) (nerveMap
          (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.relabel)))
            (nerveEquiv.symm J),
      IsEquivalence E ∧ E ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        fromTupleSheaves X W (J.card + 1) ≫ (fibre _ _).ι ∧
      lift (SSet.const (nerveEquiv.symm J)) (𝟙 _) ≫ aloneSheaves X W =
        underlyingPullback (forgetTuple X W _) ≫ E ≫ (fibre _ _).ι := by
  obtain ⟨E, hE, he⟩ := exists_isEquivalence_aloneModules X W (nerveEquiv.symm J)
  refine ⟨E, hE, he, (isPullback_aloneModules X W).hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((lift_const_aloneSheaves X W J).trans
      ((congrArg (_ ≫ ·) he.symm).trans (((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (aloneSheaves_snd X W)).trans
      ((lift_fst _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _
        _).trans ((congrArg (E ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))).trans
          (comp_const _ _))).symm))

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W W' : Prestack k} (r : W ⟶ W')

/-- **Direct images of sheaves on local systems** commute with pullback to new labels. -/
theorem equivalent_aloneSheaves_rightAdjoint
    {hQ' : Quasicategory (QCoh (localSystems X W') : SSet.{u + 1})}
    {hQ : Quasicategory (QCoh (localSystems X W) : SSet.{u + 1})}
    {q : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ'⟩}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (localSystemsMap X r))) q)
    {h' : Quasicategory (aloneModules (plainProj (spectralFamily.proj X W')))}
    {h : Quasicategory (aloneModules (plainProj (spectralFamily.proj X W)))}
    {G : (⟨_, h⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, h'⟩} {adjG : InfinityCat.Adjunction
      (ObjectProperty.homMk (pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) _)) G}
    (hG : adjG.IsOver (pullback.snd _ _) (pullback.snd _ _)) :
    AreNaturallyEquivalentOver (pullback.snd _ _) (_ ◁ q.hom ≫ aloneSheaves X W')
      (aloneSheaves X W ≫ G.hom) := by
  have hS := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hS' := SpectralFibration.isCoCartesianFibration_spectralFamily X W'
  have := (hS.of_isPullback (isPullback_aloneModules X W)).1
  have := (hS'.of_isPullback (isPullback_aloneModules X W')).1
  refine equivalent_whiskerLeft_rightAdjoint hG adj (aloneSheaves_snd X W') (aloneSheaves_snd X W)
    (whiskerLeft_aloneSheaves X r) fun s => ?_
  obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨E', hE', he', hs'⟩ := exists_isEquivalence_aloneSheaves X W' J
  obtain ⟨E, hE, he, hs⟩ := exists_isEquivalence_aloneSheaves X W J
  have := hE.1
  have e := localSystemsWithTuplesMap_forgetTuple X r (ULift.{u} (Fin (J.card + 1)))
  refine ⟨_, _, hE.1, E', E, underlyingPullback (localSystemsWithTuplesMap X r _), _, _, hE', hE,
    (isPullback_aloneModules X W).hom_ext ?_ ?_, hs', hs, ?_, fun M K H₀ H₁ => ?_⟩
  · have hF : pulledMap (plainRestriction X r) (pullback.lift_snd _ _ _) _ ≫
        pullback.fst (plainProj (spectralFamily.proj X W)) (nerveMap
          (NewLabels.over (PlainOperator.moduleObject.{u + 1} 0) ⋙ LabelledOperator.relabel)) ≫
            pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ spectralRestriction X r :=
      (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)))
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun f => E' ≫ (fibre _ _).ι ≫ f) hF).trans ?_
    rw [Category.assoc, Category.assoc, he, ← fromTupleSheaves_spectralRestriction,
      ← reassoc_of% he']
  · rw [Category.assoc, Category.assoc, hG.1, Category.assoc, Category.assoc]
    exact ((congrArg (E' ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)).trans
      ((congrArg (fun f => _ ≫ E ≫ f) (fibre_ι_comp _ _)).trans (comp_const _ _)).symm
  · exact (Prestack.underlyingPullback_comp _ _).symm.trans ((congrArg (fun f =>
      underlyingPullback f) e.symm).trans (Prestack.underlyingPullback_comp _ _))
  · exact bijective_counit_of_isUniversallyLeftAdjointable
      (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _)
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ (tuplesDeRham X _).property)
      (isPullback_localSystemsWithTuplesMap X r _) e.symm adj H₀ H₁ M K

end Sheaves

end SatakeTheory.CoarseFunctor

end
