import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSlice
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingStack.Sections.Proofs.ValueDerived
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.RepresentationSheaves
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The regular representation is the pushforward from the slice at the trivial torsor

On a classifying stack `pt/G`, maps into the sheaf of the regular representation are maps of the
values at the trivial torsor into the field.  Maps into the pushforward of the structure sheaf of
the slice of `pt/G` under the trivial torsor are the same maps, the slice having the sheaves of
the point.  So the two sheaves are isomorphic in the monoidal homotopy category.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.PerfectStacks.exists_iso_pushforward_regular`: the isomorphism.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.SymmetricMonoidalInfinityCategory
  DerivedGeometry.ComoduleTuple SatakeTheory.RankOne.DerivedGeometry.ComoduleTuple
  DerivedGeometry.TrivialTorsors SatakeTheory.RankOne.DerivedGeometry.TrivialTorsors
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

section Universal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {S : Type u₁} [Category.{v₁} S] {Q : Type u₂} [Category.{v₂} Q] {C : Type u₃}
  [Category.{v₃} C] {M : Type u₄} [Category.{v₄} M] {F : S ⥤ Q} {L : Q ⥤ C} {E : C ⥤ M}
  {Γ : C ⥤ Q} {v : S ⥤ M}

/-- An object corepresenting maps of values into `E N` is the pushforward of `N`, when values are
read through equivalences. -/
theorem nonempty_iso_rightAdjoint_of_universal [F.IsEquivalence] [E.IsEquivalence] (adj : L ⊣ Γ)
    (θ : F ⋙ L ⋙ E ≅ v) {a : S} {T : M} (κ : v.obj a ⟶ T)
    (hκ : ∀ x, Function.Bijective fun f : x ⟶ a => v.map f ≫ κ) {N : C} (i : T ≅ E.obj N) :
    Nonempty (F.obj a ≅ Γ.obj N) := by
  let ψ : L.obj (F.obj a) ⟶ N := E.preimage (θ.hom.app a ≫ κ ≫ i.hom)
  let φ : F.obj a ⟶ Γ.obj N := adj.homEquiv _ _ ψ
  have key : ∀ x, Function.Bijective fun f : x ⟶ a => F.map f ≫ φ := fun x => by
    refine ((Function.Bijective.of_comp_iff'
      (((adj.homEquiv (F.obj x) N).symm.trans
        (Functor.FullyFaithful.ofFullyFaithful E).homEquiv).bijective) _).1 ?_)
    refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
      (((Iso.refl _).homFromEquiv.trans
        ((θ.app x).symm.homFromEquiv.trans i.homToEquiv)).bijective.comp (hκ x))
    have hθ := θ.hom.naturality_assoc f (κ ≫ i.hom)
    simp [φ, Adjunction.homEquiv_naturality_left_symm, ψ, ← hθ]
  obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) (Γ.obj N)
  obtain ⟨s, hs⟩ := (key x).2 e.hom
  refine ⟨⟨φ, e.inv ≫ F.map s, ?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ := F.map_surjective (φ ≫ e.inv ≫ F.map s)
    have : t = 𝟙 a := (key a).1 (by simp [ht, hs])
    rw [← ht, this, F.map_id]
  · simp [hs]

end Universal

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Values at the origin of complexes of representations with isomorphic underlying complexes are
isomorphic. -/
theorem nonempty_iso_value_of_underlying {X Y : Point k H}
    (e : ((_root_.Comod.forget k H).mapHomologicalComplex _).obj ((toCochainFunctor k H).obj X) ≅
      ((_root_.Comod.forget k H).mapHomologicalComplex _).obj ((toCochainFunctor k H).obj Y)) :
    Nonempty ((mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).obj
        ((toSectionsHo k H).obj X) ≅
      (mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))).obj
        ((toSectionsHo k H).obj Y)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨E, ⟨ι⟩⟩ := exists_equivalence_ho_vect_derivedCategory (k := k)
  have : (Comod.baseChangeHo k).IsEquivalence := isEquivalence_baseChange_resolvedToGround k
  let β : ∀ X : Point k H, (Comod.valueHo k H ⋙ E.functor).obj ((toSectionsHo k H).obj X) ≅
      DerivedCategory.Q.obj (((_root_.Comod.forget k H).mapHomologicalComplex _).obj
        ((toCochainFunctor k H).obj X)) := fun X =>
    E.functor.mapIso ((Comod.valueHoIso k H).app X) ≪≫ ι.app _ ≪≫
      DerivedCategory.Q.mapIso ((modelModuleIso k H).app X).symm
  exact ⟨(Comod.baseChangeHo k ⋙ E.functor).preimageIso
    (β X ≪≫ DerivedCategory.Q.mapIso e ≪≫ (β Y).symm)⟩

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

include hm in
/-- **The regular representation is the pushforward of the structure sheaf** of the slice under
the trivial torsor. -/
theorem exists_iso_pushforward_regular {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {π : Prestack.point k ⟶ BG} (hπ : IsTrivialTorsorPoint k H η π)
    {s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints BG : SSet.{u + 1})}
    (hs : s ≫ Prestack.dgPoints.algebra BG = TrivialTorsors.resolutionsMap k H)
    (hsη : AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ BG.points)
      (s ≫ (Prestack.dgPoints BG).ι ≫ fst _ _))
    {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (Prestack.qcohMonoidal hm BG).total}
    (hG : IsSymMonFunctor (sectionsProj k H) (Prestack.qcohProj BG) G)
    (hGe : InfinityCat.IsEquivalence G)
    (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
      (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s
        ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs))) (𝟙 _))
    {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm
          (Prestack.pointSlice BG (η.left.app _ (trivialTorsor k H))))) ⥤
        Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm BG))}
    (adj : Prestack.pullbackColourMap hm
      (Prestack.pointSlice.toBase BG (η.left.app _ (trivialTorsor k H))) ⊣ Γ) :
    Nonempty ((representationClass k H (InfinityCat.underlyingMap G hG.1) ⋙
        underlyingToColours (Prestack.qcohMonoidal hm BG)).obj
          ((_root_.Comod.cofree k H).obj (ModuleCat.of k k)) ≅ Γ.obj (𝟙_ _)) := by
  have hT := isEquivalence_toAnimated (k := k)
  let p := Prestack.pointSlice.toBase BG (η.left.app _ (trivialTorsor k H))
  obtain ⟨j, hj, hinit⟩ := Prestack.exists_lift_pointSlice_trivialTorsor hT hπ
  let P := Prestack.pointSlice BG (η.left.app _ (trivialTorsor k H))
  obtain ⟨B, hBa, hB, hBe, -⟩ := exists_originComparison k H
  let w := (Prestack.dgPointsMap j).app _ (Prestack.groundPoint k)
  let Ev : (Prestack.QCohTensor P : SSet.{u + 1}) ⟶
    DerivedGeometry.Mod (algebraVertex (resolvedGround k)) :=
    Prestack.evaluation P w ≫ B
  have hE := Prestack.isEquivalence_evaluation_lift hT hm.1 hinit
  have hEv : Ev ≫ modProj (algebraVertex (resolvedGround k)) = Prestack.qcohProj P :=
    (Category.assoc _ _ _).trans ((congrArg (Prestack.evaluation P w ≫ ·) hB.1).trans
      (Prestack.evaluation_proj P w))
  have hR := (isSymmetricMonoidal_modProj (resolvedGround k)).isCoCartesianFibration
  have := hR.1
  have := (Prestack.qcohMonoidal hm P).isSymmetricMonoidal.isCoCartesianFibration.1
  have := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hEve : InfinityCat.IsEquivalence (InfinityCat.fibreMap Ev hEv (NFin.pt 1)) :=
    ((hE.comp hBe).isEquivalenceOver
      (Prestack.qcohMonoidal hm P).isSymmetricMonoidal.isCoCartesianFibration hR
      hEv).isEquivalence_fibreMap _
  -- the value at the trivial torsor factors through the slice
  have hval : AreNaturallyEquivalentOver (modProj (algebraVertex (resolvedGround k)))
      (G ≫ Prestack.pullback p ≫ Ev) (sectionsValue k H) := by
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left G
      (areNaturallyEquivalentOver_pullback_sectionsValue hT hπ hs hsη hBa hB)
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (sectionsValue k H)
      (sectionsValue_proj k H) hGR
    simp only [Category.id_comp] at h₁ h₂
    have hpj : Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) =
          Prestack.pullback p ≫ Prestack.evaluation P w := by
      rw [← hj, Prestack.pullback_comp, Category.assoc]
      exact congrArg _ ((cancel_mono (DerivedGeometry.Mod _).ι).1 ((Category.assoc _ _ _).trans
        (Prestack.pullback_evaluation_ι j (Prestack.groundPoint k))))
    refine CatTransfer.areNaturallyEquivalentOver_trans hR ?_ h₂
    refine (congrArg (fun φ => AreNaturallyEquivalentOver (modProj _) φ _) ?_).mp h₁
    exact congrArg (G ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B) hpj).trans (Category.assoc _ _ _)))
  let g := InfinityCat.underlyingMap G hG.1
  let Ev₁ := InfinityCat.fibreMap Ev hEv (NFin.pt 1)
  have hfac : g ≫ Prestack.underlyingPullback p ≫ Ev₁ =
      InfinityCat.fibreMap (G ≫ Prestack.pullback p ≫ Ev)
        (by rw [Category.assoc, Category.assoc, hEv, Prestack.pullback_proj, hG.1])
        (NFin.pt 1) := by
    rw [← cancel_mono (fibre (modProj (algebraVertex (resolvedGround k))) (NFin.pt 1)).ι]
    simp only [g, Ev₁, Category.assoc, Straightening.fibreMap_ι]
    rfl
  have hho : AreNaturallyEquivalent (g ≫ Prestack.underlyingPullback p ≫ Ev₁)
      (sectionsValueUnderlying k H) := hfac ▸ hval.fibreMap (NFin.pt 1)
  have : Quasicategory (underlying (sectionsProj k H) : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (underlying (modProj (algebraVertex (resolvedGround k))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨θ₀⟩ := hho.nonempty_iso_hoFunctor
  -- read in the monoidal homotopy categories
  let DQ := Prestack.qcohMonoidal hm BG
  let DP := Prestack.qcohMonoidal hm P
  let LQ := underlyingToColours DQ
  let LP := underlyingToColours DP
  have := isEquivalence_underlyingToColours DP
  have := DQ.isSymmetricMonoidal.isCoCartesianFibration.1
  have hge : InfinityCat.IsEquivalence g :=
    (hGe.isEquivalenceOver (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
      DQ.isSymmetricMonoidal.isCoCartesianFibration hG.1).isEquivalence_underlyingMap
  let F := (hoFunctor.map g).toFunctor ⋙ LQ
  let E := LP.inv ⋙ (hoFunctor.map Ev₁).toFunctor
  have : F.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (isEquivalence_hoFunctor_map hge) (isEquivalence_underlyingToColours DQ)
  have : E.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    (Functor.isEquivalence_inv LP) (isEquivalence_hoFunctor_map hEve)
  let v := mapHomotopyCategory ((truncation 2).map (sectionsValueUnderlying k H))
  let pU := (hoFunctor.map (Prestack.underlyingPullback p)).toFunctor
  let θ₁ : LQ ⋙ Prestack.pullbackColourMap hm p ≅ pU ⋙ LP :=
    underlyingToColoursIso (C := DQ) (D := DP) (Prestack.isSymMonFunctor_pullback hm p)
  let θ : F ⋙ Prestack.pullbackColourMap hm p ⋙ E ≅ v :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (hoFunctor.map g).toFunctor
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ₁ E ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft pU
          ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight LP.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _)) ≪≫
      eqToIso ((congrArg (fun φ => (hoFunctor.map g).toFunctor ⋙ Cat.Hom.toFunctor φ)
          (hoFunctor.map_comp _ _)).symm.trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm) ≪≫ θ₀
  -- the unit
  obtain ⟨V₁, ⟨e₀⟩, ⟨e₁⟩⟩ :=
    exists_iso_unit_representationColours (isSymMonFunctor_toSections_comp hG)
  let e₂ : F.obj ((toSectionsHo k H).obj ((representationPoint k H).obj V₁)) ≅ 𝟙_ _ :=
    (representationColoursIso hG).app V₁ ≪≫ e₁
  let t : E.obj (𝟙_ _) ≅ v.obj ((toSectionsHo k H).obj ((representationPoint k H).obj V₁)) :=
    E.mapIso (Functor.Monoidal.εIso (Prestack.pullbackColourMap hm p) ≪≫
      (Prestack.pullbackColourMap hm p).mapIso e₂.symm) ≪≫ θ.app _
  -- the regular representation
  let V := (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of k k)
  obtain ⟨M, W, ε, hε, hd, hW, hbij, θM, ρ, -⟩ := ComoduleComplex.exists_cofreeComplex (H := H) V
  obtain ⟨κ, -, hκ⟩ := Comod.exists_counitValueHom hW ε hε hd hbij
  let K := HomologicalComplex.single (_root_.Comod.{u, u, u} k H) (ComplexShape.up ℤ) 0
  let q : ∀ V' : _root_.Comod.{u, u, u} k H,
      (toCochainFunctor k H).obj ((representationPoint k H).obj V') ≅ K.obj V' := fun V' =>
    (toCochainFunctor k H).asEquivalence.counitIso.app _
  let r : (representationPoint k H).obj ((_root_.Comod.cofree k H).obj (ModuleCat.of k k)) ≅
      ComoduleTuple.point M :=
    (toCochainFunctor k H).preimageIso (q _ ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (_root_.Comod.cofree k H)
        (ComplexShape.up ℤ) 0).app _).symm ≪≫ θM.symm)
  let eW : ((_root_.Comod.forget k H).mapHomologicalComplex _).obj
      ((toCochainFunctor k H).obj (ComoduleTuple.point W)) ≅
      ((_root_.Comod.forget k H).mapHomologicalComplex _).obj
        ((toCochainFunctor k H).obj ((representationPoint k H).obj V₁)) :=
    ρ ≪≫ (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).mapIso e₀.symm ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (_root_.Comod.forget k H)
        (ComplexShape.up ℤ) 0).app V₁).symm ≪≫
          ((_root_.Comod.forget k H).mapHomologicalComplex _).mapIso (q V₁).symm
  obtain ⟨τ⟩ := nonempty_iso_value_of_underlying eW
  obtain ⟨i⟩ := nonempty_iso_rightAdjoint_of_universal adj θ κ hκ (τ ≪≫ t.symm)
  exact ⟨F.mapIso ((toSectionsHo k H).mapIso r) ≪≫ i⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
