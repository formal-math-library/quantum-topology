import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineAdjoints
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.LanglandsStatement.RankOne.PointLineBundle
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ComponentPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ChartDetection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ComponentNegative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.DerivedPointModel.Splitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperExists

/-!
# One component over a prestack with finitely many affine charts

Let `U` have affine diagonal and finitely many affine charts of finite type, as the stack of a
separated scheme of finite type.  The shifts of the pushforwards of the structure sheaves of the
charts detect isomorphisms and their automorphisms are seen by the skyscrapers.  So a functor
between comonadic categories over the sheaves on `U` with split comonads, as the transform on one
component, is an equivalence, and no ample bundle on `U` is needed.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Ben-Zvi, Francis and Nadler, Proposition 3.19.

## Main results

* `LanglandsSpectral.RK1.exists_chart_generators`: the generators.
* `LanglandsSpectral.RK1.isEquivalence_of_derivedPoint_charts`: the component.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory Opposite DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  SatakeTheory.RankOne.DerivedGeometry.PerfectStacks InfinityCat InfinityCat.Operators
  InfinityFoundations LanglandsStatement.RankOne SatakeTheory.RankOne.LanglandsStatement.RankOne
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section Generators

variable {U : Prestack k} (hdiag : HasAffineDiagonal U.proj)
  {hC : Quasicategory (QCoh U : SSet.{u + 1})}
  (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
  {κ : Type w} [Finite κ] {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
  (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
  (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))
  (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
  (hsky : ∀ σ : Prestack.point k ⟶ U, ∃ s, IsSkyscraper σ s)

include hdiag hUp hy hyU hft hsky

/-- **The generators**: shifts of the pushforwards from the charts detect isomorphisms, and
their automorphisms are seen by maps to the shifts of skyscrapers. -/
theorem exists_chart_generators {C : Type v} [Category.{v} C] [HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ C) [T.IsEquivalence]
    (hT : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) n x z →
      Nonempty ((T.obj (hoObj x))⟦n⟧ ≅ T.obj (hoObj z)))
    {M M' : C ⥤ C} [M.Full] [M.Faithful] [M.PreservesZeroMorphisms] [M'.Faithful]
    [M'.PreservesZeroMorphisms] (hM : ∀ x, Nonempty (M.obj x ≅ x⟦(-1 : ℤ)⟧))
    (hM' : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧)) {ι : Type*} (Y : ι → C)
    (hY : ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ, ∃ i, Nonempty (Y i ≅ (T.obj (hoObj s))⟦m⟧)) :
    ∃ s : κ × ℤ → C,
      (∀ ⦃A B : C⦄ (m : A ⟶ B),
        (∀ j, Function.Bijective fun a : M.obj (s j) ⟶ A => a ≫ m) → IsIso m) ∧
      ∀ j (a : M.obj (s j) ⟶ M'.obj (s j)),
        (∀ i (φ : s j ⟶ Y i), M.map φ ≠ 0 → a ≫ M'.map φ ≠ 0) → IsIso a := by
  obtain ⟨x, hiso, hdet⟩ := exists_detecting_charts hdiag hUp hy hyU hft
  let : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) :=
    hoPreadditive (isStableCategory_qcoh U)
  have : Quasicategory (QCoh U : SSet.{u + 1}) := (isStableCategory_qcoh U).quasicategory
  let A := fun i => T.obj (hoObj (x i))
  have add : ∀ (Z : C) (a b c : ℤ), a + b = c → Nonempty (Z⟦a⟧⟦b⟧ ≅ Z⟦c⟧) := fun Z a b c h =>
    ⟨((shiftFunctorAdd' C a b c h).app Z).symm⟩
  refine ⟨fun j => (A j.1)⟦j.2⟧, fun P Q m hm =>
    Triangulated.isIso_of_bijective_of_detects (fun j : κ × ℤ => (A j.1)⟦j.2⟧⟦(-1 : ℤ)⟧)
      (fun j p => ?_) (fun Z hZ => ?_) m (fun j => ?_), fun j a ha => ?_⟩
  · obtain ⟨e₁⟩ := add (A j.1) (j.2 + p) (-1) (j.2 - 1 + p) (by ring)
    obtain ⟨e₂⟩ := add (A j.1) (j.2 - 1) p (j.2 - 1 + p) rfl
    obtain ⟨e₃⟩ := add (A j.1) j.2 (-1) (j.2 - 1) rfl
    exact ⟨(j.1, j.2 + p), ⟨e₁ ≪≫ e₂.symm ≪≫ (shiftFunctor C p).mapIso e₃.symm⟩⟩
  · let Z₀ := T.objPreimage Z
    refine (T.map_isZero (hdet Z₀ fun n m z hz => ⟨fun a b => T.map_injective ?_⟩)).of_iso
      (T.objObjPreimageIso Z).symm
    obtain ⟨e⟩ := hT m _ _ hz
    obtain ⟨e'⟩ := add (A n) (m + 1) (-1) m (by ring)
    refine (cancel_epi (e' ≪≫ e).hom).1 ((cancel_mono (T.objObjPreimageIso Z).hom).1 ?_)
    exact (hZ (n, m + 1) _).trans (hZ (n, m + 1) _).symm
  · obtain ⟨e⟩ := hM ((A j.1)⟦j.2⟧)
    refine ⟨fun a b h => (cancel_epi e.hom).1 ((hm j).1 ?_), fun c => ?_⟩
    · simp only [Category.assoc, show a ≫ m = b ≫ m from h]
    · obtain ⟨a, ha⟩ := (hm j).2 (e.hom ≫ c)
      exact ⟨e.inv ≫ a, (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) ha).trans
        (e.inv_hom_id_assoc c))⟩
  · refine CategoryTheory.isIso_of_forall_comp_map_ne_zero ((hM' _).some ≪≫ (hM _).some.symm)
      (fun i => ⟨(hM' (Y i)).some ≪≫ (hM (Y i)).some.symm⟩) (fun u hu => ?_) a ha
    obtain ⟨w, rfl⟩ := (shiftFunctor C j.2).map_surjective u
    obtain ⟨v, rfl⟩ := T.map_surjective w
    have : IsIso v := hiso j.1 hsky v
      fun σ s hs φ hφ => by
        obtain ⟨i, ⟨e⟩⟩ := hY σ s hs j.2
        obtain ⟨ψ, hψ⟩ := hu i ((shiftFunctor C j.2).map (T.map φ) ≫ e.inv) (fun h => hφ (by
          exact T.map_injective ((shiftFunctor C j.2).map_injective
            ((cancel_mono e.inv).1 (h.trans (by rw [T.map_zero, Functor.map_zero, zero_comp]))))))
        obtain ⟨ψ₁, hψ₁⟩ := (shiftFunctor C j.2).map_surjective (ψ ≫ e.hom)
        obtain ⟨ψ₂, rfl⟩ := T.map_surjective ψ₁
        refine ⟨ψ₂, fun h => hψ ?_⟩
        rw [← cancel_mono e.hom, zero_comp, Category.assoc, ← hψ₁, ← Functor.map_comp,
          ← T.map_comp, h, T.map_zero, Functor.map_zero]
    infer_instance

/-- **One component is an equivalence**: for two adjunctions over `C` with comonads split by
functors with the values of the shifts, compatible along the left adjoint `l`, the map of comonads
being invertible at a set of objects whose values include the shifts of the skyscrapers. -/
theorem isEquivalence_of_component_charts {C D E : SSet.QCat.{u + 1}} {l : D ⟶ E} {r : E ⟶ D}
    {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E} {h : C ⟶ D}
    (adj : Bicategory.Adjunction l r) (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')
    (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β]
    (hf : IsConservative f.hom) (hf' : IsConservative f'.hom)
    (hlim : ∀ z : E.obj _⦋0⦌, ∃ (K : SSet.{u + 1}) (c : K ⊗ Δ[1] ⟶ E.obj.op),
      InfinityCat.IsColimitCocone c (opObjEquiv.symm z) ∧
      InfinityCat.IsColimitCocone (c ≫ opFunctor.map f'.hom) (opObjEquiv.symm (f'.hom.app _ z)) ∧
      ∀ i : K _⦋0⦌, ∃ x, opObjEquiv ((ι₀ ≫ c).app _ i) = g'.hom.app _ x)
    [HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory]
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory]
    [(InfinityCat.HoCat.functor (𝟙 C)).Additive] [(InfinityCat.HoCat.functor (h ≫ f)).Additive]
    (N : ((truncation 2).obj C.obj).HomotopyCategory ≌ ((truncation 2).obj C.obj).HomotopyCategory)
    [N.functor.Additive] (hN₁ : ∀ x, Nonempty (N.functor.obj x ≅ x⟦(1 : ℤ)⟧))
    {M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    [M'.Full] [M'.Faithful] [M'.PreservesZeroMorphisms]
    (hM₁ : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧))
    (q : TwoCells.toHo.obj (h ≫ f) ⟶ N.functor)
    (hq : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q.app a = 0)
    (hN : ∀ a, Nonempty (ShortComplex.mk _ _ (hq a)).Splitting)
    {ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f')}
    (hι' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0)
    (hM' : ∀ x, Nonempty (ShortComplex.mk _ _ (hι' x)).Splitting)
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory)
    [T.IsEquivalence]
    (hT : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌), IsShift (QCoh U : SSet.{u + 1}) n x z →
      Nonempty ((T.obj (hoObj x))⟦n⟧ ≅ T.obj (hoObj z)))
    (P : Set (D.obj _⦋0⦌))
    (hP : ∀ d ∈ P, IsIso ((TwoCells.toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app
      (Truncated.HomotopyCategory.mk (f.hom.app _ d))))
    (hPs : ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ,
      ∃ d ∈ P, Nonempty (Truncated.HomotopyCategory.mk (f.hom.app _ d) ≅ (T.obj (hoObj s))⟦m⟧)) :
    InfinityCat.IsEquivalence l.hom := by
  have hM : ∀ x, Nonempty (N.inverse.obj x ≅ x⟦(-1 : ℤ)⟧) := fun x => by
    obtain ⟨e⟩ := hN₁ (N.inverse.obj x)
    exact ⟨(shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).symm.app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (e.symm ≪≫ N.counitIso.app x)⟩
  obtain ⟨s, hdet, hs⟩ := exists_chart_generators hdiag hUp hy hyU hft hsky T hT hM hM₁
    (fun d : P => Truncated.HomotopyCategory.mk (f.hom.app _ d.1)) fun σ s hσ m =>
      let ⟨d, hd, e⟩ := hPs σ s hσ m
      ⟨⟨d, hd⟩, e⟩
  exact TwoCells.isEquivalence_of_split_comonad adj₁ adj₂ adj adj₀ β hf hf' hlim N.toAdjunction
    q hq hN hι' hM' s hdet P hP fun j a ha => hs j a fun d φ => ha d.1 d.2 φ

end Generators

/-- **One component is an equivalence**, for the derived point `O`: what is asked beyond the
geometry of `U` are the comonadic functor with split comonad, the square, and the behaviour of the
skyscrapers. -/
theorem isEquivalence_of_derivedPoint_charts [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {U O : Prestack k} (hdiag : HasAffineDiagonal U.proj)
    {κ : Type w} [Finite κ] {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
    (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (haff : IsAffineMorphism O.proj) (hO : UnitPushforwardSplits hm O)
    {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})}
    {hD₀ : Quasicategory (QCoh (pointProduct U O) : SSet.{u + 1})}
    (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    (hDs : HasSmallFillers.{u} (QCoh (pointProduct U O) : SSet.{u + 1}))
    {G : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hC₀⟩}
    (adj₀ : Bicategory.Adjunction (a := (⟨_, hC₀⟩ : SSet.QCat.{u + 1}))
      (b := (⟨_, hD₀⟩ : SSet.QCat.{u + 1})) (ObjectProperty.homMk
        (underlyingPullback (strictPullback.fst (toPoint U) (toPoint O) O.2))) G)
    {E : SSet.QCat.{u + 1}} (hE : IsStableCategory E.obj) (hEc : SSet.IsCocomplete.{u} E.obj)
    {f' : E ⟶ ⟨_, hC₀⟩} {g' : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ E}
    (adj₂ : Bicategory.Adjunction f' g') (hf'c : SSet.PreservesSmallColimits.{u} f'.hom)
    (hcons : IsConservative f'.hom)
    (htot : ∀ V : CosimplicialObjectIn E.obj, IsFSplit f'.hom V →
      HasPreservedTotalization f'.hom V)
    {l : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ E} {r : E ⟶ ⟨_, hD₀⟩} (adj : Bicategory.Adjunction l r)
    (β : l ≫ f' ⟶ G ≫ 𝟙 _) (hβ : IsIso β)
    (hright :
      letI : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
        hoPreadditive (isStableCategory_qcoh U)
      ∃ (M' : ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
          ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory)
        (ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f'))
        (w' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0),
        M'.Full ∧ M'.Faithful ∧ M'.PreservesZeroMorphisms ∧
        (∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting) ∧
        ∀ x z, IsShift (QCoh U : SSet.{u + 1}) (-1) x z →
          Nonempty (M'.obj (Truncated.HomotopyCategory.mk x) ≅ Truncated.HomotopyCategory.mk z))
    (hsimple : letI := hoPreadditive (isStableCategory_qcoh U)
      ∀ σ s, IsSkyscraper σ s → ∀ θ : hoObj s ⟶ hoObj (X := (QCoh U : SSet.{u + 1})) s,
        θ ≠ 0 → IsIso θ)
    (hnegative : ∀ σ s, IsSkyscraper σ s → ∀ n : ℤ, n < 0 →
      ∀ z : (QCoh U : SSet.{u + 1}) _⦋0⦌, IsShift (QCoh U : SSet.{u + 1}) n s z →
        Subsingleton (hoObj s ⟶ hoObj z))
    (hns : ∀ (R : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hD₀⟩) (adj₁ : Bicategory.Adjunction G R),
      ∀ σ s, IsSkyscraper σ s → ∀ (m : ℤ) (z : (QCoh U : SSet.{u + 1}) _⦋0⦌),
        IsShift (QCoh U : SSet.{u + 1}) m s z →
          ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj z) ∧
            ¬IsSplitMono ((InfinityCat.HoCat.functor l).map
              ((TwoCells.toHo.map adj₁.unit).app (Truncated.HomotopyCategory.mk d)))) :
    InfinityCat.IsEquivalence l.hom := by
  let C : SSet.QCat.{u + 1} := ⟨_, hC₀⟩
  let j := strictPullback.fst (toPoint U) (toPoint O) O.2
  have hst := isStableCategory_qcoh U
  -- pushforward along the derived point
  have hsq := (strictPullback.isPullback_points (toPoint U) (toPoint O) O.2).flip
  have hjl : leftFibrations (Hom.points j) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq O.2
  have hja : IsAffineMorphism (Hom.points j) :=
    IsAffineMorphism.of_isPullback (f := Hom.points (toPoint O)) haff hsq U.2
  have hj := leftFibrations_dgPointsMap j hjl
  have hjd := isAffineMorphism_dgPointsMap j hjl (isEquivalence_toAnimated k) hja
  obtain ⟨adjG⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₀⟩
  have hG : IsConservative G.hom := isConservative_affinePushforward j hj hjd adjG
  obtain ⟨hDp, -⟩ := exists_adjoints_affinePushforward j hj hjd hUp hDs
  obtain ⟨G₂, adjG₂, -, -, hcol₂, -⟩ := exists_affinePushforward j hj hjd hC₀ hD₀
  have hGc : SSet.PreservesSmallColimits.{u} G.hom :=
    preservesSmallColimits_of_areNaturallyEquivalent
      (fun _ hK => hUp.hasColimitsOfShape hK) hcol₂
      (adjG₂.areNaturallyEquivalent_right adjG (areNaturallyEquivalent_refl _))
  obtain ⟨R, ⟨adjR⟩⟩ := exists_adjunction_of_overObjects G fun d =>
    exists_isStronglyFinal_overObjects hDp (hasSmallFillers_of_locallySmall hUp.2.1) G.hom
      ((preservesSmallColimits_iff _).1 hGc) d
  obtain ⟨adj₁⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjR⟩
  -- the homotopy categories
  let _ : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive hst
  let _ : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := hoPreadditive hst
  let _ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := suspensionHasShift hst
  let _ : HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ := suspensionHasShift hst
  let _ : Preadditive ((truncation 2).obj C.obj).HomotopyCategory := hoPreadditive hst
  let φ := suspensionShiftIso hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory := this
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let _ : Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1})) :=
    cofiberPretriangulated hst φ
  let _ : Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory :=
    cofiberPretriangulated hst φ
  have := hE.quasicategory
  let _ : Preadditive (hoFunctor.obj E.obj) := hoPreadditive hE
  let _ : HasShift (hoFunctor.obj E.obj) ℤ := suspensionHasShift hE
  let φE := suspensionShiftIso hE
  have := hasZeroObject_hoFunctor hE.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj E.obj) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hE n
  let _ : Pretriangulated (hoFunctor.obj E.obj) := cofiberPretriangulated hE φE
  let _ : Preadditive ((truncation 2).obj E.obj).HomotopyCategory := hoPreadditive hE
  let _ : HasShift ((truncation 2).obj E.obj).HomotopyCategory ℤ := suspensionHasShift hE
  have : HasZeroObject ((truncation 2).obj E.obj).HomotopyCategory :=
    hasZeroObject_hoFunctor hE.exists_zero
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj E.obj).HomotopyCategory n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hE n
  let _ : Pretriangulated ((truncation 2).obj E.obj).HomotopyCategory :=
    cofiberPretriangulated hE φE
  obtain ⟨_, hF⟩ : ∃ h : (InfinityCat.HoCat.functor f').CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (InfinityCat.HoCat.functor f') h _ _ _ _ _ _ _ _ :=
    exists_isTriangulated_of_preservesSmallColimits (C := E.obj) (D := (QCoh U : SSet.{u + 1}))
      (F := f'.hom) hf'c hst.exists_zero φE φ hE.exists_zero
      (hasColimitsOfShape_of_isCocomplete hEc fun _ => inferInstance) (fun _ => Iff.rfl)
      fun _ => Iff.rfl
  have : (InfinityCat.HoCat.functor f').IsTriangulated := hF
  have hshift : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh U : SSet.{u + 1}) n x z →
        Nonempty ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) x)⟦n⟧ ≅
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) z) :=
    fun n x z h => (isShift_iff φ hst n x z).1 h
  -- the monad of the derived point
  obtain ⟨N, _, _, q, hq, hN, hN₁⟩ := exists_splitting_unit_derivedPoint hm haff hO adj₀
  have : (InfinityCat.HoCat.functor (𝟙 C)).Additive := ⟨fun {a b} {m n} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact (TwoCells.functor_id_map (C := C) (m + n)).trans (congrArg₂ (· + ·)
      (TwoCells.functor_id_map (C := C) m).symm (TwoCells.functor_id_map (C := C) n).symm)⟩
  have hN' : ∀ x, Nonempty (N.functor.obj x ≅ x⟦(1 : ℤ)⟧) := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨z, hz, ⟨e⟩⟩ := hN₁ x
    exact ⟨e ≪≫ (hshift 1 x z hz).some.symm⟩
  obtain ⟨M', ι', w', _, _, _, hs', hM'⟩ := hright
  have hM₁ : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧) := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
      ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) x)⟦(-1 : ℤ)⟧)
    obtain ⟨e⟩ := hM' x z ((isShift_iff φ hst (-1) x z).2 ⟨eqToIso hz.symm⟩)
    exact ⟨e ≪≫ eqToIso hz⟩
  -- the points
  let T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory :=
    𝟭 _
  have : T.IsEquivalence :=
    inferInstanceAs ((𝟭 (hoFunctor.obj (QCoh U : SSet.{u + 1})) :
      hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ _).IsEquivalence)
  obtain ⟨P, hP, hPs⟩ := exists_comonad_points adj₀ adj₁ adj₂ β hcons N hN' hM₁ q hq hN w' hs' T
    hsimple
    (fun σ s hs => eq_zero_of_skyscraper_shifts adj₂ hcons htot hE
      (fun n v h => by
        have := hE.quasicategory
        exact nonempty_shift_iso_of_isSuspension φ (isSuspension_map
          ((preservesSmallColimits_iff _).1 hf'c _ (small_horn_two 0))
          (fun v hv => isZeroVertex_app_of_preservesSmallColimits hf'c hst.exists_zero hv) h))
      hM₁ w' hs' T hshift hnegative hs)
    (fun σ s hs m => by
      obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
        ((Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) s)⟦m⟧)
      obtain ⟨d, ⟨e⟩, hd⟩ := hns R adj₁ σ s hs m z
        ((isShift_iff φ hst m s z).2 ⟨eqToIso hz.symm⟩)
      exact ⟨d, ⟨e ≪≫ eqToIso hz⟩, hd⟩)
  obtain ⟨adj₂'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₂⟩
  exact isEquivalence_of_component_charts hdiag hUp hy hyU hft
    (fun σ => exists_isSkyscraper_of_presentable hUp σ) adj adj₀ adj₁ adj₂ β hG hcons
    (fun z => by
      obtain ⟨K, c, hc, hcF, hx⟩ := adj₂'.exists_limit_of_cofree hcons htot z
      exact ⟨K, c, hc, hcF, fun i => (hx i).imp fun _ h => h.1⟩)
    N hN' hM₁ q hq hN w' hs' T hshift P hP hPs

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
