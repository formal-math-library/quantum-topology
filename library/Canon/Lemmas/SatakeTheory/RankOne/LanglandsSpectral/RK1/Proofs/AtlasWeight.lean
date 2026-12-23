import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DeRhamPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightAtPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.DegreeSplitAtlas
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmDescent

/-!
# The weight of a Poincaré bundle over the atlas of one degree

Let `W` parametrise by a universal bundle the part of degree `d` of the Picard stack.  Pullback
along the atlas is conservative on D-modules, and a point of `W_dR` is a line bundle of degree
`d`, so over any `A'` with a conservative map to `W_dR` a Poincaré bundle is `g ^ d` times the
pullback of a line bundle on the other factors.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.IsUniversal.isConservative_dmodPullback_degreeAtlas`
* `LanglandsSpectral.RK1.exists_pointMap_degree`: points of `W_dR` have degree `d`.
* `LanglandsSpectral.RK1.exists_weight_shape_degreeAtlas`: the shape over the atlas.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement
open DerivedGeometry.PerfectStacks SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section General

variable {A B C : ClassicalPrestack k}

omit [IsAlgClosed k] in
/-- Pullback along a composite of maps of prestacks in groupoids. -/
theorem dmodPullback_basedComp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.dmodPullback (BasedFunctor.comp F G) =
      ClassicalPrestack.dmodPullback G ≫
        Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F) :=
  (congrArg Prestack.underlyingPullback (show ClassicalPrestack.deRhamMap (BasedFunctor.comp F G) =
    ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G from rfl)).trans
      (Prestack.underlyingPullback_comp _ _)

omit [CharZero k] [IsAlgClosed k] in
/-- A point of a composite is the composite at the point. -/
theorem baseSection_comp_deRhamMap {E : ClassicalPrestack k}
    (T : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      A.toBasedCategory) (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ E.toBasedCategory) :
    (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap T) ≫
        ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G =
      BasePoint.baseSection k ≫
        ClassicalPrestack.deRhamMap (BasedFunctor.comp T (BasedFunctor.comp F G)) :=
  Category.assoc _ _ _

omit [CharZero k] [IsAlgClosed k] in
/-- A point of `D × A` and the point `Z` as a point of the swapped product. -/
theorem lift_point_comp_map_swap {Z D A L P : Prestack k} (ρ : Prestack.point k ⟶ D)
    (σ : Prestack.point k ⟶ A) (Ψ : Prestack.prod D Z ⟶ L) (f : A ⟶ P) :
    Prestack.prod.lift (Prestack.prod.map (𝟙 Z) ρ)
        (Prestack.toPoint (Prestack.prod Z (Prestack.point k)) ≫ σ) ≫
      Prestack.prod.map (Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D) ≫ Ψ) f =
    Prestack.prod.fst Z (Prestack.point k) ≫
      Prestack.prod.lift (Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) ≫ Ψ)
        (Prestack.toPoint Z ≫ σ ≫ f) := by
  refine Prestack.prod.hom_ext ?_ ?_
  · have e : Prestack.prod.map (𝟙 Z) ρ ≫
        Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D) =
        Prestack.prod.fst Z (Prestack.point k) ≫
          Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) := by
      refine Prestack.prod.hom_ext ?_ ?_
      · simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.map_snd]
        rw [← Category.assoc, Prestack.toPoint_ext (Prestack.prod.fst Z _ ≫ Prestack.toPoint Z)
          (Prestack.prod.snd Z (Prestack.point k))]
      · simp only [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.map_fst]
    simp only [Category.assoc, Prestack.prod.map_fst, Prestack.prod.lift_fst]
    rw [← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, e, Category.assoc]
  · simp only [Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd]
    rw [← Category.assoc, Prestack.prod.lift_snd, Category.assoc, ← Category.assoc
      (Prestack.prod.fst Z _), Prestack.toPoint_ext (Prestack.prod.fst Z _ ≫ Prestack.toPoint Z)
        (Prestack.toPoint (Prestack.prod Z (Prestack.point k)))]

/-- A composite of conservative maps is conservative. -/
theorem isConservative_comp {P Q R : SSet.{w}} {f : P ⟶ Q} {g : Q ⟶ R} (hf : IsConservative f)
    (hg : IsConservative g) : IsConservative (f ≫ g) :=
  fun _ _ e he => hf e (hg (e.map f) (isInvertibleEdge_of_edge_eq rfl he))

/-- A map is conservative when, after an equivalence, it is equivalent to a conservative one. -/
theorem isConservative_of_comp_equivalence {P Q R : SSet.{w}} [Quasicategory P] [Quasicategory Q]
    [Quasicategory R] {s : P ⟶ Q} {s' : Q ⟶ P} (hs' : InfinityCat.IsEquivalence s')
    (h : AreNaturallyEquivalent (s' ≫ s) (𝟙 Q)) {f : Q ⟶ R} {v : P ⟶ R}
    (hv : IsConservative v) (hf : AreNaturallyEquivalent (s ≫ f) v) : IsConservative f := by
  have hc : IsConservative (s' ≫ v) := fun _ _ a ha =>
    hs'.isInvertibleEdge_of_map a (hv (a.map s') (isInvertibleEdge_of_edge_eq rfl ha))
  refine hc.of_areNaturallyEquivalent ((hf.comp_left s').symm.trans ?_)
  have h' := h.comp_right f
  rwa [Category.assoc, Category.id_comp] at h'

end General

section Atlas

variable {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {W : Over (Spec (CommRingCat.of k))} {r : (picardDegreeFunctor x d).RepresentableBy W}

/-- The pullbacks along the atlas and the splitting compose to that along the atlas with the
trivial bundle. -/
theorem IsUniversal.areNaturallyEquivalent_split_comp {Lu : (X ⊗ W).left.LineBundle}
    (hLu : IsUniversal r Lu) :
    AreNaturallyEquivalent
      (ClassicalPrestack.dmodPullback (degreePieceSplit x (surjective_app_snd_left x) r) ≫
        Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree)))
      (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) := by
  have h := hLu.areNaturallyEquivalent_dmodPullback_split
  rw [dmodPullback_basedComp] at h
  exact h

/-- **Pullback of D-modules along the atlas of one degree is conservative.** -/
theorem IsUniversal.isConservative_dmodPullback_degreeAtlas {Lu : (X ⊗ W).left.LineBundle}
    (hLu : IsUniversal r Lu) :
    IsConservative (Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree))) := by
  have := (Prestack.isStableCategory_qcoh (schemePrestack W).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (schemeTimesGm W).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (degreePiece X d).deRham).quasicategory
  obtain ⟨hA, hB, e', h₁, h₂⟩ :=
    isEquivalence_dmodPullback_degreePieceSplit x (surjective_app_snd_left x) r
  exact isConservative_of_comp_equivalence ⟨hB, hA, _, h₂.symm, h₁.symm⟩ h₂
    (isConservative_dmodPullback_schemeToTimesGm W) hLu.areNaturallyEquivalent_split_comp

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **A point of `W_dR` is a line bundle of degree `d`.** -/
theorem exists_pointMap_degree {Lu : (X ⊗ W).left.LineBundle} (hd : HasFibreDegree Lu.1 d)
    (σ : Prestack.point k ⟶ (schemePrestack W).deRham) :
    ∃ (F : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory)
      (M : (X ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))).left.Modules)
      (hM : M.IsInvertible),
      pointBundleClass (F.obj (groundObject k)) (F.w_obj _) = Scheme.LineClass.mk M hM ∧
      M.HasLineDegree (snd X ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))).left d ∧
      σ ≫ ClassicalPrestack.deRhamMap (degreeAtlas Lu hd) ≫
          ClassicalPrestack.deRhamMap (degreePieceι X d) =
        BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap F := by
  obtain ⟨t, rfl⟩ := exists_point_deRham_eq W σ
  let T := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map t)
  let F := BasedFunctor.comp T (BasedFunctor.comp (degreeAtlas Lu hd) (degreePieceι X d))
  let c : (degreePoints X d).obj ⟨CommAlgCat.of k k⟩ :=
    ((degreeAtlas Lu hd).obj (T.obj (groundObject k))).fiber
  refine ⟨F, c.obj.of.obj, c.obj.of.property, pointBundleClass_mk c.obj, ?_,
    baseSection_comp_deRhamMap T _ _⟩
  exact (c.property k _ (𝟙 _)).of_iso
    ((Scheme.Modules.pullbackCongr
      (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id X _))).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _)

end Atlas

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {Z J O : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
  {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsGeneratingLineBundle Z L)
  {g : (Prestack.SheafClasses Z)ˣ} (hg : Units.val g = sheafClass L)
  {π : Prestack.point k ⟶ Z} (hπ : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) η π)
  (uJ : J ⟶ LanglandsStatement.localSystems X Z) (uO : O ⟶ LanglandsStatement.localSystems X Z)
  (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z)
  (hU : pullbackClass (Prestack.prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
    pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
        Prestack.prod.snd J O ≫ uO) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) *
      pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) (schemeDeRham X) ≫
        Prestack.prod.snd (Prestack.prod J O) Z) (sheafClass L))
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (ha : HasPointValues a) (hm : HasTensorValues m)
  {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
     (picardPrestack X).deRham) :
    SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P)
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {W : Over (Spec (CommRingCat.of k))} {r : (picardDegreeFunctor x d).RepresentableBy W}
  {Lu : (X ⊗ W).left.LineBundle} (hLu : IsUniversal r Lu)

include hq hη hL hg hπ hU ha hm hP hLu in
/-- **Over the atlas of degree `d` a Poincaré bundle has the weight `d`.** -/
theorem exists_weight_shape_degreeAtlas {A' : Prestack k}
    (c₀ : A' ⟶ (schemePrestack W).deRham)
    (hc₀ : IsConservative (Prestack.underlyingPullback c₀))
    (hDA : Prestack.IsPerfectArtinStack (Prestack.prod (Prestack.prod J O) A')) {κ : Type w}
    {y : κ → (Prestack.dgPoints (Prestack.prod (Prestack.prod J O) A') : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, Prestack.IsAffineOpenPoint (Prestack.prod (Prestack.prod J O) A') (y i).1.1)
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k)
        (Prestack.prod (Prestack.prod J O) A').proj z) → ∃ i, Nonempty (Edge (y i).1.1 z))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i))) :
    ∃ (A' : Prestack k) (c : A' ⟶ (degreePiece X d).deRham),
      IsConservative (Prestack.underlyingPullback c) ∧
      ∃ K₁ : (Prestack.QCoh (Prestack.prod (Prestack.prod J O) A') : SSet.{u + 1}) _⦋0⦌,
        Prestack.IsLineBundle _ K₁ ∧
        pullbackClass (Prestack.prod.map
            (Prestack.prod.lift (Prestack.prod.snd Z (Prestack.prod J O))
              (Prestack.prod.fst Z (Prestack.prod J O)) ≫ Ψ)
            (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass P) =
          pullbackClass (Prestack.prod.fst (Prestack.prod Z (Prestack.prod J O)) A' ≫
              Prestack.prod.fst Z (Prestack.prod J O)) (Units.val (g ^ d)) *
            pullbackClass (Prestack.prod.map (Prestack.prod.snd Z (Prestack.prod J O))
              (𝟙 A')) (sheafClass K₁) := by
  let D := Prestack.prod J O
  let c : A' ⟶ (degreePiece X d).deRham :=
    c₀ ≫ ClassicalPrestack.deRhamMap (degreeAtlas Lu hLu.hasFibreDegree)
  let Ψ' := Prestack.prod.lift (Prestack.prod.snd Z D) (Prestack.prod.fst Z D) ≫ Ψ
  let ψ := Prestack.prod.map Ψ' (c ≫ ClassicalPrestack.deRhamMap (degreePieceι X d))
  let s := Prestack.prod.map (Prestack.prod.lift (Prestack.toPoint D ≫ π) (𝟙 D)) (𝟙 A')
  let Q := (Prestack.underlyingPullback ψ).app (op ⦋0⦌) P
  have hQ : Prestack.IsLineBundle _ Q := hP.1.pullback ψ
  refine ⟨A', c, ?_, (Prestack.underlyingPullback s).app (op ⦋0⦌) Q, hQ.pullback s, ?_⟩
  · rw [Prestack.underlyingPullback_comp]
    exact isConservative_comp hLu.isConservative_dmodPullback_degreeAtlas hc₀
  rw [← Prestack.pullbackClass_sheafClass s Q, Prestack.pullbackClass_sheafClass ψ P]
  refine sheafClass_eq_weight_mul_prod hq hη hL hg d hπ hDA hy hcov hft hQ fun ρ σ => ?_
  rw [show sheafClass Q = pullbackClass ψ (sheafClass P) from
    (Prestack.pullbackClass_sheafClass ψ P).symm]
  obtain ⟨F, M, hM, hF, hd, hFσ⟩ := exists_pointMap_degree hLu.hasFibreDegree (σ ≫ c₀)
  let h := Prestack.prod.lift (Prestack.toPoint Z ≫ ρ) (𝟙 Z) ≫ Ψ
  have hw := pullbackClass_poincare_at_point uJ uO Ψ hU ρ hL.1 hg hP ha hm F hM hF hd
  rw [← hw, Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass]
  congr 1
  congr 1
  refine (lift_point_comp_map_swap ρ σ Ψ _).trans ?_
  simp only [c, Category.assoc] at hFσ ⊢
  rw [hFσ]
  exact congrArg (fun q => Prestack.prod.fst Z (Prestack.point k) ≫ Prestack.prod.lift _ q)
    (Category.assoc _ _ _).symm

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
