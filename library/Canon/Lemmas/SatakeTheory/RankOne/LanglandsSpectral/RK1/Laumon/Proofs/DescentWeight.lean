import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.TorsorClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TorsorsOfPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TrivialisedPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingGenerator
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.TorsorPoints

/-!
# Every line class of a scheme is, up to inversion, that of a generating line bundle at a torsor

Where a line class of a scheme is trivial the sheaf of the class is pulled back from the component
of the trivial torsor in the classifying stack, and these points cover.  So it is pulled back from
the classifying stack along one map of the stack of the scheme, and such a map is that of a torsor.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.RankOne.exists_torsor_isTorsorMap`: every map is that of a torsor.
* `LanglandsSpectral.RankOne.exists_isTorsorMap_pullbackClass_eq`: every class or its inverse
  is a value.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open AlgebraicGeometry.Scheme.LineClass (along)
open SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps (componentOver componentIncl componentSet
  leftFibrations_componentOver)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]
  {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) {Z : Prestack k}
  {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (LaurentPolynomial k) ζ)

omit [CharZero k] in
/-- An affine scheme over the field is quasicompact and separated. -/
theorem qcsSchemes_algSpec (R : CommAlgCat.{u} k) :
    qcsSchemes k ((algSpec (CommRingCat.of k)).obj (op R)) :=
  ⟨inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R)))),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩

variable [Algebra.Smooth k (LaurentPolynomial k)]

include hη hζ in
/-- **Every line class is pulled back from a generating line bundle, up to inversion.** -/
theorem exists_map_pullbackClass_eq
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
    (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
      ψ Y (along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L)
    (X : (qcsSchemes k).FullSubcategory) (a : X.obj.left.LineClass) :
    ∃ g : F.obj X.obj ⟶ Z,
      pullbackClass g (sheafClass L) = ψ X a ∨ pullbackClass g (sheafClass L) = ψ X a⁻¹ := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  obtain ⟨L₁, hL₁, hlift, -, hline⟩ := LineBundleMaps.exists_classifyingSheaf hζ
  obtain ⟨S, T, Ψ, hS, hTc, hTe, hΨ, hcomp⟩ := LineBundleMaps.exists_componentSheaf hζ
  let v₀ := torsorVertex (AddMonoidAlgebra k ℤ) ζ
  let Z₀ : Prestack k :=
    ⟨componentOver Z.obj v₀, leftFibrations_componentOver _ v₀ Z.property⟩
  let ι : Z₀ ⟶ Z := ObjectProperty.homMk (componentIncl Z.obj v₀)
  obtain ⟨g', -, hg'⟩ := hlift (pullbackClass (ι ≫ Ψ) (sheafClass T)) fun A f =>
    (hcomp (ι ≫ Ψ)).1 (fun y => by
      obtain ⟨e⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2
      exact ⟨e.map Ψ.hom.left⟩) A f
  obtain ⟨v₁, hv₁⟩ := hTc (sheafClass L₁)
  have hA : AreNaturallyEquivalentOver S.proj (Hom.points (g' ≫ v₁)) (Hom.points (ι ≫ Ψ)) := by
    rw [← hTe, ← pullbackClass_pullbackClass, hv₁, hg']
  obtain ⟨v, hv⟩ := hTc (ψ X a)
  -- the points at which the class is trivial
  have := full_trivialPointsMap a
  have := faithful_trivialPointsMap a
  let j := ClassicalPrestack.animatedPointsMap (trivialPointsMap a)
  have hj : ∀ {W : Over (animatedAlgebras k)}, IsDerivedStack W → IsLocalAlong j W := fun hW =>
    ClassicalPrestack.isLocalAlong_animatedPointsMap
      (fun C hC => ⟨_, _, _, hC.isAugmentedCechConerve_ofAlgebra hT⟩) (trivialPointsMap a)
      (exists_hom_trivialPoints a) hW
  let w : (schemeOrdinaryPoints k).obj X.obj ⟶ S.obj := η.app X.obj ≫ v.hom
  have hland : ∀ x, (j ≫ w).left.app (op ⦋0⦌) x ∈
      componentSet S.obj (Ψ.hom.left.app _ v₀) := fun x => by
    obtain ⟨⟨R, h, hh⟩, rfl⟩ := nerveEquiv.symm.surjective x
    let X' : (qcsSchemes k).FullSubcategory := ⟨_, qcsSchemes_algSpec R⟩
    let h' : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X.obj := h
    let f : X' ⟶ X := ObjectProperty.homMk h'
    let v' : F.obj X'.obj ⟶ S := F.map f.hom ≫ v
    have hv' : pullbackClass v' (sheafClass T) = 1 := by
      rw [← pullbackClass_pullbackClass, hv, ← hψn X X' f a,
        show along f.hom a = 1 from hh, map_one]
    let e : (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X'.obj)).obj := ⟨R, 𝟙 _⟩
    let y := (η.app X'.obj).left.app (op ⦋0⦌) (nerveEquiv.symm e)
    have hy := (hcomp v').2 (fun A g => by rw [hv', map_one]) y
    refine (congrArg (· ∈ componentSet S.obj (Ψ.hom.left.app _ v₀)) ?_).mp hy
    refine congrArg (v.hom.left.app (op ⦋0⦌)) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left (η.naturality h').symm) (op ⦋0⦌))
        (nerveEquiv.symm e)).trans ?_)
    refine congrArg ((η.app X.obj).left.app (op ⦋0⦌)) (ComposableArrows.ext₀ ?_)
    exact congrArg (Sigma.mk R) (Category.id_comp h')
  obtain ⟨u₀, hu₀⟩ := LineBundleMaps.exists_componentMap_comp Z.property S.property Ψ.hom hΨ
    (j ≫ w) hland
  obtain ⟨g₀, hg₀⟩ := (hj hζ.2.1).exists_comp_areNaturallyEquivalentOver Z.property
    (u₀ ≫ g'.hom)
  obtain ⟨g, hg⟩ := ((hη X.obj).2.2 Z.obj Z.property hζ.2.1
    ).exists_comp_areNaturallyEquivalentOver Z.property g₀
  have hq := leftFibrations.isCoCartesianFibration S.property
  have := S.property.innerFibration
  have hgv : AreNaturallyEquivalentOver S.proj (g ≫ v₁.hom).left v.hom.left := by
    refine ((hη X.obj).2.2 S.obj S.property hS).areNaturallyEquivalentOver S.property ?_
    refine (hj hS).areNaturallyEquivalentOver S.property ?_
    have h₁ : AreNaturallyEquivalentOver S.proj (j ≫ η.app X.obj ≫ g ≫ v₁.hom).left
        (j ≫ g₀ ≫ v₁.hom).left := by
      have := CatTransfer.areNaturallyEquivalentOver_comp_left j.left
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) v₁.hom.left
          (Over.w v₁.hom) hg)
      simp only [Over.comp_left, Category.assoc] at this ⊢
      exact this
    have h₂ : AreNaturallyEquivalentOver S.proj (j ≫ g₀ ≫ v₁.hom).left
        (u₀ ≫ (g' ≫ v₁).hom).left := by
      have := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) v₁.hom.left
          (Over.w v₁.hom) hg₀
      simp only [Over.comp_left, Category.assoc, ObjectProperty.FullSubcategory.comp_hom] at this ⊢
      exact this
    have h₃ : AreNaturallyEquivalentOver S.proj (u₀ ≫ (g' ≫ v₁).hom).left
        (u₀ ≫ componentIncl Z.obj v₀ ≫ Ψ.hom).left :=
      CatTransfer.areNaturallyEquivalentOver_comp_left u₀.left hA
    exact CatTransfer.areNaturallyEquivalentOver_trans hq h₁
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₂
        (CatTransfer.areNaturallyEquivalentOver_trans hq h₃ hu₀))
  have hc : pullbackClass (ObjectProperty.homMk g : F.obj X.obj ⟶ Z) (sheafClass L₁) = ψ X a := by
    rw [← hv₁, pullbackClass_pullbackClass, ← hv]
    exact (hTe _ _).2 hgv
  refine ⟨ObjectProperty.homMk g, ?_⟩
  rcases LineBundleMaps.eq_or_mul_eq_one_of_isGeneratingLineBundle hζ hL₁ hline hL with h | h
  · exact Or.inl (h ▸ hc)
  · refine Or.inr (left_inv_eq_right_inv (a := ψ X a) ?_ ?_)
    · rw [← hc, ← map_mul, h, map_one]
    · rw [← map_mul, mul_inv_cancel, map_one]

include hζ in
/-- **A map from the stack of a scheme to the classifying stack is that of a torsor.** -/
theorem exists_torsor_isTorsorMap
    {ψt : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
    (hψt : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψt).left
        ζ.left)
    {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSeparated Y.hom] (g : F.obj Y ⟶ Z) :
    ∃ P : SchemeTorsor (multiplicativeGroup k) Y, IsTorsorMap η ψt P g := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  obtain ⟨ψ₁, hψ₁, hfib⟩ := exists_torsorsMap_fibrewise hT hζ
    (fun R => isInitialOver_torsorArrows_of_finiteType hζ R)
  have hq := leftFibrations.isCoCartesianFibration Z.property
  have hψ₁t : AreNaturallyEquivalentOver Z.obj.hom ψt.left ψ₁.left :=
    (isLocalAlong_classifyingToTorsors
      (fun C hC => ⟨_, _, _, hC.isAugmentedCechConerve_ofAlgebra hT⟩)
      hζ.2.1).areNaturallyEquivalentOver Z.property
      (CatTransfer.areNaturallyEquivalentOver_trans hq hψt
        (CatTransfer.areNaturallyEquivalentOver_symm hq hψ₁))
  let D : SchemePoint Y ⥤ CommAlgCat.{u} k :=
    CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y)
  let w : (schemeOrdinaryPoints k).obj Y ⟶ Z.obj := η.app Y ≫ g.hom
  have hw : w.left ≫ Z.obj.hom = nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w w
  obtain ⟨t, ht⟩ :=
    (TorsorValues.isWeakEquivalence_toMapOver D ψ₁ hfib).bijective_mapπ₀.2
      (π₀.mk (vertexOfMap w.left hw))
  obtain ⟨t, rfl⟩ := π₀.mk_surjective t
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective t
  let G : SchemePoint Y ⥤ LocallyTrivialTorsor k (LaurentPolynomial k) :=
    AsSmall.up ⋙ s.toFunctor ⋙ AsSmall.down
  have hG : G ⋙ LocallyTrivialTorsor.forget k _ = D :=
    congrArg (fun T => AsSmall.up ⋙ T ⋙ AsSmall.down) s.comp_eq
  obtain ⟨P, θ, hθ⟩ := exists_pointTorsors_iso G hG
  refine ⟨P, ?_⟩
  rw [mapπ₀_mk, show (TorsorValues.toMapOver D ψ₁).app (op ⦋0⦌) (nerveEquiv.symm s) =
    TorsorValues.point ψ₁ G hG from TorsorValues.toMapOver_ofFunctor ψ₁ G hG] at ht
  have := Z.property.kanComplex_mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ ht
  obtain ⟨K, hK, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge e
  have e₁ : AreNaturallyEquivalentOver Z.obj.hom (nerveMap G ≫ ψ₁.left) w.left := by
    refine areNaturallyEquivalentOver_of_overHomotopy
      (T := (schemeOrdinaryPoints k).obj Y) (Q := Z.obj) Z.property K (h₀.trans ?_)
      (h₁.trans ?_) hK <;>
    · simp only [mapOverVertex, lift_fst_assoc, Category.id_comp]
  have e₂ : AreNaturallyEquivalentOver Z.obj.hom (nerveMap (pointTorsors P) ≫ ψ₁.left)
      (nerveMap G ≫ ψ₁.left) :=
    LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_of_natTrans
      (LocallyTrivialTorsor.forget k _) Z.property ψ₁ θ (d := D) rfl hG
      (NatTrans.ext (funext fun a => (hθ a).trans (eqToHom_app _ _).symm))
  exact CatTransfer.areNaturallyEquivalentOver_symm hq (CatTransfer.areNaturallyEquivalentOver_trans
    hq (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (pointTorsors P)) hψ₁t)
      (CatTransfer.areNaturallyEquivalentOver_trans hq e₂ e₁))

include hη in
/-- **Every line class of a scheme is, up to inversion, the class of a generating line bundle at
a torsor.** -/
theorem exists_isTorsorMap_pullbackClass_eq
    {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (LaurentPolynomial k) ζ)
    {ψt : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj}
    (hψt : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψt).left
        ζ.left)
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
    (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
      ψ Y (along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L)
    (X : (qcsSchemes k).FullSubcategory) (a : X.obj.left.LineClass) :
    ∃ (P : SchemeTorsor (multiplicativeGroup k) X.obj) (g : F.obj X.obj ⟶ Z),
      IsTorsorMap η ψt P g ∧
        (pullbackClass g (sheafClass L) = ψ X a ∨ pullbackClass g (sheafClass L) = ψ X a⁻¹) := by
  obtain ⟨g, hg⟩ := exists_map_pullbackClass_eq hη hζ hψn hL X a
  have : IsSeparated X.obj.hom := X.property.2
  obtain ⟨P, hP⟩ := exists_torsor_isTorsorMap hζ hψt g
  exact ⟨P, g, hP, hg⟩

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
