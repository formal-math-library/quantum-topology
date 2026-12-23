import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeStackCover.Proofs.Cover

/-!
# Affine opens of the stack of a scheme

Let the points of a separated scheme map universally to a derived stack. The image of an affine
open immersion is initial among the points of the stack landing in that open.

## Main results

* `LanglandsSpectral.isStronglyInitial_image_of_isOpenImmersion`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {W : DerivedGeometry.Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [AlgebraicGeometry.IsSeparated X.hom]
  {η : (schemeOrdinaryPoints k).obj X ⟶ W.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **An affine open immersion is initial among the points landing in its image.** -/
theorem isStronglyInitial_image_of_isOpenImmersion (hη : IsUniversalMapTo IsDerivedStack η)
    {s : ∀ x, (algSpec (CommRingCat.of k)).obj
      (op (pointRing (animatedAlgebras.piZero k) W.proj x)) ⟶ X}
    (c : ∀ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
      pointRing (animatedAlgebras.piZero k) W.proj
        (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1)
    (hs : ∀ x y (d : SSet.Edge x y),
      (algSpec _).map (pointMap (animatedAlgebras.piZero k) W.proj d).op ≫ s x = s y)
    (hc : ∀ {t t' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (f : t ⟶ t'),
      pointMap (animatedAlgebras.piZero k) W.proj ((nerve.edgeMk f).map η.left) ≫ (c t').hom =
        (c t).hom ≫ f.1)
    (hst : ∀ t, s (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) =
      (algSpec _).map (c t).inv.op ≫ t.2)
    {B : CommAlgCat.{u} k} (j : (algSpec (CommRingCat.of k)).obj (op B) ⟶ X)
    [IsOpenImmersion j.left] :
    ∃ h, IsStronglyInitial (X := (InfinityCat.fullSubcomplex W.points
      (pointLocus s (Set.range j.left)) : SSet.{u + 1}))
      ⟨η.left.app (op ⦋0⦌) (nerveEquiv.symm
        (((Scheme.schemePoints (CommRingCat.of k)).obj X).elementsMk B j)), h⟩ := by
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op B)).left :=
    inferInstanceAs (IsAffine (AlgebraicGeometry.Spec (CommRingCat.of B)))
  let U : X.left.Opens := j.left.opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange j.left
  let o : (Scheme.pointsIn X U).toFunctor.Elements :=
    (Scheme.pointsIn X U).toFunctor.elementsMk B ⟨j, fun _ h => h⟩
  have hlift : ∀ a : (Scheme.pointsIn X U).toFunctor.Elements,
      ∃! g : B ⟶ a.1, (algSpec (CommRingCat.of k)).map g.op ≫ j = a.2.1 :=
    fun a => Scheme.existsUnique_algSpec_lift j a.2.1 a.2.2
  have ho : Limits.IsInitial o := Limits.IsInitial.ofUniqueHom
    (fun a => CategoryOfElements.homMk o a (hlift a).choose
      (Subtype.ext (hlift a).choose_spec.1))
    fun a g => CategoryOfElements.ext _ _ _
      ((hlift a).choose_spec.2 g.1 (congrArg Subtype.val g.2))
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  let L := Scheme.pointsIn X U
  let π := animatedAlgebras.piZero k
  have hmem : ∀ a : L.toFunctor.Elements, η.left.app (op ⦋0⦌)
      (nerveEquiv.symm ((OpenSubfunctor.points L).obj a)) ∈ pointLocus s (U : Set X.left) :=
    fun a => by
      change Set.range (s _).left ⊆ (U : Set X.left)
      refine (congrArg (fun m => Set.range (CommaMorphism.left m) ⊆ (U : Set X.left))
        (hst ((OpenSubfunctor.points L).obj a))).mpr ?_
      exact L.map (c _).inv a.2.2
  have hpoint : ∀ (t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)
      (z : W.points _⦋0⦌) (h : SSet.Edge (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) z),
      (algSpec (CommRingCat.of k)).map ((c t).inv ≫ pointMap π W.proj h).op ≫ t.2 = s z :=
    fun t z h => by
      simp only [op_comp, Functor.map_comp]
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (hst t).symm).trans (hs _ _ h)
  have hL := Scheme.hasEtaleLocalisations_pointsIn X U hU
  have huniv := OpenSubfunctor.isUniversalMapTo_restrictMap η hmem hT c hc hL
    (fun t z h hz => (OpenSubfunctor.existsUnique_factor hL _
      (Eq.mpr (congrArg (fun m : _ ⟶ X => Set.range m.left ⊆ (U : Set X.left))
        (hpoint t z h)) hz)).exists)
    hη (fun x y e hx => pointLocus_edge hs e hx) (isDerivedStack_pointLocus hη.2.1 hs _)
  let N := ClassicalPrestack.ofFunctor L.toFunctor
  obtain ⟨ε, hε, hε'⟩ := N.exists_isUniversalMapTo_spec ho IsDerivedStack
    (Prestack.isDerivedStack_spec hT _)
  obtain ⟨F, hF, hFε⟩ := hε'.exists_isEquivalenceOver huniv
  let V := Over.mk ((InfinityCat.fullSubcomplex W.points
    (pointLocus s (U : Set X.left))).ι ≫ W.proj)
  have : InnerFibration V.hom := huniv.1.innerFibration
  have : Quasicategory V.left := quasicategory_of_innerFibration V.hom
  let S := (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (N.p.obj o)))).obj
  have : InnerFibration S.hom := hε'.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  have h₀ := hF.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _)
  obtain ⟨K, K₀, K₁, -, hK⟩ := hFε.exists_invertibleTransformation
  let t : N.animatedPoints.left _⦋0⦌ := ComposableArrows.mk₀ o
  let d : SSet.Edge (F.left.app _ (Prestack.Spec.identityPoint _))
      ((OpenSubfunctor.restrictMap η hmem).left.app _ t) :=
    SSet.Edge.mk
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 Δ[1]) ≫ K))
      (by rw [δ_one_component, K₀, ← hε]; rfl) (by rw [δ_zero_component, K₁])
  obtain ⟨I⟩ := (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (hK t) :
    InfinityCat.IsInvertibleEdge d).nonempty_invStruct
  exact ⟨((OpenSubfunctor.restrictMap η hmem).left.app _ t).2, h₀.of_invStruct I⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
