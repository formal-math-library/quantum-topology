import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OrdinaryAlgebras
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.CodiscreteMaps
import Canon.MainEquivalence.ParabolicLevel

/-!
# Tests of points over fields

The points over fields are those whose animated algebra is the discrete one of a field itself.  If
each map from a polynomial algebra to the field is replaced by two joined ones, the animated algebra
is equivalent to that of the field, but it is another one.  So equivalent points need not be points
over fields together.  But each point whose animated algebra is equivalent to that of a field is
equivalent to a point over the field.  The point over a product of two fields is none.
-/

namespace MainEquivalence.ParabolicLevelSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

variable {k : Type u} [Field k]

/-- **A point whose algebra is equivalent to that of a field** is equivalent to a point over the
field. -/
theorem exists_isFieldPoint {Y : Prestack k} (y : Y.points _⦋0⦌) {K : CommAlgCat.{u} k}
    (hK : IsField K) (e : SSet.Edge (Y.proj.app _ y)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ K)))
    (he : (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e.edge) :
    ∃ (z : Y.points _⦋0⦌) (f : SSet.Edge y z), IsFieldPoint Y z ∧
      Y.points.IsInvertibleEdge f.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨z, f, hz, hf⟩ := Y.property.exists_edge_lift y e
  exact ⟨z, f, ⟨K, hK, hz⟩, Y.property.isInvertibleEdge_of_map (hf ▸ he)⟩

/-- Two joined points. -/
abbrev twoPoints : SSet.{u} := SSet.codisc (ULift.{u} Bool)

/-- The functor of points of an algebra with each point replaced by two joined ones. -/
def doubledPoints (A : CommAlgCat.{u} k) :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} where
  obj P := ⟨((pointsFunctor (k := k) A).obj P).obj ⊗ twoPoints,
    have := ((pointsFunctor (k := k) A).obj P).property
    have : SSet.KanComplex twoPoints.{u} := SSet.codisc.kanComplex _
    HigherCat.kanComplex_tensor _ _⟩
  map f := ObjectProperty.homMk (((pointsFunctor (k := k) A).map f).hom ▷ _)

/-- The map that forgets which of the two points was taken. -/
def forgetDouble (A : CommAlgCat.{u} k) : doubledPoints A ⟶ pointsFunctor (k := k) A where
  app P := ObjectProperty.homMk (fst _ _)

theorem isHomotopyEquivalence_fst (X : SSet.{u}) :
    InfinityCat.IsHomotopyEquivalence (fst X twoPoints) := by
  let s : X ⟶ X ⊗ twoPoints := lift (𝟙 X) (toUnit X ≫ SSet.codisc.pt ⟨true⟩)
  let H := SSet.codisc.homotopy (fst X twoPoints ≫ toUnit X ≫ SSet.codisc.pt ⟨true⟩)
    (snd X twoPoints)
  refine ⟨s, ⟨⟨lift (fst _ _ ≫ fst _ _) H.h,
    CartesianMonoidalCategory.hom_ext _ _ (by simp [s]) (by simp [s]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => p.1.2.elim)⟩⟩, ?_⟩
  rw [show s ≫ fst X twoPoints = 𝟙 X from lift_fst _ _]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- The discrete animated algebra of `A` is equivalent to one that is not discrete. -/
theorem exists_invertible_ne (A : CommAlgCat.{u} k) :
    ∃ (B : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge B
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))),
      (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge e.edge ∧ ∀ A' : CommAlgCat.{u} k,
        B ≠ (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A') := by
  let F := doubledPoints A
  let G := pointsFunctor (k := k) A
  let e : SSet.Edge (SSet.diagramVertex (spacesOfFunctor F))
      (SSet.diagramVertex (spacesOfFunctor G)) :=
    ((nerve.edgeMk (forgetDouble A)).map (kanPresheaves (PolynomialAlgebraCat k))).ofEq
      (kanPresheaves_vertex _ F) (kanPresheaves_vertex _ G)
  have he : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge e.edge :=
    isInvertibleEdge_kanPresheaves (forgetDouble A) fun P => isHomotopyEquivalence_fst _
  obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge e).2 he).nonempty_invStruct
  have hG : IsProductPreservingAlgebra k
      (SSet.homOfVertex (SSet.diagramVertex (spacesOfFunctor G))) := by
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_pointsFunctor _, takesToProduct_pointsFunctor _⟩
  let J : I.inv.InvStruct := ⟨e, I.invHomId, I.homInvId⟩
  have hF : IsProductPreservingAlgebra k
      (SSet.homOfVertex (SSet.diagramVertex (spacesOfFunctor F))) :=
    ⟨takesToPoint_of_invertible I.inv J hG.1,
      fun P Q => takesToProduct_of_invertible I.inv J (hG.2 P Q)⟩
  have hv (A' : CommAlgCat.{u} k) : ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A')).1 = SSet.diagramVertex (spacesOfFunctor (pointsFunctor A')) :=
    (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex
      ((homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k A')))
  let e' : SSet.Edge (X := (animatedAlgebras k : SSet.{u + 1}))
      ⟨SSet.diagramVertex (spacesOfFunctor F), (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hF⟩
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :=
    SSet.Edge.mk ⟨e.edge, InfinityCat.mem_fullSubcomplex_of_edge e hF hG⟩ (Subtype.ext e.src_eq)
      (Subtype.ext (e.tgt_eq.trans (hv A).symm))
  have := animatedAlgebras.quasicategory k
  refine ⟨_, e', (InfinityCat.isInvertibleEdge_iff_edge (SSet.Edge.mk' e'.edge)).1
    (InfinityCat.isInvertibleEdge_fullSubcomplex e'.edge
      ((InfinityCat.isInvertibleEdge_iff_edge _).2 he)), fun A' h => ?_⟩
  -- the value at the algebra in no variables has two points
  have h' : SSet.diagramVertex (spacesOfFunctor F) =
      SSet.diagramVertex (spacesOfFunctor (pointsFunctor A')) :=
    (congrArg Subtype.val h).trans (hv A')
  have h₁ : Subsingleton ((spaceAt (spacesOfFunctor F) ⟨0⟩) _⦋0⦌) := by
    rw [SSet.diagramVertex_injective h']
    exact ⟨fun φ ψ => MvPolynomial.algHom_ext fun i => i.elim0⟩
  let φ : (⟨0⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A := MvPolynomial.aeval fun i => i.elim0
  have h₂ := congrFun (congrArg Prod.snd (h₁.elim (φ, fun _ => ⟨true⟩) (φ, fun _ => ⟨false⟩))) 0
  exact Bool.noConfusion (show true = false from congrArg ULift.down h₂)

/-- **Equivalent points** need not be points over fields together: of the points of the final
prestack, that over `k` is one, and it is equivalent to one that is not. -/
theorem exists_not_isFieldPoint : ∃ (y z : (point k).points _⦋0⦌) (e : SSet.Edge y z),
    (point k).points.IsInvertibleEdge e.edge ∧ IsFieldPoint (point k) z ∧
      ¬ IsFieldPoint (point k) y := by
  obtain ⟨B, e, he, h⟩ := exists_invertible_ne (CommAlgCat.of k k)
  exact ⟨B, _, e, he, ⟨_, Field.toIsField k, rfl⟩, fun ⟨K, _, hK⟩ => h K hK⟩

/-- **The point over `k × k`** is no point over a field. -/
theorem not_isFieldPoint_prod : ¬ IsFieldPoint (point k)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (k × k)))) := by
  rintro ⟨K, hK, h⟩
  obtain ⟨i⟩ := nonempty_iso_of_ofAlgebraFunctor_eq h
  let φ : k × k →ₐ[k] K := i.hom.hom
  have hφ : Function.Injective φ := (CommAlgCat.algEquivOfIso i).injective
  have h : φ (1, 0) * φ (0, 1) = 0 :=
    (map_mul φ _ _).symm.trans ((congrArg φ (by simp)).trans (map_zero φ))
  let := hK.toField
  rcases mul_eq_zero.1 h with h | h
  · exact one_ne_zero (congrArg Prod.fst (hφ (h.trans (map_zero φ).symm)))
  · exact one_ne_zero (congrArg Prod.snd (hφ (h.trans (map_zero φ).symm)))

end

end MainEquivalence.ParabolicLevelSanity
