import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientSchemePerfect
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.LineSections
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange
import Canon.Lemmas.MainEquivalence.Scaling.SmoothScaling
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants

/-!
# The quotient stack of the line by scaling

The quotient of the affine line by scaling is a perfect stack `D` over the classifying stack of the
multiplicative group.  Functions on `D` are constant and negative characters have no sections on it,
so inverse images of sheaves on `L` to `D × L` are fully faithful, and there are no maps from them
to their products with negative characters.

## Main results

* `SatakeTheory.MainEquivalence.exists_scaledLineStack`: the stack.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack Polynomial MonoidalCategory
  SymmetricMonoidalInfinityCategory InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

/-- The points of the affine line are those of the algebra of polynomials. -/
def linePointsIso (k : Type u) [CommRing k] :
    forget (CommAlgCat.{u} k) ≅ coyoneda.obj (op (CommAlgCat.of k k[X])) :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun r => CommAlgCat.ofHom (aeval (R := k) (A := R) r)
      invFun := fun f => f.hom X
      left_inv := fun r => aeval_X (R := k) (A := R) r
      right_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext
        (aeval_X (R := k) (A := R) (f.hom X))) })
    fun {R S} f => ConcreteCategory.hom_ext _ _ fun r => CommAlgCat.hom_ext
      (Polynomial.algHom_ext ((aeval_X (R := k) (A := S) (f.hom r)).trans
        (congrArg f.hom (aeval_X (R := k) (A := R) r).symm)))

variable {k : Type u} [Field k] [CharZero k]

/-- **The quotient of the line by scaling** is perfect. -/
theorem exists_isPerfectArtinStack_line {V : Prestack k}
    {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ V.obj}
    (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG) :
    ∃ (D : Prestack k) (ηD : (quotient (scaledLine k)).animatedPoints ⟶ D.obj) (δ : D ⟶ V),
      IsPerfectArtinStack D ∧ IsUniversalMapTo IsDerivedStack ηD ∧ leftFibrations (Hom.points δ) ∧
        ηD.left ≫ Hom.points δ = nerveMap (scaledLine k).torsorFunctor ≫ ηG.left := by
  obtain ⟨D, η, hη⟩ :=
    exists_isUniversalMapTo_isDerivedStack (quotient (scaledLine k)).animatedPoints
  obtain ⟨W, φ, -, ηW, hφ, -, hW, hfac, -⟩ := exists_quotientModel ηG η hG.2.1 hη
  let A := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k[X]))
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := CoordinateSystem.smooth_laurentPolynomial k
  have : IsAffine A.left := inferInstanceAs (IsAffine (Spec _))
  have : AlgebraicGeometry.Smooth A.hom := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    ((RingHom.smooth_algebraMap (R := k) (S := k[X])).2 ⟨inferInstance, inferInstance⟩)
  exact ⟨⟨W, hW.1⟩, ηW, ObjectProperty.homMk φ, isPerfectArtinStack_quotientModel (X := A)
    (W := ⟨W, hW.1⟩) (linePointsIso k ≪≫ coyonedaIsoSchemePoints _) hG hW φ hφ hfac, hW, hφ, hfac⟩

section Exterior

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {D : Prestack k} {Γ : ColoursQCoh hq D ⥤ ColoursQCoh hq (Prestack.point k)}
  (adj : pullbackColourMap hq (toPoint D) ⊣ Γ) (hD : IsPerfectArtinStack D) (L : Prestack k)

include adj hD

/-- Inverse images to products with a perfect stack are full if its functions are constant. -/
theorem full_inverseImage_prodSnd (h : IsIso (adj.unit.app (𝟙_ _))) :
    (inverseImage (prod.snd D L)).Full := by
  obtain ⟨_, _⟩ := fullyFaithful_pullback_prodSnd adj hD h L
  have := Functor.Full.of_iso (toColoursPull hq (prod.snd D L)).symm
  exact .of_comp_faithful _ (toColours hq _)

variable {L} in
/-- There are no maps to products with classes without global sections. -/
theorem subsingleton_hom_productWith {c : SheafClasses D}
    (h : ∀ F : ColoursQCoh hq D, toSkeleton F = c → IsZero (Γ.obj F))
    (N N' : StableHomotopy (isStableCategory_qcoh L)) :
    Subsingleton ((inverseImage (prod.snd D L)).obj N' ⟶ (productWith
      (pullbackClass (prod.fst D L) c)).obj ((inverseImage (prod.snd D L)).obj N)) := by
  obtain ⟨F, rfl⟩ : ∃ F : ColoursQCoh hq D, toSkeleton F = c := Quotient.exists_rep c
  let e := toColoursPull hq (prod.snd D L)
  obtain ⟨i⟩ := nonempty_tensorClass_comp_toColours_iso
    ((pullbackColourMap hq (prod.fst D L)).obj F) (RK1.toSkeleton_pullbackColourMap hq _ F)
  exact ((Functor.FullyFaithful.ofFullyFaithful (toColours hq (prod D L))).homEquiv.trans
    ((e.app N').homCongr (i.app _ ≪≫ (tensorLeft _).mapIso (e.app N) ≪≫ β_ _ _))
      ).subsingleton_congr.2 (subsingleton_hom_exterior adj hD (h F rfl) _ _)

end Exterior

/-- **The quotient stack of the line by scaling**: it is universal under the trivial torsors with a
point of the line, with the points `1` and `0`, and inverse images to products with it are fully
faithful and have no maps to their products with negative characters. -/
theorem exists_scaledLineStack [IsAlgClosed k] {V : Prestack k}
    {ηG : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ V.obj}
    (hG : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηG) {χ : Multiplicative ℤ →* SheafClasses V}
    (hχ : ∀ (n : ℤ) (M : ComoduleComplex k (AddMonoidAlgebra k ℤ)), M.IsWeightLine n →
      IsRepresentationClass ηG M (χ (.ofAdd n)))
    {η₀ : classifyingPoints k k ⟶ (Prestack.point k).obj} (h₀ : IsClassifyingStack k k η₀) :
    ∃ (D : Prestack k) (ηD : (quotient (scaledLine k)).animatedPoints ⟶ D.obj) (δ : D ⟶ V)
      (one zero : Prestack.point k ⟶ D), IsUniversalMapTo IsDerivedStack ηD ∧
        IsExtension ηD ηG (scaledLine k).projection δ ∧ IsExtension η₀ ηD (linePoint 1) one ∧
          IsExtension η₀ ηD (linePoint 0) zero ∧ ∀ L : Prestack k,
            ∃ R, Nonempty (inverseImage (prod.snd D L) ⊣ R) ∧
              (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R) ∧
                (inverseImage (prod.snd D L)).Full ∧ ∀ m < 0, ∀ N, IsZero (R.obj
                  ((productWith (pullbackClass (prod.fst _ _ ≫ δ) (χ (.ofAdd m)))).obj
                    ((inverseImage (prod.snd D L)).obj N))) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨D, ηD, δ, hD, hη, hδ, hfac⟩ := exists_isPerfectArtinStack_line hG
  obtain ⟨one, h₁⟩ := exists_isExtension (h₀.2.2 D.obj D.property hη.2.1) ηD (linePoint 1)
  obtain ⟨zero, h₂⟩ := exists_isExtension (h₀.2.2 D.obj D.property hη.2.1) ηD (linePoint 0)
  obtain ⟨S, a, -⟩ := exists_pushforward_toPoint hq D hD.2.1 hD.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq D) (isSymMonFunctor_pullback hq (toPoint D)) a
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (toPoint D))
  refine ⟨D, ηD, δ, one, zero, hη, isExtension_of_eq (Over.OverMorphism.ext hfac), h₁, h₂,
    fun L => ?_⟩
  obtain ⟨G, b, hG'⟩ := exists_cocontinuous_pushforward_prodSnd hq hD L
  let adj' : inverseImage (prod.snd D L) ⊣ StableHomotopy.map (isStableCategory_qcoh (prod D L))
    (isStableCategory_qcoh L) G.hom := b.homotopyCategoryAdjunction
  refine ⟨_, ⟨adj'⟩, FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (isCocomplete_qcoh _) hG', full_inverseImage_prodSnd adj hD L
      (isIso_unit_scaledLine hG hη hδ hfac adj), fun m hm N => ?_⟩
  have h := subsingleton_hom_productWith adj hD (fun F hF =>
    isZero_sections_scaledLine hG hη hδ hfac adj hm (hχ m) hF) N
  rw [pullbackClass_pullbackClass] at h
  exact (IsZero.iff_id_eq_zero _).2 ((adj'.homEquiv _ _).symm.injective ((h _).elim _ _))

end SatakeTheory.MainEquivalence

end
