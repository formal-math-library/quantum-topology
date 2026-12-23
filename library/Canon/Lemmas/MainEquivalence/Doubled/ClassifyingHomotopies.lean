import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps

/-!
# Homotopies of maps of classifying prestacks

The product with the interval is a functor on the spaces over `S`, and contracts onto its first end
after maps to left fibrations.  Let `π` and `π'` be homomorphisms to a group `G`, and `p` a point of
`G` with `π' = p π p⁻¹`.  Then `p` gives a homotopy of this form of their maps of classifying
prestacks.

## Main definitions and results

* `SSet.cylinder`: the product with the interval, with its ends `SSet.cylinder.ι₀`,
  `SSet.cylinder.ι₁` and its projection `SSet.cylinder.π`.
* `SSet.cylinder.areNaturallyEquivalentOver`: the contraction.
* `MainEquivalence.classifyingHomotopy`: the homotopy of a point.
-/

universe v u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  HopfAlgebra PositiveGradedBialgebra DerivedGeometry

noncomputable section

namespace SSet

variable (S : SSet.{v})

/-- The product with the interval, over `S`. -/
def cylinder : Over S ⥤ Over S where
  obj A := Over.mk (fst A.left Δ[1] ≫ A.hom)
  map f := Over.homMk (f.left ▷ Δ[1]) (by simp)

namespace cylinder

variable {S}

/-- The first end of the cylinder. -/
def ι₀ : 𝟭 _ ⟶ cylinder S where
  app A := Over.homMk SSet.ι₀ (by simp [cylinder])
  naturality _ _ f := Over.OverMorphism.ext (ι₀_comp f.left).symm

/-- The second end of the cylinder. -/
def ι₁ : 𝟭 _ ⟶ cylinder S where
  app A := Over.homMk SSet.ι₁ (by simp [cylinder])
  naturality _ _ f := Over.OverMorphism.ext (ι₁_comp f.left).symm

/-- The projection of the cylinder. -/
def π : cylinder S ⟶ 𝟭 _ where
  app A := Over.homMk (fst _ _)
  naturality _ _ f := Over.OverMorphism.ext (whiskerRight_fst f.left Δ[1])

theorem ι₀_π (A : Over S) : ι₀.app A ≫ π.app A = 𝟙 A :=
  Over.OverMorphism.ext (ι₀_fst A.left)

theorem ι₁_π (A : Over S) : ι₁.app A ≫ π.app A = 𝟙 A :=
  Over.OverMorphism.ext (ι₁_fst A.left)

theorem ι₀_contraction (A : SSet.{v}) : SSet.ι₀ ≫ (α_ A Δ[1] Δ[1]).hom ≫
    A ◁ ArrowRetraction.minMap = fst _ _ ≫ SSet.ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h₁ : SSet.ι₀ ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ = snd _ _ ≫ SSet.ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  simp only [Category.assoc, whiskerLeft_snd]
  rw [reassoc_of% h₁, ι₀_minMap]
  simp

theorem ι₁_contraction (A : SSet.{v}) : SSet.ι₁ ≫ (α_ A Δ[1] Δ[1]).hom ≫
    A ◁ ArrowRetraction.minMap = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h₁ : SSet.ι₁ ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ = snd _ _ ≫ SSet.ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  simp only [Category.assoc, whiskerLeft_snd]
  rw [reassoc_of% h₁, ι₁_minMap]
  simp

/-- **The contraction of the cylinder** onto its first end, after a map to a left fibration. -/
theorem areNaturallyEquivalentOver [Quasicategory S] {A W : Over S} (hW : leftFibrations W.hom)
    (η : (cylinder S).obj A ⟶ W) :
    AreNaturallyEquivalentOver W.hom (π.app A ≫ ι₀.app A ≫ η).left η.left := by
  refine areNaturallyEquivalentOver_of_overHomotopy (T := (cylinder S).obj A) hW
    (((α_ _ _ _).hom ≫ A.left ◁ ArrowRetraction.minMap) ≫ η.left) ?_ ?_ ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.left) (ι₀_contraction A.left)).trans
      (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.left) (ι₁_contraction A.left)).trans
      (Category.id_comp _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans ?_)
    simp [cylinder]

end cylinder

end SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}

/-- The homotopy of a transformation. -/
def animatedHomotopy (α : F ⟶ G) : (cylinder _).obj X.animatedPoints ⟶ Y.animatedPoints :=
  Over.homMk (nerveHomotopy α.toNatTrans) (by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (nerveHomotopy_pointsProjection α)).trans (Category.assoc _ _ _)))

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

variable {k H A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {π π' : H →ₐc[k] A}

/-- The automorphism of the trivial torsor that is given by a point over the ground field. -/
abbrev pointAutomorphism (p : H →ₐ[k] k)
    (a : (ClassicalPrestack.classifying (affineGroupFunctor k A)).toBasedCategory.obj) :
    (classifyingFunctor π).obj a ⟶ (classifyingFunctor π').obj a :=
  ⟨𝟙 a.base, constantPoint a.base p, rfl⟩

/-- The transformation of a point that conjugates two homomorphisms. -/
def classifyingTransformation (p : H →ₐ[k] k) (h : π.comp (pointConjugationHom p) = π') :
    classifyingFunctor π ⟶ classifyingFunctor π' where
  toNatTrans :=
    { app := pointAutomorphism p
      naturality {a b} q := by
        subst h
        have hγ {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
            pointsMap k H f.hom (constantPoint R p) = constantPoint S p :=
          Units.ext (WithConv.ext (AlgHom.ext fun _ => f.hom.commutes _))
        refine ActedFunctor.QuotientPoint.Hom.ext ((Category.comp_id _).trans
          (Category.id_comp _).symm) ?_
        change constantPoint b.base p * pointsMap k H (𝟙 b.base : b.base ⟶ _).hom
              (pointsPrecomp π b.base q.elem) =
            pointsPrecomp (pointConjugationHom p) b.base (pointsPrecomp π b.base q.elem) *
              pointsMap k H q.base.hom (constantPoint a.base p)
        rw [hγ, pointsPrecomp_pointConjugationHom, inv_mul_cancel_right]
        rfl }
  isHomLift' a := IsHomLift.map (ActedFunctor.QuotientPoint.forget _) (pointAutomorphism p a)

/-- **The homotopy of a point** that conjugates two homomorphisms. -/
def classifyingHomotopy (p : H →ₐ[k] k) (h : π.comp (pointConjugationHom p) = π') :
    (cylinder _).obj (classifyingPoints k A) ⟶ classifyingPoints k H :=
  ClassicalPrestack.animatedHomotopy (classifyingTransformation p h)

theorem ι₀_classifyingHomotopy (p : H →ₐ[k] k) (h : π.comp (pointConjugationHom p) = π') :
    cylinder.ι₀.app _ ≫ classifyingHomotopy p h = classifyingPointsMap π :=
  Over.OverMorphism.ext (ι₀_nerveHomotopy _)

theorem ι₁_classifyingHomotopy (p : H →ₐ[k] k) (h : π.comp (pointConjugationHom p) = π') :
    cylinder.ι₁.app _ ≫ classifyingHomotopy p h = classifyingPointsMap π' :=
  Over.OverMorphism.ext (ι₁_nerveHomotopy _)

/-- Homotopies of points restricted along a homomorphism. -/
theorem map_classifyingHomotopy (δ : A →ₐc[k] B) (p : H →ₐ[k] k)
    (h : π.comp (pointConjugationHom p) = π') :
    (cylinder _).map (classifyingPointsMap δ) ≫ classifyingHomotopy p h =
      classifyingHomotopy (π := δ.comp π) (π' := δ.comp π') p
        ((BialgHom.comp_assoc _ _ _).trans (congrArg δ.comp h)) :=
  Over.OverMorphism.ext ((nerveMap_whiskerRight_nerveHomotopy _ _).trans
    (nerveHomotopy_congr rfl rfl fun _ => HEq.rfl))

/-- Homotopies of points followed by a homomorphism. -/
theorem classifyingHomotopy_comp {ρ ρ' : A →ₐc[k] B} (p : A →ₐ[k] k)
    (h : ρ.comp (pointConjugationHom p) = ρ') (π : H →ₐc[k] A)
    (h' : (ρ.comp π).comp (pointConjugationHom (p.comp (π : H →ₐ[k] A))) = ρ'.comp π) :
    classifyingHomotopy p h ≫ classifyingPointsMap π =
      classifyingHomotopy (p.comp (π : H →ₐ[k] A)) h' :=
  Over.OverMorphism.ext ((nerveHomotopy_whiskerRight _ _).trans (nerveHomotopy_congr rfl rfl
    fun _ => heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl (Units.ext (WithConv.ext
      (AlgHom.ext fun _ => rfl))))))

/-- The homotopy of the unit is constant. -/
theorem classifyingHomotopy_counit (π : H →ₐc[k] A)
    (h : π.comp (pointConjugationHom (Bialgebra.counitAlgHom k H)) = π) :
    classifyingHomotopy (Bialgebra.counitAlgHom k H) h =
      cylinder.π.app _ ≫ classifyingPointsMap π := by
  have e : classifyingTransformation (Bialgebra.counitAlgHom k H) h = 𝟙 (classifyingFunctor π) :=
    BasedNatTrans.ext _ _ (NatTrans.ext (funext fun a => ActedFunctor.QuotientPoint.Hom.ext rfl
      (Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl)))))
  refine Over.OverMorphism.ext ((congrArg (fun α : classifyingFunctor π ⟶ classifyingFunctor π =>
    nerveHomotopy α.toNatTrans) e).trans (nerveHomotopy_id _))

end MainEquivalence

end
