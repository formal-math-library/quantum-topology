import Canon.Lemmas.MainEquivalence.Doubled.ClassifyingHomotopies
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.ContractionFunctor

/-!
# Homotopies of pairs of trivial torsors

A point of the multiplicative group is an automorphism of the trivial torsor.  So it gives a
homotopy of pairs of a trivial torsor of the multiplicative group and one of an affine group `M`.
Followed by the twist by a central one-parameter group of `M` this is the homotopy of its value at
the point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairHomotopy`: the homotopy.
* `SatakeTheory.MainEquivalence.pairHomotopy_twist`: the twist by a central one-parameter group.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat HopfAlgebra PositiveGradedBialgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (K : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (p : AddMonoidAlgebra k ℤ →ₐ[k] k)

/-- Trivial torsors with a trivial torsor of the multiplicative group. -/
def trivialPair : (classifying K).toBasedCategory ⥤ᵇ
    (quotient (withFactor (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k ℤ)))
      K)).toBasedCategory where
  obj a := ⟨a.base, PUnit.unit⟩
  map f := ⟨f.base, (1, f.elem), rfl⟩
  map_id _ := rfl
  map_comp _ g := ActedFunctor.QuotientPoint.Hom.ext rfl (Prod.ext
    ((mul_one _).symm.trans (congrArg (_ * ·)
      (map_one ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map g.base).hom).symm)) rfl)
  w := rfl

/-- The automorphism of the pair of trivial torsors that is given by a point of the multiplicative
group. -/
def pairTransformation : trivialPair K ⟶ trivialPair K where
  toNatTrans :=
    { app a := ⟨𝟙 a.base, (constantPoint a.base p, 1), rfl⟩
      naturality {_ b} f := ActedFunctor.QuotientPoint.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Prod.ext
          ((congrArg (constantPoint b.base p * ·)
              (map_one ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map (𝟙 b.base)).hom)).trans
            ((mul_one _).trans ((one_mul _).trans (Units.ext (WithConv.ext (AlgHom.ext fun _ =>
              f.base.hom.commutes _)))).symm))
          ((one_mul _).trans ((congrArg (fun h => h.hom f.elem) (K.map_id b.base)).trans
            ((mul_one _).symm.trans (congrArg (f.elem * ·) (map_one (K.map f.base).hom).symm))))) }
  isHomLift' a := IsHomLift.map (ActedFunctor.QuotientPoint.forget _)
    (⟨𝟙 a.base, (constantPoint a.base p, 1), rfl⟩ : (trivialPair K).obj a ⟶ (trivialPair K).obj a)

/-- The homotopy of a point of the multiplicative group, for pairs of trivial torsors. -/
def pairHomotopy : (cylinder _).obj (classifying K).animatedPoints ⟶
    (quotient (withFactor (ActedFunctor.point (affineGroupFunctor k (AddMonoidAlgebra k ℤ)))
      K)).animatedPoints :=
  animatedHomotopy (pairTransformation K p)

theorem ι₀_pairHomotopy :
    cylinder.ι₀.app _ ≫ pairHomotopy K p = animatedPointsMap (trivialPair K) :=
  Over.OverMorphism.ext (ι₀_nerveHomotopy _)

theorem ι₁_pairHomotopy :
    cylinder.ι₁.app _ ≫ pairHomotopy K p = animatedPointsMap (trivialPair K) :=
  Over.OverMorphism.ext (ι₁_nerveHomotopy _)

/-- The homotopy is constant on the second factor. -/
theorem pairHomotopy_snd :
    pairHomotopy K p ≫ animatedPointsMap (withFactorSnd _ K) = cylinder.π.app _ :=
  Over.OverMorphism.ext ((nerveHomotopy_whiskerRight _ _).trans ((nerveHomotopy_congr rfl rfl
    fun _ => heq_of_eq rfl).trans (nerveHomotopy_id _)))

/-- On the first factor the homotopy comes from the trivial group. -/
theorem pairHomotopy_fst :
    pairHomotopy K p ≫ animatedPointsMap (withFactorFst _ K) =
      (cylinder _).map (animatedPointsMap (toTrivial K)) ≫ pairHomotopy (affineGroupFunctor k k) p ≫
        animatedPointsMap (withFactorFst _ _) := by
  refine Over.OverMorphism.ext ((nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_
    ((congrArg (_ ≫ ·) (nerveHomotopy_whiskerRight _ _)).trans
      (nerveMap_whiskerRight_nerveHomotopy _ _)).symm))
  exact nerveHomotopy_congr rfl rfl fun _ => HEq.rfl

variable {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}

/-- The twist of the homotopy by a central one-parameter group. -/
theorem pairHomotopy_twist (hζ : IsCentralCocharacter ζ)
    (hz : (BialgHom.id k B).comp (pointConjugationHom (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))) =
      BialgHom.id k B) :
    pairHomotopy (affineGroupFunctor k B) p ≫ animatedPointsMap (centralTwistFunctor hζ) =
      classifyingHomotopy (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)) hz := by
  have h : (trivialPair (affineGroupFunctor k B)).toFunctor ⋙ (centralTwistFunctor hζ).toFunctor =
      (classifyingFunctor (BialgHom.id k B)).toFunctor :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq
      (ActedFunctor.QuotientPoint.Hom.ext rfl ((congrArg (· * (show Points k B b.base from f.elem))
        (map_one (pointsPrecomp ζ b.base))).trans (one_mul _)))
  refine Over.OverMorphism.ext ((nerveHomotopy_whiskerRight _ _).trans
    (nerveHomotopy_congr h h fun a => heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl ?_)))
  exact (mul_one _).trans (Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl)))

end SatakeTheory.MainEquivalence

end
