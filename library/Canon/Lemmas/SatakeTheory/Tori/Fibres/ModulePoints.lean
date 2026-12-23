import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Restriction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.DGPointFamilies

/-!
# Spectral points over operations with module output, as local systems with tuples

A family of spectral points over dg algebras whose operations have the module as output gives, with
a tuple of points of the curve over the same algebras, a family of dg points of the prestack of
local systems with tuples.

## Main definitions and results

* `SatakeTheory.modulePoint`: the family of dg points.
* `SatakeTheory.modulePoint_comp`: it is natural in the family.
* `SatakeTheory.modulePoint_tupleChange`: it is natural in the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsTheory.ModuleLabels

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The tuples of the spectral points over dg algebras. -/
abbrev dgPointTuples :
    pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶ (heckeTuples X).left :=
  pullback.fst _ _ ≫ (localSystemPoints X W).hom

variable {X W} {ι κ : Type u} {K M : SSet.{u + 1}}
  (P : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k))
  (hP : HasModuleOutput (P ≫ dgPointTuples X W))

/-- The local systems of a family of spectral points with module output. -/
def moduleSystem : K ⟶ (localSystems X W).points :=
  (restrictToCurve hP (Over.homMk (U := Over.mk (P ≫ dgPointTuples X W)) (P ≫ pullback.fst _ _)
    (Category.assoc _ _ _))).left

/-- The algebras of the local systems. -/
theorem moduleSystem_proj :
    moduleSystem P hP ≫ (localSystems X W).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  refine (Over.w (restrictToCurve hP _)).trans ?_
  refine Eq.trans ?_ ((congrArg (P ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (P ≫ ·) (Category.assoc _ _ _))

/-- The local systems are natural in the family. -/
theorem moduleSystem_comp (c : M ⟶ K) (h : HasModuleOutput ((c ≫ P) ≫ dgPointTuples X W)) :
    moduleSystem (c ≫ P) h = c ≫ moduleSystem P hP := by
  refine Eq.trans ?_ (congrArg CommaMorphism.left (restrictToCurve_natural hP c _))
  exact restrictToCurve_left_congr (Category.assoc _ _ _) _ _ _ _ (Category.assoc _ _ _)

variable (τ : K ⟶ (tuplesDeRham X ι).points)
  (hτ : τ ≫ (tuplesDeRham X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k)

include hτ in
/-- Tuples restricted along a map lie over the restricted algebras. -/
theorem comp_tuple_proj (c : M ⟶ K) : (c ≫ τ) ≫ (tuplesDeRham X ι).proj =
    ((c ≫ P) ≫ pullback.snd _ _) ≫ toAnimated k := by
  simp only [Category.assoc] at hτ ⊢
  rw [hτ]

include hτ in
/-- Tuples restricted along a map of labels lie over the same algebras. -/
theorem tuple_diagonal_proj (φ : κ → ι) :
    (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ)) ≫ (tuplesDeRham X κ).proj =
      (P ≫ pullback.snd _ _) ≫ toAnimated k := by
  rw [Category.assoc, Prestack.Hom.points_proj, hτ]

/-- The local systems of a family with its tuples, as points of the local systems with tuples. -/
def moduleWithTuple : K ⟶ (localSystemsWithTuples X W ι).points :=
  pullback.lift (moduleSystem P hP) τ ((moduleSystem_proj P hP).trans hτ.symm)

/-- Their algebras. -/
theorem moduleWithTuple_proj :
    moduleWithTuple P hP τ hτ ≫ (localSystemsWithTuples X W ι).proj =
      (P ≫ pullback.snd _ _) ≫ toAnimated k :=
  (pullback.lift_snd_assoc _ _ _ _).trans hτ

/-- They are natural in the family. -/
theorem moduleWithTuple_comp (c : M ⟶ K) (h : HasModuleOutput ((c ≫ P) ≫ dgPointTuples X W)) :
    moduleWithTuple (c ≫ P) h (c ≫ τ) (comp_tuple_proj P τ hτ c) =
      c ≫ moduleWithTuple P hP τ hτ :=
  pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((moduleSystem_comp P hP c h).trans
      ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (pullback.lift_fst _ _ _))).symm))
    ((pullback.lift_snd _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (pullback.lift_snd _ _ _))).symm)

/-- The tuples restricted along a map of labels. -/
theorem moduleWithTuple_tupleChange (φ : κ → ι) :
    moduleWithTuple P hP τ hτ ≫ Prestack.Hom.points (tupleChange X W φ) =
      moduleWithTuple P hP (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ))
        (tuple_diagonal_proj P τ hτ φ) :=
  pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _).symm)))

/-- **The dg points of local systems with tuples** of a family of spectral points with module
output and a family of tuples. -/
def modulePoint : K ⟶ Prestack.dgPoints (localSystemsWithTuples X W ι) :=
  dgPointFamily (moduleWithTuple P hP τ hτ) (P ≫ pullback.snd _ _) (moduleWithTuple_proj P hP τ hτ)

/-- Their points are the local systems with the tuples. -/
theorem modulePoint_points :
    modulePoint P hP τ hτ ≫ (Prestack.dgPoints (localSystemsWithTuples X W ι)).ι ≫ fst _ _ =
      moduleWithTuple P hP τ hτ :=
  dgPointFamily_points _ _ _

/-- The dg algebras are those of the spectral points. -/
theorem modulePoint_algebra :
    modulePoint P hP τ hτ ≫ Prestack.dgPoints.algebra (localSystemsWithTuples X W ι) =
      P ≫ pullback.snd _ _ :=
  dgPointFamily_algebra _ _ _

/-- The dg points depend on the spectral points and the tuples alone. -/
theorem modulePoint_congr {P P' : K ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k)}
    (hP : HasModuleOutput (P ≫ dgPointTuples X W)) (hP' : HasModuleOutput (P' ≫ dgPointTuples X W))
    {τ τ' : K ⟶ (tuplesDeRham X ι).points}
    (hτ : τ ≫ (tuplesDeRham X ι).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k)
    (hτ' : τ' ≫ (tuplesDeRham X ι).proj = (P' ≫ pullback.snd _ _) ≫ toAnimated k) (h : P = P')
    (h' : τ = τ') : modulePoint P hP τ hτ = modulePoint P' hP' τ' hτ' := by
  subst h h'
  rfl

/-- The dg points are natural in the family. -/
theorem modulePoint_comp (c : M ⟶ K) (h : HasModuleOutput ((c ≫ P) ≫ dgPointTuples X W)) :
    modulePoint (c ≫ P) h (c ≫ τ) (comp_tuple_proj P τ hτ c) = c ≫ modulePoint P hP τ hτ := by
  refine dgPoints_hom_ext ?_ ?_
  · rw [Category.assoc, modulePoint_points, modulePoint_points, moduleWithTuple_comp P hP τ hτ]
  · rw [Category.assoc, modulePoint_algebra, modulePoint_algebra, Category.assoc]

/-- The tuples restricted along a map of labels. -/
theorem modulePoint_tupleChange (φ : κ → ι) :
    modulePoint P hP τ hτ ≫ Prestack.dgPointsMap (tupleChange X W φ) =
      modulePoint P hP (τ ≫ Prestack.Hom.points (tuplesDiagonal X φ))
        (tuple_diagonal_proj P τ hτ φ) := by
  have e := moduleWithTuple_tupleChange P hP τ hτ φ
  have h' : (moduleWithTuple P hP τ hτ ≫ Prestack.Hom.points (tupleChange X W φ)) ≫
      (localSystemsWithTuples X W κ).proj = (P ≫ pullback.snd _ _) ≫ toAnimated k := by
    rw [e, moduleWithTuple_proj]
  refine (dgPointFamily_map _ _ _ _ h').trans ?_
  simp only [e]
  rfl

end SatakeTheory

end
