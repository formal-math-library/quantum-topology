import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffineCharts
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeClass
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.ClassAt

/-!
# The degree on the fibres through classes on the charts

The point of the rigidified Picard functor given by a class over `R` has degree `d` on the fibres
exactly when the Euler characteristic of the class at every point of `R` with values in a field
exceeds that of the structure bundle by `d`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.classAt_mem_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {R : Type u} [CommRing R] [Algebra k R]

/-- A line bundle has degree `d` on the fibres exactly when its class has at all field points. -/
theorem hasFibreDegree_iff (L : (X ⊗ specOver k R).left.LineBundle) (d : ℤ) :
    HasFibreDegree L.1 d ↔ ∀ (K : Type u) [Field K] [Algebra k K] [Algebra R K]
      [IsScalarTower k R K],
      (TwoChartCurve.BundleClass.baseChange K (C.bundleClass L)).euler =
        (1 : C.toTwoChartCurve.BundleClass K).euler + d := by
  refine ⟨fun h K _ _ _ _ ↦ ?_, fun h K _ b s ↦ ?_⟩
  · rw [← C.bundleClass_pullback, ← C.hasLineDegree_iff]
    exact h K _ (specOverMap (IsScalarTower.toAlgHom k R K))
  · obtain ⟨alg, g, hg⟩ := exists_algHom_of_point (k := k) (R := R) s.left
    let := alg
    have hb : b = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      rw [← show s.left ≫ (specOver k R).hom = b from Over.w s, ← hg]
      exact Over.w (specOverMap g)
    subst hb
    let : Algebra R K := g.toRingHom.toAlgebra
    have : IsScalarTower k R K := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
    obtain rfl : s = specOverMap (IsScalarTower.toAlgHom k R K) :=
      Over.OverMorphism.ext hg.symm
    refine (C.hasLineDegree_iff _ d).2 ((congrArg _ (C.bundleClass_pullback K L)).trans (h K))

/-- The point given by a class has degree `d` on the fibres exactly when the class has at all
field points. -/
theorem classAt_mem_iff (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (a : C.toTwoChartCurve.BundleClass R) (d : ℤ) :
    (∃ M : RigidifiedLineBundle x (specOver k R),
        C.classAt x a = Quotient.mk'' M ∧ HasFibreDegree M.bundle.1 d) ↔
      ∀ (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K],
        (TwoChartCurve.BundleClass.baseChange K a).euler =
          (1 : C.toTwoChartCurve.BundleClass K).euler + d := by
  have key : ∀ M : RigidifiedLineBundle x (specOver k R), C.classAt x a = Quotient.mk'' M →
      ∀ (K : Type u) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower k R K],
        TwoChartCurve.BundleClass.baseChange K a =
          TwoChartCurve.BundleClass.baseChange K (C.bundleClass M.bundle) := by
    intro M hM K _ _ _ _
    refine C.classAt_injective x ?_
    rw [← C.map_classAt, ← C.map_classAt, classAt_bundleClass,
      classOf_eq x (surjective_app_snd_left x) (L := M.bundle) M (.of_iso (Iso.refl _)), hM]
  constructor
  · rintro ⟨M, hM, hdeg⟩ K _ _ _ _
    rw [key M hM K]
    exact (C.hasFibreDegree_iff M.bundle d).1 hdeg K
  · intro h
    obtain ⟨M, hM⟩ := Quotient.exists_rep (C.classAt x a)
    refine ⟨M, hM.symm, (C.hasFibreDegree_iff M.bundle d).2 fun K _ _ _ _ ↦ ?_⟩
    rw [← key M hM.symm K]
    exact h K

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover
