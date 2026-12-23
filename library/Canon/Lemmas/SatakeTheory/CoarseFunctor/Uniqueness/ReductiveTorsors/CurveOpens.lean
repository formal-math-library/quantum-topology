/-
Open subsets of a curve.
-/
import Canon.ClassicalLanglands.GraphsComplement
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Cohomology
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Open subsets of a curve

A non-empty open subset of a smooth projective curve over an algebraically closed field contains
the complement of finitely many points.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

universe u

namespace SatakeTheory.CoarseFunctor

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- **A non-empty open subset of the curve over an algebraically closed field** contains the
complement of finitely many points. -/
theorem exists_graphsComplementOpens_le {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    (W : (Limits.pullback X.hom ((Spec (.of K)).asOver (Spec (.of k))).hom).Opens)
    (hW : ∃ w, w ∈ W) :
    ∃ (J : Type u) (_ : Fintype J) (z : J → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)),
      graphsComplementOpens z ≤ W := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of K) := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have hf : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd K
  have := CurveBridge.isIntegral f
  have hfin : {y | y ∉ W}.Finite := by
    have h := CurveBridge.finite_compl f W hW
    rwa [← Set.compl_eq_univ_sdiff] at h
  have hcl (y : {y | y ∉ W}) : IsClosed ({y.1} : Set _) := by
    refine (CurveBridge.eq_genericPoint_or_isClosed f y.1).resolve_left fun h => y.2 ?_
    obtain ⟨w, hw⟩ := hW
    rw [h]
    exact (genericPoint_specializes (α := ↥Y.left) w).mem_open W.isOpen hw
  let g (y : {y | y ∉ W}) : (Spec (.of K)).asOver (Spec (.of k)) ⟶ Y :=
    Over.homMk (pointOfClosedPoint f y.1 (hcl y)) (by
      rw [← Over.w (snd X ((Spec (.of K)).asOver (Spec (.of k))))]
      exact pointOfClosedPoint_comp_assoc f y.1 (hcl y) _)
  have hg (y) : g y ≫ snd _ _ = 𝟙 _ := Over.OverMorphism.ext (pointOfClosedPoint_comp f y.1 (hcl y))
  refine ⟨_, hfin.fintype, fun y => g y ≫ fst _ _, fun y hy => ?_⟩
  by_contra hyW
  let := hfin.fintype
  refine (mem_graphsComplementOpens _ y).1 hy ⟨y, hyW⟩ ⟨IsLocalRing.closedPoint K, ?_⟩
  refine Eq.trans ?_ (pointOfClosedPoint_apply f y (hcl ⟨y, hyW⟩) (IsLocalRing.closedPoint K))
  refine congrArg (fun j : Spec (.of K) ⟶ Y.left => j (IsLocalRing.closedPoint K))
    (Limits.pullback.hom_ext ?_ ?_)
  · exact Limits.pullback.lift_fst _ _ _
  · exact (Limits.pullback.lift_snd _ _ _).trans (congrArg CommaMorphism.left (hg ⟨y, hyW⟩)).symm

end SatakeTheory.CoarseFunctor
