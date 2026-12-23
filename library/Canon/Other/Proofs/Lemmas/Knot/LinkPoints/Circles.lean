import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# A link as a space

The points of a link are a sum of as many circles as it has components, so its Euler
characteristic is zero.
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- Finitely many circles have Euler characteristic zero. -/
theorem hasEulerChar_fin_prod_circle : ∀ n : ℕ, HasEulerChar (Fin n × AddCircle (1 : ℝ)) 0
  | 0 => hasEulerChar_of_isEmpty
  | n + 1 => by
    have h : HasEulerChar (AddCircle (1 : ℝ)) 0 :=
      hasEulerChar_circle.of_homeomorph (AddCircle.homeomorphCircle one_ne_zero).symm
    exact ((hasEulerChar_fin_prod_circle n).sum
      (h.of_homeomorph (Homeomorph.uniqueProd (Fin 1) (AddCircle (1 : ℝ))).symm)).of_homeomorph
        (Homeomorph.sumProdDistrib.symm.trans
          (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl _)))

namespace Link

variable (L : Link)

/-- The components of a link on their circles. -/
def circleMap (p : Fin L.numComponents × AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  (L.periodic p.1).lift p.2

@[simp]
theorem circleMap_coe (i : Fin L.numComponents) (s : ℝ) : L.circleMap (i, s) = L.curve i s :=
  rfl

theorem continuous_circleMap : Continuous L.circleMap :=
  continuous_prod_of_discrete_left.2 fun i ↦ continuous_coinduced_dom.2 (L.smooth i).continuous

theorem injective_circleMap : Injective L.circleMap := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  induction x using QuotientAddGroup.induction_on with | H s => ?_
  induction y using QuotientAddGroup.induction_on with | H t => ?_
  obtain ⟨rfl, k, rfl⟩ := L.eq_imp i j s t h
  exact Prod.ext rfl (QuotientAddGroup.eq.2 ⟨k, by simp⟩)

theorem range_circleMap : range L.circleMap = L.image := by
  refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨⟨i, θ⟩, rfl⟩
    induction θ using QuotientAddGroup.induction_on with | H s => ?_
    exact mem_iUnion.2 ⟨i, s, rfl⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(i, s), rfl⟩

/-- A link has Euler characteristic zero. -/
theorem hasEulerChar_image : HasEulerChar L.image 0 :=
  (hasEulerChar_fin_prod_circle _).of_homeomorph <|
    (L.continuous_circleMap.isClosedEmbedding L.injective_circleMap).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr L.range_circleMap)

end Link

end Canon

end
