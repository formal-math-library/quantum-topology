/-
The values of the cocycles of tubes on meridian discs.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TubeCochain

/-!
# Values on meridian discs

An integral cocycle of the product of the circle with the plane that vanishes off the core and has
the value `d` on a disc of a fibre gives, through a tube, a complex cocycle supported on the core
with value `d` on a disc bounded by the meridian, and a primitive of it.

## Main results

* `FarTopology.Rank.Base.exists_tubeClass`: the cocycle with its value and primitive.
-/

open CategoryTheory Simplicial Opposite Set Metric Topology AlgebraicTopology SingularSimplex
open Knot TopologicalFour
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- The circle of radius one in the fibre of the product of the circle with the plane at `1`. -/
def fibreCircle : C(Circle, Circle × ℂ) := ⟨fun z => (1, (z : ℂ)), by fun_prop⟩

/-- The unit circle of a fibre bounds in the fibre. -/
theorem exists_fibreDisc : ∃ A : singularChain (Circle × ℂ) 2,
    singularChainBoundary (Circle × ℂ) 2 A = loopChain fibreCircle ∧
      A ∈ singularChainsIn (Circle × ℂ) ({1} ×ˢ univ) 2 := by
  let c : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  let j : C(ℂ, Circle × ℂ) := ⟨fun y => (1, y), by fun_prop⟩
  obtain ⟨A, hA⟩ := exists_boundary_eq_sum_loopChain (X := ℂ) (x := c 1) ({()} : Finset Unit)
    (fun _ => 1) (fun _ => c) (fun _ => FundamentalGroup.circleClass c)
    (fun _ _ => FundamentalGroup.representsLoop_circleClass c) (by
      have h : ∀ g : FundamentalGroup ℂ (c 1), Additive.ofMul (Abelianization.of g) = 0 :=
        fun g => by
          rw [Subsingleton.elim g 1, MonoidHom.map_one]
          rfl
      simp [h])
  refine ⟨singularChainPush 2 j A, ?_,
    singularChainPush_mem_singularChainsIn_of_forall 2 j (T := {1} ×ˢ univ)
      (fun y => ⟨rfl, mem_univ y⟩) A⟩
  rw [singularChainBoundary_singularChainPush, hA]
  simp only [Finset.sum_singleton, one_smul]
  exact lmapDomain_loopChain j c

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [Subsingleton (singularCohomologyB ℚ M ℚ 1)] {O : singularChain M 3 → M → Prop}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The class of a tube.**  A cocycle with value `d` on fibre discs gives one supported on the
core, equal to it in the tube, with value `d` on a meridian disc, and a primitive. -/
theorem exists_tubeClass (hO : IsOrientation O) {e : C(EuclideanSpace ℝ (Fin 3), M)}
    (he : IsOpenEmbedding e) (T : Tube K) {v : singularCochain (Circle × ℂ) ℤ 2}
    (hv : singularCoboundary ℤ (Circle × ℂ) ℤ 2 v = 0)
    (hv0 : IsVanishingOn v (univ ×ˢ ({0} : Set ℂ))ᶜ) {d : ℤ}
    (hd : ∀ A ∈ singularChainsIn (Circle × ℂ) ({1} ×ˢ univ) 2,
      singularChainBoundary (Circle × ℂ) 2 A = loopChain fibreCircle →
        Finsupp.linearCombination ℤ v A = d) :
    ∃ (w : singularCochain M ℤ 2) (A : singularChain (EuclideanSpace ℝ (Fin 3)) 2)
      (l : singularCochain M ℂ 1),
      IsVanishingOn w (tubeBall e T 0)ᶜ ∧
      singularCoboundary ℂ M ℂ 2 (intCochain w) = 0 ∧
      singularCochainMap ℤ ℤ 2 (e.comp T.circleTubeMap) w = v ∧
      singularChainBoundary _ 2 A = loopChain (meridianLoop T 1) ∧
      Finsupp.linearCombination ℤ (intCochain w) (singularChainPush 2 e A) = d ∧
      singularCoboundary ℂ M ℂ 1 l = intCochain w := by
  obtain ⟨w, hw, hw0, hwv⟩ := exists_tubeCochain he T hv hv0
  obtain ⟨A₀, hA₀, hA₀f⟩ := exists_fibreDisc
  have hwC : singularCoboundary ℂ M ℂ 2 (intCochain w) = 0 := by
    rw [singularCoboundary_intCochain, hw]
    exact funext fun σ => Int.cast_zero
  have hA : singularChainBoundary _ 2 (singularChainPush 2 T.circleTubeMap A₀) =
      loopChain (meridianLoop T 1) := by
    rw [singularChainBoundary_singularChainPush, hA₀]
    refine (lmapDomain_loopChain T.circleTubeMap fibreCircle).trans (congrArg loopChain ?_)
    ext1 z
    show T.circleTubeMap (1, (z : ℂ)) = T.circleTubeMap (1, ((1 : ℝ) : ℂ) * z)
    rw [Complex.ofReal_one, one_mul]
  obtain ⟨l, hl⟩ := exists_coboundary_eq_tube (T := T) hO he le_rfl one_pos hwC
    (isVanishingOn_intCochain hw0) hA
  refine ⟨w, _, l, hw0, hwC, hwv, hA, ?_, hl⟩
  rw [linearCombination_intCochain, ← singularChainPush_comp,
    ← linearCombination_singularCochainMap_eq (R := ℤ), hwv, hd A₀ hA₀f hA₀]

end FarTopology.Rank.Base

end
