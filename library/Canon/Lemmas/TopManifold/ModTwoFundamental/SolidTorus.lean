/-
The fundamental chain of the open solid torus along its core, modulo two.
-/
import Canon.Lemmas.RelativeCohomology.CrossEvaluation
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.TopManifold.ModTwoFundamental.ChainValues

/-!
# The open solid torus

The cross product of the loop of the circle and a small square of the plane is a chain of the open
solid torus `S¹ × ℂ` whose boundary misses the core and whose local class modulo two is not zero at
any point of the core.

## Main definitions

* `TopManifold.circleLoopChain`: the loop that runs once around the circle.

## Main results

* `TopManifold.exists_planeChain`: the square and a cocycle with the value one on it.
* `TopManifold.modTwoClass_crossChain_ne_zero`: the local classes of the cross product.
-/

open AlgebraicTopology Set Topology StableMappingClass.Moduli

noncomputable section

namespace TopManifold

/-- At every point of the circle there is a local cocycle modulo two with the value one on the loop
that runs once around the circle. -/
theorem exists_relativeCocycles_loop_eq_one (a : Circle) :
    ∃ α ∈ relativeCocycles (ZMod 2) Circle (ZMod 2) {a}ᶜ 1,
      α (SingularSimplex.ofPath (Circle.loop 0 1)) = 1 := by
  have : ContractibleSpace ↥({a}ᶜ : Set Circle) :=
    Metric.contractibleSpace_sphere_compl_singleton (E := ℂ) a
  have := subsingleton_singularCohomology_one (ZMod 2) ↥({a}ᶜ : Set Circle) (ZMod 2)
  obtain ⟨c, hc⟩ := (singularCohomologyOneCircle (ZMod 2) (ZMod 2)).surjective 1
  obtain ⟨c', rfl⟩ := (relativeCohomology.forget_empty_bijective (ZMod 2) (ZMod 2) rfl 1).2 c
  obtain ⟨c, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2) (ZMod 2) 1
    (mapsTo_empty _ ({a}ᶜ : Set Circle)) (fun _ hx => hx) c'
    ((relativeCohomology.forget_injective_of_eq_empty (ZMod 2) (ZMod 2) preimage_empty
      1).subsingleton.elim _ _)
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.forget_map_id] at hc
  let α' : singularCocyclesB (ZMod 2) Circle (ZMod 2) 1 := ⟨α, mem_singularCocycles_iff.2 α.2.2⟩
  exact ⟨α, α.2, (singularCohomologyOneCircle_mk α').symm.trans hc⟩

/-- The complex plane has an integral relative cycle on which a local cocycle modulo two at the
origin has the value one. -/
theorem exists_planeChain : ∃ z : singularChain ℂ 2,
    singularChainBoundary ℂ 2 z ∈ singularChainsIn ℂ {0}ᶜ 1 ∧
      ∃ β ∈ relativeCocycles (ZMod 2) ℂ (ZMod 2) {0}ᶜ 2, Finsupp.linearCombination ℤ β z = 1 := by
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let g : C(Fin 2 → ℝ, ℂ) := ⟨e.symm, e.symm.continuous⟩
  let k : C(ℂ, Fin 2 → ℝ) := ⟨e, e.continuous⟩
  have hk : MapsTo k ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 2 → ℝ)) := fun x hx h =>
    hx (e.map_eq_zero_iff.1 h)
  obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.euclideanGenerator (ZMod 2) (1 + 1))
  refine ⟨singularChainPush 2 g (squareChain planeToEuclidean), ?_, _,
    (relativeCocycleMap (ZMod 2) (ZMod 2) 2 k hk β).2, ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 1 g (S := {0}ᶜ) (T := {0}ᶜ)
      (fun x hx h => hx (e.symm.map_eq_zero_iff.1 h))
      singularChainBoundary_squareChain_planeToEuclidean_mem
  · have h1 := relativeCohomology.evalChain_euclideanGenerator_two (ZMod 2)
    rw [← hβ, relativeCohomology.evalChain_mk] at h1
    rw [linearCombination_singularChainPush]
    have h2 : singularCochainMap (ZMod 2) (ZMod 2) 2 k (β : singularCochain _ (ZMod 2) 2) ∘
        singularSimplexMap 2 g = β := funext fun σ => congrArg β.1
      (SingularSimplex.ext_toMap fun t => e.apply_symm_apply (SingularSimplex.toMap σ t))
    exact (congrArg (fun φ => Finsupp.linearCombination ℤ φ _) h2).trans (h1.trans (by decide))

/-- The loop that runs once around the circle, as a chain. -/
def circleLoopChain : singularChain Circle 1 :=
  Finsupp.single (SingularSimplex.ofPath (Circle.loop 0 1)) 1

/-- The loop is a cycle. -/
theorem singularChainBoundary_circleLoopChain :
    singularChainBoundary Circle 1 circleLoopChain = 0 := by
  rw [circleLoopChain, singularChainBoundary_single_succ, Fin.sum_univ_two,
    SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
  simp

/-- **The local classes of a cross product.**  The cross product of the loop of the circle and a
relative cycle of the plane, on which a local cocycle at the origin has the value one, is a relative
cycle of the open solid torus with local classes different from zero at the points of the core. -/
theorem modTwoClass_crossChain_ne_zero {z : singularChain ℂ 2}
    (hz : singularChainBoundary ℂ 2 z ∈ singularChainsIn ℂ {0}ᶜ 1)
    {β : singularCochain ℂ (ZMod 2) 2} (hβ : β ∈ relativeCocycles (ZMod 2) ℂ (ZMod 2) {0}ᶜ 2)
    (h : Finsupp.linearCombination ℤ β z = 1) (a : Circle) :
    singularChainBoundary (Circle × ℂ) 3 (crossChain 3 circleLoopChain z) ∈
        singularChainsIn (Circle × ℂ) (Prod.snd ⁻¹' {0}ᶜ) 2 ∧
      modTwoClass ({(a, 0)}ᶜ : Set (Circle × ℂ)) 3 (crossChain 3 circleLoopChain z) ≠ 0 := by
  have hb : singularChainBoundary (Circle × ℂ) 3 (crossChain 3 circleLoopChain z) ∈
      singularChainsIn (Circle × ℂ) (Prod.snd ⁻¹' {0}ᶜ) 2 := by
    rw [CrossProduct.singularChainBoundary_crossChain (by norm_num),
      singularChainBoundary_circleLoopChain,
      show crossChain 2 (0 : singularChain Circle 0) z = 0 from map_zero _, zero_add]
    exact Submodule.smul_mem _ _ (crossChain_mem_singularChainsIn _ hz)
  refine ⟨hb, fun h0 => ?_⟩
  obtain ⟨α, hα, hα1⟩ := exists_relativeCocycles_loop_eq_one a
  have hu : (Prod.fst ⁻¹' {a}ᶜ ∪ Prod.snd ⁻¹' {0}ᶜ : Set (Circle × ℂ)) = {(a, 0)}ᶜ := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff, imp_iff_not_or]
  obtain ⟨χ, hχ, -, hχ1⟩ := exists_relativeCocycles_union_linearCombination_eq
    (LinearMap.mul (ZMod 2) (ZMod 2)) (S := Prod.fst ⁻¹' {a}ᶜ) (T := Prod.snd ⁻¹' {0}ᶜ)
    ((isOpen_compl_singleton.preimage continuous_fst).preimage continuous_subtype_val)
    ((isOpen_compl_singleton.preimage continuous_snd).preimage continuous_subtype_val)
    (relativeCocycleMap (ZMod 2) (ZMod 2) 1 (⟨Prod.fst, continuous_fst⟩ : C(Circle × ℂ, Circle))
      (mapsTo_preimage _ _) ⟨α, hα⟩).2
    (relativeCocycleMap (ZMod 2) (ZMod 2) 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × ℂ, ℂ))
      (mapsTo_preimage _ _) ⟨β, hβ⟩).2
  rw [hu] at hχ
  have h1 := hχ1 (crossChain 3 circleLoopChain z) (Submodule.mem_sup_right hb)
  have hc : ∀ θ : singularCochain Circle (ZMod 2) (1 - 1),
      Finsupp.linearCombination ℤ θ (singularChainBoundary Circle 1 circleLoopChain) = 0 := fun θ =>
    (congrArg (Finsupp.linearCombination ℤ θ) singularChainBoundary_circleLoopChain).trans
      (LinearMap.map_zero _)
  have h2 := linearCombination_cochainCup_crossChain (R := ZMod 2) (m := 1) (n := 2) (r := 3)
    (c := circleLoopChain) hc (z := z) (B := {0}ᶜ) hz rfl (φ := α) (mem_singularCocycles_iff.2 hα.2)
    (ψ := β) hβ
  rw [h, mul_one, circleLoopChain, Finsupp.linearCombination_single, one_smul, hα1] at h2
  have h3 := linearCombination_eq_zero_of_modTwoClass_eq_zero (c := crossChain 3 circleLoopChain z)
    (.of_boundary_mem (singularChainsIn_mono (hu ▸ subset_union_right) 2 hb)) h0 hχ
  exact zero_ne_one (h3.symm.trans (h1.trans h2))

/-- **The value of a product on the cross product.**  The product of a cocycle of degree one of the
open solid torus and a local cocycle of the plane has on the cross product the value of the first
on the core. -/
theorem linearCombination_cochainCup_crossChain_circle {z : singularChain ℂ 2}
    (hz : singularChainBoundary ℂ 2 z ∈ singularChainsIn ℂ {0}ᶜ 1)
    {β : singularCochain ℂ (ZMod 2) 2} (hβ : β ∈ relativeCocycles (ZMod 2) ℂ (ZMod 2) {0}ᶜ 2)
    (h : Finsupp.linearCombination ℤ β z = 1) {φ : singularCochain (Circle × ℂ) (ZMod 2) 1}
    (hφ : φ ∈ singularCocyclesB (ZMod 2) (Circle × ℂ) (ZMod 2) 1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 2 φ
        (singularCochainMap (ZMod 2) (ZMod 2) 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × ℂ, ℂ)) β))
        (crossChain 3 circleLoopChain z) =
      singularCochainMap (ZMod 2) (ZMod 2) 1
        (⟨fun x => (x, 0), by fun_prop⟩ : C(Circle, Circle × ℂ)) φ
        (SingularSimplex.ofPath (Circle.loop 0 1)) := by
  let i : C(Circle, Circle × ℂ) := ⟨fun x => (x, 0), by fun_prop⟩
  let p : C(Circle × ℂ, Circle) := ⟨Prod.fst, continuous_fst⟩
  let q : C(Circle × ℂ, ℂ) := ⟨Prod.snd, continuous_snd⟩
  have hH : (ContinuousMap.id (Circle × ℂ)).Homotopic (i.comp p) :=
    ⟨{ toFun := fun x => (x.2.1, ((1 - (x.1 : ℝ) : ℝ) : ℂ) * x.2.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x => by simp
       map_one_left := fun x => by simp [i, p] }⟩
  have hq := (relativeCocycleMap (ZMod 2) (ZMod 2) 2 q (mapsTo_preimage q ({0}ᶜ : Set ℂ)) ⟨β, hβ⟩).2
  have hb := (modTwoClass_crossChain_ne_zero hz hβ h 1).1
  -- the cocycle is cohomologous to the one that is constant along the discs
  obtain ⟨H⟩ := hH
  obtain ⟨η, hη⟩ := singularCochainMap_sub_mem_singularCoboundaries (ZMod 2) (ZMod 2) 1 H ⟨φ, hφ⟩
  obtain ⟨θ, hθ, hθ'⟩ := exists_coboundary_eq_cochainCupAux_left (LinearMap.mul (ZMod 2) (ZMod 2))
    (S := (∅ : Set (Circle × ℂ))) (η := η) (mem_relativeCochains_iff_forall.2 fun _ hσ =>
      (hσ (Classical.arbitrary _)).elim) hq 3 rfl
  have h0 := (linearCombination_singularCoboundaryTo (R := ZMod 2) 3 θ
    (crossChain 3 circleLoopChain z)).trans
      (linearCombination_eq_zero_of_mem_relativeCochains hθ.2 hb)
  have hc : ∀ θ : singularCochain Circle (ZMod 2) (1 - 1),
      Finsupp.linearCombination ℤ θ (singularChainBoundary Circle 1 circleLoopChain) = 0 := fun θ =>
    (congrArg (Finsupp.linearCombination ℤ θ) singularChainBoundary_circleLoopChain).trans
      (LinearMap.map_zero _)
  have h2 := linearCombination_cochainCup_crossChain (R := ZMod 2) (m := 1) (n := 2) (r := 3)
    (c := circleLoopChain) hc (z := z) (B := {0}ᶜ) hz rfl
    (singularCocycleMap (ZMod 2) (ZMod 2) 1 i ⟨φ, hφ⟩).2 (ψ := β) hβ
  rw [h, mul_one, circleLoopChain, Finsupp.linearCombination_single, one_smul] at h2
  rw [show singularCoboundaryTo (ZMod 2) (Circle × ℂ) (ZMod 2) 3 θ = _ from hθ', hη, map_sub,
    LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h0
  exact h0.trans h2

end TopManifold
