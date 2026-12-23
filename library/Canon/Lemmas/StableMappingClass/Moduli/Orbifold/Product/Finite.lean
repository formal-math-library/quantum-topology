/-
Integration over finite products.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Cycle

/-!
# The integral over a finite product

The iterated cross product of integral cycles `z i` of spaces `X i` is a cycle of their product
on which the cross product of classes `a i` takes the value `∏ ⟨a i, z i⟩`.  Hence functionals
which are multiples of evaluations on integral cycles have a functional on the product that
integrates cross products.

## Main results

* `exists_cycle_evalCycle_prod`;
* `exists_integratesCrossProducts`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite DirectSum

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- **The cycle of a finite product**: the cross product of classes takes on it the product of
their values. -/
theorem exists_cycle_evalCycle_prod :
    ∀ {N : ℕ} {X : Fin N → Type u} [∀ i, TopologicalSpace (X i)] (n : Fin N → ℕ)
      (z : ∀ i, singularChain (X i) (n i))
      (hz : ∀ i, singularChainBoundary (X i) (n i) (z i) = 0),
      ∃ (r : ℕ) (Z : singularChain (∀ i, X i) r)
        (hZ : singularChainBoundary (∀ i, X i) r Z = 0),
        ∀ a : ∀ i, ComplexCohomology (X i),
          evalCycle Z hZ (List.ofFn fun i => ComplexCohomology.pullback
            (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, X i, X i)) (a i)).prod =
            ∏ i, evalCycle (z i) (hz i) (a i) := by
  intro N
  induction N with
  | zero =>
    intro X _ n z hz
    refine ⟨0, Finsupp.single (SingularSimplex.vertexAt fun i => i.elim0) 1, rfl, fun a => ?_⟩
    rw [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    have h1 : (1 : ComplexCohomology (∀ i, X i)) = ComplexCohomology.of 0
        (Submodule.Quotient.mk (constantCocycle ℂ (∀ i, X i) (1 : ℂ))) := rfl
    rw [h1]
    erw [evalCycle_of_mk]
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  | succ N ih =>
    intro X _ n z hz
    obtain ⟨r, Z, hZ, hval⟩ := ih (fun i => n i.succ) (fun i => z i.succ) (fun i => hz i.succ)
    let e : C(X 0 × (∀ i : Fin N, X i.succ), ∀ i, X i) :=
      ⟨fun p => Fin.cons p.1 p.2, by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd⟩
    have hC := singularChainBoundary_crossChain (r := n 0 + r) rfl (hz 0) hZ
    refine ⟨n 0 + r, singularChainPush (n 0 + r) e (crossChain (n 0 + r) (z 0) Z),
      singularChainBoundary_push_eq_zero e hC, fun a => ?_⟩
    rw [← evalCycle_pullback e _ hC, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod,
      Fin.prod_univ_succ, List.map_ofFn]
    have h0 : ComplexCohomology.pullback e (ComplexCohomology.pullback
        (⟨fun x => x 0, continuous_apply 0⟩ : C(∀ i, X i, X 0)) (a 0)) =
        ComplexCohomology.pullback
          (⟨Prod.fst, continuous_fst⟩ : C(X 0 × (∀ i : Fin N, X i.succ), X 0)) (a 0) :=
      singularCohomologyRingMap_map ℂ _ _ _
    have h1 : (ComplexCohomology.pullback e ∘ fun i : Fin N => ComplexCohomology.pullback
        (⟨fun x => x i.succ, continuous_apply i.succ⟩ : C(∀ i, X i, X i.succ)) (a i.succ)) =
        ComplexCohomology.pullback
          (⟨Prod.snd, continuous_snd⟩ : C(X 0 × (∀ i : Fin N, X i.succ), _)) ∘
        fun i : Fin N => ComplexCohomology.pullback
          (⟨fun x => x i, continuous_apply i⟩ : C(∀ i : Fin N, X i.succ, X i.succ)) (a i.succ) := by
      funext i
      rw [Function.comp_apply, Function.comp_apply, ComplexCohomology.pullback,
        ComplexCohomology.pullback, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
      rfl
    rw [h0, h1, ← List.map_ofFn, ← map_list_prod, evalCycle_crossChain rfl (hz 0) hZ, hval]

/-- **Integration over a finite product.**  For multiples of evaluations on integral cycles there
is a functional on the cohomology of the product which integrates cross products. -/
theorem exists_integratesCrossProducts {N : ℕ} {X : Fin N → Type u} [∀ i, TopologicalSpace (X i)]
    (n : Fin N → ℕ) (z : ∀ i, singularChain (X i) (n i))
    (hz : ∀ i, singularChainBoundary (X i) (n i) (z i) = 0) (c : Fin N → ℂ) :
    ∃ P : ComplexCohomology (∀ i, X i) →ₗ[ℂ] ℂ, ModuliIntersectionData.IntegratesCrossProducts
      (fun i => c i • evalCycle (z i) (hz i)) P := by
  obtain ⟨r, Z, hZ, hval⟩ := exists_cycle_evalCycle_prod n z hz
  refine ⟨(∏ i, c i) • evalCycle Z hZ, fun a => ?_⟩
  rw [LinearMap.smul_apply, hval, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

end StableMappingClass.Moduli
