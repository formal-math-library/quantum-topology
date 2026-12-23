/-
Integrals over the Riemann sphere that count the point `0`.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OriginValue
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TautologicalLine
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BallSimplex

/-!
# Integrals over the Riemann sphere

A cocycle of the Riemann sphere that vanishes off `0` has the same value on the square around `0`
and on the small positive simplices around `0`.  So the value on a cycle that near `0` is the square
is an integral which counts the point `0`.

## Main results

* `Supplements.ChernClass.apply_eq_linearCombination_sphereSquare`: the values.
* `Supplements.ChernClass.exists_countsPoint`: the integral.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber CategoryTheory Simplicial
open Bundle hiding sphereLine
open GromovWitten ModuliIntersectionData OpenCochains StableMappingClass.Moduli

noncomputable section

namespace Supplements.ChernClass

/-- A cocycle that vanishes on `S` has the same value on chains that are homologous relative to
`S`. -/
theorem linearCombination_eq_of_homologousRel {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (u : relativeCocycles ℂ X ℂ S n) {c z : singularChain X n} (h : HomologousRel S c z) :
    Finsupp.linearCombination ℤ u.1 z = Finsupp.linearCombination ℤ u.1 c := by
  obtain ⟨b, v, hv, hb⟩ := h
  have h0 := linearCombination_singularCoboundary_eq (R := ℂ) n u.1 b
  rw [show singularCoboundary ℂ X ℂ n u.1 = 0 from u.2.2, linearCombination_zero_cochain, hb,
    map_sub, map_sub, linearCombination_eq_zero_of_mem_relativeCochains u.2.1 hv, sub_zero] at h0
  exact sub_eq_zero.1 h0.symm

/-- The points of the sphere other than `0` form a contractible space. -/
theorem contractibleSpace_compl_zero :
    ContractibleSpace ↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := by
  have h : Set.range sphereSecondPoint = {((0 : ℂ) : OnePoint ℂ)}ᶜ := Set.Subset.antisymm
    (Set.range_subset_iff.2 fun y => (sphereSecondPoint_mem y).1)
    fun x hx => ⟨_, sphereSecondPoint_invCoord hx⟩
  exact h ▸ isOpenEmbedding_sphereSecondPoint.toIsEmbedding.toHomeomorph.symm.contractibleSpace

/-- **A cocycle that vanishes off `0`** has the same value on the square around `0` and on the small
positive simplices around `0`. -/
theorem apply_eq_linearCombination_sphereSquare
    (u : relativeCocycles ℂ (OnePoint ℂ) ℂ ({((0 : ℂ) : OnePoint ℂ)}ᶜ) 2) {p : Fin 3 → Fin 1 → ℂ}
    (hp : IsPositiveSimplexAtZero (d := 1) p)
    {s : (TopCat.toSSet.obj (TopCat.of (OnePoint ℂ))) _⦋2⦌}
    (hs : IsAffineSimplex (d := 1) (fun t => ((t.1 0 : ℂ) : OnePoint ℂ)) p s) :
    u.1 s = Finsupp.linearCombination ℤ u.1 sphereSquare := by
  let s' : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌ :=
    SingularSimplex.ofMap ⟨fun t => SingularSimplex.affine p t 0, by fun_prop⟩
  have hs' (t) : SingularSimplex.toMap s' t = SingularSimplex.affine p t 0 := by
    rw [SingularSimplex.toMap_ofMap]
    rfl
  have hss : singularSimplexMap 2 sphereFinite s' = s := SingularSimplex.ext_toMap fun t =>
    (congrArg ((↑) : ℂ → OnePoint ℂ) (hs' t)).trans (toMap_eq_of_isAffineSimplex (d := 1) hs
      (fun t => ⟨_, affine_eq_sum_complex (d := 1) p t ▸ sum_complex_mem_ball hp.1 t⟩)
      (fun _ => rfl) t).symm
  let w := relativeCocycleMap ℂ ℂ 2 sphereFinite mapsTo_sphereFinite u
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℤ)
  have hψ' := mk_complexCocycle_complexClass ψ hψ
  obtain ⟨r, hr⟩ := exists_eq_smul_complexClass
    (Submodule.Quotient.mk w : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2)
  have h1 := (mk_eq_complexClass_iff hp hs').1 hψ'
  have h2 := (mk_eq_complexClass_iff (φ := w - (r - 1) • complexCocycle ψ) hp hs').1 (by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hr, hψ', ← sub_smul, sub_sub_cancel,
      one_smul])
  change w.1 s' - (r - 1) * (complexCocycle ψ).1 s' = 1 at h2
  have h3 : Finsupp.linearCombination ℤ (complexCocycle ψ).1 (squareChain planeToComplex) = 1 := by
    refine (linearCombination_comp_addMonoidHom (Int.castAddHom ℂ) ψ.1 _).trans ?_
    rw [← relativeCohomology.evalChain_mk (R := ℤ) _
      singularChainBoundary_squareChain_planeToComplex_mem, hψ, evalChain_complexClass]
    exact Int.cast_one
  have h4 := congrArg (relativeCohomology.evalChain ℂ ℂ (squareChain planeToComplex)
    singularChainBoundary_squareChain_planeToComplex_mem) hr
  rw [map_smul, ← hψ', relativeCohomology.evalChain_mk, relativeCohomology.evalChain_mk, h3,
    smul_eq_mul, mul_one] at h4
  rw [← hss]
  refine Eq.trans ?_ (h4.symm.trans (linearCombination_singularCochainMap_squareChain ℂ _ _ u.1))
  change w.1 s' = r
  rw [h1] at h2
  linear_combination h2

/-- **There is an integral on the Riemann sphere that counts the point `0`**: the value on a cycle
that near `0` is the square around `0`. -/
theorem exists_countsPoint : ∃ I : ComplexCohomology (OnePoint ℂ) →ₗ[ℂ] ℂ,
    CountsPoint (fun t : Metric.ball (0 : Fin 1 → ℂ) 1 => ((t.1 0 : ℂ) : OnePoint ℂ)) 1 I := by
  obtain ⟨z, hz, h⟩ := exists_cycle_homologousRel_sphereSquare
  let ev : singularCohomologyB ℂ (OnePoint ℂ) ℂ 2 →ₗ[ℂ] ℂ :=
    Submodule.liftQ _ ((cochainEval ℂ ℂ z).comp (Submodule.subtype _)) <| by
      rintro ⟨φ, hφ⟩ hb
      obtain ⟨η, rfl⟩ : φ ∈ LinearMap.range (singularCoboundary ℂ (OnePoint ℂ) ℂ 1) := hb
      exact (linearCombination_singularCoboundary_eq (R := ℂ) 1 η z).trans (by rw [hz, map_zero])
  refine ⟨ev.comp (DirectSum.component ℂ ℕ _ 2), fun p hp s hs u hu => ?_⟩
  rw [Nat.cast_one, mul_one]
  refine (congrArg ev (DirectSum.component.lof_self ℂ (2 * 1)
    (Submodule.Quotient.mk u : singularCohomologyB ℂ (OnePoint ℂ) ℂ (2 * 1)))).trans ?_
  exact (linearCombination_eq_of_homologousRel ⟨u.1, hu, u.2⟩ h).trans
    (apply_eq_linearCombination_sphereSquare ⟨u.1, hu, u.2⟩ hp hs).symm

end Supplements.ChernClass
