/-
The Chern class of the tautological line bundle over the Riemann sphere.
-/
import Canon.Lemmas.Supplements.ChernClass.Integral
import Canon.Lemmas.Supplements.ChernClass.SphereIntegral
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The Chern class of the tautological line bundle

The top Chern class with complex coefficients of a vector bundle over a compact complex manifold is
the image of the integral one.  So the tautological line bundle over the Riemann sphere has the
Chern number `-1`.

## Main results

* `Supplements.ChernClass.linearCombination_sphereLine`,
  `Supplements.ChernClass.integral_sphereLine`: the Chern number of the tautological line bundle.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Canon.Models.RiemannSphereOnePoint
open Bundle hiding sphereLine
open ModuliIntersectionData FurtherNotions.WeightFiltration StableMappingClass.Moduli

noncomputable section

namespace Supplements.ChernClass

/-- The Riemann sphere as a complex manifold of dimension one. -/
@[reducible] def sphereCharts : ChartedSpace (Fin 1 → ℂ) (OnePoint ℂ) :=
  let _ := sphereChartedSpace
  let _ : ChartedSpace (Fin 1 → ℂ) ℂ :=
    (Homeomorph.funUnique (Fin 1) ℂ).symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  ChartedSpace.comp (Fin 1 → ℂ) ℂ (OnePoint ℂ)

/-- The first Chern class of the tautological line bundle over the Riemann sphere is the image of
the integral one. -/
theorem eq_coefficientMap_sphereLine [MulAction ℂ (TotalSpace ℂ sphereLine.Fiber)]
    (hV : ∀ (t : ℂ) (x : TotalSpace ℂ sphereLine.Fiber), t • x = ⟨x.proj, t • x.2⟩)
    {c : ℕ → ComplexCohomology (OnePoint ℂ)}
    (hc : IsChernClasses ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩ 1 c)
    {d : singularCohomologyB ℤ (OnePoint ℂ) ℤ (2 * 1)}
    (hd : IsTopChernClass ℂ sphereLine.Fiber 1 d) :
    c 1 = ComplexCohomology.of (2 * 1)
      (coefficientMap (OnePoint ℂ) (2 * 1) (Int.castRingHom ℂ).toSemilinearMap d) :=
  let _ := sphereCharts
  eq_of_isChernClass (D := 1) hV ((Module.finrank_self ℂ).symm ▸ hc) one_ne_zero
    (.inl ⟨0, hd.1, hd⟩)

/-- **The tautological line bundle** over the Riemann sphere has the Chern number `-1`: every
cocycle of its first Chern class has the value `-1` on every cycle that near `0` is the square
around `0` run counterclockwise. -/
theorem linearCombination_sphereLine [MulAction ℂ (TotalSpace ℂ sphereLine.Fiber)]
    (hV : ∀ (t : ℂ) (x : TotalSpace ℂ sphereLine.Fiber), t • x = ⟨x.proj, t • x.2⟩)
    {c : ℕ → ComplexCohomology (OnePoint ℂ)}
    (hc : IsChernClasses ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩ 1 c)
    {ψ : singularCocyclesB ℂ (OnePoint ℂ) ℂ (2 * 1)}
    (hψ : ComplexCohomology.of _ (Submodule.Quotient.mk ψ) = c 1)
    {z : singularChain (OnePoint ℂ) 2} (hz : singularChainBoundary (OnePoint ℂ) 2 z = 0)
    (h : HomologousRel ({((0 : ℂ) : OnePoint ℂ)}ᶜ) sphereSquare z) :
    Finsupp.linearCombination ℤ ψ.1 z = -1 := by
  let _ := sphereCharts
  obtain ⟨u, d, hu, hd, hval⟩ := exists_sphereLine_euler 1
  simp only [one_smul] at hu
  have h1 := DirectSum.of_injective _ (hψ.trans
    (eq_coefficientMap_sphereLine hV hc ⟨Module.finrank_self ℂ, u, hu, hd⟩))
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  obtain ⟨η, hη⟩ : ψ.1 - (coefficientCocycle _ _ (Int.castRingHom ℂ).toSemilinearMap φ).1 ∈
    singularCoboundariesB ℂ (OnePoint ℂ) ℂ 2 :=
      (Submodule.Quotient.eq ((singularCoboundariesB ℂ (OnePoint ℂ) ℂ 2).submoduleOf _)).1 h1
  have h2 := linearCombination_singularCoboundary_eq (R := ℂ) 1 η z
  rw [hη, hz, map_zero, linearCombination_sub_cochain, sub_eq_zero] at h2
  refine h2.trans ((linearCombination_comp_addMonoidHom (Int.castAddHom ℂ) φ.1 z).trans ?_)
  rw [hval φ z rfl hz h]
  simp

/-- **The tautological line bundle** over the Riemann sphere has the Chern number `-1`, for every
integral that counts the point `0`. -/
theorem integral_sphereLine [MulAction ℂ (TotalSpace ℂ sphereLine.Fiber)]
    (hV : ∀ (t : ℂ) (x : TotalSpace ℂ sphereLine.Fiber), t • x = ⟨x.proj, t • x.2⟩)
    {c : ℕ → ComplexCohomology (OnePoint ℂ)}
    (hc : IsChernClasses ⟨π ℂ sphereLine.Fiber, FiberBundle.continuous_proj ℂ sphereLine.Fiber⟩ 1 c)
    {I : ComplexCohomology (OnePoint ℂ) →ₗ[ℂ] ℂ} (hI : CountsPoint
      (fun t : Metric.ball (0 : Fin 1 → ℂ) 1 => ((t.1 0 : ℂ) : OnePoint ℂ)) 1 I) :
    I (c 1) = -1 := by
  let _ := sphereCharts
  have := contractibleSpace_compl_zero
  have := subsingleton_singularCohomology_of_contractibleSpace ℂ
    ↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) ℂ one_ne_zero
  have := subsingleton_singularCohomology_of_contractibleSpace ℂ
    ↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) ℂ two_ne_zero
  obtain ⟨u, d, hu, hd, -⟩ := exists_sphereLine_euler 1
  simp only [one_smul] at hu
  obtain ⟨v, hv⟩ := (relativeCohomology.forget_bijective_of_subsingleton ℂ ℂ
    (S := ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) (n := 1)).2
    (coefficientMap (OnePoint ℂ) 2 (Int.castRingHom ℂ).toSemilinearMap d)
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h1 : ComplexCohomology.of _ (Submodule.Quotient.mk ⟨v.1, v.2.2⟩) = c 1 :=
    (congrArg (ComplexCohomology.of 2) hv).trans
      (eq_coefficientMap_sphereLine hV hc ⟨Module.finrank_self ℂ, u, hu, hd⟩).symm
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero 1
  obtain ⟨s, hs⟩ := exists_isAffineSimplex (d := 1)
    (φ := fun t : Metric.ball (0 : Fin 1 → ℂ) 1 => ((t.1 0 : ℂ) : OnePoint ℂ))
    (OnePoint.continuous_coe.comp
      ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)) hp
  obtain ⟨z, hz, h⟩ := exists_cycle_homologousRel_sphereSquare
  have h2 := hI p hp s hs ⟨v.1, v.2.2⟩ v.2.1
  rw [h1, Nat.cast_one, mul_one] at h2
  rw [h2]
  exact (apply_eq_linearCombination_sphereSquare v hp hs).trans
    ((linearCombination_eq_of_homologousRel v h).symm.trans
      (linearCombination_sphereLine hV hc h1 hz h))

end Supplements.ChernClass
