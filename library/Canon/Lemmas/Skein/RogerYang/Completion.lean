/-
The topological skein algebra of Roger and Yang.
-/
import Canon.Lemmas.Skein.RelatorCompletion
import Canon.Lemmas.Skein.RogerYang.Stack.Relators

/-!
# The topological skein algebra of Roger and Yang

Roger and Yang take the formal power series in `h` whose coefficients are combinations of isotopy
classes of links and monomials in the punctures, and divide them by four relations, in the category
of topological modules.  Their algebra is the `h`-adic completion of the skein module of arcs and
links over the Laurent polynomials in the punctures with coefficients in `ℂ⟦h⟧`.

## Main result

* `Skein.RogerYang.SkeinModule.exists_quotient_addEquiv_adicCompletion`
-/

open scoped Manifold ContDiff
open PowerSeries Skein.RelatorAlgebra

noncomputable section

namespace Skein.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- **The topological skein algebra of Roger and Yang.**  Let `P` be the algebra of formal power
series in `h` with coefficients in `ℂ[L, V^±]`, the algebra of the isotopy classes of links, with
stacking as product, and of the central variables of the punctures and their inverses.  The closure
`J` of the submodule that the four relations generate is a two-sided ideal of `P`, and `P ⧸ J` is
the `h`-adic completion of the skein module over `ℂ⟦h⟧[V^±]`.  In the source `s = exp (h / 8)` and
`u v = v`. -/
theorem SkeinModule.exists_quotient_addEquiv_adicCompletion (o : Manifold.Orientation (𝓡 2) Sbar)
    (s : (AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ))ˣ) (u : V → (AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ))ˣ) :
    ∃ (J : Ideal (MonoidAlgebra ℂ (LinkClass V × Multiplicative (V →₀ ℤ)))⟦X⟧) (_ : J.IsTwoSided)
      (Ψ : _ ⧸ J ≃+ AdicCompletion
        (Ideal.span {(.single 0 X : AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ))}) (SkeinModule o _ s u)),
      (∀ p, p ∈ J ↔ ∀ n, ∃ y ∈ Submodule.span (AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ))
        (relators o _ s u), X ^ n ∣ p - toSeries (.ofCoeff y)) ∧
      (∀ L : Link V,
        Ψ (Ideal.Quotient.mk J (PowerSeries.C (MonoidAlgebra.single (LinkClass.mk L, 1) 1))) =
          AdicCompletion.of _ _ (SkeinModule.mk o _ s u L)) ∧
      ∀ (c : AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ)) p,
        Ψ (Ideal.Quotient.mk J (toSeries (algebraMap _ _ c)) * p) = c • Ψ p := by
  let R := AddMonoidAlgebra ℂ⟦X⟧ (V →₀ ℤ)
  let P := (MonoidAlgebra ℂ (LinkClass V × Multiplicative (V →₀ ℤ)))⟦X⟧
  let t : MonoidAlgebra R (LinkClass V) →+* P := toSeries
  have ht : ∀ n x, X ^ n ∣ t x ↔ ∃ y, x = (.single 0 X : R) ^ n • y := X_pow_dvd_toSeries_iff
  have hd : ∀ p n, ∃ x, X ^ n ∣ p - t x := exists_X_pow_dvd_sub_toSeries
  obtain ⟨J, hJ, Ψ, h1, h2, h3⟩ := RelatorAlgebra.exists_quotient_addEquiv_adicCompletion
    (.single 0 X : R) t ht hd (Submodule.span R (relators o R s u))
    (mapDomain_mul_left_mem_span o R s u) (mapDomain_mul_right_mem_span o R s u)
  refine ⟨J, hJ, Ψ, h1, fun L => ?_, h3⟩
  have e : PowerSeries.C (MonoidAlgebra.single (LinkClass.mk L, 1) (1 : ℂ)) =
      t (.single (LinkClass.mk L) 1) := by
    ext1 i
    refine Eq.trans ?_ (coeff_toSeries_single (LinkClass.mk L) 0 1 i).symm
    rw [coeff_C, coeff_one]
    split
    · rfl
    · simp
  exact (congrArg (fun q => Ψ (Ideal.Quotient.mk J q)) e).trans (h2 (.single (LinkClass.mk L) 1))

end Skein.RogerYang
