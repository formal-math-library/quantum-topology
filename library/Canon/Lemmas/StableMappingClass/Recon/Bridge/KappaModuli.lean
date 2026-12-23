/-
The class of the group of a kappa class of the moduli space without points.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.KappaBase
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport

/-!
# The class of the kappa class of the base

A bundle of closed surfaces over the classifying space of a group maps to forgetting the point of
the curves with one point.  If the class of the group of `ψ` upstairs is a non-zero multiple of a
rational class whose power has non-zero integral along the fibre, and integration downstairs is
push-forward, then the class of the group of `κ` of the curves without points is a non-zero
multiple of that integral.

## Main results

* `StableMappingClass.Recon.exists_groupClass_kappaClass_eq_smul`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite AlgebraicTopology
open groupCohomology (iCocycles π)
open ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass.Classifying StableMappingClass.FibreTransfer

noncomputable section

namespace StableMappingClass.Recon

variable {G H : Type} [Group G] [Group H] {p : H →* G} {E B E' B' : SSet.{0}} {q : E ⟶ B}
  {q' : E' ⟶ B'} {c : B ⟶ barSSet G} {c' : E ⟶ barSSet H} {g : E ⟶ E'} {f : B ⟶ B'}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {M : ModuliIntersectionData.{1}}

/-- **The class of `κ_(j+1)` of the curves without points** on the base of a bundle mapped to
forgetting a point is a non-zero multiple of the integral along the fibre. -/
theorem exists_groupClass_kappaClass_eq_smul (hM : IntegralFacts M)
    (hpair : ∀ g n, 2 < 2 * g + n → ∀ a : ComplexCohomology (M.space g n),
      (∀ c, M.integral g n (a * c) = 0) → a = 0)
    {γ j : ℕ} (fX : C(X, M.space γ 1)) (fY : C(Y, M.space γ 0))
    (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial ℂ p.ker ℂ) i))
    (e₂ : groupHomology (Rep.trivial ℂ p.ker ℂ) 2 ≃ₗ[ℂ] ℂ)
    (e : groupCohomology.cocycles (Rep.trivial ℂ H ℂ) 2)
    (he : ∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles (Rep.trivial ℂ H ℂ) 2 e) z ≠ 0)
    (hq : IsSurfaceFibration q
      (SSet.pullCochain c' (barCochain ℂ 2 (iCocycles (Rep.trivial ℂ H ℂ) 2 e))))
    (hc : c' ≫ barMap p = q ≫ c) (hE : ∀ n, Function.Bijective (cohomologyMap ℂ c' n))
    (hB : ∀ n, Function.Bijective (cohomologyMap ℂ c n)) (hB₀ : Subsingleton (SSet.π₀ B))
    {T : ∀ i, (Fin i → G) → FibreChain ℂ G H (i + 2)} {r : ℂ}
    (hv : IsFibreValue p (π _ 2 e) (T 0 ![]) r)
    {x : groupCohomology (Rep.trivial ℚ H ℚ) 2}
    {b : groupCohomology (Rep.trivial ℂ G ℂ) (2 * j + 2)}
    (hb : IsTransferIntegral p T (complexClass (cupPow x (j + 1))) b) (hb₀ : b ≠ 0)
    {e' : E' _⦋2⦌ → ℂ} (he' : SSet.coboundary e' = 0) (hg : g ≫ q' = q ≫ f)
    (ι : E' ⟶ TopCat.toSSet.obj (TopCat.of X)) (ι' : B' ⟶ TopCat.toSSet.obj (TopCat.of Y))
    (hint : ∀ (φ : singularCocyclesB ℂ X ℂ (2 * j + 2 + 2))
        (β : singularCocyclesB ℂ Y ℂ (2 * j + 2)),
      ComplexCohomology.of _ (Submodule.Quotient.mk φ) =
        cohomologyRingTransport ℂ fX (M.psiClass (Fin.last 0) ^ (j + 1 + 1)) →
      ComplexCohomology.of _ (Submodule.Quotient.mk β) =
        cohomologyRingTransport ℂ fY (kappaClass M (j + 1) γ 0) →
      ∀ r' T', FibreTransfer.IsTransfer q' e' r' f T' →
        integral (T' (2 * j + 2)) (cochainMap ℂ ι _ φ.1) -
          r' • SSet.pullCochain f (cochainMap ℂ ι' _ β.1) ∈ coboundaries ℂ B (2 * j + 2))
    {s : ℂ} (hs : s ≠ 0)
    (hψ : groupClass hE (g ≫ ι) 2 (cohomologyRingTransport ℂ fX (M.psiClass (Fin.last 0))) =
      s • complexClass x) :
    ∃ t : ℂ, t ≠ 0 ∧ groupClass hB (f ≫ ι') (2 * j + 2)
      (cohomologyRingTransport ℂ fY (kappaClass M (j + 1) γ 0)) = t • b := by
  have h2 : IsPureDegree 2 (cohomologyRingTransport ℂ fX (M.psiClass (Fin.last 0))) :=
    ⟨_, cohomologyRingTransport_of fX 2 _⟩
  have hω := groupClass_pow hE (g ≫ ι) h2 hψ (j + 1)
  rw [← map_pow] at hω
  obtain ⟨a, ha⟩ : IsPureDegree (2 * j + 2 + 2)
      (cohomologyRingTransport ℂ fX (M.psiClass (Fin.last 0) ^ (j + 1 + 1))) := by
    rw [map_pow, show 2 * j + 2 + 2 = (j + 1 + 1) * 2 by ring]
    exact h2.pow _
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨κ, hκ⟩ : IsPureDegree (2 * j + 2) (kappaClass M (j + 1) γ 0) :=
    isPureDegree_kappaClass hM hpair (j + 1) γ 0
  obtain ⟨β, hβ⟩ := singularCohomologyB.exists_mk_eq (cohomologyTransport ℂ fY (2 * j + 2) κ)
  have hk : cohomologyRingTransport ℂ fY (kappaClass M (j + 1) γ 0) =
      ComplexCohomology.of (2 * j + 2) (Submodule.Quotient.mk β) := by
    rw [hκ]
    exact (cohomologyRingTransport_of fY _ κ).trans (congrArg _ hβ.symm)
  obtain ⟨t, ht, h⟩ := exists_groupClass_eq_smul_fibreIntegral hp hvan e₂ e he hq hc hE hB hB₀ hv
    hb hb₀ he' hg ι ι' φ β (hint φ β ha.symm hk.symm) (pow_ne_zero (j + 1 + 1) hs)
    ((congrArg _ ha.symm).trans hω)
  exact ⟨t, ht, (congrArg _ hk).trans h⟩

end StableMappingClass.Recon
