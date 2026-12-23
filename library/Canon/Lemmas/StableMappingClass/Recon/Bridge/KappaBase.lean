/-
The group class of a push-forward on the base of a bundle.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.KappaValue
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses

/-!
# The class of the base

The bundle of closed surfaces over the classifying space of the group maps to a fibration over a
space along which integration is push-forward.  A class upstairs whose class of the group is a
non-zero multiple of one with non-zero integral along the fibre has a push-forward whose class of
the group of the base is a non-zero multiple of that integral.

## Main results

* `StableMappingClass.Recon.exists_groupClass_eq_smul_fibreIntegral`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite AlgebraicTopology
open groupCohomology (iCocycles π)
open StableMappingClass.Classifying StableMappingClass.FibreTransfer

noncomputable section

namespace StableMappingClass.Recon

variable {G H : Type} [Group G] [Group H] {p : H →* G} {E B E' B' : SSet.{0}} {q : E ⟶ B}
  {q' : E' ⟶ B'} {c : B ⟶ barSSet G} {c' : E ⟶ barSSet H} {g : E ⟶ E'} {f : B ⟶ B'}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The class of the base of the push-forward** is a non-zero multiple of the integral along
the fibre. -/
theorem exists_groupClass_eq_smul_fibreIntegral (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial ℂ p.ker ℂ) i))
    (e₂ : groupHomology (Rep.trivial ℂ p.ker ℂ) 2 ≃ₗ[ℂ] ℂ)
    (e : groupCohomology.cocycles (Rep.trivial ℂ H ℂ) 2)
    (he : ∃ z, fibreBoundary p 1 z = 0 ∧ chainEval (iCocycles (Rep.trivial ℂ H ℂ) 2 e) z ≠ 0)
    (hq : IsSurfaceFibration q
      (SSet.pullCochain c' (barCochain ℂ 2 (iCocycles (Rep.trivial ℂ H ℂ) 2 e))))
    (hc : c' ≫ barMap p = q ≫ c) (hE : ∀ n, Function.Bijective (cohomologyMap ℂ c' n))
    (hB : ∀ n, Function.Bijective (cohomologyMap ℂ c n)) (hB₀ : Subsingleton (SSet.π₀ B))
    {T : ∀ i, (Fin i → G) → FibreChain ℂ G H (i + 2)} {r : ℂ}
    (hv : IsFibreValue p (π _ 2 e) (T 0 ![]) r) {n : ℕ}
    {y : groupCohomology (Rep.trivial ℂ H ℂ) (n + 2)} {b : groupCohomology (Rep.trivial ℂ G ℂ) n}
    (hb : IsTransferIntegral p T y b) (hb₀ : b ≠ 0)
    {e' : E' _⦋2⦌ → ℂ} (he' : SSet.coboundary e' = 0) (hg : g ≫ q' = q ≫ f)
    (ι : E' ⟶ TopCat.toSSet.obj (TopCat.of X)) (ι' : B' ⟶ TopCat.toSSet.obj (TopCat.of Y))
    (φ : singularCocyclesB ℂ X ℂ (n + 2)) (β : singularCocyclesB ℂ Y ℂ n)
    (hint : ∀ r' T', FibreTransfer.IsTransfer q' e' r' f T' →
      integral (T' n) (cochainMap ℂ ι (n + 2) φ.1) -
        r' • SSet.pullCochain f (cochainMap ℂ ι' n β.1) ∈ coboundaries ℂ B n)
    {s : ℂ} (hs : s ≠ 0)
    (hy : groupClass hE (g ≫ ι) (n + 2)
      (ComplexCohomology.of (n + 2) (Submodule.Quotient.mk φ)) = s • y) :
    ∃ t : ℂ, t ≠ 0 ∧
      groupClass hB (f ≫ ι') n (ComplexCohomology.of n (Submodule.Quotient.mk β)) = t • b := by
  obtain ⟨z, rfl⟩ : ∃ z, π _ (n + 2) z = y := by
    induction y using groupCohomology_induction_on with
    | h z => exact ⟨z, rfl⟩
  rw [groupClass_eq_iff, simplicialClass_of_mk, map_smul, map_smul, barClass_π] at hy
  obtain ⟨t, ht, h⟩ := exists_classOf_eq_smul_fibreIntegral hp hvan e₂ e he hq hc (hB n).injective
    hB₀ hv z hb hb₀ he' hg (w := cocycleMap ι' n (simplicialCocycle n β)) hint hs
    ((classOf_eq_iff (a := cocycleMap (g ≫ ι) (n + 2) (simplicialCocycle (n + 2) φ))
      (b := s • cocycleMap c' (n + 2) (barCocycle (n + 2) z))).1 hy)
  refine ⟨t, ht, ?_⟩
  rw [groupClass_eq_iff, simplicialClass_of_mk, map_smul, map_smul, ← h]
  rfl

end StableMappingClass.Recon
