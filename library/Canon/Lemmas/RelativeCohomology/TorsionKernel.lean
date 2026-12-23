/-
Integral relative classes without values are torsion.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.IntegralHomology
import Canon.Lemmas.SingularCohomology.FreeRank

/-!
# Integral relative classes without values are torsion

If the relative homology of a pair is finitely generated, an integral relative class that vanishes
on all relative cycles has finite order.

## Main results

* `AlgebraicTopology.relativeCohomology.exists_zsmul_eq_zero`.
-/

open Set Module

noncomputable section

namespace AlgebraicTopology.relativeCohomology

variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- **An integral relative class that vanishes on all relative cycles has finite order**, if the
relative homology in the degree below is finitely generated. -/
theorem exists_zsmul_eq_zero {m : ℕ} (hfin : Module.Finite ℤ (relativeCycles X S m ⧸
      (relativeTrivialCycles X S m).comap (relativeCycles X S m).subtype))
    {c : relativeCohomology ℤ X ℤ S (m + 1)}
    (hc : ∀ z (hz : z ∈ relativeCycles X S (m + 1)), evalChain ℤ ℤ z hz c = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ k • c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  -- a rational primitive of the cocycle
  obtain ⟨χ, hχS, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (A := ℚ)
    (Module.Baer.of_divisible ℚ) (S := S) (φ := fun σ => (φ.1 σ : ℚ)) fun z hz => by
      have h := linearCombination_comp_addMonoidHom (Int.castAddHom ℚ) φ.1 z
      exact h.trans (by rw [← evalChain_mk z hz φ, hc z hz, map_zero])
  have hδ : ∀ w, Finsupp.linearCombination ℤ χ (singularChainBoundary X (m + 1) w) =
      (Finsupp.linearCombination ℤ φ.1 w : ℤ) := fun w => by
    rw [← linearCombination_singularCoboundary_eq (R := ℚ), hχ]
    exact linearCombination_comp_addMonoidHom (Int.castAddHom ℚ) φ.1 w
  -- its values on the trivial cycles are integers
  have hint : ∀ z ∈ relativeTrivialCycles X S m,
      ∃ k : ℤ, (k : ℚ) = Finsupp.linearCombination ℤ χ z := by
    intro z hz
    obtain ⟨r, hr, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
    exact ⟨Finsupp.linearCombination ℤ φ.1 w, by
      rw [map_add, hχS.linearCombination_eq_zero hr, zero_add, hδ]⟩
  -- the relative cycles are the kernel of a map into a free group
  let g : singularChain X m →ₗ[ℤ] _ := (Finsupp.lsubtypeDomain
    {σ | ¬ ∀ t, SingularSimplex.toMap σ t ∈ S}).comp (singularChainBoundary X m)
  have hg : LinearMap.ker g = relativeCycles X S m := by
    ext z
    rw [LinearMap.mem_ker, mem_relativeCycles, mem_singularChainsIn_iff]
    refine ⟨fun h σ hσ => ?_, fun h => Finsupp.ext fun σ => ?_⟩
    · by_contra hS
      exact Finsupp.mem_support_iff.1 hσ (DFunLike.congr_fun h ⟨σ, hS⟩)
    · by_contra h0
      exact σ.2 (h σ.1 (Finsupp.mem_support_iff.2 h0))
  obtain ⟨π, hπs, hπ⟩ : ∃ π : LinearMap.ker g →ₗ[ℤ] (relativeCycles X S m ⧸
      (relativeTrivialCycles X S m).comap (relativeCycles X S m).subtype),
      Function.Surjective π ∧ ∀ z, π z = 0 ↔ z.1 ∈ relativeTrivialCycles X S m :=
    ⟨(Submodule.mkQ _).comp (LinearEquiv.ofEq _ _ hg).toLinearMap,
      (Submodule.mkQ_surjective _).comp (LinearEquiv.surjective _),
      fun z => Submodule.Quotient.mk_eq_zero _⟩
  obtain ⟨l, hl⟩ : ∃ l : LinearMap.ker π →ₗ[ℤ] ℤ,
      ∀ z, (l z : ℚ) = Finsupp.linearCombination ℤ χ z.1.1 := by
    choose l hl using fun z : LinearMap.ker π => hint z.1.1 ((hπ z.1).1 z.2)
    have hadd : ∀ z z', l (z + z') = l z + l z' := fun z z' => by
      have h : ((l (z + z') : ℤ) : ℚ) = (l z : ℚ) + (l z' : ℚ) := by
        rw [hl, hl, hl]
        exact map_add (Finsupp.linearCombination ℤ χ) z.1.1 z'.1.1
      exact_mod_cast h
    exact ⟨(AddMonoidHom.mk' l hadd).toIntLinearMap, hl⟩
  obtain ⟨k, hk, e, he⟩ := LinearMap.exists_smul_extends_of_finite g π hπs l
  have he' : ∀ z ∈ relativeTrivialCycles X S m,
      (e z : ℚ) = k * Finsupp.linearCombination ℤ χ z := fun z hz => by
    have h := he ⟨⟨z, hg.ge (relativeTrivialCycles_le hz)⟩, (hπ _).2 hz⟩
    rw [h, smul_eq_mul, Int.cast_mul, hl]
  refine ⟨k, hk, (Submodule.Quotient.mk_eq_zero _ (x := k • φ)).2 ⟨cochainOfLinearMap e,
    mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun τ => ?_⟩⟩
  · have hσ' := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    have h := he' _ (Submodule.mem_sup_left hσ')
    rw [hχS.linearCombination_eq_zero hσ', mul_zero] at h
    exact_mod_cast h
  · have h := he' _ (Submodule.mem_sup_right ⟨Finsupp.single τ 1, rfl⟩)
    rw [hδ, Finsupp.linearCombination_single, one_smul] at h
    rw [singularCoboundary_cochainOfLinearMap_apply]
    exact_mod_cast h

end AlgebraicTopology.relativeCohomology
