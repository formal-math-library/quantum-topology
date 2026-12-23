/-
Integral additive functions on finitely many real numbers.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Integral additive functions

* `SeibergWitten.HeegaardPlug.exists_integral_functional`: finitely many real numbers can be made
  integers by an additive function that keeps the positive ones positive.
-/

open Set Filter Topology

namespace SeibergWitten.HeegaardPlug

/-- For finitely many real numbers there is an additive function with integral values on them that
is positive on the positive ones. -/
theorem exists_integral_functional {F : Set ℝ} (hF : F.Finite) :
    ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ F, (0 < v → 0 < l v) ∧ ∃ n : ℤ, l v = n := by
  have := hF.to_subtype
  have : FiniteDimensional ℚ (Submodule.span ℚ F) := FiniteDimensional.span_of_finite ℚ hF
  set e := Module.finBasis ℚ (Submodule.span ℚ F)
  set n := Module.finrank ℚ (Submodule.span ℚ F)
  have hmem : ∀ v ∈ F, v ∈ Submodule.span ℚ F := fun v hv => Submodule.subset_span hv
  -- the value at `v` of the function with the values `t` on the basis
  set g : Submodule.span ℚ F → (Fin n → ℝ) → ℝ := fun v t => ∑ k, (e.repr v k : ℝ) * t k with hg
  have hge : ∀ v : Submodule.span ℚ F, g v (fun k => (e k : ℝ)) = v := fun v => by
    conv_rhs => rw [← e.sum_repr v]
    simp only [hg, Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def]
  have hev : ∀ᶠ t in 𝓝 fun k => (e k : ℝ), ∀ v : F, 0 < (v : ℝ) → 0 < g ⟨v, hmem v v.2⟩ t := by
    refine eventually_all.2 fun v => ?_
    by_cases hv : 0 < (v : ℝ)
    · have hc : Continuous (g ⟨v, hmem v v.2⟩) := by fun_prop
      refine (hc.continuousAt.eventually (lt_mem_nhds ?_)).mono fun t ht _ => ht
      rwa [hge]
    · exact .of_forall fun t h => absurd h hv
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℚ, ∀ v : F, 0 < (v : ℝ) → 0 < g ⟨v, hmem v v.2⟩ fun k => q k := by
    have hd : DenseRange (Pi.map fun _ : Fin n => ((↑) : ℚ → ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨t, ht⟩ := hd.exists_mem_open isOpen_interior ⟨_, mem_interior_iff_mem_nhds.2 hev⟩
    exact ⟨t, interior_subset ht⟩
  obtain ⟨l, hl⟩ := (e.constr ℚ q).exists_extend
  have hlv : ∀ v : F, ((l v : ℚ) : ℝ) = g ⟨v, hmem v v.2⟩ fun k => q k := fun v => by
    have h := LinearMap.congr_fun hl ⟨v, hmem v v.2⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_apply_fintype] at h
    simp [h, hg, Module.Basis.equivFun_apply]
  have := Fintype.ofFinite F
  have hN : 0 < ∏ v : F, (l v).den := Finset.prod_pos fun v _ => (l v).den_pos
  refine ⟨(∏ v : F, (l v).den : ℕ) • l, fun v hv => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : (0 : ℝ) < (l v : ℚ) := (hlv ⟨v, hv⟩).symm ▸ hq ⟨v, hv⟩ h
    rw [LinearMap.smul_apply]
    exact nsmul_pos (by exact_mod_cast h1) hN.ne'
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun v : F => (l v).den)
      (Finset.mem_univ (⟨v, hv⟩ : F))
    refine ⟨k * (l v).num, ?_⟩
    rw [LinearMap.smul_apply, hk, nsmul_eq_mul, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring

end SeibergWitten.HeegaardPlug
