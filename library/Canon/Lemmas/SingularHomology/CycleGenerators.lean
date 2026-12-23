/-
Finitely many cycles which generate the homology.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Finitely many cycles which generate the homology

When the integral homology of a space is of finite type, in each degree finitely many cycles
generate the cycles modulo boundaries, for chains taken as finite combinations of simplices.

## Main results

* `AlgebraicTopology.IsHomologyFinite.exists_fg_cycles`.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- If the homology of `X` is of finite type, in each degree the cycles are, up to boundaries,
those of a finitely generated subgroup. -/
theorem IsHomologyFinite.exists_fg_cycles {N : ℕ} (h : IsHomologyFinite X N) (j : ℕ) :
    ∃ G : Submodule ℤ (singularChain X j), G.FG ∧ G ≤ LinearMap.ker (singularChainBoundary X j) ∧
      LinearMap.ker (singularChainBoundary X j) ≤
        G ⊔ LinearMap.range (singularChainBoundary X (j + 1)) := by
  classical
  set K := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)
  set e := singularChainLinearEquivFinsupp ℤ X j
  -- the cycles of the complex are the cycles
  have hcyc : ∀ x : K.X j, IsCycle ℤ K j x ↔ singularChainBoundary X j (e x) = 0 := by
    intro x
    cases j with
    | zero => exact ⟨fun _ => rfl, fun _ => isCycle_zero ℤ x⟩
    | succ m =>
      rw [isCycle_succ_iff]
      have h1 := LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) m) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      exact ⟨fun h2 => h1.trans (by rw [h2, map_zero]), fun h2 =>
        (singularChainLinearEquivFinsupp ℤ X m).map_eq_zero_iff.1 (h1.symm.trans h2)⟩
  have : Module.Finite ℤ (K.homology j) := h.1 j
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℤ) (M := K.homology j))
  choose g hg hgs using fun z : K.homology j => exists_cycleClass ℤ (K := K) j z
  refine ⟨Submodule.span ℤ ((fun z => e (g z)) '' s),
    ⟨s.image fun z => e (g z), by rw [Finset.coe_image]⟩, Submodule.span_le.2 ?_, fun c hc => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (hcyc _).1 (hg z)
  · obtain ⟨x, rfl⟩ := e.surjective c
    have key : ∀ z ∈ Submodule.span ℤ (s : Set (K.homology j)), ∃ y : K.X j, IsCycle ℤ K j y ∧
        cycleClass ℤ K j y = z ∧ e y ∈ Submodule.span ℤ ((fun z => e (g z)) '' s) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ⟨g z, hg z, hgs z, Submodule.subset_span ⟨z, hz, rfl⟩⟩
      | zero => exact ⟨0, IsCycle.zero ℤ j, cycleClass_zero ℤ j, by simp⟩
      | add a b _ _ iha ihb =>
        obtain ⟨y, hy₀, hy, hy'⟩ := iha
        obtain ⟨w, hw₀, hw, hw'⟩ := ihb
        exact ⟨y + w, hy₀.add ℤ j hw₀, by rw [cycleClass_add ℤ j y w hy₀ hw₀, hy, hw], by
          rw [map_add]; exact Submodule.add_mem _ hy' hw'⟩
      | smul r a _ iha =>
        obtain ⟨y, hy₀, hy, hy'⟩ := iha
        refine ⟨_, IsCycle.smul ℤ j r hy₀, (cycleClass_smul ℤ j r y hy₀).trans (by rw [hy]), ?_⟩
        exact (LinearMap.map_smul e.toLinearMap r y).symm ▸ Submodule.smul_mem _ r hy'
    obtain ⟨y, hy₀, hy, hy'⟩ := key (cycleClass ℤ K j x) (by rw [hs]; exact Submodule.mem_top)
    obtain ⟨w, hw⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ j (x - y)
      (IsCycle.sub ℤ j ((hcyc x).2 hc) hy₀) (by
        rw [cycleClass_sub ℤ j x y ((hcyc x).2 hc) hy₀, hy, sub_self])
    refine Submodule.mem_sup.2 ⟨e y, hy', e x - e y,
      ⟨singularChainLinearEquivFinsupp ℤ X (j + 1) w, ?_⟩, by abel⟩
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) j) w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, hw, map_sub]

end AlgebraicTopology
