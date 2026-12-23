/-
Cohomology classes supported on a closed subset of a compact orbifold.
-/
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CocyclePullback
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# Supported classes

A class which vanishes on the cycles avoiding `S` is the class of a cocycle vanishing off `S`.
A push forward of the unit class along `s` is such a class for the range of `s`, so it pulls back
to zero along a map homotopic to one which avoids that range.

Route: universal coefficients for the representative; for the push forward the dual cocycle of
a cycle off the range can be taken zero near the range.

## Main results

* `StableMappingClass.Moduli.exists_isRelCocycleOn_mk_eq`: the representative.
* `IsOrbifoldAtlas.exists_isRelCocycleOn_of_isPushforward`: the support of a push forward.
* `IsOrbifoldAtlas.pullback_eq_zero_of_homotopic`: its vanishing.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum
open ModuliIntersectionData

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cocycle killing the relative cycles of the whole space has the class zero. -/
theorem mk_eq_zero_of_killsRelCycles {S : Set X} {k : ℕ} {φ : singularCocyclesB ℂ X ℂ k}
    (h : KillsRelCycles S univ φ.1) :
    (Submodule.Quotient.mk φ : singularCohomologyB ℂ X ℂ k) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundariesB_of_forall fun w hw =>
    h w ((mem_singularChainsIn_iff w).2 fun _ _ _ => mem_univ _) (by
      rw [hw]; exact Submodule.zero_mem _))

/-- **A class which vanishes on the cycles off `S` is the class of a cocycle vanishing off
`S`.** -/
theorem exists_isRelCocycleOn_mk_eq {S : Set X} {k : ℕ} (φ : singularCocyclesB ℂ X ℂ k)
    (h : ∀ z ∈ singularChainsIn X Sᶜ k, singularChainBoundary X k z = 0 →
      Finsupp.linearCombination ℤ φ.1 z = 0) :
    ∃ T : singularCocyclesB ℂ X ℂ k,
      (Submodule.Quotient.mk T : singularCohomologyB ℂ X ℂ k) = Submodule.Quotient.mk φ ∧
        IsRelCocycleOn S univ T.1 := by
  have hd : ∀ T : singularCocyclesB ℂ X ℂ k,
      IsVanishingOn (singularCoboundary ℂ X ℂ k T.1) univ := fun T σ _ => by
    rw [mem_singularCocycles_iff.1 T.2]
    rfl
  rcases k with _ | m
  · refine ⟨φ, rfl, fun σ hσ => ?_, hd φ⟩
    have h1 := h _ (single_mem_singularChainsIn_of_forall_mem σ (fun t => (hσ t).2) 1) rfl
    rwa [Finsupp.linearCombination_single, one_smul] at h1
  have hk : KillsRelCycles univ Sᶜ φ.1 := fun z hz hdz =>
    h z hz (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_sdiff_inter.symm.mono_left
      (by simp)) hdz hdz)
  obtain ⟨β, -, hβ⟩ := hk.exists_primitive
  refine ⟨⟨φ.1 - singularCoboundary ℂ X ℂ m β, Submodule.sub_mem _ φ.2
    (mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℂ X ℂ m β))⟩, ?_,
      hβ.mono fun v hv => hv.2, hd _⟩
  refine (Submodule.Quotient.eq _).2 ?_
  rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    sub_sub_cancel_left]
  exact Submodule.neg_mem _ ⟨β, rfl⟩

namespace IsOrbifoldAtlas

variable {d : ℕ} {weight : Y → ℕ} {chart : Y → OrbifoldChart d Y} [T2Space Y] [CompactSpace Y]
  [CompactSpace X]

/-- **The push forward of the unit class is supported on the range**: it is the class of a
cocycle vanishing off it. -/
theorem exists_isRelCocycleOn_of_isPushforward (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {s : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {k : ℕ} (hk : k ≤ 2 * d)
    {c : singularCohomologyB ℂ Y ℂ k}
    (hc : IsPushforward s I h.integral 1 (ComplexCohomology.of k c)) :
    ∃ T : singularCocyclesB ℂ Y ℂ k, Submodule.Quotient.mk T = c ∧
      IsRelCocycleOn (range s) univ T.1 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine exists_isRelCocycleOn_mk_eq φ fun w hw hdw => ?_
  obtain ⟨ψ, ⟨V, -, hSV, hψV⟩, hdual⟩ := h.exists_supported_integral_mul_eq hd
    (k := 2 * d - k) (l := k) (by omega) (isCompact_range s.continuous).isClosed hw hdw
  have hs : ComplexCohomology.pullback s
      (ComplexCohomology.of (2 * d - k) (Submodule.Quotient.mk ψ)) = 0 :=
    pullback_of_mk_eq_zero hψV fun x => hSV (mem_range_self x)
  refine (hdual φ).symm.trans ((congrArg h.integral (of_mul_of_comm _ _)).trans ?_)
  rw [map_zsmul]
  refine (congrArg _ (hc _)).trans ?_
  rw [one_mul, hs, map_zero, smul_zero]

/-- **The push forward of the unit class pulls back to zero** along a map homotopic to one whose
range avoids that of `s`. -/
theorem pullback_eq_zero_of_homotopic (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {s : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {k : ℕ} (hk : k ≤ 2 * d)
    {c : singularCohomologyB ℂ Y ℂ k}
    (hc : IsPushforward s I h.integral 1 (ComplexCohomology.of k c)) {Z : Type u}
    [TopologicalSpace Z] {g g' : C(Z, Y)} (hg : g.Homotopic g') (hg' : ∀ z, g' z ∉ range s) :
    ComplexCohomology.pullback g (ComplexCohomology.of k c) = 0 := by
  obtain ⟨T, rfl, hT⟩ := h.exists_isRelCocycleOn_of_isPushforward hd hk hc
  rw [ComplexCohomology.pullback, singularCohomologyRingMap_eq_of_homotopic ℂ hg]
  exact pullback_of_mk_eq_zero hT.1 fun z => ⟨mem_univ _, hg' z⟩

end IsOrbifoldAtlas

end StableMappingClass.Moduli
