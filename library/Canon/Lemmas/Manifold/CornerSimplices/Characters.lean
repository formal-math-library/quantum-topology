import Canon.Lemmas.Checks.DifferentialCharacter.Curvature
import Canon.Lemmas.Manifold.CornerSimplices.FlatteningHomotopy
import Canon.Lemmas.Manifold.CornerSimplices.NullIntegrals

/-!
# Differential characters of manifolds with boundary

The differential characters of a manifold `M` are homomorphisms on the cycles of smooth simplices.
If `M` has a boundary, it makes a difference to the cycles whether a simplex has to extend to a
smooth map of an open set to `M` or only to be smooth on the closed simplex. It makes none to the
characters: the restriction of characters from the larger group of cycles to the smaller one is
bijective.

## Main results

* `Manifold.DeRhamPeriods.bijOn_comp_inclCycles`: the restriction of characters is bijective.
* `Manifold.DeRhamPeriods.hasIntegralPeriods_iff_closedSmoothCycles`: a form has integral periods on
  the smaller group of cycles exactly when it has them on the larger one.
-/

open CategoryTheory Finsupp Set SingularSubdivision
open scoped ContDiff Manifold

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

/-- The cycles of simplices that are smooth on the closed standard simplex. -/
def closedSmoothCycles : (k : ℕ) → Submodule ℤ (SChain M k)
  | 0 => closedSmoothChains I M 0
  | k + 1 => closedSmoothChains I M (k + 1) ⊓ LinearMap.ker (sbdry M k)

variable {I M} {k : ℕ}

/-- Cycles are chains. -/
theorem closedSmoothCycles_le : closedSmoothCycles I M k ≤ closedSmoothChains I M k := by
  cases k
  exacts [le_rfl, inf_le_left]

/-- The boundary of a chain is a cycle. -/
theorem sbdry_mem_closedSmoothCycles {c : SChain M (k + 1)}
    (hc : c ∈ closedSmoothChains I M (k + 1)) : sbdry M k c ∈ closedSmoothCycles I M k := by
  cases k with
  | zero => exact sbdry_mem_closedSmoothChains hc
  | succ k => exact ⟨sbdry_mem_closedSmoothChains hc, sbdry_sbdry c⟩

/-- A cycle differs from its flattening by the boundary of a chain over which forms have integral
zero. The chain is smooth if the cycle is. -/
theorem exists_sbdry_eq_flattenChain_sub {z : SChain M k} (hz : z ∈ closedSmoothCycles I M k) :
    ∃ p ∈ closedSmoothChains I M (k + 1), sbdry M k p = flattenChain M k z - z ∧
      (∀ η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ, formIntegral I η p = 0) ∧
      (z ∈ smoothChains I M k → p ∈ smoothChains I M (k + 1)) := by
  cases k with
  | zero => exact ⟨0, zero_mem _, by simp [flattenChain_zero], fun _ => map_zero _,
      fun _ => zero_mem _⟩
  | succ k =>
    have h := sbdry_flattenHomotopy z
    rw [LinearMap.mem_ker.1 hz.2, map_zero, add_zero] at h
    exact ⟨flattenHomotopy M (k + 1) z, flattenHomotopy_mem_closedSmoothChains hz.1, h,
      formIntegral_flattenHomotopy hz.1, flattenHomotopy_mem_smoothChains⟩

variable [IsManifold I ∞ M]

variable (I M k) in
/-- The cycles of smooth simplices, as chains of continuous maps. -/
def cyclesToSChain :
    ((smoothSingularChainComplex I M).cycles k : ModuleCat.{u} ℤ) →ₗ[ℤ] SChain M k :=
  toSChain k ∘ₗ ((smoothSingularChainComplex I M).iCycles k).hom

/-- A cycle of smooth simplices is determined by its chain of continuous maps. -/
theorem cyclesToSChain_injective : Function.Injective (cyclesToSChain I M k) :=
  toSChain_injective.comp (smoothSingularChainComplex.iCycles_injective I M k)

/-- The chain of continuous maps of a boundary is the boundary. -/
theorem cyclesToSChain_toCycles (B : SmoothSimplex I M (k + 1) →₀ ℤ) :
    cyclesToSChain I M k (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) =
      sbdry M k (toSChain (k + 1) B) :=
  (congrArg (toSChain k) (smoothSingularChainComplex.iCycles_toCycles I M k B)).trans
    (sbdry_toSChain B).symm

/-- The chains of continuous maps that come from cycles of smooth simplices. -/
theorem range_cyclesToSChain :
    LinearMap.range (cyclesToSChain I M k) = closedSmoothCycles I M k ⊓ smoothChains I M k := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, rfl⟩
    have h : cyclesToSChain I M k z ∈ smoothChains I M k := toSChain_mem _
    refine ⟨?_, h⟩
    cases k with
    | zero => exact smoothChains_le_closedSmoothChains h
    | succ k =>
      refine ⟨smoothChains_le_closedSmoothChains h, LinearMap.mem_ker.2 ?_⟩
      refine (sbdry_toSChain _).trans ((congrArg (toSChain k) ?_).trans (map_zero _))
      exact congrArg (fun f => f.hom z) ((smoothSingularChainComplex I M).iCycles_d (k + 1) k)
  · obtain ⟨d, rfl⟩ := exists_toSChain_eq hz.2
    cases k with
    | zero =>
      obtain ⟨y, hy⟩ := smoothSingularChainComplex.exists_iCycles_eq_zero I M d
      exact ⟨y, congrArg (toSChain 0) hy⟩
    | succ k =>
      obtain ⟨y, hy⟩ := smoothSingularChainComplex.exists_iCycles_eq_succ I M k d
        (toSChain_injective (((sbdry_toSChain d).symm.trans (LinearMap.mem_ker.1 hz.1.2)).trans
          (map_zero _).symm))
      exact ⟨y, congrArg (toSChain (k + 1)) hy⟩

variable (I M k) in
/-- The inclusion of the cycles of smooth simplices in those of the simplices that are smooth on the
closed simplex. -/
def inclCycles : ((smoothSingularChainComplex I M).cycles k : ModuleCat.{u} ℤ) →ₗ[ℤ]
    closedSmoothCycles I M k :=
  (cyclesToSChain I M k).codRestrict _ fun z =>
    (range_cyclesToSChain.le (LinearMap.mem_range_self _ z)).1

/-- A differential character on the cycles of simplices that are smooth on the closed simplex: its
values on boundaries are the integrals of a form, reduced modulo one. -/
def IsClosedSmoothCharacter (β : closedSmoothCycles I M k →+ AddCircle (1 : ℝ)) : Prop :=
  ∃ Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ, IsSmoothForm I Ω ∧
    ∀ B (hB : B ∈ closedSmoothChains I M (k + 1)),
      β ⟨sbdry M k B, sbdry_mem_closedSmoothCycles hB⟩ = (formIntegral I Ω B : AddCircle (1 : ℝ))

/-- A character has the same value on a cycle and on its flattening. -/
theorem IsClosedSmoothCharacter.apply_eq {β : closedSmoothCycles I M k →+ AddCircle (1 : ℝ)}
    (hβ : IsClosedSmoothCharacter β) {y : (smoothSingularChainComplex I M).cycles k}
    {z : closedSmoothCycles I M k} (hy : cyclesToSChain I M k y = flattenChain M k z) :
    β z = β (inclCycles I M k y) := by
  obtain ⟨Ω, -, hΩ⟩ := hβ
  obtain ⟨p, hp, hpz, hp0, -⟩ := exists_sbdry_eq_flattenChain_sub z.2
  have h : (⟨sbdry M k p, sbdry_mem_closedSmoothCycles hp⟩ : closedSmoothCycles I M k) =
      inclCycles I M k y - z :=
    Subtype.ext (hpz.trans (congrArg (· - z.1) hy.symm))
  have h0 := hΩ p hp
  rw [h, hp0, map_sub, AddCircle.coe_zero, sub_eq_zero] at h0
  exact h0.symm

/-- The flattening of a cycle is a cycle of smooth simplices. -/
theorem exists_cyclesToSChain_eq_flattenChain (z : closedSmoothCycles I M k) :
    ∃ y, cyclesToSChain I M k y = flattenChain M k z := by
  obtain ⟨p, hp, hpz, -, -⟩ := exists_sbdry_eq_flattenChain_sub z.2
  refine LinearMap.mem_range.1 (range_cyclesToSChain.ge ⟨?_, flattenChain_mem_smoothChains
    (closedSmoothCycles_le z.2)⟩)
  rw [← sub_add_cancel (flattenChain M k z) z.1, ← hpz]
  exact add_mem (sbdry_mem_closedSmoothCycles hp) z.2

/-- **The differential characters of a manifold with boundary** are the same on the cycles of
simplices that extend to smooth maps of open sets and on those of simplices that are smooth on the
closed simplex: the restriction of characters is bijective. -/
theorem bijOn_comp_inclCycles :
    BijOn (fun β : closedSmoothCycles I M k →+ AddCircle (1 : ℝ) =>
      β.comp (inclCycles I M k).toAddMonoidHom) {β | IsClosedSmoothCharacter β}
      (differentialCharacters I M k) := by
  refine ⟨fun β ⟨Ω, hΩ, hβ⟩ => AddSubgroup.subset_closure ⟨Ω, hΩ, fun B => ?_⟩,
    fun β hβ β' hβ' h => AddMonoidHom.ext fun z => ?_, fun α hα => ?_⟩
  · have hB : toSChain (k + 1) B ∈ smoothChains I M (k + 1) := toSChain_mem B
    have h := hβ _ (smoothChains_le_closedSmoothChains hB)
    rw [formIntegral_eq_schainIntegral Ω hB, schainIntegral_toSChain] at h
    exact (congrArg β (Subtype.ext (cyclesToSChain_toCycles B))).trans h
  · obtain ⟨y, hy⟩ := exists_cyclesToSChain_eq_flattenChain z
    exact ((hβ.apply_eq hy).trans (DFunLike.congr_fun h y)).trans (hβ'.apply_eq hy).symm
  · obtain ⟨Ω, ⟨hΩ, hαΩ⟩, -⟩ := (Checks.DifferentialCharacter.mem_iff_existsUnique_curvature α).1 hα
    choose y hy using exists_cyclesToSChain_eq_flattenChain (I := I) (M := M) (k := k)
    let f : closedSmoothCycles I M k →+ (smoothSingularChainComplex I M).cycles k :=
      AddMonoidHom.mk' y fun z z' => cyclesToSChain_injective (by
        rw [map_add, hy, hy, hy]
        exact map_add _ _ _)
    -- the value on a smooth chain in the sense of continuous maps
    have hα' : ∀ c ∈ smoothChains I M (k + 1), ∀ y', cyclesToSChain I M k y' = sbdry M k c →
        α y' = (formIntegral I Ω c : AddCircle (1 : ℝ)) := by
      intro c hc y' hy'
      obtain ⟨B, rfl⟩ := exists_toSChain_eq hc
      rw [formIntegral_eq_schainIntegral Ω hc, schainIntegral_toSChain, ← hαΩ]
      exact congrArg α (cyclesToSChain_injective (hy'.trans (cyclesToSChain_toCycles B).symm))
    refine ⟨α.comp f, ⟨Ω, hΩ, fun B hB => ?_⟩, AddMonoidHom.ext fun z => ?_⟩
    · rw [← formIntegral_flattenChain hB]
      exact hα' _ (flattenChain_mem_smoothChains hB) _ ((hy _).trans (sbdry_flattenChain B).symm)
    · obtain ⟨p, -, hpz, hp0, hp⟩ := exists_sbdry_eq_flattenChain_sub (inclCycles I M k z).2
      have h := hα' p (hp (range_cyclesToSChain.le (LinearMap.mem_range_self _ z)).2)
        (f (inclCycles I M k z) - z) (by rw [map_sub, hpz]; exact congrArg (· - _) (hy _))
      rw [hp0, map_sub, AddCircle.coe_zero, sub_eq_zero] at h
      exact h

/-- **Integral periods on a manifold with boundary**: a form has integral integrals over the cycles
of simplices that extend to smooth maps of open sets exactly when it has them over the cycles of
simplices that are smooth on the closed simplex. -/
theorem hasIntegralPeriods_iff_closedSmoothCycles
    (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    HasIntegralPeriods I Ω ↔
      ∀ z ∈ closedSmoothCycles I M (k + 1), ∃ n : ℤ, formIntegral I Ω z = n := by
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hz.1)
    obtain ⟨n, hn⟩ := h d (toSChain_injective (by
      rw [← sbdry_toSChain, hd, sbdry_flattenChain, LinearMap.mem_ker.1 hz.2, map_zero, map_zero]))
    refine ⟨n, ?_⟩
    rw [← hn, ← schainIntegral_toSChain, ← formIntegral_eq_schainIntegral Ω (toSChain_mem d), hd,
      formIntegral_flattenChain hz.1]
  · have hs : toSChain (k + 1) z ∈ smoothChains I M (k + 1) := toSChain_mem z
    obtain ⟨n, hn⟩ := h _ ⟨smoothChains_le_closedSmoothChains hs, LinearMap.mem_ker.2
      ((sbdry_toSChain z).trans ((congrArg (toSChain k) hz).trans (map_zero _)))⟩
    exact ⟨n, by rw [← hn, formIntegral_eq_schainIntegral Ω hs, schainIntegral_toSChain]⟩

end Manifold.DeRhamPeriods
