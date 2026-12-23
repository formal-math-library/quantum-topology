/-
The integral of a cocycle supported at finitely many points of an orbifold.
-/
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.FundamentalValue

/-!
# Cocycles supported at finitely many points

The integral over a compact orbifold of a cocycle of top degree that vanishes off finitely many
points is the sum of its values at the points, each divided by the order of the group of the point.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_eq_sum_of_finset`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {weight : X → ℕ}
  {chart : X → OrbifoldChart d X}

/-- **The integral of a cocycle with finite support.**  The value at a point is that on small chains
which represent the orientation there. -/
theorem IsOrbifoldAtlas.integral_eq_sum_of_finset (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {Z : Finset X} {χ : singularCocyclesB ℂ X ℂ (2 * d)} (hχ : IsVanishingOn χ.1 (Z : Set X)ᶜ)
    {a : X → ℂ} (ha : ∀ x ∈ Z, ∀ O : Set (chart x).source, IsOpen O → (chart x).centre ∈ O →
      ∃ g ∈ singularChainsIn (chart x).source O (2 * d),
        (chart x).orientation g (chart x).centre ∧
          Finsupp.linearCombination ℤ χ.1 (singularChainPush (2 * d) (chart x).map g) = a x) :
    h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk χ)) =
      ∑ x ∈ Z, a x * (weight x : ℂ)⁻¹ := by
  classical
  have hx : ∀ x, (chart x).map (chart x).centre = x := h.apply_zero
  have hω : ∀ x, ∃ ω : singularCocyclesB ℂ X ℂ (2 * d), IsVanishingOn ω.1 {x}ᶜ ∧
      ∀ g, (chart x).orientation g (chart x).centre →
        Finsupp.linearCombination ℤ ω.1 (singularChainPush (2 * d) (chart x).map g) = 1 := by
    intro x
    obtain ⟨ω, hω, hω0, hω1⟩ := (chart x).exists_centreCocycle
    exact ⟨⟨ω, mem_singularCocycles_iff.2 hω⟩, by rwa [hx] at hω0, hω1⟩
  choose ω hω0 hω1 using hω
  -- the open sets round the points
  let U : X → Set X := fun x => (chart x).target ∩ (Z.erase x : Set X)ᶜ
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (chart x).isOpen_target.inter (Z.erase x).finite_toSet.isClosed.isOpen_compl
  have hxU : ∀ x, x ∈ U x := fun x =>
    ⟨(chart x).range_map.subset ⟨_, hx x⟩, fun hm => (Finset.mem_erase.1 hm).1 rfl⟩
  have hK : (⋃ x ∈ Z, {x}) = (Z : Set X) := biUnion_of_singleton _
  let T : singularCochain X ℂ (2 * d) := χ.1 - ∑ x ∈ Z, a x • (ω x).1
  have hT : T = (χ - ∑ x ∈ Z, a x • ω x).1 := by
    simp [T]
  have hrel : IsRelCocycleOn (⋃ x ∈ Z, {x}) univ T := by
    refine ⟨(hχ.mono fun x hx => hK ▸ hx.2).sub fun σ hσ => ?_, isVanishingOn_univ_iff.2 ?_⟩
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun x hxZ => ((hω0 x).smul _) σ fun t ht =>
        (hσ t).2 (mem_biUnion hxZ ht)
    · rw [hT]
      exact mem_singularCocycles_iff.1 (χ - ∑ x ∈ Z, a x • ω x).2
  have hkill : KillsRelCycles (⋃ x ∈ Z, {x}) univ T := by
    refine killsRelCycles_of_cover (hK ▸ Z.finite_toSet.isClosed) (fun x _ => hU x)
      (fun x _ => singleton_subset_iff.2 (hxU x)) (fun x hxZ y _ hne => disjoint_singleton_left.2
        fun hm => hm.2 (Finset.mem_erase.2 ⟨hne, hxZ⟩)) hrel fun x hxZ => ?_
    obtain ⟨g, hgU, hg, hga⟩ := ha x hxZ ((chart x).map ⁻¹' U x)
      ((hU x).preimage (chart x).map.continuous) (by rw [mem_preimage, hx]; exact hxU x)
    obtain ⟨b, hb⟩ := exists_isOrientedFundamentalChain (chart x).isOrientation_orientation
      (isCompact_singleton (x := (chart x).centre))
    refine (chart x).killsRelCycles_of_fundamentalChain hd (hK ▸ Z.finite_toSet.isClosed) (hU x)
      inter_subset_left isCompact_singleton isPreconnected_singleton (fun v => ⟨?_, fun hv => ?_⟩)
      (hrel.mono (subset_univ _)) ⟨boundary_mem_of_homologousRel hb.1
        ((chart x).isOrientation_orientation.homologousRel (hb.2 _ rfl) hg), fun v hv => by
          rwa [mem_singleton_iff.1 hv]⟩ hgU ?_
    · rintro rfl
      rw [hx]
      exact ⟨mem_biUnion hxZ rfl, hxU x⟩
    · refine (chart x).eq_centre ((hx x).symm ▸ by_contra fun hne => hv.2.2 (Finset.mem_erase.2
        ⟨hne, ?_⟩))
      exact Finset.mem_coe.1 (hK ▸ hv.1)
    · change cochainEval ℂ ℂ _ _ = 0
      rw [map_sub, map_sum, Finset.sum_eq_single x (fun y hyZ hne => ?_) fun hn => absurd hxZ hn,
        map_smul, cochainEval_apply, cochainEval_apply, hga, hω1 x g hg, smul_eq_mul, mul_one,
        sub_self]
      rw [map_smul, cochainEval_apply, (hω0 y).linearCombination_eq_zero
        (singularChainPush_mem_singularChainsIn _ _ (T := {y}ᶜ) (fun v hv hvy => hv.2 ?_) hgU),
        smul_zero]
      rw [mem_singleton_iff.1 hvy]
      exact Finset.mem_erase.2 ⟨hne, hyZ⟩
  let I : singularCocyclesB ℂ X ℂ (2 * d) →ₗ[ℂ] ℂ := h.integral ∘ₗ
    ComplexCohomology.of (2 * d) ∘ₗ Submodule.mkQ _
  have h0 : I (χ - ∑ x ∈ Z, a x • ω x) = 0 := by
    obtain ⟨z, L, hL, hz, hc⟩ := h.exists_fundamentalCycle
    change h.integral (ComplexCohomology.of (2 * d)
      (Submodule.Quotient.mk (χ - ∑ x ∈ Z, a x • ω x))) = 0
    rw [h.integral_eq_evalCycle hd hL hz hc, LinearMap.smul_apply, evalCycle_of_mk, ← hT,
      hkill z ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) (by
        rw [hz]
        exact Submodule.zero_mem _), smul_zero]
  rw [map_sub, map_sum, sub_eq_zero] at h0
  refine h0.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_smul, smul_eq_mul]
  exact congrArg _ (h.integral_centreCocycle x (ω x) (hω0 x) (hω1 x))

end StableMappingClass.Moduli
