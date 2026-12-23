import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutEscape
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold

/-!
# The cut side of a bounded surface

A side manifold cut along a two-sided surface each component of which meets the edge is again a
compact side, the part where the cut function is at least one half, and spheres bound balls in it
when they do in the side.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_cutSide`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ}

/-- The cut of a compact side along a two-sided surface, each component of which meets the edge,
is a compact side in the open side, in which spheres bound balls. -/
theorem IsCompactSide.exists_cutSide [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x})
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (D : CutFrame S) :
    ∃ h' : N → ℝ, IsCompactSide h' ∧ SpheresBoundBalls {x | 0 < h' x} ∧
      {x | 0 ≤ h' x} ⊆ {x | 0 < h x} ∧
      {x | 0 ≤ h' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} := by
  classical
  let M := {x // 0 ≤ h x}
  have : CompactSpace M := isCompact_iff_compactSpace.1 hh.isCompact
  have hint : ∀ x : M, x ∈ (𝓡∂ 3).interior M ↔ 0 < h x.1 := fun x => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary, hbd]
    exact ⟨fun hne => lt_of_le_of_ne x.2 (Ne.symm hne), fun hlt => hlt.ne'⟩
  -- the function on the ambient manifold
  let F : N → ℝ := extend Subtype.val D.cutFunction 0
  let h' : N → ℝ := fun x => F x - 1 / 2
  have hF : ∀ x : M, F x = D.cutFunction x := fun x => Subtype.val_injective.extend_apply _ _ _
  have hF0 : ∀ y, ¬ (∃ x : M, x.1 = y) → F y = 0 := fun y hy => extend_apply' _ _ _ hy
  let K : Set N := Subtype.val '' tsupport D.cutFunction
  have hKc : IsCompact K := (isClosed_tsupport _).isCompact.image continuous_subtype_val
  have hKp : K ⊆ {x | 0 < h x} := image_subset_iff.2 fun x hx =>
    (hint x).1 (D.tsupport_cutFunction_subset hx)
  have hoff : ∀ y ∉ K, F y = 0 := fun y hy => by
    by_cases hm : ∃ x : M, x.1 = y
    · obtain ⟨x, rfl⟩ := hm
      rw [hF]
      exact image_eq_zero_of_notMem_tsupport fun hx => hy ⟨x, hx, rfl⟩
    · exact hF0 y hm
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := fun y => by
    by_cases hy : y ∈ K
    · let x₀ : M := ⟨y, (hKp hy).le⟩
      let r : N → M := fun z => if hz : 0 ≤ h z then ⟨z, hz⟩ else x₀
      have hr := (hinv r fun x => dif_pos x.2).mono fun z (hz : 0 < h z) => hz.le
      refine (((D.contMDiff_cutFunction hS.1).comp_contMDiffOn hr).contMDiffAt
        (hh.isOpen_pos.mem_nhds (hKp hy))).congr_of_eventuallyEq
          (eventuallyEq_of_mem (hh.isOpen_pos.mem_nhds (hKp hy)) fun z hz => ?_)
      rw [comp_apply, show r z = ⟨z, le_of_lt hz⟩ from dif_pos (le_of_lt hz), ← hF ⟨z, le_of_lt hz⟩]
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hy) hoff)
  have hmem : ∀ y, 0 ≤ h' y ↔ ∃ x : M, 1 / 2 ≤ D.cutFunction x ∧ x.1 = y := fun y => by
    constructor
    · intro hy
      replace hy : 1 / 2 ≤ F y := sub_nonneg.1 hy
      by_cases hm : ∃ x : M, x.1 = y
      · obtain ⟨x, rfl⟩ := hm
        exact ⟨x, (hF x).symm ▸ hy, rfl⟩
      · rw [hF0 y hm] at hy
        norm_num at hy
    · rintro ⟨x, hx, rfl⟩
      exact sub_nonneg.2 ((hF x).symm ▸ hx)
  have hset : {x | 0 ≤ h' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} :=
    Set.ext fun y => hmem y
  have hsub : {x | 0 ≤ h' x} ⊆ {x | 0 < h x} := by
    intro y hy
    refine hKp (by_contra fun hK => ?_)
    have : (1 : ℝ) / 2 ≤ 0 := hoff y hK ▸ sub_nonneg.1 hy
    norm_num at this
  have hside : IsCompactSide h' := by
    refine ⟨hsmooth.sub contMDiff_const, fun y hy hd => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := (hmem y).1 hy.ge
      obtain ⟨v, hv⟩ := D.exists_mfderiv_cutFunction_ne_zero hS.1
        (show D.cutFunction x = 1 / 2 from (hF x) ▸ sub_eq_zero.1 hy)
      have h1 : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (h' ∘ Subtype.val) x
          ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' x.1).comp
            (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : M → N) x)) :=
        ((hsmooth.sub contMDiff_const).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
          (hval.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show h' ∘ (Subtype.val : M → N) = fun z => D.cutFunction z - 1 / 2 from
        funext fun z => congrArg (· - 1 / 2) (hF z)] at h1
      have h2 := hasMFDerivAt_unique h1
        ((((D.contMDiff_cutFunction hS.1).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          (hasMFDerivAt_const (1 / 2 : ℝ) x)))
      have h3 := DFunLike.congr_fun h2 v
      rw [hd] at h3
      refine hv (Eq.trans ?_ h3.symm)
      exact (sub_zero _).symm
    · rw [hset]
      exact (isClosed_le continuous_const
        (D.contMDiff_cutFunction hS.1).continuous).isCompact.image continuous_subtype_val
  refine ⟨h', hside, ?_, hsub, hset⟩
  refine hb.of_escape (fun y hy => hsub (show 0 ≤ h' y from le_of_lt hy)) fun y hy hy' => ?_
  obtain ⟨C, hC, hyC, hCle, z, hz, hzb⟩ := D.exists_preconnected_to_boundary hSb
    (x := ⟨y, le_of_lt hy⟩) (by
      have : F y - 1 / 2 ≤ 0 := not_lt.1 hy'
      rw [← hF]
      exact sub_nonpos.1 this)
  refine ⟨Subtype.val '' C, hC.image _ continuous_subtype_val.continuousOn,
    mem_image_of_mem _ hyC, disjoint_left.2 ?_, z, mem_image_of_mem _ hz, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hpos
    have : 0 < F x - 1 / 2 := hpos
    linarith [hCle x hx, hF x]
  · exact hbd.le hzb

end Canon.Chartwise

end
