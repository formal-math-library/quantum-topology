/-
Pushing a path off a closed coordinate ball.
-/
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.FundamentalGroup.PathValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pushing a path off a closed coordinate ball

Let `φ` be an open embedding of a finite-dimensional real normed space `F` of dimension at least
two into a path-connected Hausdorff space `X`.  The image of a closed ball of `F` does not
disconnect `X`, and every path of `X` whose end points lie outside this image is homotopic,
with fixed end points, to a path which misses the image altogether.

## Main results

* `isPathConnected_compl_closedBall`: the complement of a closed ball about the origin of a real
  normed space of dimension at least two is path-connected.
* `Topology.IsOpenEmbedding.isPathConnected_compl_image_closedBall`: the complement of the image
  of a closed ball under an open embedding into a path-connected Hausdorff space is
  path-connected.
* `Path.exists_homotopic_forall_notMem_image_closedBall`: a path with end points outside the
  image of a closed ball is homotopic to a path outside this image.
-/

open Set Metric Topology

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complement of a closed ball about the origin of a real normed space of dimension at
least two is path-connected. -/
theorem isPathConnected_compl_closedBall (hF : 1 < Module.rank ℝ F) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (closedBall (0 : F) r)ᶜ := by
  have h1 : IsPathConnected (sphere (0 : F) 1 ×ˢ Ioi r) :=
    (isPathConnected_sphere hF 0 zero_le_one).prod
      ((convex_Ioi r).isPathConnected ⟨r + 1, by simp⟩)
  have h2 : (closedBall (0 : F) r)ᶜ = (fun p : F × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioi r) := by
    ext v
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
    constructor
    · intro hv
      have hv0 : 0 < ‖v‖ := hr.trans_lt hv
      exact ⟨‖v‖⁻¹ • v, ‖v‖, ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne'],
        hv⟩, by rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]⟩
    · rintro ⟨u, s, ⟨hu, hs⟩, rfl⟩
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hr.trans hs.le)]
      exact hs
  rw [h2]
  exact h1.image (by fun_prop)

end Normed

section Push

variable {X : Type*} {F : Type*}

/-- The complement of the image of a set, together with the range of the map, is everything. -/
theorem Set.compl_image_union_range (φ : F → X) (s : Set F) : (φ '' s)ᶜ ∪ range φ = univ := by
  ext y
  simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
  by_cases hy : y ∈ φ '' s
  · exact Or.inr (image_subset_range _ _ hy)
  · exact Or.inl hy

/-- The part of the range of an injective map outside the image of a set is the image of the
complement of the set. -/
theorem Function.Injective.compl_image_inter_range {φ : F → X} (hφ : Function.Injective φ)
    (s : Set F) : (φ '' s)ᶜ ∩ range φ = φ '' sᶜ := by
  ext y
  constructor
  · rintro ⟨hy, v, rfl⟩
    exact ⟨v, fun hv => hy ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun ⟨v', hv', h⟩ => hv (hφ h ▸ hv'), v, rfl⟩

variable [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The complement of the image of a closed ball under an open embedding of a real normed space
of finite dimension at least two into a path-connected Hausdorff space is path-connected. -/
theorem Topology.IsOpenEmbedding.isPathConnected_compl_image_closedBall
    (hF : 1 < Module.rank ℝ F) {φ : F → X} (hφ : IsOpenEmbedding φ) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (φ '' closedBall 0 r)ᶜ :=
  isPathConnected_of_isOpen_union_of_inter
    ((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl hφ.isOpen_range
    (compl_image_union_range φ _)
    (hφ.injective.compl_image_inter_range _ ▸
      (isPathConnected_compl_closedBall hF hr).image hφ.continuous)

/-- **Pushing a path off a closed coordinate ball.**  Let `φ` be an open embedding of a real
normed space of finite dimension at least two into a path-connected Hausdorff space.  Every path
whose end points lie outside the image of the closed ball of radius `r` is homotopic, with fixed
end points, to a path which misses this image. -/
theorem Path.exists_homotopic_forall_notMem_image_closedBall (hF : 1 < Module.rank ℝ F)
    {φ : F → X} (hφ : IsOpenEmbedding φ) {r : ℝ} (hr : 0 ≤ r) {a b : X}
    (ha : a ∉ φ '' closedBall 0 r) (hb : b ∉ φ '' closedBall 0 r) (γ : Path a b) :
    ∃ q : Path a b, (∀ t, q t ∉ φ '' closedBall 0 r) ∧ γ.Homotopic q := by
  set U : Set X := (φ '' closedBall 0 r)ᶜ
  have hU : IsOpen U := ((isCompact_closedBall 0 r).image hφ.continuous).isClosed.isOpen_compl
  have hW : IsPathConnected (U ∩ range φ) :=
    hφ.injective.compl_image_inter_range _ ▸
      (isPathConnected_compl_closedBall hF hr).image hφ.continuous
  have hU0 : IsPathConnected U := hφ.isPathConnected_compl_image_closedBall hF hr
  have hV1 : IsSimplyConnected (range φ) := by
    rw [← image_univ, hφ.isEmbedding.isSimplyConnected_image]
    exact (Homeomorph.Set.univ F).symm.toHomotopyEquiv.simplyConnectedSpace_iff.1
      (SimplyConnectedSpace.ofContractible F)
  obtain ⟨w, hw⟩ := hW.nonempty
  -- paths inside `U` from a point of the shell to the two end points
  have hja : JoinedIn U w a := hU0.joinedIn w hw.1 a ha
  have hjb : JoinedIn U w b := hU0.joinedIn w hw.1 b hb
  set α : Path w a := hja.somePath
  set β : Path w b := hjb.somePath
  obtain ⟨q₀, hq₀, hq₀'⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union hU
    hφ.isOpen_range (compl_image_union_range φ _) hU0 hV1 hW hw ((α.trans γ).trans β.symm)
  refine ⟨(α.symm.trans q₀).trans β, fun t => ?_, ?_⟩
  · have hsub : range ((α.symm.trans q₀).trans β) ⊆ U := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      refine union_subset (union_subset ?_ ?_) ?_
      · rintro _ ⟨s, rfl⟩
        exact hja.somePath_mem s
      · rintro _ ⟨s, rfl⟩
        exact hq₀ s
      · rintro _ ⟨s, rfl⟩
        exact hjb.somePath_mem s
    exact hsub (mem_range_self t)
  · have h1 : Path.Homotopic.Quotient.mk ((α.symm.trans q₀).trans β) =
        Path.Homotopic.Quotient.mk γ := by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.eq.2 hq₀', Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_symm]
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    exact (Path.Homotopic.Quotient.exact h1).symm

end Push
