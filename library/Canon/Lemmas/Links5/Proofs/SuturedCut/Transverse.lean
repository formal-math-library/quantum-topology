/-
The sutures of a copy of a side are cut out transversally.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy

/-!
# The sutures of a side are cut out transversally

If a side with a suture function has a copy that is a sutured manifold, then the suture function is
transverse to the edge at its zeros there.

## Main results

* `Links5.SuturedCut.surjective_mfderiv_of_isSideCopy`
-/

open scoped Manifold ContDiff
open Set Function Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The sutures of a side are cut out transversally**: across the annuli the height is constant
and the suture function grows. -/
theorem surjective_mfderiv_of_isSideCopy {h s : N → ℝ} (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {f : M → N} (hf : γ.IsSideCopy oN h s f) {x : N}
    (hx : h x = 0) (hsx : s x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x) := by
  obtain ⟨δ, hδ, hA, hP, hM⟩ := hf.exists_width
  -- the point lies on a suture
  obtain ⟨i, z, rfl⟩ : ∃ i z, f (γ.collar i (z, 0)) = x := by
    obtain ⟨y, hy, rfl⟩ := hf.image_boundary.superset hx
    rw [γ.boundary_eq, hf.tori_eq, union_empty] at hy
    rcases hy with (hy | hy) | hy
    · linarith [hP y hy, hδ.1]
    · linarith [hM y hy, hδ.1]
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hy
      have h0 : t = 0 := by
        simpa [hδ.1.ne'] using (hA i z t ⟨ht.1.le, ht.2.le⟩).symm.trans hsx
      exact ⟨i, z, by rw [h0]⟩
  -- the curve across it
  let c : ℝ → N := fun t => f (γ.collar i (z, t))
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 := (hf.contMDiff.comp
    ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).mdifferentiable (by simp) 0
  have hd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (c 0) := fun hg => hg.mdifferentiable (by simp) _
  have key : ∀ {g : N → ℝ} {a : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → HasDerivAt (g ∘ c) a 0 →
      mvfderiv (𝓡 3) g (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) = a := fun hg ha =>
    (mvfderiv_comp_apply 0 (hd hg) hc _).symm.trans <| (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (mfderiv_eq_fderiv.trans ha.hasFDerivAt.fderiv)).trans (by simp)
  have h1 := key hh.contMDiff (a := 0) <| (hasDerivAt_const 0 0).congr_of_eventuallyEq <|
    .of_forall fun t => hf.image_boundary.subset ⟨_, γ.collar_subset i ⟨(z, t), rfl⟩, rfl⟩
  have h2 := key hs (a := δ) <| ((hasDerivAt_id' 0).const_mul δ |>.congr_deriv
    (mul_one δ)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) one_pos) fun t ht => hA i z t ht
  obtain ⟨u, hu⟩ : ∃ u, mvfderiv (𝓡 3) h (c 0) u ≠ 0 := by
    by_contra! hz
    exact hh.regular _ hx (ContinuousLinearMap.ext hz)
  refine (Canon.surjective_mfderiv_pair_iff (hd hh.contMDiff) (hd hs)).2 fun a b =>
    ⟨(a / mvfderiv (𝓡 3) h (c 0) u) • u + ((b - a / mvfderiv (𝓡 3) h (c 0) u *
      mvfderiv (𝓡 3) s (c 0) u) / δ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ), ?_, ?_⟩
  · simp [h1, hu]
  · simp [h2, hδ.1.ne']

end Links5.SuturedCut

end
