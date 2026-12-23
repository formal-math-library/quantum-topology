/-
Products and lifts of homeomorphisms over planes of regular fibres.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Surface.Homogeneous

/-!
# Over planes of regular fibres

Over an open plane of regular points of the space of fibres a Seifert fibration is a product.  So
a homeomorphism of the space of fibres that moves only a compact set inside such a plane lifts to
one of the manifold.

## Main results

* `Manifold3.SeifertIsotopy.exists_planeProduct`: the product.
* `Manifold3.SeifertIsotopy.exists_lift_homeomorph`: the lift.
* `Manifold3.SeifertIsotopy.fibres_apply_iff_of_lift`: a lift keeps the fibres.
-/

open Set Function Topology

noncomputable section

universe u

namespace Manifold3.SeifertIsotopy

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : SeifertFibration M}
  {e : ℝ × ℝ → Quotient S.fibres}

/-- **A product over a plane of regular fibres.** -/
theorem exists_planeProduct (he : IsOpenEmbedding e) (hreg : range e ⊆ S.regularPart) :
    ∃ c : (ℝ × ℝ) × Circle → M, IsOpenEmbedding c ∧ range c = S.fibreMk ⁻¹' range e ∧
      ∀ q, S.fibreMk (c q) = e q.1 := by
  have hloc : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : M × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → M),
      IsTrivialPullback S.fibreMk e A Φ Ψ := fun b => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := S.exists_isTrivialPullback_nhds (hreg (mem_range_self b))
    exact ⟨_, he.continuous.continuousAt.preimage_mem_nhds hA, _, _, h.comp he.continuous⟩
  obtain ⟨Φ, Ψ, hΨ⟩ := exists_isTrivialPullback_univ hloc
  have hΨc : Continuous Ψ := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hΨ.continuousOn_param
  have hp : ∀ q, S.fibreMk (Ψ q) = e q.1 := fun q => hΨ.proj_param _ (mem_univ _) _
  obtain ⟨h1, h2⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk he hΨc hp
    (fun b v w h => by
      simpa [hΨ.coord_param _ (mem_univ _)] using congrArg (fun x => Φ (x, b)) h)
    fun b x hx => ⟨Φ (x, b), hΨ.param_coord x b (mem_univ _) hx⟩
  exact ⟨Ψ, h1, h2, hp⟩

/-- **The lift of a homeomorphism with support in a plane of regular fibres.** -/
theorem exists_lift_homeomorph (he : IsOpenEmbedding e) (hreg : range e ⊆ S.regularPart)
    (g : Quotient S.fibres ≃ₜ Quotient S.fibres) {C : Set (Quotient S.fibres)} (hC : IsCompact C)
    (hCe : C ⊆ range e) (hg : ∀ b, b ∉ C → g b = b) :
    ∃ H : M ≃ₜ M, ∀ x, S.fibreMk (H x) = g (S.fibreMk x) := by
  obtain ⟨c, hc, hcr, hcm⟩ := exists_planeProduct he hreg
  let E := he.toOpenPartialHomeomorph e
  have hgs : ∀ b, b ∉ C → g.symm b = b := fun b hb => by rw [g.symm_apply_eq, hg b hb]
  have hmem : ∀ f : Quotient S.fibres ≃ₜ Quotient S.fibres, (∀ b, b ∉ C → f b = b) →
      ∀ u, f (e u) ∈ range e := fun f hf u => by
    by_contra h
    have h1 : f (f (e u)) = f (e u) := hf _ fun hC' => h (hCe hC')
    exact h (by rw [f.injective h1]; exact mem_range_self u)
  have hback : ∀ f : Quotient S.fibres ≃ₜ Quotient S.fibres, (∀ b, b ∉ C → f b = b) →
      ∀ u, e (E.symm (f (e u))) = f (e u) := fun f hf u =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv e he (hmem f hf u)
  have hcont : ∀ f : Quotient S.fibres ≃ₜ Quotient S.fibres, (∀ b, b ∉ C → f b = b) →
      Continuous fun u => E.symm (f (e u)) := fun f hf =>
    continuous_iff_continuousAt.2 fun u =>
      (E.symm.continuousAt (by simpa [E] using hmem f hf u)).comp
        (f.continuous.comp he.continuous).continuousAt
  let ψ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun u => E.symm (g (e u))
      invFun := fun u => E.symm (g.symm (e u))
      left_inv := fun u => he.injective (by
        rw [hback _ hgs, hback _ hg, g.symm_apply_apply])
      right_inv := fun u => he.injective (by
        rw [hback _ hg, hback _ hgs, g.apply_symm_apply])
      continuous_toFun := hcont _ hg
      continuous_invFun := hcont _ hgs }
  have hK : IsCompact (e ⁻¹' C) := he.isInducing.isCompact_iff.2 (by
    rwa [image_preimage_eq_of_subset hCe])
  have hψ : ∀ q : (ℝ × ℝ) × Circle, q ∉ (e ⁻¹' C) ×ˢ (univ : Set Circle) →
      ψ.prodCongr (Homeomorph.refl Circle) q = q := fun q hq =>
    Prod.ext (he.injective ((hback _ hg q.1).trans (hg _ fun h => hq ⟨h, trivial⟩))) rfl
  refine ⟨Surface.transplantHomeomorph hc _ (hK.prod isCompact_univ) hψ, fun x => ?_⟩
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [Surface.transplantHomeomorph_apply, hcm, hcm]
    exact hback _ hg q.1
  · rw [Surface.transplantHomeomorph_of_notMem hc _ (hK.prod isCompact_univ) hψ
      fun h => hx (image_subset_range _ _ h)]
    exact (hg _ fun h => hx (hcr ▸ hCe h)).symm

omit [T2Space M] in
/-- A lift of a bijection of the space of fibres keeps the fibres. -/
theorem fibres_apply_iff_of_lift {g : Quotient S.fibres → Quotient S.fibres} (hg : Injective g)
    {H : M → M} (hH : ∀ x, S.fibreMk (H x) = g (S.fibreMk x)) (x y : M) :
    S.fibres (H x) (H y) ↔ S.fibres x y := by
  rw [← S.fibreMk_eq_iff, hH, hH, hg.eq_iff, S.fibreMk_eq_iff]

end Manifold3.SeifertIsotopy

end
