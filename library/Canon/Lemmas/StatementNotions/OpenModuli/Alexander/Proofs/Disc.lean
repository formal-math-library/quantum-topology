/-
Diffeomorphisms of a disc which are the identity near the boundary.
-/
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Contraction
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyGroup
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Diffeomorphisms of a disc

The interior of a disc is a plane, so by Smale's theorem a diffeomorphism of a disc which is the
identity near the boundary is isotopic to the identity through such diffeomorphisms.

## Main results

* `StatementNotions.OpenModuli.exists_mem_isotopyGroup_of_disc`.
-/

open Set Function Metric Topology TopologicalSpace
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The interior of a disc is a plane. -/
theorem exists_plane_interior (o : Manifold.Orientation (𝓡∂ 2) S) (hS : Surface.IsOfType S 0 1 0) :
    ∃ j : ℂ → S, Injective j ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ j ∧
      range j = ((𝓡∂ 2).boundary S)ᶜ := by
  set U : Opens S := ⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have hU : Surface.IsOfType U 0 0 1 := hS.interior (𝓡∂ 2) finrank_euclideanSpace_fin
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation) (o.restrictOpens U)
    (Surface.isOfType_plane.of_homeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph.symm) hU
  refine ⟨fun p => (e p : S), Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · exact fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (e.isLocalDiffeomorph p)
      (Manifold.isLocalDiffeomorph_subtype_val U (e p))
  · rw [ModelWithCorners.compl_boundary, show (fun p => (e p : S)) = Subtype.val ∘ e from rfl,
      range_comp, EquivLike.range_eq_univ, image_univ, Subtype.range_coe]
    rfl

/-- A diffeomorphism of the plane with compact support is isotopic to the identity. -/
theorem exists_move_of_plane {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hb : Bijective φ)
    (hinj : ∀ z, Injective (fderiv ℝ φ z)) {K : Set ℂ} (hK : IsCompact K) (hφK : ∀ z ∉ K, φ z = z) :
    ∃ F : Move 𝓘(ℝ, ℂ) ℝ ℂ, (∀ z, F.toFun (0, z) = z) ∧ ∀ z, F.toFun (1, z) = φ z := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨Φ, hΦ, hΦb, hΦi, hΦR, hΦ0, hΦ1, -⟩ := DiscDiffeo.exists_contraction_disc (P := ℝ) hR
    (φ := fun w => φ w.2) (hφ.comp contDiff_snd) (fun _ => hb) (fun _ => hinj)
    fun _ z hz => hφK z fun h => absurd (mem_ball_zero_iff.1 (hKR h)) (not_lt.2 hz)
  have hs : ContDiff ℝ ∞ fun w : ℝ × ℂ => Φ (1 - w.1, 0, w.2) :=
    hΦ.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd))
  obtain ⟨F, hF⟩ := exists_move_of_bijective (I := 𝓘(ℝ, ℂ)) (Q := ℝ)
    (k := fun w : ℝ × ℂ => Φ (1 - w.1, 0, w.2))
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hs.contMDiff) (isCompact_closedBall (0 : ℂ) R)
    (fun t z hz => hΦR _ _ z (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le)) (fun t => hΦb (1 - t) 0) (fun t z => by
      rw [mfderiv_eq_fderiv]
      exact hΦi (1 - t) 0 z)
  exact ⟨F, fun z => by rw [hF]; exact hΦ1 _ (by simp) _ _,
    fun z => by rw [hF]; exact hΦ0 _ (by simp) _ _⟩

/-- **A diffeomorphism of a disc which is the identity near the boundary** is isotopic to the
identity through such diffeomorphisms. -/
theorem exists_mem_isotopyGroup_of_disc [CompactSpace S] [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : Surface.IsOfType S 0 1 0)
    (k : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) {W : Set S} (hW : IsOpen W) (hbW : (𝓡∂ 2).boundary S ⊆ W)
    (hk : ∀ x ∈ W, k x = x) :
    ∃ W' : Set S, IsOpen W' ∧ (𝓡∂ 2).boundary S ⊆ W' ∧ k.toEquiv ∈ isotopyGroup (𝓡∂ 2) W' := by
  obtain ⟨j, hjinj, hj, hjr⟩ := exists_plane_interior o hS
  have hWj : Wᶜ ⊆ range j := hjr ▸ compl_subset_compl.2 hbW
  let K : Move (𝓡∂ 2) ℝ S := ⟨fun q => k q.2, fun q => k.symm q.2, k.contMDiff.comp contMDiff_snd,
    k.symm.contMDiff.comp contMDiff_snd, fun _ => k.symm_apply_apply, fun _ => k.apply_symm_apply,
    Wᶜ, hW.isClosed_compl.isCompact, fun _ x hx => hk x (not_notMem.1 hx)⟩
  obtain ⟨g, hg, -⟩ := Move.exists_restrict hjinj hj K hW.isClosed_compl.isCompact hWj
    fun _ x hx => hk x (not_notMem.1 hx)
  obtain ⟨C, hC, hgC⟩ := g.exists_support
  obtain ⟨F, hF0, hF1⟩ := exists_move_of_plane (φ := member g 0) (member g 0).contDiff
    (member g 0).bijective (fun z => by
      rw [← mfderiv_eq_fderiv]
      exact ((member g 0).mfderivToContinuousLinearEquiv (by simp) z).injective) hC (hgC 0)
  obtain ⟨D, hD, hFD⟩ := F.exists_support
  obtain ⟨F', hF', hF'off, hF'D⟩ := Move.exists_implant hjinj hj F
  refine ⟨(j '' D)ᶜ, (hD.image hj.contMDiff.continuous).isClosed.isOpen_compl,
    subset_compl_comm.1 ((image_subset_range j D).trans hjr.subset), F', fun x => ?_, fun x => ?_,
    fun t x hx => hF'D D hFD t x hx⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF', hF0]
    · exact hF'off 0 x hx
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hF', hF1]
      exact hg 0 y
    · exact (hF'off 1 x hx).trans (hk x (hbW (by rwa [hjr, notMem_compl_iff] at hx))).symm

end StatementNotions.OpenModuli
