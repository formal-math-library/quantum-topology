/-
The action through the collar of a Heegaard splitting of the 3-sphere is the collar action along
an end collar of the interior of the first handlebody.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.WRT.HeegaardPairing
import Canon.WRT.BHMVSpace

/-!
# The collar action of a Heegaard splitting

Let `s` be a Heegaard splitting of the 3-sphere along an oriented surface `F`
(`WRT.HeegaardSplitting`).  The collar `s.collar : F × ℝ → s.lower` of the boundary inside the
interior of the first handlebody is an end collar (`Skein.IsCollarOfEnd`), and the action of the
skein algebra of `F` through this collar, `WRT.BHMVSpace.collarAction`, is the bilinear map of
the collar action `Skein.collarAction` along it.

## Main results

* `WRT.HeegaardSplitting.isCollarOfEnd_collar`: the collar is an end collar.
* `WRT.HeegaardSplitting.collarAction_eq`: the two actions agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace WRT.HeegaardSplitting

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- The collar of the boundary inside the first handlebody of a Heegaard splitting is an end
collar of the interior of the handlebody: the part of the collar at the heights `t ≥ 0` is the
part of the two-sided collar between the heights `-1 / 2` and `0`, which is closed in the
interior since the surface is compact. -/
theorem isCollarOfEnd_collar : IsCollarOfEnd oF s.lowerOrientation s.collar := by
  have hval : (Subtype.val : s.lower → _) ∘ s.collar =
      s.bicollar ∘ Prod.map (id : F → F) lowerCollar := rfl
  have hloc : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) lowerCollar) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl J F ∞).isLocalDiffeomorph
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero isReparam_lowerCollar.1
        fun t => (isReparam_lowerCollar.2 t).ne')
  refine ⟨fun q => Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val s.lower (s.collar q)) ?_,
    s.isSplittingCollar.injective_collar s.coe_collar,
    s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar, ?_⟩
  · rw [hval]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (hloc q) (s.isLocalDiffeomorph _)
  · have := s.compactSpace
    have hK : IsCompact (s.bicollar '' (univ ×ˢ Icc (-1 / 2 : ℝ) 0)) :=
      (isCompact_univ.prod isCompact_Icc).image s.isLocalDiffeomorph.contMDiff.continuous
    have h : s.collar '' {p | 0 ≤ p.2} =
        Subtype.val ⁻¹' (s.bicollar '' (univ ×ˢ Icc (-1 / 2 : ℝ) 0)) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : (0 : ℝ) ≤ p.2 := hp
        refine ⟨(p.1, lowerCollar p.2), ⟨mem_univ _, ?_, (lowerCollar_neg _).le⟩, rfl⟩
        rcases hp'.eq_or_lt with h0 | h0
        · rw [← h0]
          unfold lowerCollar
          norm_num
        · exact (neg_half_lt_lowerCollar h0).le
      · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, hq⟩
        have hu0 : u < 0 := by
          rw [← s.isSplittingCollar.mem_left_iff x u, hq]
          exact q.2
        obtain ⟨t, rfl⟩ := exists_lowerCollar_eq (by linarith [hu.1]) hu0
        refine ⟨(x, t), ?_, Subtype.ext hq⟩
        by_contra hneg
        have h1 := lowerCollar_lt_neg_half (not_le.1 hneg)
        linarith [hu.1]
    rw [h]
    exact hK.isClosed.preimage continuous_subtype_val

/-- **The action through the collar of a Heegaard splitting is the collar action.**  The
bilinear map `WRT.BHMVSpace.collarAction s R A`, given by the unions of a framed link of the
interior of the first handlebody off the collar with the copy of a framed link of the thickened
surface in the collar, is the bilinear map of the collar action along the end collar
`s.collar`. -/
theorem collarAction_eq [T2Space F] (R : Type*) [CommRing R] (A : Rˣ) :
    BHMVSpace.collarAction s R A =
      (Skein.collarAction s.isCollarOfEnd_collar R A).toLinearMap :=
  (s.existsUnique_collarAction R A).unique
    (Classical.choose_spec (s.existsUnique_collarAction R A)).1
    fun _ _ _ hd hK => s.isCollarOfEnd_collar.collarAction_mk_mk_of_disjoint R A hd hK

end WRT.HeegaardSplitting
