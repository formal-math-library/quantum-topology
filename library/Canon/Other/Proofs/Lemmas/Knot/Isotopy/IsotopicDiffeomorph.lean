import Canon.Other.Proofs.Lemmas.Knot.Tube.Rigidity
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RelativeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Isotopic smooth knots differ by a diffeomorphism

Ambient isotopy is topological. Filling the exteriors of smooth Seifert tubes gives a
homeomorphism of the sphere which is smooth on a tube about the first knot, so it agrees on a
thinner one with a diffeomorphism: two smooth knots that are ambient isotopic differ by an
orientation-preserving diffeomorphism.

## Main results

* `Canon.IsSeifertFramedTube.exists_diffeomorph_of_areAmbientIsotopic`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

attribute [local instance] finrank_real_complex_fact'

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two smooth knots that are ambient isotopic differ by an orientation-preserving
diffeomorphism of the sphere. -/
theorem IsSeifertFramedTube.exists_diffeomorph_of_areAmbientIsotopic {K L : Set SphereThree}
    {T T' : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K T)
    (hT' : IsSeifertFramedTube (ManifoldOrientation.sphere 3) L T')
    (hKL : AreAmbientIsotopic K L) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
        D '' K = L := by
  obtain ⟨g, hg, hgK⟩ := hKL
  obtain ⟨hTo, -⟩ := id hT
  obtain ⟨hTo', -⟩ := id hT'
  obtain ⟨hTS, hTK⟩ := hT.isSeifertFramed_restrict
  have hτ : IsTube (g ∘ closedUnitTube T) :=
    IsTube.homeomorph_comp ⟨T, hTo.isOpenEmbedding, fun _ => rfl⟩ g
  obtain ⟨R, hR, hRt, e, he⟩ := hτ.exists_exteriorHomeomorph_smooth
    (hTo.isOrientationPreservingTube_restrict.homeomorph_comp
      hg.isOrientationPreservingEmbedding) (hTS.homeomorph_comp g)
    (show tubeCore (g ∘ closedUnitTube T) = L by
      rw [tubeCore_homeomorph_comp, ← hgK]; exact congrArg _ hTK) hT'
  obtain ⟨H, hH, -⟩ := hτ.exists_fill hRt e he
  set h := g.trans H
  have hh : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 → h (T p) = R p := fun p hp =>
    hH (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩)
  obtain ⟨K', hRo, hRL⟩ : ∃ K', IsOrientedTube (ManifoldOrientation.sphere 3) K' R ∧
      range (fun z : Circle => R (z, 0)) = L := by
    rcases hR with rfl | rfl
    · exact ⟨L, hTo', hTo'.range_core⟩
    · refine ⟨_, hTo'.comp_tubeReversal, ?_⟩
      rw [← hTo'.range_core]
      exact (Equiv.inv Circle).surjective.range_comp (fun z => T' (z, 0)) ▸
        congrArg range (funext fun z => by simp [tubeReversal_apply])
  have hlt : IsOpen {p : Circle × ℂ | ‖p.2‖ < 1} := isOpen_lt continuous_snd.norm continuous_const
  have hK : K = range fun z : Circle => T (z, 0) := hTo.range_core.symm
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  have hP : IsCompact (T '' univ ×ˢ closedBall 0 (1 / 2)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image hTo.isOpenEmbedding.continuous
  obtain ⟨D, hDP⟩ := Smoothing.exists_diffeomorph_eqOn h hP.isClosed (by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    have hp' : ‖p.2‖ < 1 := (mem_closedBall_zero_iff.1 hp).trans_lt (by norm_num)
    exact (hTo.isLocalDiffeomorph p).of_comp_right (J := 𝓡 3)
      ((hRo.isLocalDiffeomorph p).congr_of_eventuallyEq
        (eventually_of_mem (hlt.mem_nhds hp') fun q hq => hh q (le_of_lt hq))))
  set V := T '' univ ×ˢ ball 0 (1 / 2)
  have hV : IsOpen V := hTo.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hKV : K ⊆ V := hK ▸ range_subset_iff.2 fun z =>
    mem_image_of_mem T ⟨mem_univ _, mem_ball_self (by norm_num)⟩
  have hDh : EqOn D h V :=
    hDP.mono (image_mono (prod_mono subset_rfl ball_subset_closedBall))
  have hDK : ∀ z : Circle, D (T (z, 0)) = R (z, 0) := fun z =>
    (hDh (hKV (hK ▸ mem_range_self z))).trans (hh _ (by simp))
  refine ⟨D, fun x => ?_, ?_⟩
  · -- at a point of the core the diffeomorphism turns the one oriented tube into the other
    set c : E3 → Circle × ℂ := solidTorusCoord
    have hc : Continuous c := TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous
    have hev : D ∘ (T ∘ c) =ᶠ[𝓝 0] R ∘ c := by
      have h0 : T (c 0) ∈ V := hKV (hK ▸ ⟨Circle.exp 0, congrArg T (Prod.ext (by simp [c,
        solidTorusCoord]) (Complex.ext (by simp [c, solidTorusCoord])
        (by simp [c, solidTorusCoord])))⟩)
      have hn : ‖(c 0).2‖ < 1 := by
        rw [show (c 0).2 = 0 from Complex.ext (by simp [c, solidTorusCoord])
          (by simp [c, solidTorusCoord]), norm_zero]
        exact one_pos
      filter_upwards [((hTo.isOpenEmbedding.continuous.comp hc).isOpen_preimage _ hV).mem_nhds h0,
        (hlt.preimage hc).mem_nhds hn] with u hu hu'
      exact (hDh hu).trans (hh _ (le_of_lt hu'))
    have h0 : PreservesOrientationAt (ManifoldOrientation.sphere 3)
        (ManifoldOrientation.sphere 3) D (T (c 0)) :=
      (hTo.preservesOrientationAt_coord 0).of_comp_right
        ((hRo.preservesOrientationAt_coord 0).congr hev)
        (D.contMDiff.mdifferentiableAt (by simp))
        ((hTo.isLocalDiffeomorph.contMDiff.comp
          TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff).mdifferentiableAt (by simp))
    have hcon : IsPreconnected (univ : Set SphereThree) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
      exact isPreconnected_sphere
        (by rw [← Module.finrank_eq_rank]; simp) (0 : EuclideanSpace ℝ (Fin 4)) 1
    exact h0.of_isPreconnected (s := univ)
      (fun y _ => (D.contMDiff.of_le (by simp)).contMDiffAt)
      (fun y _ => bijective_differential (D.isLocalDiffeomorph y) (by simp)) (mem_univ _)
      (mem_univ x) (hs := hcon)
  · rw [hK, ← range_comp, ← hRL]
    exact congrArg range (funext hDK)

end Canon

end
