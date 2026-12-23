import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Group

/-!
# Twists along positive bands with one core are isotopic

On a closed surface two positive bands with the same core and sign have isotopic twists, as they
give one mapping class.

## Main results

* `SignedBand.Positive.exists_isotopy_twist`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- On a compact surface a smooth isotopy of the identity has compact support. -/
theorem IsSmoothlyIsotopicToId.isCompactlyIsotopicToId [CompactSpace F] {P : Set F} {f : F → F}
    (h : IsSmoothlyIsotopicToId (𝓡 2) P f) : IsCompactlyIsotopicToId (𝓡 2) f := by
  obtain ⟨G, G', hG, hG', hl, hr, -, h0, h1⟩ := h
  exact ⟨fun t =>
      { toFun := fun x => G (t, x)
        invFun := fun x => G' (t, x)
        left_inv := hl t
        right_inv := hr t
        contMDiff_toFun := hG.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hG'.comp (contMDiff_const.prodMk contMDiff_id) },
    hG, hG', h0, funext h1, univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩

namespace SignedBand.Positive

/-- An isotopy carries the twist along a positive band to that along another one with the same
core and sign. -/
theorem exists_isotopy_twist [CompactSpace F] (a b : Positive o)
    (hr : a.1.core.range = b.1.core.range) (hs : a.1.sign = b.1.sign) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ ∀ p, h (a.1.twist p) = b.1.twist p := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  have hcls := Band.twistClass_eq_of_range_eq (o := o)
    (p := prodOrientation realOrientation realOrientation) finrank_euclideanSpace_fin hr.symm
    b.1.isAnnularBand b.2 (fun _ => rfl) a.1.isAnnularBand a.2 (fun _ => rfl) (-(a.1.sign : ℤ))
  rw [Band.twistClass, Band.twistClass, MappingClassGroup.mk_eq_mk_iff] at hcls
  refine ⟨_, hcls.isCompactlyIsotopicToId, fun p => ?_⟩
  show Band.twist b.1.band (-(-(a.1.sign : ℤ)))
    (Band.twist a.1.band (-(a.1.sign : ℤ)) (a.1.twist p)) = _
  rw [show a.1.twist p = Band.twist a.1.band (a.1.sign : ℤ) p from rfl,
    ← Band.twist_add a.1.isAnnularBand, neg_add_cancel, Band.twist_zero a.1.isAnnularBand, neg_neg,
    show b.1.twist p = Band.twist b.1.band (b.1.sign : ℤ) p from rfl, hs]

end SignedBand.Positive

end Canon
