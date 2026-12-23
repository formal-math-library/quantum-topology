import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.AnnulusMeridians
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.AnnulusPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Cancel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Lower
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DiscTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Slide

/-!
# The moves of layered links of positive words

The layered moves hold for every collar of a connected surface. For a layered setting the lower
system satisfies the conditions of a lower system.

## Main results

* `LayerCollar.hasTwistMoves`: the moves hold;
* `LayeredSetting.isLowerSystem_low`: the lower system is a lower system.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace LayerCollar

open SignedBand (Positive)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [PreconnectedSpace F]

/-- The layered moves hold for the collar of a connected surface. -/
theorem hasTwistMoves (c : LayerCollar F) (o : ManifoldOrientation (𝓡 2) F) :
    c.HasTwistMoves o where
  slide u v a b := c.equivalent_slide o _ _ a.1 b.1
  cancel u v b := c.equivalent_cancel _ _ b.1
  isotopy u v b _ hh := c.equivalent_map_of_isotopic _ _ b.1 hh
  exchange u v a b := c.equivalent_exchange _ _ a.2 b.2
  disc v b := c.equivalent_cons_of_boundsDiscBelow b.1 _
  meridians v a e := c.equivalent_inverse_of_meetsOnce _ a.2 e.2
  annulus v a b hs h := by
    refine .trans _ _ _ (.rel _ _ (.inl (c.isIsotopicUnoriented_layeredLink_cons_cons a.2 b.2
      (Int.units_ne_iff_eq_neg.1 hs) h _))) ?_
    have h₁ := c.equivalent_cancel [] (v.map (↑)) b.1.inverse
    rwa [show b.1.inverse.inverse = b.1 from congrArg Subtype.val b.inverse_inverse] at h₁

end LayerCollar

namespace LayeredSetting

variable {g : ℕ} (s : LayeredSetting g)

/-- The lower system is a lower system. -/
theorem isLowerSystem_low : s.collar.IsLowerSystem s.low :=
  ⟨s.boundsDiscBelow_low, s.coboundAnnulusBelow_of_meetsOnce⟩

end LayeredSetting

end Canon
