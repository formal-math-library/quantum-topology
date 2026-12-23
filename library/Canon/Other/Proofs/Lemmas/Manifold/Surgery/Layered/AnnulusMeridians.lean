import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.AnnulusTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Braid
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Lower
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LowerCurves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Disjoint

/-!
# Meridian curves of one disc cobound an annulus below

Two disjoint curves which cross once one curve `x` of the lower system of a setting and miss the
others are moved below to one another. A diffeomorphism made of the two twists along `x` and the
first curve carries that curve to `x` and the second one to a curve off the system, which bounds a
disc below as well; both curves are then twist images of such curves along one curve `e` crossing
both once, and those are moved below to `e`.

## Main results

* `LayerCollar.isMovedBelow_twist_disc`: the twist image of a disc curve along a curve crossing it
  once is moved below to that curve;
* `LayeredSetting.coboundAnnulusBelow_of_meetsOnce`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

namespace LayerCollar

variable [CompactSpace F] (c : LayerCollar F)

/-- A curve crossing a disc curve once is moved below to the image of the disc curve under a
twist along it. -/
theorem isMovedBelow_twist_disc {o : ManifoldOrientation (𝓡 2) F} {a e : SignedBand F}
    (ha : a.IsPositive o) (he : e.IsPositive o) (hs : a.sign = e.sign)
    (h1 : a.core.MeetsOnce e.core) (hd : c.BoundsDiscBelow a.core)
    {q : SimpleClosedCurve (𝓡 2) F} (hq : q.range = e.twist '' a.core.range) :
    c.IsMovedBelow e.core q := by
  obtain ⟨h, ⟨Ψ, hΨ, hΨ', hΨ0, rfl, -⟩, -, him⟩ := ha.exists_isotopy_image_eq he hs h1
    isOpen_univ (subset_univ _) (subset_univ _) (fun x hx => absurd (mem_univ x) hx)
    (fun x hx => absurd (mem_univ x) hx)
  refine (c.isMovedBelow_twist_of_meetsOnce o a hd h1 (-(a.sign : ℤ))
    (q := e.core.mapDiffeomorph a.twist.symm) (SimpleClosedCurve.range_mapDiffeomorph _ _)).trans ?_
  refine .of_family (p := e.core) (fun u => (Ψ u).symm.trans a.twist.symm)
    (a.twist.symm.contMDiff.comp hΨ') ?_ ?_
  · rw [SimpleClosedCurve.range_mapDiffeomorph]
    refine image_congr fun x _ => congrArg a.twist.symm ?_
    exact (Ψ 0).symm_apply_eq.2 (hΨ0 x).symm
  · rw [hq, ← him]
    simp only [image_image]
    refine image_congr fun x _ => ?_
    show a.twist.symm ((Ψ 1).symm (Ψ 1 (a.twist (e.twist x)))) = e.twist x
    rw [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]

end LayerCollar

namespace LayeredSetting

variable {g : ℕ} (s : LayeredSetting g)

/-- Two disjoint curves which cross one lower curve once and miss the others cobound an annulus
below. -/
theorem coboundAnnulusBelow_of_meetsOnce (i : Fin g)
    (p q : SimpleClosedCurve (𝓡 2) s.surface.carrier) (hpq : Disjoint p.range q.range)
    (hp : (s.low.curve i).MeetsOnce p) (hq : (s.low.curve i).MeetsOnce q)
    (hp' : ∀ j, j ≠ i → Disjoint (s.low.curve j).range p.range)
    (hq' : ∀ j, j ≠ i → Disjoint (s.low.curve j).range q.range) :
    s.collar.CoboundAnnulusBelow p q := by
  refine ⟨hpq, ?_⟩
  have := s.connectedSpace
  set o := s.surface.orientation
  set V := s.low.complExcept i
  have hV : IsOpen V := s.low.isOpen_complExcept i
  obtain ⟨a, ha, has, haV, hac⟩ := SignedBand.exists_isPositive_subset o hV
    (γ := s.low.curve i) (s.low.range_subset_complExcept i) 1
  obtain ⟨b, hb, hbs, hbV, hbc⟩ := SignedBand.exists_isPositive_subset o
    (hV.inter q.isCompact_range.isClosed.isOpen_compl) (γ := p)
    (subset_inter (CutVertex.subset_complExcept_iff.2 hp') hpq.subset_compl_right) 1
  have hbV' : range b.band ⊆ V := hbV.trans inter_subset_left
  have hbq : ∀ x ∈ q.range, b.twist x = x := fun x hx =>
    Band.twist_of_notMem (fun h => (hbV h).2 hx) _
  have hab : a.core.MeetsOnce b.core :=
    ((hp.of_range_eq hac.symm).symm.of_range_eq hbc.symm).symm
  obtain ⟨h, hh, hhfix, him⟩ := ha.exists_isotopy_image_eq hb (has.trans hbs.symm) hab hV
    (hac.trans_le (s.low.range_subset_complExcept i))
    (hbc.trans_le (CutVertex.subset_complExcept_iff.2 hp'))
    (a.eqOn_twist_compl haV) (b.eqOn_twist_compl hbV')
  have hho := IsCompactlyIsotopicToId.isOrientationPreserving (o := o) hh
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, rfl, -⟩ := hh
  -- the diffeomorphism carrying `p` to the lower curve
  set G₀ := (b.twist.trans a.twist).trans (Ψ 1) with hG₀
  set G := G₀.symm with hG
  have hGo : IsOrientationPreserving o o G := by
    refine IsOrientationPreserving.diffeomorph_symm ?_
    exact hho.comp ((SignedBand.isOrientationPreserving_twist o a).comp
      (SignedBand.isOrientationPreserving_twist o b) (a.twist.mdifferentiable (by simp))
      (b.twist.mdifferentiable (by simp)))
      ((Ψ 1).mdifferentiable (by simp)) ((b.twist.trans a.twist).mdifferentiable (by simp))
  have hGp : G '' p.range = a.core.range := by
    rw [← hbc, ← him, image_image, image_image, image_image]
    exact (image_congr fun x _ => G₀.symm_apply_apply x).trans (image_id' _)
  have hfix : ∀ x ∉ V, G x = x := fun x hx => G₀.symm_apply_eq.2 <| by
    show x = Ψ 1 (a.twist (b.twist x))
    rw [b.eqOn_twist_compl hbV' hx, id, a.eqOn_twist_compl haV hx, id, hhfix hx, id]
  -- the curve off the system
  set x' := q.mapDiffeomorph G
  have hx' : ∀ j, Disjoint (s.low.curve j).range x'.range := fun j => by
    rw [SimpleClosedCurve.range_mapDiffeomorph]
    by_cases hj : j = i
    · rw [hj, ← hac, ← hGp]
      exact disjoint_image_of_injective G.injective hpq
    · have hGj : G '' (s.low.curve j).range = (s.low.curve j).range :=
        (image_congr fun y hy => hfix y fun hc => hc (mem_biUnion (mem_compl_singleton_iff.2 hj)
          hy)).trans (image_id' _)
      rw [← hGj]
      exact disjoint_image_of_injective G.injective (hq' j hj)
  have hd := s.boundsDiscBelow_of_disjoint hx'
  have hda : s.collar.BoundsDiscBelow a.core :=
    (s.boundsDiscBelow_low i).of_range_eq hac.symm
  -- the twist along the image of the lower curve
  set e := a.map G with hedef
  have he : e.IsPositive o := ha.map hGo
  have hae : a.core.MeetsOnce e.core := by
    rw [hedef, a.core_map G]
    have := ((hab.mapDiffeomorph G).symm).of_range_eq (γ' := a.core)
      (by rw [SimpleClosedCurve.range_mapDiffeomorph, hbc, hGp])
    exact this
  obtain ⟨a', ha', ha's, -, ha'c⟩ := SignedBand.exists_isPositive_subset o isOpen_univ
    (γ := x') (subset_univ _) 1
  have ha'e : a'.core.MeetsOnce e.core := by
    rw [hedef, a.core_map G]
    refine SimpleClosedCurve.MeetsOnce.of_range_eq ?_ ha'c.symm
    exact ((hq.of_range_eq hac.symm).mapDiffeomorph G).symm
  have key : ∀ (r : SimpleClosedCurve (𝓡 2) s.surface.carrier),
      b.twist '' r.range = r.range → ∀ t : SimpleClosedCurve (𝓡 2) s.surface.carrier,
        t.range = e.twist '' (G '' r.range) → s.collar.IsMovedBelow r t := fun r hr t ht => by
    refine .of_family (p := r)
      (fun u => a.twist.trans ((b.twist.trans a.twist).trans (Ψ u)).symm)
      ((b.twist.symm.contMDiff.comp a.twist.symm.contMDiff).comp
        (hΨ'.comp (contMDiff_fst.prodMk (a.twist.contMDiff.comp contMDiff_snd)))) ?_ ?_
    · conv_rhs => rw [← b.twist.toEquiv.symm_image_image r.range]
      refine (image_congr fun x _ => ?_).trans (congrArg (fun S => b.twist.symm '' S) hr.symm)
      show b.twist.symm (a.twist.symm ((Ψ 0).symm (a.twist x))) = b.twist.symm x
      exact (congrArg (fun y => b.twist.symm (a.twist.symm y))
        ((Ψ 0).symm_apply_eq.2 (hΨ0 (a.twist x)).symm)).trans
          (congrArg b.twist.symm (a.twist.symm_apply_apply x))
    · rw [ht, image_image]
      refine image_congr fun x _ => ?_
      exact (a.twist_map_apply G x).symm
  obtain ⟨tp, htp⟩ : ∃ t : SimpleClosedCurve (𝓡 2) s.surface.carrier,
      t.range = e.twist '' a.core.range :=
    ⟨a.core.mapDiffeomorph e.twist, SimpleClosedCurve.range_mapDiffeomorph _ _⟩
  obtain ⟨tq, htq⟩ : ∃ t : SimpleClosedCurve (𝓡 2) s.surface.carrier,
      t.range = e.twist '' a'.core.range :=
    ⟨a'.core.mapDiffeomorph e.twist, SimpleClosedCurve.range_mapDiffeomorph _ _⟩
  have hp₁ := key p (hbc ▸ b.image_twist_range_core) tp (by rw [htp, hGp])
  have hq₁ := key q ((image_congr hbq).trans (image_id' _)) tq
    (by rw [htq, ha'c, SimpleClosedCurve.range_mapDiffeomorph])
  have hp₂ := s.collar.isMovedBelow_twist_disc ha he rfl hae hda htp
  have hq₂ := s.collar.isMovedBelow_twist_disc ha' he (ha's.trans has.symm) ha'e
    (hd.of_range_eq ha'c.symm) htq
  exact hp₁.trans (hp₂.symm.trans (hq₂.trans hq₁.symm))

end LayeredSetting

end Canon

end
