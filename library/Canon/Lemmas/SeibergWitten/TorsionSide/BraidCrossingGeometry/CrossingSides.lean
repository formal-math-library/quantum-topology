/-
The classes of the fillings at a crossing.
-/
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.Refill
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistMeridional

/-!
# The sides and the smoothing of a crossing

A turn of the tube of the circle fills it along a slope; filling the auxiliary knot back then
gives the exterior of the link of that side, with the class one on every meridian,
whose value on the core is the linking number `k`; meridional closings stay meridional.
After a longitudinal filling of the circle,
filling the auxiliary knot back gives a piece with a class which is `k` on the core as well.

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.exists_refill_link`: refilling into the exterior of a link.
* `SeibergWitten.TorsionSide.IsCrossingLink.exists_side`: the classes of a side.
* `SeibergWitten.TorsionSide.IsCrossingLink.exists_smoothedSide`: those of the smoothing.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **Refilling the auxiliary knot** of a side gives the exterior of its link, with the class
which is one on every meridian. -/
theorem TubeTurn.exists_refill_link {m : ℕ} {L₀ : Link (𝓡 3) S3 m}
    {L' : Link (𝓡 3) S3 (m + 1)} {T' : Tube L'} (hT' : T'.PreservesOrientation o3)
    (e : ∀ j t, L' j.castSucc t = L₀ j t)
    {p : (linkPiece T' o3).H →+ ℤ × ℤ}
    (hp : ∀ i, p (linkMeridian T' o3 i) = filledValue m i) (hm : 0 < m) :
    ∃ (T₁ : Tube L₀) (f : TorusFilling (linkPiece T' o3) (linkPiece T₁ o3))
      (c : (linkPiece T₁ o3).H →+ ℤ),
      T₁.PreservesOrientation o3 ∧ f.IsSlopeStandard ∧ (∀ i, c (T₁.pieceMeridian i) = 1) ∧
      (linkPiece T₁ o3).IsAdmissible c ∧ c.comp f.inclH = (AddMonoidHom.fst ℤ ℤ).comp p ∧
      c f.core = (p (linkParallel T' o3 (Fin.last m))).1 ∧
      ∀ hf κ, IsMeridional T₁ κ → IsMeridional T' (κ.comp f hf) := by
  let h := TubeTurn.id T' o3
  obtain ⟨c, hc, hcomp, hadm⟩ := TubeTurn.exists_hom_refill hT' h hp rfl hm
  have hcore : c h.filling.core = (p (linkParallel T' o3 (Fin.last m))).1 := by
    rw [← h.inclH_linkParallel_last]
    exact DFunLike.congr_fun hcomp _
  have hc' : ∀ i, c (h.tube.pieceMeridian i) = 1 := fun i =>
    (congrArg c (h.tube.pieceMeridian_eq i)).trans (hc i)
  suffices key : ∀ (L'' : Link (𝓡 3) S3 m) (T'' : Tube L''), T''.PreservesOrientation o3 →
      L'' = L₀ → ∀ (f : TorusFilling (linkPiece T' o3) (linkPiece T'' o3))
        (c : (linkPiece T'' o3).H →+ ℤ),
        f.IsSlopeStandard → (∀ i, c (T''.pieceMeridian i) = 1) →
        (linkPiece T'' o3).IsAdmissible c → c.comp f.inclH = (AddMonoidHom.fst ℤ ℤ).comp p →
        c f.core = (p (linkParallel T' o3 (Fin.last m))).1 →
        (∀ hf κ, IsMeridional T'' κ → IsMeridional T' (κ.comp f hf)) → _ from
    key h.link h.tube (h.preservesOrientation_tube hT') (Link.ext e) h.filling c
      h.isSlopeStandard_filling hc' hadm hcomp hcore fun hf κ hκ => hκ.refill hf
  rintro L'' T'' hor rfl f c h1 h2 h3 h4 h5 h6
  exact ⟨T'', f, c, hor, h1, h2, h3, h4, h5, h6⟩

variable {n : ℕ} {L : Link (𝓡 3) S3 (n + 2)} {T : Tube L} {σ : ℤˣ} {k : ℤ}

namespace IsCrossingLink

variable (h : IsCrossingLink T σ k) {π : (linkPiece T o3).H →+ ℤ × (ℤ × ℤ)}
  (hm : ∀ i, π (linkMeridian T o3 i) = crossingValue n i)
  (hk₁ : (π (linkParallel T o3 (Fin.last n).castSucc)).1 = k)
include h hm hk₁

/-- **The classes of a side of a crossing**: those of the filling of the circle by a turn and of
the link after the auxiliary knot is filled back. -/
theorem exists_side {q : ℤ} {F : S3 → S3} (hF : TubeTurn T o3 q F) {L₀ : Link (𝓡 3) S3 n}
    (e : ∀ j t, F (L j.castSucc.castSucc t) = L₀ j t) :
    ∃ (p : (linkPiece hF.tube o3).H →+ ℤ × ℤ) (T₁ : Tube L₀)
      (f : TorusFilling (linkPiece hF.tube o3) (linkPiece T₁ o3))
      (c : (linkPiece T₁ o3).H →+ ℤ),
      p.comp hF.filling.inclH = ((AddMonoidHom.id ℤ).prodMap
        (AddMonoidHom.snd ℤ ℤ - (q * σ) • AddMonoidHom.fst ℤ ℤ)).comp π ∧
      p hF.filling.core = (0, (σ : ℤ)) ∧
      (∀ (N : ℤ) (s : ℤ →+ ℤ), |s 1| < N →
        (linkPiece hF.tube o3).IsAdmissible ((sliceLevel N s).comp p)) ∧
      T₁.PreservesOrientation o3 ∧ f.IsSlopeStandard ∧ (∀ i, c (T₁.pieceMeridian i) = 1) ∧
      (linkPiece T₁ o3).IsAdmissible c ∧ c.comp f.inclH = (AddMonoidHom.fst ℤ ℤ).comp p ∧
      c f.core = k ∧
      ∀ hf κ, IsMeridional T₁ κ → IsMeridional hF.tube (κ.comp f hf) := by
  obtain ⟨p, hp, hpi, hcore⟩ := hF.exists_slopeHom h.preservesOrientation h.framing_circle
    h.linking_circle h.linking_circle_knot hm
  obtain ⟨T₁, f, c, hor, hf, hc, hadm, hcomp, hk, hmer⟩ := TubeTurn.exists_refill_link
    (hF.preservesOrientation_tube h.preservesOrientation) e hp h.pos
  refine ⟨p, T₁, f, c, hpi, hcore, fun N s hN => h.isAdmissible_slope hk₁ hF hp hpi hN, hor, hf,
    hc, hadm, hcomp, hk.trans ?_, hmer⟩
  rw [← hF.inclH_linkParallel_castSucc (Fin.last n), ← AddMonoidHom.comp_apply (g := p), hpi]
  simp [hk₁]

end IsCrossingLink

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L' : Link (𝓡 3) Y (n + 1)} {T' : Tube L'}

/-- **The classes of the smoothing of a crossing**: those of a longitudinal filling of the circle
and of the piece in which the auxiliary knot is filled back. -/
theorem IsCrossingLink.exists_smoothedSide (h : IsCrossingLink T σ k)
    {π : (linkPiece T o3).H →+ ℤ × (ℤ × ℤ)}
    (hm : ∀ i, π (linkMeridian T o3 i) = crossingValue n i)
    (hc : π (linkParallel T o3 (Fin.last (n + 1))) = (0, (0, (σ : ℤ))))
    (hk₁ : (π (linkParallel T o3 (Fin.last n).castSucc)).1 = k)
    (hk₂ : (π (linkParallel T o3 (Fin.last n).castSucc)).2.1 = σ)
    (f : TorusFilling (linkPiece T o3) (linkPiece T' oY)) (hslot : f.slot = Fin.last (n + 1))
    (hend : f.incl.comp ((linkPiece T o3).torus (Fin.last n).castSucc) =
      (linkPiece T' oY).torus (Fin.last n))
    {g : C(Torus, Circle × ℂ)}
    (hg : f.solidTorus.comp g = f.incl.comp ((linkPiece T o3).torus f.slot)) (u : ℤˣ)
    (hgm : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map meridianCurve integralH1.circleGenerator) =
        (u : ℤ) • integralH1.circleGenerator)
    (hgp : integralH1.map (ContinuousMap.fst.comp g)
      (integralH1.map parallelCurve integralH1.circleGenerator) = 0) :
    ∃ (p : (linkPiece T' oY).H →+ ℤ × ℤ) (c : (linkPiece (TubeTurn.id T' oY).tube oY).H →+ ℤ),
      p.comp f.inclH = ((AddMonoidHom.id ℤ).prodMap (AddMonoidHom.fst ℤ ℤ)).comp π ∧
      p f.core = (0, (u : ℤ)) ∧
      (∀ (N : ℤ) (s : ℤ →+ ℤ), |s 1| < N →
        (linkPiece T' oY).IsAdmissible ((sliceLevel N s).comp p)) ∧
      c.comp (TubeTurn.id T' oY).filling.inclH = (AddMonoidHom.fst ℤ ℤ).comp p ∧
      c (TubeTurn.id T' oY).filling.core = k := by
  obtain ⟨p, hp, hcore, hadm⟩ := h.exists_longitudinalHom hm hc hk₁ hk₂ f hslot hg u hgm hgp
  have hcurve : ∀ v : integralH1 Torus,
      f.inclH ((linkPiece T o3).classMap (integralH1.map
        ((linkPiece T o3).torus (Fin.last n).castSucc) v)) =
      (linkPiece T' oY).classMap (integralH1.map ((linkPiece T' oY).torus (Fin.last n)) v) :=
    fun v => by
    rw [TorusFilling.inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply]
    exact congrArg (fun u => (linkPiece T' oY).classMap (integralH1.map u v)) hend
  have hmer : ((AddMonoidHom.fst ℤ ℤ).comp p) (linkMeridian T' oY (Fin.last n)) = 0 := by
    rw [linkMeridian, AddMonoidHom.comp_apply, ← hcurve, ← AddMonoidHom.comp_apply (g := p), hp]
    show (π (linkMeridian T o3 (Fin.last n).castSucc)).1 = 0
    simp [hm, crossingValue]
  obtain ⟨c, hcc, hck⟩ := exists_hom_refill_id T' oY _ hmer
  refine ⟨p, c, hp, hcore, hadm, hcc, hck.trans ?_⟩
  rw [linkParallel, AddMonoidHom.comp_apply, ← hcurve, ← AddMonoidHom.comp_apply (g := p), hp]
  exact hk₁

end SeibergWitten.TorsionSide

end
