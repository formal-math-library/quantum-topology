/-
The strands of a coupon in the ball, in the source and in the proofs.
-/
import Canon.Lemmas.Links5.Proofs.CouponBall.BallMap
import Canon.Lemmas.Links5.Proofs.CouponBall.Sides
import Canon.Lemmas.Links5.Proofs.CouponBall.StandardSphere
import Canon.Lemmas.Published5.CouponBall.Unique

/-!
# The strands of a coupon in the ball

After the straightening of the ball the strands of the coupon of the proofs follow the legs of the
coupon of the source: they have the same points, directions and colours, and their bands are on the
sides of the drawn normals.

## Main results

* `Links5.isStrandFollowedBy_graph`
-/

open scoped Manifold ContDiff Topology
open Set Function CGP CGP.DecoratedSurface QuantumGroup.UnrolledSl2
open RibbonGraphB (outward)
open Canon (collarModel unitBallDomain differential)
open Canon.CouponBall (portRadius edgeRadius bandField legBand)
open Canon.SpherePlane (embedding)
open Knot (coords3)
open Skein (ofCoords3 ofCoords3_apply)

noncomputable section

namespace Links5

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

attribute [local instance] Bridge.weightRibbon

/-- **The strands of the coupon in the ball of the proofs follow those of the source.** -/
theorem isStrandFollowedBy_graph {U : List (WeightModuleB r × Bool)}
    {d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1}
    {h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0}
    {W : BordismB (DecoratedSurface.empty r).surface (standardSphere U d hd h0).surface}
    {T : CobordismGraph (S := DecoratedSurface.empty r) (S' := standardSphere U d hd h0) W}
    {ι : W.carrier → ℝ × ℝ × ℝ} {f : CategoryTheory.Arrow (WeightModuleB r)}
    (hι : IsSpaceModel W ι {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1})
    (hfig : T.figure.image ι = Published5.CouponModel.spaceFigure U f)
    {t : List (Canon.TangleEnd (Canon.UnrolledWeightModule r))} (hn : t.length = U.length)
    (hend : ∀ k, t.get k = (Bridge.toOtherObj U[Fin.cast hn k].1, U[Fin.cast hn k].2))
    (g : Canon.CouponColour (Canon.UnrolledWeightModule r) [] t) {η : Fin t.length → ℝ}
    {Ψ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → ℝ}
    (h : IsStraightening t.length η Ψ Φ ρ)
    {φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ unitBallDomain.Space}
    (hφ : ∀ x, unitBallDomain.val (φ x) = Φ (ofCoords3 (ι x))) :
    T.IsStrandFollowedBy (Canon.CouponBall.graph g) φ where
  strand e s hs := by
    obtain j | j := e
    · exact j.elim0
    change Fin t.length at j
    change s ∈ Icc (0 : ℝ) 1 at hs
    obtain ⟨R, hR, hleg⟩ := h.leg j
    have hp := Canon.CouponBall.portRadius_lt_one j
    have hρ := Canon.CouponBall.edgeRadius_mem j hs
    rcases hρ.2.eq_or_lt with h1 | h1
    · refine Or.inl ⟨j, if (t.get j).2 then 1 else 0, j, rfl, ?_, ?_⟩
      · have h2 : (if (t.get j).2 then s else 1 - s) = 1 := by
          have h3 : (1 - portRadius t.length j) * (if (t.get j).2 then s else 1 - s) =
              (1 - portRadius t.length j) * 1 := by
            rw [edgeRadius] at h1
            linarith
          exact mul_left_cancel₀ (sub_pos.2 hp).ne' h3
        cases hb : (t.get j).2 <;> simp [hb, -List.get_eq_getElem] at h2 ⊢ <;> linarith
      · show (if decide ((if (t.get j).2 then (1 : Fin 2) else 0) = 0) = (t.get j).2 then _
          else _) = _
        cases hb : (t.get j).2 <;> simp
    obtain ⟨a, ha, haR⟩ := hR ⟨hρ.1, h1⟩
    obtain ⟨-, hΦ, ⟨c, hc, hd⟩, hN⟩ := hleg a ha
    set p := embedding !₂[realAxis t.length (j + 1), 0] with hpdef
    set x := IsStandardSphere.point U.length (Fin.cast hn j) with hxdef
    have hx : x.1 = p := (coe_standardPoint _ _).trans
      (congrArg (fun n => embedding !₂[realAxis n ((j : ℕ) + 1), 0]) hn.symm)
    obtain ⟨z, hz, hze⟩ : (spherePoint 0 a x,
        ((1 : ℝ) * outward U[Fin.cast hn j].2) • spherePoint 0 1 x,
        (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (0 : ℝ) • spherePoint 0 1 x,
        U[Fin.cast hn j].1) ∈ (T.figure.image ι).1 := by
      rw [hfig]
      exact mem_iUnion.2 ⟨Fin.cast hn j, a, ha, 1, one_pos, 1, one_pos, 0, rfl⟩
    have e1 : ofCoords3 (ι z.1) = a • p := by
      rw [show ι z.1 = spherePoint 0 a x from congrArg Prod.fst hze, ofCoords3_spherePoint, hx]
    have e2 : ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1) =
        ((1 : ℝ) * outward (t.get j).2) • p := by
      refine (congrArg (fun q => ofCoords3 q.2.1) hze).trans ?_
      rw [hend]
      show ofCoords3 (_ • spherePoint 0 1 x) = _
      rw [map_smul, ofCoords3_spherePoint, one_smul, hx]
    have e3 : ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1) =
        (1 : ℝ) • !₂[0, -1, 0] + (0 : ℝ) • p := by
      refine (congrArg (fun q => ofCoords3 q.2.2.1) hze).trans ?_
      show ofCoords3 (_ • _ + _ • spherePoint 0 1 x) = _
      rw [map_add, map_smul, map_smul, ofCoords3_spherePoint, one_smul, one_smul, hx,
        ofCoords3_apply, one_smul]
    have e4 : z.2.2.2 = U[Fin.cast hn j].1 := congrArg (fun q => q.2.2.2) hze
    have hval := differential_val_ballMap hι.1 hφ z.1
    rw [e1] at hval
    have hproj : (legBand t j s).proj = φ z.1 := unitBallDomain.val_injective (by
      rw [Canon.CouponBall.val_legBand j hs, hφ, e1, hΦ, haR])
    have key : ∀ y, y = φ z.1 → ∀ v w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
        differential (collarModel 2) (𝓡 3) unitBallDomain.val y v =
          differential (collarModel 2) (𝓡 3) unitBallDomain.val (φ z.1) w → v = w := by
      rintro _ rfl v w e
      exact (unitBallDomain.bijective_differential_val _).1 e
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin (2 + 1)),
        (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) φ z.1 w :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (legBand t j s).2 :=
      (φ.mfderivToContinuousLinearEquiv (by simp) z.1).surjective _
    have hp' := sub_pos.2 hp
    have hcone : ∀ T' v' ν' : ℝ × ℝ × ℝ, ofCoords3 T' = ((1 : ℝ) * outward (t.get j).2) • p →
        fderiv ℝ Φ (a • p) (ofCoords3 v') = bandField (t.get j).2 j (edgeRadius t j s) →
        ofCoords3 ν' = (1 : ℝ) • !₂[0, -1, 0] + (0 : ℝ) • p → InCone T' v' ν' := by
      intro T' v' ν' hT hv hν
      refine inCone_of_map (A := coords3.comp ((fderiv ℝ Φ (a • p)).comp ofCoords3))
        (det3_fderiv_pos h.preserves (a • p)) ?_
      have h2 := inCone_bandField j (t.get j).2 (ρ := edgeRadius t j s)
        ((Canon.CouponBall.portRadius_pos j).trans_le hρ.1) hc hd hN one_pos one_pos 0
      rw [← hT, ← hv, ← hν] at h2
      exact h2
    refine Or.inr ⟨z, hz, w, (1 - portRadius t.length j) / c, div_pos hp' hc, hproj, ?_, ?_,
      hw.symm, bandAt_of_inCone T hz ((hι.1 _).mdifferentiableAt (by simp)) (hι.2.2.2 z.1)
        (hcone _ _ _ e2 ?_ e3)⟩
    · show (t.get j).1 = _
      rw [hend, e4]
    · refine key _ hproj _ _ ((Canon.CouponBall.differential_val_velocity j hs).trans ?_)
      refine Eq.trans ?_ ((map_smul _ _ _).trans (congrArg (((1 - portRadius t.length j) / c) • ·)
        ((hval z.2.1).trans (congrArg _ e2)))).symm
      rw [map_smul, hd, smul_smul, smul_smul]
      congr 1
      cases (t.get j).2
      · simp [outward]
        field_simp
        ring
      · simp [outward]
        field_simp
    · have key' : ∀ y, φ z.1 = y → ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
          differential (collarModel 2) (𝓡 3) unitBallDomain.val (φ z.1) v =
            differential (collarModel 2) (𝓡 3) unitBallDomain.val y v := by
        rintro _ rfl v
        rfl
      exact (hval w).symm.trans ((congrArg _ hw).trans ((key' _ hproj.symm _).trans
        (Canon.CouponBall.differential_val_legBand j hs)))
  strand_surj z hz := by
    have hz' : (ι z.1, _) ∈ (T.figure.image ι).1 := ⟨z, hz, rfl⟩
    rw [hfig] at hz'
    obtain ⟨k, a, ha, _, -, _, -, _, hze⟩ := mem_iUnion.1 hz'
    let j : Fin t.length := Fin.cast hn.symm k
    obtain ⟨R, -, hleg⟩ := h.leg j
    obtain ⟨hR, hΦ, -⟩ := hleg a ha
    obtain ⟨s, hs, hsR⟩ := Canon.CouponBall.exists_edgeRadius_eq j (Ico_subset_Icc_self hR)
    refine ⟨Sum.inr j, s, hs, unitBallDomain.val_injective ?_⟩
    have hx : (IsStandardSphere.point U.length k).1 = embedding !₂[realAxis t.length (j + 1), 0] :=
      (coe_standardPoint _ _).trans
        (congrArg (fun n => embedding !₂[realAxis n ((j : ℕ) + 1), 0]) hn.symm)
    refine (Canon.CouponBall.val_legBand j hs).trans ?_
    rw [hφ, show ι z.1 = spherePoint 0 a (IsStandardSphere.point U.length k) from
      congrArg Prod.fst hze, ofCoords3_spherePoint, hx, hΦ, hsR]

end Links5

end
