/-
A bad arc of a glued space of ideal triangles has the class of the arc over a small half-circle
around a cusp on the boundary.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.QuantumTrace.BadArc.CornerDepth
import Canon.Lemmas.QuantumTrace.BadArc.FanArc
import Canon.Lemmas.Skein.BadArcs

/-!
# Bad arcs and half-circles around the cusps

Let `S` be the space obtained by gluing finitely many ideal triangles along their sides.  A bad
arc of `S` is a stated corner arc, with states `-` and `+`, of some chart of `S` at a boundary
puncture.  The chart is arbitrary; this file brings the bad arc to a standard position with
respect to the triangles: it has the class of the vertical band over a small half-circle, in the
chart around the cusps, about the centre of a cusp on the boundary, run from the boundary edge
that leaves the cusp to the one that arrives at it with the height going up.

The corner arc is first pushed into the puncture (`Skein.CornerDepth`), until it lies in the
half-disc of the chart around the cusps
(`Surface.IdealRealization.exists_cusp_of_isOrientedCorner`), where the open half-disc is convex
and two vertical arcs from the lower boundary ray to the upper one, lower end first, are isotopic
(`Skein.IsPlaneCoordinates.class_eq_of_isVerticalArc_opens`).

## Main statements

* `Surface.IdealRealization.exists_mk_eq_mk_halfCircle_of_isBadArc`: the class of a bad arc is
  the class of the band over any small half-circle around some cusp on the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealRealization

open Skein

universe u v

variable {ι : Type u} [Finite ι] [Nonempty ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)]

/-- **A bad arc has the class of the band over a small half-circle around a cusp.**  Let `T` be
a bad arc of the space obtained by gluing finitely many ideal triangles.  There is a cusp on the
boundary, with centre `C` in the chart around the cusps, such that for every radius
`ρ < 1 / 4` and every half-width `w < 1 / 2` the half-circle `t ↦ C + ρ exp (i (π t - π / 2))`,
`t ∈ [0, 1]`, is the image under the chart of a curve `γ` of the glued space, the vertical band
of half-width `w` over `γ` with the height `t` is a boundary tangle, and with the states `-` at
its first end and `+` at its second end it has the class of `T` in the stated skein algebra. -/
theorem exists_mk_eq_mk_halfCircle_of_isBadArc
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (hT : T.IsBadArc (orientation (side := side))) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (f : ι) (i : Fin 3),
      CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i) ∧
      ∀ ρ w : ℝ, 0 < ρ → ρ < 1 / 4 → 0 < w → w < 1 / 2 →
        ∃ γ : ℝ → IdealRealization side,
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧
            bCuspMapC hs.out (γ t) = bCuspCentre hs.out (Sum.inl f, i) +
              ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) ∧
          ∃ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
              (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w),
            StatedSkein.mk orientation R r T =
              StatedSkein.mk orientation R r (arcTangle h (-1) 1) := by
  obtain ⟨T₀, hT₀, hmk⟩ := hT.exists_mk_eq R r
  rw [← hmk]
  clear hT hmk T
  obtain ⟨ψ, f₀, hψ, hf₀, hB, hE⟩ := hT₀
  have hstd := hψ.isTangleParam_arch
  have e₁ := StatedSkein.mk_eq_mk_arcTangle_arch_of_cornerArc (o := orientation (side := side))
    R r hstd hf₀ hB hE
  obtain ⟨f, i, hm, hdeep⟩ := exists_cusp_of_isOrientedCorner hψ
  refine ⟨f, i, hm, fun ρ w hρ hρ' hw hw' => ?_⟩
  set C := bCuspCentre hs.out (Sum.inl f, i) with hC
  obtain ⟨δ, hδ, hδ'⟩ := hdeep (1 / 4) (by norm_num)
  -- the corner arc at the depth `c`
  set c : ℝ := min δ 1 with hc_def
  have hc : 0 < c := lt_min hδ one_pos
  have hcδ : c ≤ δ := min_le_left _ _
  have hc3 : c < 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Tc, hTc, hloc, hcls⟩ := CornerDepth.exists_isVerticalArc_class_eq hψ.1 hψ.2.1
    hψ.2.2.1 hψ.2.2.2.1 hc hc3 hstd (-1 : ℤˣ) 1
  -- the plane coordinates of the half-disc of the cusp and the band over the half-circle
  obtain ⟨V, par, pl, hV, hpc, hΦ⟩ := exists_isPlaneCoordinates_cusp hm
  have hfan := isTangleParam_verticalBand_par_halfCircle hpc hρ hρ' hw hw'
  obtain ⟨hFan, hFanV, hA0, hB0⟩ :=
    isVerticalArc_arcTangle_par_halfCircle hpc hρ hρ' hw hfan (-1) 1
  refine ⟨_, bCuspMapC_par_halfCircle hV hpc hΦ hρ hρ', hfan, ?_⟩
  -- the deep part of the chart lies in the half-disc of the cusp
  have hmemV : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ ≤ c → ψ x ∈ V := fun x hx hxc =>
    (hV _).2 ⟨(hδ' x hx (hxc.trans hcδ)).1, (hδ' x hx (hxc.trans hcδ)).2.1⟩
  have hCre : C.re = 0 := re_bCuspCentre_of_isMixed hs.out hm
  -- the coordinates of the image of a point of the diameter
  have hend : ∀ b : ℝ, b ≠ 0 → |b| ≤ c → ∃ hb : ψ (halfPlanePt 0 b) ∈ V,
      pl ⟨ψ (halfPlanePt 0 b), hb⟩ 0 = 0 ∧ ‖pl ⟨ψ (halfPlanePt 0 b), hb⟩‖ < 1 / 4 ∧
      (b < 0 → pl ⟨ψ (halfPlanePt 0 b), hb⟩ 1 < 0) ∧
      (0 < b → 0 < pl ⟨ψ (halfPlanePt 0 b), hb⟩ 1) := by
    intro b hb hbc
    have h0 : (halfPlanePt 0 b).val 0 = 0 := by
      rw [halfPlanePt_val_zero]
      exact max_self 0
    have h1 : (halfPlanePt 0 b).val 1 = b := halfPlanePt_val_one 0 b
    have hne : halfPlanePt 0 b ≠ 0 := fun e => hb (by rw [← h1, e]; rfl)
    have hnorm : ‖(halfPlanePt 0 b).val‖ ≤ c := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      simpa [Real.sqrt_sq_eq_abs] using hbc
    have hd := hδ' _ hne (hnorm.trans hcδ)
    have hbV := hmemV _ hne hnorm
    have hΦb := hΦ ⟨ψ (halfPlanePt 0 b), hbV⟩
    change bCuspMapC hs.out (ψ (halfPlanePt 0 b)) = _ at hΦb
    have hre : (bCuspMapC hs.out (ψ (halfPlanePt 0 b))).re = 0 :=
      re_bCuspMapC_eq_zero hd.1 ((hψ.2.2.2.1 _ hne).2 h0)
    refine ⟨hbV, ?_, (hpc.pl_mem _).2.2, fun hneg => ?_, fun hpos => ?_⟩
    · have := congrArg Complex.re hΦb
      rw [hre, Complex.add_re, hCre, zero_add] at this
      exact this.symm
    · have h2 := hd.2.2.1 h0 (by rw [h1]; exact hneg)
      rw [hΦb, Complex.add_im] at h2
      change C.im + pl ⟨ψ (halfPlanePt 0 b), hbV⟩ 1 < C.im at h2
      linarith
    · have h2 := hd.2.2.2 h0 (by rw [h1]; exact hpos)
      rw [hΦb, Complex.add_im] at h2
      change C.im < C.im + pl ⟨ψ (halfPlanePt 0 b), hbV⟩ 1 at h2
      linarith
  obtain ⟨hb₁, h10, h1n, h1neg, -⟩ := hend (-c) (by linarith) (by rw [abs_neg, abs_of_pos hc])
  obtain ⟨hb₂, h20, h2n, -, h2pos⟩ := hend c hc.ne' (by rw [abs_of_pos hc])
  have key := hpc.class_eq_of_isVerticalArc_opens (orientation (side := side))
    (convex_openHalfDisc (1 / 4)) (fun x hx => hx.1)
    (fun x hx hxK => DiscArc.halfDisc_diff_subset hx hxK)
    (DiscArc.convex_lowerRay (1 / 4)) (DiscArc.convex_upperRay (1 / 4))
    (fun x hx => DiscArc.lowerRay_subset (1 / 4) hx)
    (fun x hx => DiscArc.upperRay_subset (1 / 4) hx)
    (disjoint_left.2 fun x hx hx' => lt_asymm hx.2.1 hx'.2.1)
    hTc hFan (fun p hp => by
      obtain ⟨x, hx, hxc, e⟩ := hloc p hp
      rw [e]
      exact hmemV x hx hxc) hFanV
    ⟨pl ⟨_, hb₁⟩, ⟨h10, h1neg (by linarith), h1n⟩, congrArg Subtype.val (hpc.par_pl _)⟩
    ⟨pl ⟨_, hb₂⟩, ⟨h20, h2pos hc, h2n⟩, congrArg Subtype.val (hpc.par_pl _)⟩
    ⟨_, hA0, rfl⟩ ⟨_, hB0, rfl⟩ (fun _ => by norm_num)
  rw [e₁]
  unfold StatedSkein.mk
  rw [hcls, key]

end Surface.IdealRealization
