import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureMotion
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturePush

/-!
# The marked interval at a puncture

An embedded disc of a surface gives coordinates at its centre `x`. Of the surface without `x`, the
marked disc is the disc of centre `-1/4` and radius `1/8` in these coordinates, west of `x`, and
the push moves all points radially away from `x` until they are at distance more than `3/8`.

## Main definitions

* `Canon.DiscEmbeddings.punctureInterval`: the marked interval of the surface without `x`.
* `Canon.DiscEmbeddings.punctureLoop`: the loop of the marked disc round `x`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

namespace DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1)

/-- The disc of centre `-ζ/4` and radius `1/8` at a direction `ζ` from the puncture, with the
radial push off it. -/
def orbitDisc (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    PushOffDisc (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) :=
  .of
    (disc := d.planeDiscs (fun _ z => -(1 / 4 * ζ) + 1 / 8 * z) (fun _ => by fun_prop)
      (fun _ _ hz => orbitPoint_mem hζ hz)
      (fun i j z _ w _ h => ⟨Subsingleton.elim i j, by linear_combination 8 * h⟩)
      (fun _ z _ => (isPlaneOrientationPreservingAt_affine (a := 1 / 8) (by norm_num) _ z).congr
        (Filter.Eventually.of_forall fun u => add_comm _ _)))
    (pushBy := d.puncturePush)
    (pushBy_zero := d.puncturePush_zero)
    (isOpenEmbedding_pushBy := d.isOpenEmbedding_puncturePush)
    (isPositiveAt_pushBy_comp := fun t _ _ hh => d.isPositiveAt_puncturePush_comp t hh)
    (pushBy_one_ne := fun x z h => by
      have h' : d.pushPoint 1 x = d.coord.symm (-(1 / 4 * ζ) + 1 / 8 * (z : ℂ)) :=
        congrArg Subtype.val h
      have hb := (norm_orbitPoint_bounds hζ z.2).2
      by_cases hx : (x : S) ∈ d.coord.source
      · rw [d.pushPoint_of_mem 1 hx] at h'
        have := d.injOn_coord_symm (radialPush_mem (by simp) (d.coord_mem_ball hx))
          (orbitPoint_mem hζ z.2).1 h'
        rw [← this, norm_radialPush zero_le_one (d.coord_ne_zero hx x.2)] at hb
        linarith [lt_pushRadius_one (norm_pos_iff.2 (d.coord_ne_zero hx x.2))]
      · rw [d.pushPoint_of_notMem 1 hx] at h'
        exact hx (h' ▸ d.coord.map_target (d.coord_target.symm ▸ (orbitPoint_mem hζ z.2).1)))

/-- The marked disc west of the puncture, with the radial push off it. -/
def punctureDisc :
    PushOffDisc (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) :=
  d.orbitDisc 1 norm_one

/-- No stage of the push brings the outer half of the marked disc to the inner one, and what the
push has moved off the disc stays off it. -/
theorem keepsApart_punctureDisc : d.punctureDisc.KeepsApart := by
  refine ⟨fun t z w h => ?_, fun t x z h => ?_⟩
  · have hpt : ∀ (i : Fin 2) (u : PlaneDisc),
        (((DiscConfiguration.pair 0).precomp d.punctureDisc.disc).1 (i, u) : S) =
          d.coord.symm (-(1 / 4) + 1 / 8 * (((DiscConfiguration.pair 0).toFun (i, u)).2 : ℂ)) :=
      fun i u => congrArg d.coord.symm (by simp [DiscConfiguration.toFun])
    have hm : ∀ u : PlaneDisc, -(1 / 4) + 1 / 8 * (u : ℂ) ∈ ball (0 : ℂ) 1 := fun u => by
      simpa using (orbitPoint_mem norm_one u.2).1
    have h' : d.pushPoint t
        (((DiscConfiguration.pair 0).precomp d.punctureDisc.disc).1 (0, z) : S) =
          ((DiscConfiguration.pair 0).precomp d.punctureDisc.disc).1 (1, w) :=
      congrArg Subtype.val h
    rw [hpt, hpt, d.pushPoint_of_mem t (d.coord.map_target (d.coord_target.symm ▸ hm _)),
      d.coord.right_inv (d.coord_target.symm ▸ hm _)] at h'
    have h'' := d.injOn_coord_symm (radialPush_mem t.2 (hm _)) (hm _) h'
    refine radialPush_half_ne t.2.1 z.2 w.2 ?_
    have e0 : (-(5 / 16) + 1 / 16 * z : ℂ) =
        -(1 / 4) + 1 / 8 * (((DiscConfiguration.pair 0).toFun (0, z)).2 : ℂ) := by
      simp [DiscConfiguration.toFun, DiscConfiguration.pair]; ring
    have e1 : (-(3 / 16) + 1 / 16 * w : ℂ) =
        -(1 / 4) + 1 / 8 * (((DiscConfiguration.pair 0).toFun (1, w)).2 : ℂ) := by
      simp [DiscConfiguration.toFun, DiscConfiguration.pair]; ring
    rw [e0, e1]
    exact h''
  · have hz := (orbitPoint_mem norm_one z.2).1
    have hu := (norm_orbitPoint_bounds norm_one z.2).2
    have h' : d.pushPoint t (d.pushPoint 1 (x : S)) =
        d.coord.symm (-(1 / 4 * 1) + 1 / 8 * (z : ℂ)) := congrArg Subtype.val h
    by_cases hx : (x : S) ∈ d.coord.source
    · have h0 := d.coord_ne_zero hx x.2
      have hm := radialPush_mem (t := 1) (by simp) (d.coord_mem_ball hx)
      rw [d.pushPoint_of_mem 1 hx,
        d.pushPoint_of_mem t (d.coord.map_target (d.coord_target.symm ▸ hm)),
        d.coord.right_inv (d.coord_target.symm ▸ hm)] at h'
      have e := d.injOn_coord_symm (radialPush_mem t.2 hm) hz h'
      rw [← e, norm_radialPush t.2.1 (radialPush_ne_zero zero_le_one h0)] at hu
      have h1 := lt_pushRadius_one (norm_pos_iff.2 h0)
      have h2 : ‖radialPush 1 (d.coord x)‖ ≤ pushRadius t ‖radialPush 1 (d.coord x)‖ :=
        le_add_of_nonneg_right (mul_nonneg t.2.1 (le_max_left _ _))
      rw [norm_radialPush zero_le_one h0] at h2 hu
      linarith
    · rw [d.pushPoint_of_notMem 1 hx, d.pushPoint_of_notMem t hx] at h'
      exact hx (h' ▸ d.coord.map_target (d.coord_target.symm ▸ hz))

/-- The marked interval next to the puncture at the centre of an embedded disc, west of it in the
coordinates of the disc: the radial push moves the outer half of the marked disc away from the
inner one.


-/
def punctureInterval :
    MarkedInterval (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) :=
  ⟨d.punctureDisc, d.keepsApart_punctureDisc⟩

/-- The loop of the marked disc once anticlockwise round the puncture, without turning, beside a
pushed family of discs which stays fixed.


-/
def punctureLoop {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) :
    Path (d.punctureInterval.join r e) (d.punctureInterval.join r e) where
  toFun t := (d.orbitDisc (Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I))
    (Complex.norm_exp_ofReal_mul_I _)).join r e
  continuous_toFun := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    let pt : I × PlaneDisc → ({d.centrePoint}ᶜ : Set S) := fun p => ⟨d.coord.symm
      (-(1 / 4 * Complex.exp ((2 * Real.pi * (p.1 : ℝ) : ℝ) * Complex.I)) + 1 / 8 * (p.2 : ℂ)),
      d.coord_symm_ne_centrePoint
        (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).1
        (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).2⟩
    have h0 : Continuous pt :=
      Continuous.subtype_mk (d.continuousOn_coord_symm.comp_continuous (by fun_prop)
        fun p => (orbitPoint_mem (Complex.norm_exp_ofReal_mul_I _) p.2.2).1) _
    have h : Continuous fun q : Fin (r + 1) × (I × PlaneDisc) =>
        (Fin.cases (pt q.2) (fun i => d.punctureInterval.push (e.1 (i, q.2.2))) q.1 :
          ({d.centrePoint}ᶜ : Set S)) :=
      continuous_prod_of_discrete_left.2 <| Fin.cases h0 fun i =>
        d.punctureInterval.push.continuous.comp
          (e.1.continuous.comp (continuous_const.prodMk continuous_snd))
    have h2 := h.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) :
        Continuous fun p : I × (Fin (r + 1) × PlaneDisc) => (p.2.1, (p.1, p.2.2)))
    refine h2.congr ?_
    rintro ⟨t, i, z⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  source' := by
    refine DiscEmbeddings.ext fun i z => ?_
    induction i using Fin.cases with
    | zero => exact Subtype.ext (congrArg d.coord.symm (by simp))
    | succ i => rfl
  target' := by
    refine DiscEmbeddings.ext fun i z => ?_
    induction i using Fin.cases with
    | zero => exact Subtype.ext (congrArg d.coord.symm (by simp [Complex.exp_two_pi_mul_I]))
    | succ i => rfl

theorem punctureInterval_disc (z : PlaneDisc) :
    (d.punctureInterval.disc.1 (0, z) : S) = d.coord.symm (-(1 / 4) + 1 / 8 * (z : ℂ)) :=
  congrArg d.coord.symm (by simp)

end DiscEmbeddings

end Canon

end
