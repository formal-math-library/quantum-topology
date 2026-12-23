import Canon.Models.SlabUnknot
import Canon.Models.LinkingNumber.Comm
import Canon.Models.LinkingNumber.Disk
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# Framings and linking numbers of round unknots and unlinks

A ribbon in a horizontal plane has framing number `0` alone. The round unknot at height `1/2`
carries the framing `1`, and two copies of it at the heights `1/2` and `5/2` form a framed unlink
whose linking matrix is the identity.

## Main results

* `FramedUnlink.isFramingNumber_eq_zero_of_planar`: planar ribbons have framing number `0` only.
* `FramedUnlink.isLinkingMatrix_splitPair`: the linking matrix of the split pair.
* `FramedUnlink.isLinkingMatrix_splitPair_apply`: its entry between the components is forced.
-/

open Set Function
open scoped unitInterval ContDiff

noncomputable section

namespace FramedUnlink

/-- The only framing number of a ribbon lying in the horizontal plane `z = 0` is `0`: the middle
and the edge of a band with that image are disjoint plane curves, and the square of their
differences stays in the plane, off the ray along which linking is counted. -/
theorem isFramingNumber_eq_zero_of_planar {L : FramedLink (ℝ × ℝ × ℝ)} {k : L.ι} {n : ℤ}
    (hplane : ∀ p : Circle × I, (L.ribbonMap (k, p)).2.2 = 0) (h : L.IsFramingNumber k n) :
    n = 0 := by
  obtain ⟨b, ⟨hdisj, D, hT, rfl⟩, himg⟩ := h
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : Circle, b.toFun (z, u) 2 = 0 := fun u hu z => by
    obtain ⟨p, hp⟩ := himg.subset ⟨(z, u), ⟨mem_univ _, hu⟩, rfl⟩
    exact ((congrArg (fun x => x.2.2) hp).symm.trans (hplane p) :)
  have hzero : b.core.lkCount b.pushoff = 0 := by
    refine Linking.isCount_theCount.van _ fun p hp => ?_
    obtain ⟨h1, -, h3⟩ := hp
    have hcore := hz (1 / 2) ⟨by norm_num, by norm_num⟩
      (Circle.exp (2 * Real.pi * (p.1 : ℝ)))
    have hpush := hz 1 ⟨zero_le_one, le_rfl⟩ (Circle.exp (2 * Real.pi * (p.2 : ℝ)))
    refine disjoint_left.1 hdisj ⟨Circle.exp (2 * Real.pi * (p.1 : ℝ)), rfl⟩
      ⟨Circle.exp (2 * Real.pi * (p.2 : ℝ)), ?_⟩
    ext i
    simp only [ParametrizedKnot.loop, Linking.loopOf, Linking.coords, ContinuousMap.sub_apply,
      ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
      ContinuousMap.coe_mk, Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at h1 h3
    fin_cases i
    · exact h3.symm
    · exact h1.symm
    · exact hpush.trans hcore.symm
  exact (Linking.Disk.lkCount_eq_sum _ _ hdisj D.toFun D.contDiff' D.boundary' hT).symm.trans hzero

/-- The round unknot with framing `+1`, drawn at height `1/2`, has framing number `1`. -/
theorem isFramingNumber_liftedUnknot (k : SlabUnknotModel.liftedUnknot.ι) :
    SlabUnknotModel.liftedUnknot.IsFramingNumber k 1 := by
  refine ⟨SlabUnknotModel.slabBand, SlabUnknotModel.isSelfLinkingNumber_slabBand,
    Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(z, ⟨s, hs⟩), (SlabUnknotModel.bandMap_eq_toFun z ⟨s, hs⟩).symm⟩
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨(z, (s : ℝ)), ⟨mem_univ _, s.2⟩, SlabUnknotModel.bandMap_eq_toFun z s⟩

/-- The positive unknot's tube stays within `1/4` of the plane `z = 0`. -/
theorem abs_height_positiveUnknot_lt (x : Circle × I × I) :
    |(FramedLink.positiveUnknot.toFun () x).2.2| < 1 / 4 := by
  obtain ⟨θ, s, u⟩ := x
  have hθ : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have m1 := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  have m2 := mul_nonneg u.2.1 (sub_nonneg.2 u.2.2)
  show |((θ : ℂ).re * ((u : ℝ) - 1 / 2) - (θ : ℂ).im * ((s : ℝ) - 1 / 2)) / 4| < 1 / 4
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg ((θ : ℂ).re + ((u : ℝ) - 1 / 2)),
    sq_nonneg ((θ : ℂ).re - ((u : ℝ) - 1 / 2)), sq_nonneg ((θ : ℂ).im + ((s : ℝ) - 1 / 2)),
    sq_nonneg ((θ : ℂ).im - ((s : ℝ) - 1 / 2))]

/-- The height of the two components of `splitPair`: `1/2` and `5/2`. -/
def height (b : Bool) : ℝ := if b then 5 / 2 else 1 / 2

/-- The unlink of two `+1`-framed round unknots, drawn around the vertical axis at the heights
`1/2` and `5/2`. -/
def splitPair : FramedLink (ℝ × ℝ × ℝ) where
  ι := Bool
  toFun k := ⟨fun x => FramedLink.positiveUnknot.toFun () x + (0, 0, height k), by fun_prop⟩
  injective := by
    rintro ⟨k, x⟩ ⟨k', x'⟩ h
    have hz := congrArg (fun p => p.2.2) h
    simp only [ContinuousMap.coe_mk, Prod.snd_add, height] at hz
    have h1 := abs_lt.1 (abs_height_positiveUnknot_lt x)
    have h2 := abs_lt.1 (abs_height_positiveUnknot_lt x')
    obtain rfl : k = k' := by
      cases k <;> cases k' <;> first
        | rfl
        | (exfalso; simp only [Bool.false_eq_true, if_false, if_true] at hz; linarith)
    have hx := @FramedLink.positiveUnknot.injective ((), x) ((), x') (add_right_cancel h)
    exact Prod.ext rfl (Prod.mk.inj hx).2

/-- A band moved by the vector `v`. -/
def shiftBand (b : KnottedBand) (v : EuclideanSpace ℝ (Fin 3)) : KnottedBand where
  toFun p := v + b.toFun p
  contDiff' := contDiff_const.add b.contDiff'
  injOn' p hp q hq h := b.injOn' hp hq (add_left_cancel h)
  linearIndependent' t u hu := by
    rw [deriv_const_add, deriv_const_add]
    exact b.linearIndependent' t u hu

/-- A disk spanning a knot, moved by `v`, spans the moved knot. -/
def shiftDisk (b : KnottedBand) (v : EuclideanSpace ℝ (Fin 3)) (D : b.core.SpanningDisk) :
    (shiftBand b v).core.SpanningDisk where
  toFun w := v + D.toFun w
  contDiff' := contDiff_const.add D.contDiff'
  injective_fderiv' w hw := by
    rw [fderiv_const_add]
    exact D.injective_fderiv' w hw
  boundary' z := congrArg (v + ·) (D.boundary' z)

/-- Moving a band keeps its self-linking number. -/
theorem isSelfLinkingNumber_shiftBand {b : KnottedBand} {n : ℤ} (v : EuclideanSpace ℝ (Fin 3))
    (h : b.IsSelfLinkingNumber n) : (shiftBand b v).IsSelfLinkingNumber n := by
  obtain ⟨hdisj, D, hT, hn⟩ := h
  have happ : ∀ z, (shiftBand b v).pushoff z = v + b.pushoff z := fun _ => rfl
  have hint : (shiftDisk b v D).intersections (shiftBand b v).pushoff =
      D.intersections b.pushoff := Set.ext fun w => and_congr_right fun _ =>
    exists_congr fun z => add_right_inj v
  have hdet : ∀ w t, (shiftDisk b v D).frameDet (shiftBand b v).pushoff w t =
      D.frameDet b.pushoff w t := fun w t => by
    have hv : (shiftBand b v).pushoff.velocity t = b.pushoff.velocity t := by
      simp only [ParametrizedKnot.velocity, happ, deriv_const_add]
    have hD : (shiftDisk b v D).toFun = fun w => v + D.toFun w := rfl
    rw [ParametrizedKnot.SpanningDisk.frameDet, ParametrizedKnot.SpanningDisk.frameDet, hv, hD,
      fderiv_const_add]
  have hmeet : ∀ w t, (shiftDisk b v D).toFun w = (shiftBand b v).pushoff (Circle.exp t) ↔
      D.toFun w = b.pushoff (Circle.exp t) := fun w t => add_right_inj v
  refine ⟨Set.disjoint_left.2 ?_, shiftDisk b v D, ⟨hint ▸ hT.1, fun w hw t ht => ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact disjoint_left.1 hdisj ⟨z, rfl⟩ ⟨z', add_left_cancel hz'⟩
  · rw [hdet]
    exact hT.2 w (hint ▸ hw) t ((hmeet w t).1 ht)
  · rw [← hn, ParametrizedKnot.SpanningDisk.intersectionNumber,
      ParametrizedKnot.SpanningDisk.intersectionNumber, hint]
    refine finsum_congr fun w => finsum_congr fun _ => ?_
    have e1 : (∃ t, (shiftDisk b v D).toFun w = (shiftBand b v).pushoff (Circle.exp t) ∧
          0 < (shiftDisk b v D).frameDet (shiftBand b v).pushoff w t) ↔
        ∃ t, D.toFun w = b.pushoff (Circle.exp t) ∧ 0 < D.frameDet b.pushoff w t :=
      exists_congr fun t => and_congr (hmeet w t) (by rw [hdet])
    have e2 : (∃ t, (shiftDisk b v D).toFun w = (shiftBand b v).pushoff (Circle.exp t) ∧
          (shiftDisk b v D).frameDet (shiftBand b v).pushoff w t < 0) ↔
        ∃ t, D.toFun w = b.pushoff (Circle.exp t) ∧ D.frameDet b.pushoff w t < 0 :=
      exists_congr fun t => and_congr (hmeet w t) (by rw [hdet])
    simp only [ParametrizedKnot.SpanningDisk.localSign]
    classical
    exact if_congr e1 rfl (if_congr e2 rfl rfl)

/-- The vertical vector that moves the slab unknot to the component `k` of `splitPair`. -/
def lift (k : Bool) : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, height k - 1 / 2]

/-- The moved slab band is the ribbon of the component `k` of `splitPair`. -/
theorem shiftBand_eq_ribbonMap (k : Bool) (z : Circle) (s : I) :
    ((shiftBand SlabUnknotModel.slabBand (lift k)).toFun (z, s) 0,
      (shiftBand SlabUnknotModel.slabBand (lift k)).toFun (z, s) 1,
      (shiftBand SlabUnknotModel.slabBand (lift k)).toFun (z, s) 2) =
      splitPair.ribbonMap (k, z, s) := by
  have h := SlabUnknotModel.bandMap_eq_toFun z s
  simp only [Prod.ext_iff, SlabUnknotModel.liftedUnknot, ContinuousMap.coe_mk, Prod.fst_add,
    Prod.snd_add] at h
  obtain ⟨h0, h1, h2⟩ := h
  simp [Prod.ext_iff, FramedLink.ribbonMap, splitPair, shiftBand, lift,
    SlabUnknotModel.slabBand, h0, h1, h2]
  ring

/-- Both components of `splitPair` have framing number `1`. -/
theorem isFramingNumber_splitPair (k : splitPair.ι) : splitPair.IsFramingNumber k 1 := by
  refine ⟨shiftBand SlabUnknotModel.slabBand (lift k),
    isSelfLinkingNumber_shiftBand _ SlabUnknotModel.isSelfLinkingNumber_slabBand,
    Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(z, ⟨s, hs⟩), (shiftBand_eq_ribbonMap k z ⟨s, hs⟩).symm⟩
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨(z, (s : ℝ)), ⟨mem_univ _, s.2⟩, shiftBand_eq_ribbonMap k z s⟩

/-- The core of the component `k` of `splitPair`: the unit circle at its height. -/
abbrev coreKnot (k : Bool) : ParametrizedKnot := (shiftBand SlabUnknotModel.slabBand (lift k)).core

/-- The core of a component, in coordinates, is the middle of its ribbon. -/
theorem coreKnot_coords (k : Bool) (z : Circle) :
    (coreKnot k z 0, coreKnot k z 1, coreKnot k z 2) =
      splitPair.ribbonMap (k, z, ⟨1 / 2, by norm_num, by norm_num⟩) :=
  shiftBand_eq_ribbonMap k z ⟨1 / 2, by norm_num, by norm_num⟩

/-- The cores are horizontal, at the heights `1/2` and `5/2`. -/
theorem coreKnot_height (k : Bool) (z : Circle) : coreKnot k z 2 = height k := by
  show (lift k + SlabUnknotModel.bandMap (z, 1 / 2)) 2 = _
  simp [lift, SlabUnknotModel.bandMap, SlabUnknotModel.offset]

/-- The two cores have linking number `0`: the flat disk of either stays at its height. -/
theorem isLinkingNumber_coreKnot {j k : Bool} (h : j ≠ k) :
    (coreKnot j).IsLinkingNumber (coreKnot k) 0 := by
  have hh : height j ≠ height k := by cases j <;> cases k <;> simp_all [height] <;> norm_num
  have hdisk : ∀ w, (lift j + SlabUnknotModel.coreDisk.toFun w) 2 = height j := fun w => by
    simp [lift, SlabUnknotModel.coreDisk, SlabUnknotModel.diskMap]
  let D := shiftDisk SlabUnknotModel.slabBand (lift j) SlabUnknotModel.coreDisk
  have hint : D.intersections (coreKnot k) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun w ⟨_, z, hz⟩ => hh <| by
      rw [← hdisk w, ← coreKnot_height k z]
      exact (congrArg (fun x => x 2) hz).symm
  refine ⟨Set.disjoint_left.2 ?_, D, ⟨by rw [hint]; exact finite_empty, by rw [hint]; simp⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact hh ((coreKnot_height j z).symm.trans
      ((congrArg (fun x => x 2) hz').symm.trans (coreKnot_height k z')))
  · rw [ParametrizedKnot.SpanningDisk.intersectionNumber, hint, finsum_mem_empty]

/-- The constant homotopy of the core of a component of `splitPair` stays in its ribbon. -/
theorem coreKnot_homotopy (k : Bool) : ∃ H : C(I × Circle, ℝ × ℝ × ℝ),
    (∀ θ : Circle, H (0, θ) = (coreKnot k θ 0, coreKnot k θ 1, coreKnot k θ 2)) ∧
      (∀ θ : Circle, H (1, θ) = splitPair.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      range H ⊆ range fun p : Circle × I => splitPair.ribbonMap (k, p) := by
  have hb : FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by norm_num [FramedLink.band])
  refine ⟨⟨fun p => splitPair.toFun k (p.2, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩, fun θ => ?_, fun _ => rfl, ?_⟩
  · rw [coreKnot_coords, FramedLink.ribbonMap, hb]; rfl
  · rintro _ ⟨⟨t, θ⟩, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), by simp only [FramedLink.ribbonMap, hb]; rfl⟩

open scoped Classical in
/-- The identity matrix is a linking matrix of the split pair. -/
theorem isLinkingMatrix_splitPair : splitPair.IsLinkingMatrix 1 := by
  refine ⟨fun k => by rw [Matrix.one_apply_eq]; exact isFramingNumber_splitPair k,
    fun j k hjk => ?_⟩
  have hsub : ∀ b : Bool, range (fun θ : Circle =>
      (coreKnot b θ 0, coreKnot b θ 1, coreKnot b θ 2)) ⊆
      range fun p : Circle × I => splitPair.ribbonMap (b, p) := fun b => by
    rintro _ ⟨θ, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), (coreKnot_coords b θ).symm⟩
  refine ⟨coreKnot j, coreKnot k, ?_, hsub j, coreKnot_homotopy j, hsub k, coreKnot_homotopy k⟩
  rw [Matrix.one_apply_ne hjk]
  exact isLinkingNumber_coreKnot hjk

/-- The lower component passes the upper one zero times: the difference of their heights is
negative, off the ray along which linking is counted. -/
theorem lkCount_eq_zero_of_lower_upper {K K' : ParametrizedKnot}
    (hK : range (fun θ : Circle => (K.toFun θ 0, K.toFun θ 1, K.toFun θ 2)) ⊆
      range fun p : Circle × I => splitPair.ribbonMap (false, p))
    (hK' : range (fun θ : Circle => (K'.toFun θ 0, K'.toFun θ 1, K'.toFun θ 2)) ⊆
      range fun p : Circle × I => splitPair.ribbonMap (true, p)) : K.lkCount K' = 0 := by
  have hz : ∀ (b : Bool) (p : Circle × I),
      |(splitPair.ribbonMap (b, p)).2.2 - height b| < 1 / 4 := fun b p => by
    simp only [FramedLink.ribbonMap, splitPair, ContinuousMap.coe_mk, Prod.snd_add,
      add_sub_cancel_right]
    exact abs_height_positiveUnknot_lt _
  refine Linking.isCount_theCount.van _ fun q hq => ?_
  obtain ⟨-, h2, -⟩ := hq
  obtain ⟨p, hp⟩ := hK ⟨Circle.exp (2 * Real.pi * (q.1 : ℝ)), rfl⟩
  obtain ⟨p', hp'⟩ := hK' ⟨Circle.exp (2 * Real.pi * (q.2 : ℝ)), rfl⟩
  have a := abs_lt.1 (hz false p)
  have b := abs_lt.1 (hz true p')
  rw [congrArg (fun x => x.2.2) hp] at a
  rw [congrArg (fun x => x.2.2) hp'] at b
  simp only [ParametrizedKnot.loop, Linking.loopOf, Linking.coords, ContinuousMap.sub_apply,
    ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply,
    ContinuousMap.coe_mk, Prod.fst_sub, Prod.snd_sub, sub_nonneg] at h2
  simp only [height, Bool.false_eq_true, if_false, if_true] at a b
  change (K'.toFun _).ofLp 2 ≤ (K.toFun _).ofLp 2 at h2
  linarith

/-- Every linking matrix of the split pair has `0` between its two components. -/
theorem isLinkingMatrix_splitPair_apply {Λ : Matrix splitPair.ι splitPair.ι ℤ}
    (h : splitPair.IsLinkingMatrix Λ) {j k : splitPair.ι} (hjk : j ≠ k) : Λ j k = 0 := by
  obtain ⟨K, K', ⟨hdisj, D, hT, hn⟩, hK, -, hK', -⟩ := h.2 j k hjk
  have hl : ∀ L : ParametrizedKnot, L.loop 0 = L.loop 1 := fun L => by
    simp [ParametrizedKnot.loop, Linking.loopOf]
  have hzero : K.lkCount K' = 0 := by
    cases j <;> cases k <;> try exact absurd rfl hjk
    · exact lkCount_eq_zero_of_lower_upper hK hK'
    · have hne : ∀ u v, K'.loop u ≠ K.loop v := fun u v e =>
        disjoint_left.1 hdisj ⟨Circle.exp (2 * Real.pi * (v : ℝ)), rfl⟩
          ⟨Circle.exp (2 * Real.pi * (u : ℝ)), Linking.coords_injective e⟩
      exact (Linking.lk_comm _ _ (hl K') (hl K) hne).trans
        (lkCount_eq_zero_of_lower_upper hK' hK)
  rw [← hn]
  exact (Linking.Disk.lkCount_eq_sum K K' hdisj D.toFun D.contDiff' D.boundary' hT).symm.trans
    hzero

end FramedUnlink
