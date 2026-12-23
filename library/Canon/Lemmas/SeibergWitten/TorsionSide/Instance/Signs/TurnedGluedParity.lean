/-
The parity of the fields glued from turned fields.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Neck
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.SeamSlide
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SeamTurn
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TurnedPiece

/-!
# Glued turned fields have the parity of composites

Let outward fields of the pieces of a cut, which are the fields along the ends from height `-1`
on, be turned into the fields of the ends of matched data.  A field glued from the turned fields
is carried by the slide of the seams to a composite of the outward fields, up to segments of
fields without zero: near a middle torus both point out of the nearer piece, or both are
horizontal and, after adding a turn through the second circle, never opposite.  So the parity of
the glued field depends only on the outward fields.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.closedParity_eq_of_isSeamComposite`: the parity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The coefficients of a field are a positive multiple of its direction. -/
private theorem exists_pos_coeff_eq {X : TorusManifold} {e : Fin 3 → X.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : X.Field) {x : X.carrier}
    (hx : u x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, he.coeff i x (u x) = c * direction he u x i := by
  have h0 : 0 < ∑ j, he.coeff j x (u x) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (sum_sq_coeff_ne_zero he hx).symm
  refine ⟨_, Real.sqrt_pos.2 h0, fun i => ?_⟩
  show _ = _ * ((Real.sqrt _)⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 h0).ne', one_mul]

/-- A segment of positive weights and positive multiples of one vector has no zero. -/
private theorem smul_add_smul_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V}
    (hv : v ≠ 0) {c s : ℝ} (hc : 0 < c) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • c • v + s • v ≠ 0 := by
  rw [smul_smul, ← add_smul, smul_ne_zero_iff]
  refine ⟨?_, hv⟩
  rcases hs.2.eq_or_lt with rfl | h1
  · norm_num
  · nlinarith [hs.1, mul_pos (sub_pos.2 h1) hc]

namespace TorusCut

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

namespace Neck

variable (N : C.Neck d)

/-- On a piece a field with the directions of the turned field is a positive multiple of its
image. -/
private theorem exists_pos_apply_pushed (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field} (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) (a : ι) (z : (P a).carrier) :
    ∃ c : ℝ, 0 < c ∧ X (C.pushed d a z) =
      c • mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z ((d a).turnedField (Q a) z) := by
  set v := (d a).turnedField (Q a) with hv
  set x := C.pushed d a z with hx
  obtain ⟨c₁, hc₁, h₁⟩ := exists_pos_coeff_eq N.isFrame X (hX0 x)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_coeff_eq (N.isFrame_piece a) v
    ((d a).turnedField_ne_zero (Q a) z)
  -- the stretched factor does not see a turned field
  have hs : ∀ i, stretchFactor (C.seamRegion d 1) (C.seamHeight d) endProfile i x *
      (N.isFrame_piece a).coeff i z (v z) = (N.isFrame_piece a).coeff i z (v z) := fun i => by
    by_cases hi : i = 2
    · subst hi
      by_cases hxU : x ∈ C.seamRegion d 1
      · obtain ⟨j, u, hu, rfl⟩ := (h.pushed_mem_seamRegion_iff a z).1 hxU
        have hu2 : 2 < u 2 := strictMono_seamPush.lt_iff_lt.1 (by
          rw [seamPush_eq_sub_three (by norm_num) (by norm_num)]
          linarith)
        have hturn : v ((P a).endMap j ((d a).endCoord j) u) =
            (d a).endField ((P a).endMap j ((d a).endCoord j) u) := by
          refine (d a).turnedField_eq (Q a) ?_
          rw [TorusManifold.PreData.turnDepth, max_eq_right ((hQ a).trans (by norm_num)),
            (d a).exhaustion_endMap j (by linarith)]
          linarith
        obtain ⟨c₃, -, h₃⟩ := exists_pos_coeff_eq (N.isFrame_piece a) (d a).endField
          ((d a).isEndField.ne_zero ((P a).endMap j ((d a).endCoord j) u))
        have h0 : (N.isFrame_piece a).coeff 2 _ (v ((P a).endMap j ((d a).endCoord j) u)) = 0 := by
          rw [hturn, h₃, ← N.direction_pushed, N.isRotatedFlatRegion.direction_two _ hxU,
            mul_zero]
        rw [h0, mul_zero]
      · simp [stretchFactor, neckScale, indicator_of_notMem hxU]
    · simp [stretchFactor, hi]
  refine ⟨c₁ / c₂, div_pos hc₁ hc₂, ?_⟩
  have hp : (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (v z) : EuclideanSpace ℝ (Fin 3)) =
      ∑ i, (N.isFrame_piece a).coeff i z (v z) • (N.frame i x : EuclideanSpace ℝ (Fin 3)) := by
    conv_lhs => rw [(N.isFrame_piece a).coeff_sum_eq v (mem_univ z)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, N.mfderiv_pushed a z i]
    exact (smul_smul _ _ _).trans (by rw [mul_comm, hs i])
  refine Eq.trans ?_ (congrArg ((c₁ / c₂) • ·) hp.symm)
  rw [N.isFrame.coeff_sum_eq X (mem_univ x), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, h₁, h₂, congrFun (hdir a z) i, ← mul_assoc, div_mul_cancel₀ _ hc₂.ne']

/-- Such a field is along the first coordinate on the middle tori. -/
private theorem exists_pos_apply_middle (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) (k : Fin C.numSeams)
    {y : Fin 3 → ℝ} (hy : y 2 = 0) :
    ∃ c : ℝ, 0 < c ∧ X (C.seamCollar d k y) =
      c • mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y (Pi.single 0 1) := by
  have hys : y ∈ slab 1 := by simp [mem_slab, hy]
  set x := C.seamCollar d k y with hx
  have hF0 : N.field x ≠ 0 := fun h0 => by
    have h1 := (N.field_seamCollar k y hys).symm.trans h0
    have h2 := ((TorusCut.IsMatched.isTorusCollar_seamCollar k 1).bijective_mfderiv y hys).injective
      (h1.trans (map_zero (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y)).symm)
    exact one_ne_zero (α := ℝ)
      ((Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) (0 : Fin 3) 1).symm.trans (congrFun h2 0))
  have heq : direction N.isFrame X x = direction N.isFrame N.field x := by
    set γ : ℝ → Fin 3 → ℝ := fun t => y + t • Pi.single 2 1
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = y := by simp [γ]
    have hc : ContinuousAt (fun t => C.seamCollar d k (γ t)) 0 :=
      ContinuousAt.comp (by
        rw [hγ0]
        exact ((TorusCut.IsMatched.isTorusCollar_seamCollar k 1).contMDiffAt hys).continuousAt)
        hγ.continuousAt
    have hF : ContinuousAt (direction N.isFrame N.field) (C.seamCollar d k (γ 0)) := by
      rw [hγ0]
      exact (N.isRotatedFlatRegion.contMDiffOn_direction.contMDiffAt
        (N.isRotatedFlatRegion.isOpen.mem_nhds
          (mem_iUnion.2 ⟨k, mem_image_of_mem _ hys⟩))).continuousAt
    have hG : ContinuousAt (direction N.isFrame X) (C.seamCollar d k (γ 0)) :=
      (SeibergWitten.contMDiff_direction N.isFrame X hX hX0).continuous.continuousAt
    have h1 : Tendsto (fun t => direction N.isFrame X (C.seamCollar d k (γ t))) (𝓝[≠] 0)
        (𝓝 (direction N.isFrame X x)) := by
      have := (hG.comp (f := fun t => C.seamCollar d k (γ t)) hc).tendsto
      rw [comp_def] at this
      simp only [hγ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => direction N.isFrame N.field (C.seamCollar d k (γ t))) (𝓝[≠] 0)
        (𝓝 (direction N.isFrame N.field x)) := by
      have := (hF.comp (f := fun t => C.seamCollar d k (γ t)) hc).tendsto
      rw [comp_def] at this
      simp only [hγ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos)] with t ht htI
    have hy2 : γ t 2 = t := by simp [γ, hy]
    obtain ⟨c, u, hu, e⟩ := h.exists_pushed_eq_seamCollar (d := d) k (y := γ t)
      (by rw [hy2]; exact ht)
    rw [← e, hdir, N.direction_pushed]
    have hu2 : 2 ≤ u 2 := strictMono_seamPush.le_iff_le.1 (by
      rw [hu, hy2, seamPush_eq_sub_three (by norm_num) (by norm_num)]
      linarith [abs_lt.2 ⟨htI.1, htI.2⟩])
    have hturn : (d (C.side (k, c)).1).turnedField (Q _)
        ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2) u) =
        (d (C.side (k, c)).1).endField
          ((P _).endMap (C.side (k, c)).2 ((d _).endCoord (C.side (k, c)).2) u) := by
      refine (d _).turnedField_eq (Q _) ?_
      rw [TorusManifold.PreData.turnDepth, max_eq_right ((hQ _).trans (by norm_num)),
        (d _).exhaustion_endMap _ (by linarith)]
      linarith
    simp only [direction, hturn]
  obtain ⟨c₁, hc₁, h₁⟩ := exists_pos_coeff_eq N.isFrame X (hX0 x)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_coeff_eq N.isFrame N.field hF0
  refine ⟨c₁ / c₂, div_pos hc₁ hc₂, ?_⟩
  refine Eq.trans ?_ (congrArg ((c₁ / c₂) • ·) (N.field_seamCollar k y hys))
  rw [← hx, N.isFrame.coeff_sum_eq X (mem_univ x)]
  conv_rhs => rw [N.isFrame.coeff_sum_eq N.field (mem_univ x)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, h₁, h₂, congrFun heq i, ← mul_assoc, div_mul_cancel₀ _ hc₂.ne']

/-- In the coordinates of a seam, within distance four of the middle, such a field points out of
the nearer piece or is a positive multiple of the first coordinate field. -/
private theorem exists_apply_seamCollar (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) (k : Fin C.numSeams)
    {y : Fin 3 → ℝ} (hy : |y 2| ≤ 4) :
    ∃ v : Fin 3 → ℝ, X (C.seamCollar d k y) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y v ∧
      v 2 * y 2 ≤ 0 ∧ (y 2 = 0 → v 2 = 0) ∧
      (v 2 = 0 → ∃ t : ℝ, 0 < t ∧ v = t • Pi.single 0 1) := by
  rcases eq_or_ne (y 2) 0 with hy0 | hy0
  · obtain ⟨c, hc, e⟩ := N.exists_pos_apply_middle h hQ hX hX0 hdir k hy0
    have h2 : (c • (Pi.single 0 1 : Fin 3 → ℝ)) 2 = 0 := by simp
    exact ⟨c • (Pi.single 0 1 : Fin 3 → ℝ), e.trans (map_smul _ _ _).symm,
      by rw [h2, zero_mul], fun _ => h2, fun _ => ⟨c, hc, rfl⟩⟩
  -- a side
  have key : ∀ (c : Bool) (w : Fin 3 → ℝ), w 2 < 0 → -4 ≤ w 2 →
      ∃ v : Fin 3 → ℝ, X (C.sideMap d (k, c) w) =
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) w v ∧
        0 ≤ v 2 ∧ (v 2 = 0 → ∃ t : ℝ, 0 < t ∧ v = t • Pi.single 0 1) := by
    intro c w hw hw4
    set a := (C.side (k, c)).1
    set i := (C.side (k, c)).2
    set E := (P a).endMap i ((d a).endCoord i) with hE
    obtain ⟨s, hs⟩ := exists_seamPush_eq hw
    set u := Function.update w 2 s
    have hu : seamLift u = w := funext fun j => by
      by_cases hj : j = 2
      · subst hj
        simp [u, hs]
      · simp [u, seamLift_apply_of_ne _ hj, Function.update_of_ne hj]
    have hu2 : u 2 = s := Function.update_self _ _ _
    have hs1 : -1 ≤ s := strictMono_seamPush.le_iff_le.1 (by
      rw [hs, seamPush_eq_sub_three (by norm_num) (by norm_num)]
      linarith)
    have hexh : (d a).exhaustion (E u) ≤ max s 0 := by
      rcases lt_or_ge 0 s with h0 | h0
      · rw [hE, (d a).exhaustion_endMap i (by rw [hu2]; exact h0), hu2]
        exact le_max_left _ _
      · refine le_max_of_le_right (not_lt.1 fun hpos => ?_)
        obtain ⟨j, p, hp, e⟩ := ((d a).exhaustion_pos_iff _).1 hpos
        have hcoord := (d a).endCoord_two i u
        obtain ⟨rfl, rfl⟩ := (P a).torusEnd_inj e
        change 0 < (d a).endCoord i u 2 at hp
        rw [hcoord, hu2] at hp
        linarith
    set h₀ : Fin 3 → ℝ := ((d a).endCoord i).symm (Pi.single 2 1)
    have hh2 : h₀ 2 = 1 := by
      have := (d a).endCoord_two i h₀
      rwa [ContinuousLinearEquiv.apply_symm_apply, Pi.single_eq_same, eq_comm] at this
    have hmd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u :=
      (((P a).isTorusCollar_endMap i ((d a).endCoord i) ((d a).endCoord_two i)
        (|u 2| + 1)).contMDiffAt (mem_slab.2 (lt_add_one |u 2|))).mdifferentiableAt (by simp)
    -- the outward field in the coordinates
    have hQu : (Q a).toFun (E u) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u h₀ := by
      have hp : (Q a).bound ≤ (torusCover ((d a).endCoord i u)).2 := by
        show _ ≤ (d a).endCoord i u 2
        rw [(d a).endCoord_two, hu2]
        exact (hQ a).trans hs1
      refine ((Q a).apply_torusEnd i _ hp).trans ?_
      have hA := ((d a).endCoord i).toContinuousLinearMap.hasFDerivAt (x := u)
      have hcomp := (((P a).isLocalDiffeomorph_torusEnd i _).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp u ((contMDiff_torusCover.mdifferentiableAt
          (by simp)).hasMFDerivAt.comp u (hasMFDerivAt_iff_hasFDerivAt.2 hA))
      have hEfun : E = (P a).torusEnd i ∘ torusCover ∘ (d a).endCoord i := rfl
      rw [hEfun]
      refine Eq.trans ?_ (DFunLike.congr_fun hcomp.mfderiv h₀).symm
      show _ = mfderiv endModel (𝓡 3) ((P a).torusEnd i) _ (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel
        torusCover ((d a).endCoord i u) ((d a).endCoord i h₀))
      rw [ContinuousLinearEquiv.apply_symm_apply, mfderiv_torusCover_single_two]
    set θ := Real.smoothTransition ((d a).exhaustion (E u) - TorusManifold.PreData.turnDepth (Q a))
    have hdepth : TorusManifold.PreData.turnDepth (Q a) = 1 :=
      max_eq_right ((hQ a).trans (by norm_num))
    obtain ⟨ρ, hρ, hend⟩ : ∃ ρ : ℝ, 0 < ρ ∧ θ • (d a).endField (E u) =
        θ • ρ • mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u (Pi.single 0 1) := by
      rcases eq_or_ne θ 0 with h0 | h0
      · exact ⟨1, one_pos, by simp [h0]⟩
      have h1 : 1 < s := by
        by_contra hle
        refine h0 (Real.smoothTransition.zero_of_nonpos ?_)
        rw [hdepth, sub_nonpos]
        exact hexh.trans (max_le (not_lt.1 hle) zero_le_one)
      obtain ⟨c₀, hc₀, hce⟩ := exists_pos_coeff_eq (d a).isFrame (d a).endField
        ((d a).isEndField.ne_zero (E u))
      refine ⟨c₀, hc₀, congrArg (θ • ·) ?_⟩
      rw [(d a).mfderiv_endMap i u (by linarith)]
      show _ = c₀ • flatField (d a).isFrame (d a).endField 0 (E u)
      conv_lhs => rw [(d a).isFrame.coeff_sum_eq (d a).endField (mem_univ (E u))]
      have h2 := (d a).direction_two (E u) (by
        rw [hE, (d a).exhaustion_endMap i (by linarith)]
        linarith)
      rw [flatField, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, hce]
      fin_cases l <;> simp [axisTurn, h2]
    obtain ⟨c₁, hc₁, hXu⟩ := N.exists_pos_apply_pushed h hQ hX0 hdir a (E u)
    set w₀ : Fin 3 → ℝ := (1 - θ) • h₀ + (θ * ρ) • Pi.single 0 1
    have hturn : (d a).turnedField (Q a) (E u) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u w₀ := by
      set D := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u
      refine Eq.trans ?_ ((map_add D _ _).trans
        (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).symm
      show (1 - θ) • (Q a).toFun (E u) + θ • (d a).endField (E u) = _
      rw [hend, hQu, smul_smul]
    have hside : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) (seamLift u) :=
      ((C.isLocalDiffeomorph_incl a).mdifferentiable (by simp) _).comp _
        ((((P a).isTorusCollar_endMap i ((d a).endCoord i) ((d a).endCoord_two i)
          (|seamLift u 2| + 1)).contMDiffAt
            (mem_slab.2 (lt_add_one |seamLift u 2|))).mdifferentiableAt (by simp))
    have hL : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) seamLift u :=
      (contDiff_seamLift.differentiable (by simp) u).mdifferentiableAt
    have hpush : ⇑(C.pushed d a) ∘ E = C.sideMap d (k, c) ∘ seamLift :=
      funext fun v => C.pushed_endMap d (k, c) v
    have hpt : C.pushed d a (E u) = C.sideMap d (k, c) w :=
      (congrFun hpush u).trans (congrArg _ hu)
    have hd : (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) (E u) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) E u w₀) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) w
          (fderiv ℝ seamLift u w₀) := by
      have h1 := DFunLike.congr_fun (mfderiv_comp u
        ((C.isLocalDiffeomorph_pushed d a).mdifferentiable (by simp) (E u)) hmd) w₀
      rw [hpush, mfderiv_comp u hside hL, mfderiv_eq_fderiv, hu] at h1
      exact h1.symm
    refine ⟨c₁ • fderiv ℝ seamLift u w₀, ?_, ?_⟩
    · rw [← hpt]
      refine hXu.trans ?_
      rw [hturn]
      refine Eq.trans (congrArg (c₁ • ·) hd) ?_
      exact (map_smul (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.sideMap d (k, c)) w) _ _).symm
    have hlin : ∀ v : Fin 3 → ℝ, fderiv ℝ seamLift u v 2 = deriv seamPush (u 2) * v 2 := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [map_smul, fderiv_seamLift, Fin.sum_univ_three, mul_comm]
    have hv2 : (c₁ • fderiv ℝ seamLift u w₀) 2 = c₁ * (deriv seamPush (u 2) * (1 - θ)) := by
      show c₁ * fderiv ℝ seamLift u w₀ 2 = _
      rw [hlin]
      simp [w₀, hh2]
    have hg := deriv_seamPush_pos (u 2)
    refine ⟨?_, fun h0 => ⟨c₁ * ρ, mul_pos hc₁ hρ, ?_⟩⟩
    · rw [hv2]
      exact mul_nonneg hc₁.le (mul_nonneg hg.le (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    · rw [hv2] at h0
      have hθ : θ = 1 := by
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 hc₁.ne'
        · linarith [(mul_eq_zero.1 h0).resolve_left hg.ne']
      have : fderiv ℝ seamLift u w₀ = ρ • Pi.single 0 1 := by
        simp [w₀, hθ, map_smul, fderiv_seamLift]
      rw [this, smul_smul]
  rcases hy0.lt_or_gt with hy' | hy'
  · obtain ⟨v, hv, hv2, hv0⟩ := key false y hy' (neg_le_of_abs_le hy)
    exact ⟨v, hv, mul_nonpos_of_nonneg_of_nonpos hv2 hy'.le, fun e => absurd e hy'.ne, hv0⟩
  · set F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
      ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
    have hFflip : ⇑F = seamFlip := funext fun v => funext fun j => by
      fin_cases j <;> simp [F, seamFlip]
    obtain ⟨v, hv, hv2, hv0⟩ := key true (seamFlip y) (by simpa [seamFlip] using hy')
      (by simp only [seamFlip, Matrix.cons_val]; linarith [le_of_abs_le hy])
    refine ⟨F v, ?_, ?_, fun e => absurd e hy'.ne', fun e => ?_⟩
    · have hcol : C.sideMap d (k, true) = C.seamCollar d k ∘ F := funext fun w => by
        show _ = C.seamCollar d k (F w)
        rw [hFflip, h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]
      have hFy : F (seamFlip y) = y := by rw [hFflip, seamFlip_seamFlip]
      have hk : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) (F (seamFlip y)) :=
        ((TorusCut.IsMatched.isTorusCollar_seamCollar k (|F (seamFlip y) 2| + 1)).contMDiffAt
          (mem_slab.2 (lt_add_one _))).mdifferentiableAt (by simp)
      rw [hcol, comp_apply, mfderiv_comp (seamFlip y) hk F.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, F.fderiv, hFy] at hv
      exact hv
    · rw [hFflip]
      simp only [seamFlip, Matrix.cons_val]
      nlinarith
    · obtain ⟨t, ht, rfl⟩ := hv0 (by simpa [hFflip, seamFlip] using e)
      refine ⟨t, ht, ?_⟩
      rw [map_smul, hFflip]
      congr 1
      funext j
      fin_cases j <;> simp [seamFlip]

/-- The segment from the glued field to the slid composite, below the seams. -/
private theorem segment_incl_ne_zero (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field} (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
    {W : M.Field} (hW : C.IsSeamComposite Q W) (σ : Fin C.numSeams → ℝ)
    {Ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hΨp : ∀ a z, (∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}) →
      Ψ (C.incl a z) = C.pushed d a z) {a : ι} {z : (P a).carrier}
    (hz : ∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • X (Ψ (C.incl a z)) + s • mfderiv (𝓡 3) (𝓡 3) Ψ (C.incl a z)
      (W (C.incl a z) + C.secondPart σ (C.incl a z)) ≠ 0 := by
  have hev : ∀ᶠ z' in 𝓝 z, (Ψ ∘ C.incl a) z' = C.pushed d a z' := by
    have hopen : IsOpen (⋃ i, (P a).torusEnd i '' {p | -1 ≤ p.2})ᶜ :=
      (isClosed_iUnion_of_finite fun i =>
        (P a).isClosed_image_torusEnd_Ici i (-1)).isOpen_compl
    filter_upwards [hopen.mem_nhds (by simpa using hz)] with z' hz'
    exact hΨp a z' (by simpa using hz')
  have hd : (mfderiv (𝓡 3) (𝓡 3) Ψ (C.incl a z) (W (C.incl a z) + C.secondPart σ (C.incl a z)) :
      EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z ((Q a).toFun z) := by
    rw [secondPart_incl h σ a hz, add_zero, hW.apply_incl a z (fun i hm =>
      hz i (image_mono (show {p : Torus × ℝ | -1 < p.2} ⊆ {p | -1 ≤ p.2} from
        fun q (hq : -1 < q.2) => (hq.le : -1 ≤ q.2)) hm))]
    have h2 := DFunLike.congr_fun (mfderiv_comp z
      ((Ψ.contMDiff.mdifferentiableAt (by simp)) : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ (C.incl a z))
      ((C.isLocalDiffeomorph_incl a z).mdifferentiableAt (by simp))) ((Q a).toFun z)
    rw [EventuallyEq.mfderiv_eq hev] at h2
    exact h2.symm
  have hexh : (d a).exhaustion z ≤ 0 := not_lt.1 fun hpos => by
    obtain ⟨i, p, hp, e⟩ := ((d a).exhaustion_pos_iff z).1 hpos
    exact hz i ⟨p, show -1 ≤ p.2 by linarith, e⟩
  have hturn : (d a).turnedField (Q a) z = (Q a).toFun z := by
    simp [TorusManifold.PreData.turnedField, Real.smoothTransition.zero_of_nonpos
      (by linarith [TorusManifold.PreData.turnDepth_pos (Q a)] :
        (d a).exhaustion z - TorusManifold.PreData.turnDepth (Q a) ≤ 0)]
  obtain ⟨c, hc, e⟩ := N.exists_pos_apply_pushed h hQ hX0 hdir a z
  rw [hΨp a z hz, e, hturn]
  intro h0
  refine smul_add_smul_ne_zero (v := mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z ((Q a).toFun z))
    ?_ hc hs ?_
  · exact fun h1 => (Q a).ne_zero z
      (((C.isLocalDiffeomorph_pushed d a z).mfderivToContinuousLinearEquiv
        (by simp)).injective (h1.trans (map_zero _).symm))
  · exact (congrArg (_ + s • ·) hd.symm).trans h0

/-- The segment from the glued field to the slid composite, near a seam. -/
private theorem segment_seamCollar_ne_zero (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
    {W : M.Field} (hW : C.IsSeamComposite Q W) {σ : Fin C.numSeams → ℝ}
    (hσ0 : ∀ k, σ k ≠ 0 ∧
      0 ≤ σ k * (d (C.side (k, false)).1).endCoord (C.side (k, false)).2 (Pi.single 0 1) 1)
    {Ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hΨc : ∀ k y, Ψ (C.seamCollar d k y) = C.seamCollar d k (slideLift y))
    {k : Fin C.numSeams} {y : Fin 3 → ℝ} (hy : |y 2| ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • X (Ψ (C.seamCollar d k y)) + s • mfderiv (𝓡 3) (𝓡 3) Ψ (C.seamCollar d k y)
      (W (C.seamCollar d k y) + C.secondPart σ (C.seamCollar d k y)) ≠ 0 := by
  set y' := slideLift y with hy'
  have hy4 : |y' 2| ≤ 4 := by
    have hlo := strictMono_seamSlide.monotone (abs_le.1 hy).1
    have hhi := strictMono_seamSlide.monotone (abs_le.1 hy).2
    rw [seamSlide_neg_one] at hlo
    rw [← neg_neg (1 : ℝ), seamSlide_neg, seamSlide_neg_one, neg_neg] at hhi
    rw [hy', slideLift_two, abs_le]
    exact ⟨hlo, hhi⟩
  obtain ⟨v, hv, hv2, hvmid, hv0⟩ := N.exists_apply_seamCollar h hQ hX hX0 hdir k hy4
  obtain ⟨a, B, hB, ha, ha', e⟩ := hW.exists_add_secondPart_eq h σ k hy
  specialize e 1
  rw [one_smul, one_mul] at e
  set A := (d (C.side (k, false)).1).endCoord (C.side (k, false)).2
  set w := A.symm ![B / (2 * Real.pi), σ k * seamBump (y 2) / (2 * Real.pi), a]
  have hcol : ∀ z : Fin 3 → ℝ,
      MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) z := fun z =>
    ((TorusCut.IsMatched.isTorusCollar_seamCollar k (|z 2| + 1)).contMDiffAt
      (mem_slab.2 (lt_add_one _))).mdifferentiableAt (by simp)
  have hd : (mfderiv (𝓡 3) (𝓡 3) Ψ (C.seamCollar d k y)
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y w) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y' (fderiv ℝ slideLift y w) := by
    have h2 := DFunLike.congr_fun (mfderiv_comp y
      ((Ψ.contMDiff.mdifferentiableAt (by simp)) :
        MDifferentiableAt (𝓡 3) (𝓡 3) Ψ (C.seamCollar d k y)) (hcol y)) w
    rw [show ⇑Ψ ∘ C.seamCollar d k = C.seamCollar d k ∘ slideLift from funext (hΨc k),
      mfderiv_comp y (hcol _) (contDiff_slideLift.differentiable (by simp) y).mdifferentiableAt,
      mfderiv_eq_fderiv] at h2
    exact h2.symm
  intro h0
  rw [hΨc, e, hv] at h0
  set D := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (C.seamCollar d k) y'
  have h1 : (1 - s) • v + s • fderiv ℝ slideLift y w = 0 :=
    ((TorusCut.IsMatched.isTorusCollar_seamCollar k (|y' 2| + 1)).bijective_mfderiv y'
      (mem_slab.2 (lt_add_one _))).injective
      (((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).trans
        (((congrArg (_ + s • ·) hd.symm).trans h0).trans (map_zero D).symm))
  have hw2 : w 2 = a := by
    have := (d _).endCoord_two (C.side (k, false)).2 w
    rw [show (d _).endCoord (C.side (k, false)).2 = A from rfl,
      ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  -- both ends of the segment
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at h1
    exact hX0 (C.seamCollar d k y') (by rw [hv, h1]; exact map_zero _)
  rcases hs.2.eq_or_lt with rfl | hs1
  · simp only [sub_self, one_smul, zero_smul, zero_add] at h1
    refine add_secondPart_ne_zero h hW σ 1 (C.seamCollar d k y) ?_
    rw [one_smul, e, (isLocalDiffeomorph_slideLift y).mfderivToContinuousLinearEquiv
      (by simp : (∞ : ℕ∞ω) ≠ 0) |>.injective (a₁ := w) (a₂ := 0)
        ((DFunLike.congr_fun (mfderiv_eq_fderiv (f := slideLift)) w).trans
          (h1.trans (map_zero _).symm))]
    exact map_zero _
  -- no component across
  have h12 := congrFun h1 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fderiv_slideLift_two, hw2,
    Pi.zero_apply] at h12
  have hg := deriv_seamSlide_pos (y 2)
  rw [hy', slideLift_two] at hv2 hvmid
  obtain ⟨hv20, ha0⟩ : v 2 = 0 ∧ a = 0 := by
    rcases eq_or_ne (y 2) 0 with h00 | h00
    · have := hvmid (by rw [h00, seamSlide_zero])
      rw [this, mul_zero, zero_add] at h12
      exact ⟨this, (mul_eq_zero.1 ((mul_eq_zero.1 h12).resolve_left hs0.ne')).resolve_left hg.ne'⟩
    have key : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        (1 - s) * p + s * (deriv seamSlide (y 2) * q) = 0 → p = 0 ∧ q = 0 := fun p q hp hq he => by
      have hp' := mul_nonneg (sub_pos.2 hs1).le hp
      have hq' := mul_nonneg hs0.le (mul_nonneg hg.le hq)
      exact ⟨(mul_eq_zero.1 (le_antisymm (by linarith) hp')).resolve_left (sub_pos.2 hs1).ne',
        (mul_eq_zero.1 ((mul_eq_zero.1 (le_antisymm (by linarith) hq')).resolve_left
          hs0.ne')).resolve_left hg.ne'⟩
    rcases h00.lt_or_gt with h00 | h00
    · have hneg := seamSlide_neg_iff.2 h00
      exact key _ _ (by nlinarith) (by nlinarith) h12
    · have hpos : 0 < seamSlide (y 2) := by
        have := strictMono_seamSlide h00
        rwa [seamSlide_zero] at this
      obtain ⟨e1, e2⟩ := key (-(v 2)) (-a) (by nlinarith) (by nlinarith) (by linarith)
      exact ⟨neg_eq_zero.1 e1, neg_eq_zero.1 e2⟩
  -- the second circle
  obtain ⟨t, ht, rfl⟩ := hv0 hv20
  have hb : seamBump (y 2) = 1 := seamBump.one_of_mem_closedBall (by
    have : |y 2| < 1 / 2 := not_le.1 fun hle => ha' hle ha0
    simpa [seamBump] using this.le)
  rw [fderiv_slideLift, hw2, ha0] at h1
  simp only [mul_zero, zero_smul, add_zero] at h1
  have h11 := congrFun (congrArg A h1) 1
  simp only [w, map_add, map_smul, map_zero, ContinuousLinearEquiv.apply_symm_apply,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul, hb, mul_one] at h11
  obtain ⟨hσne, hσA⟩ := hσ0 k
  have h2π : σ k / (2 * Real.pi) * σ k > 0 := by
    rw [div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.2 hσne) Real.two_pi_pos
  have hzero : σ k * ((1 - s) * (t * A (Pi.single 0 1) 1) + s * (σ k / (2 * Real.pi))) = 0 := by
    rw [h11, mul_zero]
  nlinarith [mul_pos hs0 h2π, mul_nonneg (mul_nonneg (sub_pos.2 hs1).le ht.le) hσA]

/-- **The parity of a field glued from turned fields** is that of any composite of the outward
fields, whatever the data and the necks. -/
theorem closedParity_eq_of_isSeamComposite (h : C.IsMatched d r) {Q : ∀ a, (P a).OutwardField}
    (hQ : ∀ a, (Q a).bound ≤ -1) {X : M.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hX0 : ∀ x, X x ≠ 0)
    (hdir : ∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z)
    {W : M.Field} (hW : C.IsSeamComposite Q W) :
    M.closedParity X = M.closedParity W := by
  obtain ⟨Ψ, hΨ, hΨc, hΨp⟩ := h.exists_seamSlide
  set σ : Fin C.numSeams → ℝ := fun k =>
    if (d (C.side (k, false)).1).endCoord (C.side (k, false)).2 (Pi.single 0 1) 1 < 0 then -1
      else 1 with hσ
  have hσ0 : ∀ k, σ k ≠ 0 ∧
      0 ≤ σ k * (d (C.side (k, false)).1).endCoord (C.side (k, false)).2 (Pi.single 0 1) 1 :=
    fun k => by
      simp only [hσ]
      split_ifs with hneg
      · exact ⟨by norm_num, by linarith⟩
      · exact ⟨by norm_num, by linarith⟩
  have hV0 : ∀ (s : ℝ) x, W x + s • C.secondPart σ x ≠ 0 :=
    add_secondPart_ne_zero h hW σ
  have hVs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, W x + C.secondPart σ x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    hW.contMDiff.add_section (C.contMDiff_secondPart σ)
  have h1 : M.closedParity W = M.closedParity fun x => W x + C.secondPart σ x :=
    TorusManifold.closedParity_eq_of_segment W (fun x => W x + C.secondPart σ x) hW.contMDiff
      hVs fun s x => by
        rw [show (1 - s) • W x + s • (W x + C.secondPart σ x) = W x + s • C.secondPart σ x by
          module]
        exact hV0 s x
  rw [h1, ← TorusManifold.closedParity_pushField Ψ hΨ fun x => W x + C.secondPart σ x]
  refine TorusManifold.closedParity_eq_of_segment_Icc X _ hX
    (TorusManifold.contMDiff_pushField Ψ hVs) fun s hs x => ?_
  obtain ⟨x, rfl⟩ := Ψ.surjective x
  show (1 - s) • X (Ψ x) +
    s • TorusManifold.pushField Ψ (fun x => W x + C.secondPart σ x) (Ψ x) ≠ 0
  rw [TorusManifold.pushField_apply]
  rcases h.exists_low_or_seamCollar x with ⟨a, z, hz, rfl⟩ | ⟨k, y, hy, rfl⟩
  · exact N.segment_incl_ne_zero h hQ hX0 hdir hW σ hΨp hz hs
  · exact N.segment_seamCollar_ne_zero h hQ hX hX0 hdir hW hσ0 hΨc hy hs

end Neck

end TorusCut

end SeibergWitten.TorsionSide

end
