/-
Small circles beside a tangle in a thickened surface have one class.
-/
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Manifold3.FlatCrossing.Basic
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.RefinedNotions.CrossingCurl.Moves
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Small circles beside a tangle

A map of the unit ball beside a tangle carries the flat unit circle, with the vertical field, to a
closed curve beside the tangle. Where the complement of the tangle is connected, all these curves
have one class: the map may be shrunk, replaced by its differential and moved.

## Main definitions

* `RefinedNotions.CrossingCurl.ring`: the flat unit circle, of period one.
* `RefinedNotions.CrossingCurl.IsBallBeside F L h`: the map `h` embeds the unit ball beside `L`.
* `RefinedNotions.CrossingCurl.addRing L h`: the curves with the image of the circle added.

## Main results

* `RefinedNotions.CrossingCurl.mk_addRing_eq`: **all small circles beside a tangle have one class**.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open Function Homfly Knot.BallCurve Metric Set
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F Qin Qout : Set ℂ} {L : FramedCurves}

/-! ### The flat circle -/

/-- The flat unit circle, of period one. -/
def ring (t : ℝ) : R3 :=
  vec (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) 0

theorem contDiff_ring : ContDiff ℝ ∞ ring := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  exact contDiff_vec (Real.contDiff_cos.comp h) (Real.contDiff_sin.comp h) contDiff_const

theorem periodic_ring : Periodic ring 1 := fun t => by
  simp only [ring, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem norm_ring (t : ℝ) : ‖ring t‖ = 1 := by
  have h := norm_sq_vec (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) 0
  rw [Real.cos_sq_add_sin_sq, zero_pow two_ne_zero, add_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem ring_mem (t : ℝ) : ring t ∈ closedBall (0 : R3) 1 := by
  rw [mem_closedBall_zero_iff, norm_ring]

theorem ring_inj {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : ring t = ring t') : t = t' := by
  obtain ⟨h0, h1, -⟩ := vec_eq_iff.1 h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  have h2 : t - t' = k := by
    have := Real.pi_pos
    have h3 : 2 * Real.pi * (t - t' - k) = 0 := by linear_combination hk
    linarith [(mul_eq_zero.1 h3).resolve_left (by positivity)]
  have h4 : (-1 : ℝ) < k := by linarith [ht.1, ht'.2]
  have h5 : (k : ℝ) < 1 := by linarith [ht.2, ht'.1]
  norm_cast at h4 h5
  obtain rfl : k = 0 := by omega
  simpa [sub_eq_zero] using h2

theorem deriv_ring (t : ℝ) : deriv ring t = vec (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))
    (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) 0 := by
  have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact (hasDerivAt_vec h.cos h.sin (hasDerivAt_const t (0 : ℝ))).deriv

/-- A field that is the vertical turned about the circle is transverse to it. -/
theorem indep_ring (t α : ℝ) :
    LinearIndependent ℝ ![deriv ring t, Real.cos α • vertical + Real.sin α • ring t] := by
  rw [LinearIndependent.pair_iff, deriv_ring]
  intro a b h
  have e0 := congrArg (fun p : R3 => p 0) h
  have e1 := congrArg (fun p : R3 => p 1) h
  have e2 := congrArg (fun p : R3 => p 2) h
  simp [ring, vertical, -mul_eq_zero] at e0 e1 e2
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hα := Real.sin_sq_add_cos_sq α
  have hπ := Real.pi_pos
  have ha : a * (2 * Real.pi) = 0 := by
    linear_combination Real.cos (2 * Real.pi * t) * e1 - Real.sin (2 * Real.pi * t) * e0 -
      a * (2 * Real.pi) * hs
  have ha' : a = 0 := (mul_eq_zero.1 ha).resolve_right (by positivity)
  subst ha'
  refine ⟨rfl, ?_⟩
  have h3 : b * Real.sin α = 0 := by
    linear_combination Real.cos (2 * Real.pi * t) * e0 + Real.sin (2 * Real.pi * t) * e1 -
      b * Real.sin α * hs
  linear_combination Real.sin α * h3 + Real.cos α * e2 - b * hα

/-! ### Closed curves in a ball -/

/-- A closed curve in a region that is embedded beside a tangle. -/
theorem isBeside_comp {h : R3 → R3} {S : Set R3} (hh : ContDiff ℝ ∞ h) (hinj : InjOn h S)
    (hd : ∀ x ∈ S, Injective (fderiv ℝ h x)) {c ν : ℝ → R3} (hc : ContDiff ℝ ∞ c)
    (hν : ContDiff ℝ ∞ ν) (hc1 : Periodic c 1) (hν1 : Periodic ν 1)
    (hci : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, c t = c t' → t = t')
    (hi : ∀ t, LinearIndependent ℝ ![deriv c t, ν t]) (hS : ∀ t, c t ∈ S)
    (hm : ∀ t, h (c t) ∈ thickening F \ curveSet L) :
    IsBeside F L (h ∘ c) fun t => fderiv ℝ h (c t) (ν t) where
  contDiff := hh.comp hc
  contDiff_field := ((hh.fderiv_right (by simp)).comp hc).clm_apply hν
  periodic := hc1.comp h
  periodic_field t := by simp only [hc1 t, hν1 t]
  inj t ht t' ht' e := hci t ht t' ht' (hinj (hS t) (hS t') e)
  indep t := by
    rw [((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt).deriv]
    refine LinearIndependent.pair_iff.2 fun a b e => LinearIndependent.pair_iff.1 (hi t) a b ?_
    exact hd _ (hS t) (by rw [map_add, map_smul, map_smul, map_zero]; exact e)
  mem := hm

/-- The map `h` embeds the unit ball beside the curves `L`. -/
structure IsBallBeside (F : Set ℂ) (L : FramedCurves) (h : R3 → R3) : Prop where
  contDiff : ContDiff ℝ ∞ h
  injOn : InjOn h (closedBall 0 1)
  injective_fderiv : ∀ x ∈ closedBall (0 : R3) 1, Injective (fderiv ℝ h x)
  mem : ∀ x ∈ closedBall (0 : R3) 1, h x ∈ thickening F \ curveSet L

/-- The curves with the image of the flat circle under `h`. -/
def addRing (L : FramedCurves) (h : R3 → R3) : FramedCurves :=
  addCurve L (h ∘ ring) fun t => fderiv ℝ h (ring t) vertical

theorem IsBallBeside.isBeside {h : R3 → R3} (hh : IsBallBeside F L h) :
    IsBeside F L (h ∘ ring) fun t => fderiv ℝ h (ring t) vertical :=
  isBeside_comp hh.contDiff hh.injOn hh.injective_fderiv contDiff_ring contDiff_const periodic_ring
    (fun _ => rfl) (fun _ ht _ ht' => ring_inj ht ht')
    (fun t => by simpa using indep_ring t 0) ring_mem fun t => hh.mem _ (ring_mem t)

theorem IsBallBeside.isSurfaceTangle {h : R3 → R3} (hh : IsBallBeside F L h)
    (hL : IsSurfaceTangle F Qin Qout L) : IsSurfaceTangle F Qin Qout (addRing L h) :=
  isSurfaceTangle_addCurve hL hh.isBeside

/-- A moving ball carries the circle along. -/
theorem mk_addRing_eq_of_family (hL : IsSurfaceTangle F Qin Qout L) {h : ℝ → R3 → R3}
    (hh : ContDiff ℝ ∞ fun q : ℝ × R3 => h q.1 q.2)
    (H : ∀ u ∈ Icc (0 : ℝ) 1, IsBallBeside F L (h u))
    (h0 : IsSurfaceTangle F Qin Qout (addRing L (h 0)))
    (h1 : IsSurfaceTangle F Qin Qout (addRing L (h 1))) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h0⟩ = Quot.mk _ ⟨_, h1⟩ := by
  refine mk_addCurve_eq hL (C := fun u => h u ∘ ring)
    (W := fun u t => fderiv ℝ (h u) (ring t) vertical)
    (hh.comp (contDiff_fst.prodMk (contDiff_ring.comp contDiff_snd))) ?_
    (fun u hu => (H u hu).isBeside) h0 h1
  refine ContDiff.clm_apply (ContDiff.fderiv (f := fun p : ℝ × ℝ => h p.1) (m := ∞) ?_
    (contDiff_ring.comp contDiff_snd) le_rfl) contDiff_const
  exact hh.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

/-! ### Affine balls -/

/-- The linear maps of space that preserve the orientation form a connected set. -/
theorem isPreconnected_det_pos : IsPreconnected {B : R3 →L[ℝ] R3 | 0 < B.det} := by
  let l : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] R3 →L[ℝ] R3 :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hl : ∀ M, (l M).det = M.det := fun M => by
    show LinearMap.det ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M : R3 →L[ℝ] R3) :
      R3 →ₗ[ℝ] R3) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact LinearMap.det_toLin (PiLp.basisFun 2 ℝ (Fin 3)) M
  have h : {B : R3 →L[ℝ] R3 | 0 < B.det} = l '' Matrix.DetPos (Fin 3) := by
    ext B
    constructor
    · intro hB
      obtain ⟨M, rfl⟩ := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).surjective B
      exact ⟨M, (hB : 0 < (l M).det).trans_eq (hl M), rfl⟩
    · rintro ⟨M, hM, rfl⟩
      exact (hM : 0 < M.det).trans_eq (hl M).symm
  rw [h]
  exact Matrix.isPathConnected_detPos.isConnected.isPreconnected.image _
    l.continuous_of_finiteDimensional.continuousOn

theorem injective_of_det_pos {B : R3 →L[ℝ] R3} (h : 0 < B.det) : Injective B :=
  (B.toContinuousLinearEquivOfDetNeZero h.ne').injective

/-- The affine balls that are small against the distance from the tangle and from the ends of the
surface. -/
def smallBalls (F : Set ℂ) (L : FramedCurves) : Set (R3 × (R3 →L[ℝ] R3)) :=
  {q | 0 < q.2.det ∧ ‖q.2‖ < infDist q.1 (curveSet L ∪ (thickening F)ᶜ)}

theorem isOpen_smallBalls (F : Set ℂ) (L : FramedCurves) : IsOpen (smallBalls F L) :=
  (isOpen_lt continuous_const (ContinuousLinearMap.continuous_det.comp continuous_snd)).inter
    (isOpen_lt continuous_snd.norm ((continuous_infDist_pt _).comp continuous_fst))

/-- Such a ball lies beside the tangle. -/
theorem isBallBeside_of_mem {q : R3 × (R3 →L[ℝ] R3)} (hq : q ∈ smallBalls F L) :
    IsBallBeside F L fun x => q.1 + q.2 x where
  contDiff := contDiff_const.add q.2.contDiff
  injOn _ _ _ _ e := injective_of_det_pos hq.1 (add_left_cancel e)
  injective_fderiv x _ := by
    rw [fderiv_const_add, q.2.fderiv]
    exact injective_of_det_pos hq.1
  mem x hx := by
    have h1 : q.1 + q.2 x ∉ curveSet L ∪ (thickening F)ᶜ := fun h => by
      have h2 : infDist q.1 (curveSet L ∪ (thickening F)ᶜ) ≤ dist q.1 (q.1 + q.2 x) :=
        infDist_le_dist_of_mem h
      rw [dist_self_add_right] at h2
      exact ((h2.trans (q.2.le_of_opNorm_le_of_le le_rfl (mem_closedBall_zero_iff.1 hx))).trans_eq
        (mul_one _)).not_gt hq.2
    exact ⟨not_not.1 fun h => h1 (Or.inr h), fun h => h1 (Or.inl h)⟩

/-- The small affine balls form a connected set if the complement of the tangle does. -/
theorem isPreconnected_smallBalls (hL : IsSurfaceTangle F Qin Qout L)
    (hne : (curveSet L ∪ (thickening F)ᶜ).Nonempty)
    (hU : IsPreconnected (thickening F \ curveSet L)) :
    IsPreconnected (smallBalls F L) := by
  set K := curveSet L ∪ (thickening F)ᶜ with hK
  have hKc : IsClosed K :=
    (isCompact_curveSet hL).isClosed.union (isOpen_thickening F).isClosed_compl
  have hpos : ∀ p, 0 < infDist p K ↔ p ∈ thickening F \ curveSet L := fun p => by
    rw [← hKc.notMem_iff_infDist_pos hne, hK, mem_union, mem_compl_iff, mem_sdiff]
    tauto
  have hn : ∀ B : R3 →L[ℝ] R3, 0 < B.det → ‖B‖ ≠ 0 := fun B hB h => by
    rw [norm_eq_zero.1 h] at hB
    have : (0 : R3 →L[ℝ] R3).det = 0 := by
      show LinearMap.det (0 : R3 →ₗ[ℝ] R3) = 0
      simp
    exact hB.ne' this
  let Φ : R3 × (R3 →L[ℝ] R3) × ℝ → R3 × (R3 →L[ℝ] R3) :=
    fun q => (q.1, (q.2.2 * infDist q.1 K / ‖q.2.1‖) • q.2.1)
  have h : smallBalls F L = Φ '' ((thickening F \ curveSet L) ×ˢ
      ({B : R3 →L[ℝ] R3 | 0 < B.det} ×ˢ Ioo (0 : ℝ) 1)) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (norm_nonneg q.2).trans_lt h2
      have h4 := hn _ h1
      refine ⟨(q.1, q.2, ‖q.2‖ / infDist q.1 K), ⟨(hpos _).1 h3, h1, by positivity,
        (div_lt_one h3).2 h2⟩, Prod.ext rfl ?_⟩
      show (‖q.2‖ / infDist q.1 K * infDist q.1 K / ‖q.2‖) • q.2 = q.2
      rw [div_mul_cancel₀ _ h3.ne', div_self h4, one_smul]
    · rintro ⟨⟨p, B, s⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
      have h5 := (hpos p).2 h1
      have h6 := hn B h2
      have h7 : 0 < s * infDist p K / ‖B‖ := by
        have := (norm_nonneg B).lt_of_ne' h6
        positivity
      refine ⟨?_, ?_⟩
      · show 0 < LinearMap.det ((s * infDist p K / ‖B‖) • (B : R3 →ₗ[ℝ] R3))
        rw [LinearMap.det_smul]
        exact mul_pos (pow_pos h7 _) h2
      · show ‖(s * infDist p K / ‖B‖) • B‖ < infDist p K
        rw [norm_smul, Real.norm_of_nonneg h7.le, div_mul_cancel₀ _ h6]
        exact mul_lt_of_lt_one_left h5 h4
  rw [h]
  refine (hU.prod (isPreconnected_det_pos.prod isPreconnected_Ioo)).image _ ?_
  refine continuousOn_fst.prodMk (ContinuousOn.smul (ContinuousOn.div ?_ ?_ fun q hq =>
    hn _ hq.2.1) ?_)
  · exact ((continuous_snd.comp continuous_snd).mul
      ((continuous_infDist_pt K).comp continuous_fst)).continuousOn
  · exact (continuous_fst.comp continuous_snd).norm.continuousOn
  · exact (continuous_fst.comp continuous_snd).continuousOn

/-- The circles of all small affine balls have one class. -/
theorem mk_addRing_eq_of_mem (hL : IsSurfaceTangle F Qin Qout L)
    (hne : (curveSet L ∪ (thickening F)ᶜ).Nonempty)
    (hU : IsPreconnected (thickening F \ curveSet L))
    {q q' : R3 × (R3 →L[ℝ] R3)} (hq : q ∈ smallBalls F L) (hq' : q' ∈ smallBalls F L)
    (h : IsSurfaceTangle F Qin Qout (addRing L fun x => q.1 + q.2 x))
    (h' : IsSurfaceTangle F Qin Qout (addRing L fun x => q'.1 + q'.2 x)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h⟩ = Quot.mk _ ⟨_, h'⟩ := by
  classical
  let _ : TopologicalSpace (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout))) := ⊥
  have : DiscreteTopology (Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout))) := ⟨rfl⟩
  let f : R3 × (R3 →L[ℝ] R3) → Quot (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) :=
    fun q => if h : IsSurfaceTangle F Qin Qout (addRing L fun x => q.1 + q.2 x) then
      Quot.mk _ ⟨_, h⟩ else Quot.mk _ ⟨L, hL⟩
  have hf : ∀ {q} (h : IsSurfaceTangle F Qin Qout (addRing L fun x => q.1 + q.2 x)),
      f q = Quot.mk _ ⟨_, h⟩ := fun h => dif_pos h
  rw [← hf h, ← hf h']
  refine (isPreconnected_smallBalls hL hne hU).constant (fun q hq => ?_) hq hq'
  obtain ⟨ε, hε, hs⟩ := isOpen_iff.1 (isOpen_smallBalls F L) q hq
  refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := f q)).congr ?_)
  filter_upwards [ball_mem_nhds q hε] with r hr
  let w : ℝ → R3 × (R3 →L[ℝ] R3) := fun u => (q.1 + u • (r.1 - q.1), q.2 + u • (r.2 - q.2))
  have hB := fun u hu => isBallBeside_of_mem (q := w u)
    (hs ((convex_ball q ε).add_smul_sub_mem (mem_ball_self hε) hr hu))
  have e := mk_addRing_eq_of_family hL (h := fun u x => (w u).1 + (w u).2 x) ?_ hB
    ((hB 0 ⟨le_rfl, zero_le_one⟩).isSurfaceTangle hL)
    ((hB 1 ⟨zero_le_one, le_rfl⟩).isSurfaceTangle hL)
  · have h0 : w 0 = q := Prod.ext (by simp [w]) (ContinuousLinearMap.ext fun x => by simp [w])
    have h1 : w 1 = r := Prod.ext (by simp [w]) (ContinuousLinearMap.ext fun x => by simp [w])
    rwa [← hf, ← hf, h0, h1] at e
  · exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).clm_apply contDiff_snd)

/-! ### Any ball -/

/-- A map whose derivative on the unit ball is near an invertible linear map embeds the ball. -/
theorem isBallBeside_of_norm_fderiv_sub_le {h : R3 → R3} (hh : ContDiff ℝ ∞ h)
    {A : R3 →L[ℝ] R3} {c : ℝ} (hc : 0 < c) (hA : ∀ v, c * ‖v‖ ≤ ‖A v‖)
    (hd : ∀ x ∈ closedBall (0 : R3) 1, ‖fderiv ℝ h x - A‖ ≤ c / 2)
    (hm : ∀ x ∈ closedBall (0 : R3) 1, h x ∈ thickening F \ curveSet L) : IsBallBeside F L h where
  contDiff := hh
  injOn x hx y hy e := by
    have h1 := (convex_closedBall (0 : R3) 1).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hh.differentiable (by simp) z) hd hx hy
    rw [e, sub_self, zero_sub, norm_neg] at h1
    have h2 := hA (y - x)
    have h3 : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm
  injective_fderiv x hx := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 := (fderiv ℝ h x - A).le_of_opNorm_le (hd x hx) v
    rw [sub_apply, hv, zero_sub, norm_neg] at h1
    have h2 := hA v
    have h3 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.1 h3
  mem := hm

/-- The circle of a ball is that of a small affine ball. -/
theorem exists_mem_smallBalls (hL : IsSurfaceTangle F Qin Qout L)
    (hne : (curveSet L ∪ (thickening F)ᶜ).Nonempty) {φ : R3 → R3} (hφ : IsBallBeside F L φ)
    (h0 : 0 < (fderiv ℝ φ 0).det) (h : IsSurfaceTangle F Qin Qout (addRing L φ)) :
    ∃ q ∈ smallBalls F L, ∃ h' : IsSurfaceTangle F Qin Qout (addRing L fun x => q.1 + q.2 x),
      Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h⟩ = Quot.mk _ ⟨_, h'⟩ := by
  set A := fderiv ℝ φ 0 with hA
  have hz : (0 : R3) ∈ closedBall (0 : R3) 1 := mem_closedBall_self zero_le_one
  obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖A v‖ := by
    let e := A.toContinuousLinearEquivOfDetNeZero h0.ne'
    refine ⟨(‖(e.symm : R3 →L[ℝ] R3)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have h1 := (e.symm : R3 →L[ℝ] R3).le_opNorm (A v)
    have h2 : (e.symm : R3 →L[ℝ] R3) (A v) = v := e.symm_apply_apply v
    rw [h2] at h1
    nlinarith [norm_nonneg (A v)]
  have hopen : IsOpen (thickening F \ curveSet L) :=
    (isOpen_thickening F).sdiff (isCompact_curveSet hL).isClosed
  obtain ⟨ε, hε, hεs⟩ := isOpen_iff.1 hopen _ (hφ.mem 0 hz)
  have hcont : Continuous (fderiv ℝ φ) := hφ.contDiff.continuous_fderiv (by simp)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (hcont.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (fderiv ℝ φ 0) (half_pos hc)))
    (hφ.contDiff.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ 0) hε)))
  have hKc : IsClosed (curveSet L ∪ (thickening F)ᶜ) :=
    (isCompact_curveSet hL).isClosed.union (isOpen_thickening F).isClosed_compl
  have hK : 0 < infDist (φ 0) (curveSet L ∪ (thickening F)ᶜ) := by
    rw [← hKc.notMem_iff_infDist_pos hne, mem_union, mem_compl_iff]
    have := hφ.mem 0 hz
    rw [mem_sdiff] at this
    tauto
  -- a small radius
  obtain ⟨r, hr, hr1, hrρ, hrε, hrK⟩ : ∃ r > 0, r ≤ 1 ∧ r < ρ ∧ r * ‖A‖ < ε ∧
      r * ‖A‖ < infDist (φ 0) (curveSet L ∪ (thickening F)ᶜ) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ r < ρ ∧ r * ‖A‖ < ε ∧
        r * ‖A‖ < infDist (φ 0) (curveSet L ∪ (thickening F)ᶜ) := by
      have h2 : Filter.Tendsto (fun r : ℝ => r * ‖A‖) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun r : ℝ => r * ‖A‖ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h3 : Filter.Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      exact (h3.eventually (ge_mem_nhds one_pos)).and ((h3.eventually (gt_mem_nhds hρ)).and
        ((h2.eventually (gt_mem_nhds hε)).and (h2.eventually (gt_mem_nhds hK))))
    obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, h3, h2⟩
  have hx : ∀ x ∈ closedBall (0 : R3) 1, r • x ∈ ball (0 : R3) ρ := fun x hx => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [mem_closedBall_zero_iff.1 hx, norm_nonneg x]
  -- the ball shrinks
  have hs : ∀ s : ℝ, 0 < s → s ≤ 1 → IsBallBeside F L fun x => φ (s • x) := fun s hs hs1 => by
    have hb : ∀ x ∈ closedBall (0 : R3) 1, s • x ∈ closedBall (0 : R3) 1 := fun x hx => by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_one₀ hs1 (norm_nonneg x) hx
    refine ⟨hφ.contDiff.comp (contDiff_id.const_smul s), fun x hx y hy e =>
      smul_right_injective R3 hs.ne' (hφ.injOn (hb x hx) (hb y hy) e), fun x hx => ?_,
      fun x hx => hφ.mem _ (hb x hx)⟩
    rw [fderiv_comp_smul]
    exact fun v w hvw => hφ.injective_fderiv _ (hb x hx) (smul_right_injective R3 hs.ne' hvw)
  have h1 := mk_addRing_eq_of_family hL (h := fun u x => φ ((1 - u + u * r) • x))
    (hφ.contDiff.comp (((contDiff_const.sub contDiff_fst).add
      (contDiff_fst.mul contDiff_const)).smul contDiff_snd))
    (fun u hu => hs _ (by nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hr1)])
      (by nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hr1)]))
    (by simpa using h) (by simpa using (hs r hr hr1).isSurfaceTangle hL)
  -- the small ball becomes affine
  have hq : ((φ 0, r • A) : R3 × (R3 →L[ℝ] R3)) ∈ smallBalls F L := by
    refine ⟨?_, ?_⟩
    · show 0 < LinearMap.det (r • (A : R3 →ₗ[ℝ] R3))
      rw [LinearMap.det_smul]
      exact mul_pos (pow_pos hr _) h0
    · show ‖r • A‖ < _
      rwa [norm_smul, Real.norm_of_nonneg hr.le]
  let g : ℝ → R3 → R3 := fun u x => φ (r • x) + u • (φ 0 + r • A x - φ (r • x))
  have hg : ContDiff ℝ ∞ fun q : ℝ × R3 => g q.1 q.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × R3 => φ (r • q.2) :=
      hφ.contDiff.comp (contDiff_snd.const_smul r)
    exact h2.add (contDiff_fst.smul ((contDiff_const.add
      ((A.contDiff.comp contDiff_snd).const_smul r)).sub h2))
  have hgB : ∀ u ∈ Icc (0 : ℝ) 1, IsBallBeside F L (g u) := fun u hu => by
    refine isBallBeside_of_norm_fderiv_sub_le (A := r • A) (c := r * c)
      (hg.comp (contDiff_const.prodMk contDiff_id)) (mul_pos hr hc) (fun v => ?_) (fun x hx' => ?_)
      fun x hx' => hεs ?_
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcA v) hr.le
    · have h2 : HasFDerivAt (fun x => φ (r • x)) (r • fderiv ℝ φ (r • x)) x := by
        rw [← fderiv_comp_smul]
        exact ((hφ.contDiff.comp (contDiff_id.const_smul r)).differentiable (by simp) x).hasFDerivAt
      have h3 : HasFDerivAt (g u) (r • fderiv ℝ φ (r • x) +
          u • (r • A - r • fderiv ℝ φ (r • x))) x :=
        h2.add (((A.hasFDerivAt.const_smul r).const_add (φ 0)).sub h2 |>.const_smul u)
      rw [h3.fderiv, show r • fderiv ℝ φ (r • x) + u • (r • A - r • fderiv ℝ φ (r • x)) - r • A =
        ((1 - u) * r) • (fderiv ℝ φ (r • x) - A) by module, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hr.le)]
      have h4 : ‖fderiv ℝ φ (r • x) - A‖ ≤ c / 2 := mem_closedBall_iff_norm.1 (hρs (hx x hx')).1
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sub_nonneg.2 hu.2) hr.le)
      nlinarith [mul_nonneg hu.1 (mul_pos hr hc).le]
    · refine (convex_ball (φ 0) ε).add_smul_sub_mem (hρs (hx x hx')).2 ?_ hu
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      have h2 := A.le_opNorm x
      have h3 := mem_closedBall_zero_iff.1 hx'
      nlinarith [norm_nonneg A, norm_nonneg x, mul_le_mul_of_nonneg_left h3 (norm_nonneg A)]
  have h2 := mk_addRing_eq_of_family hL hg hgB ((hgB 0 ⟨le_rfl, zero_le_one⟩).isSurfaceTangle hL)
    ((hgB 1 ⟨zero_le_one, le_rfl⟩).isSurfaceTangle hL)
  refine ⟨_, hq, (isBallBeside_of_mem hq).isSurfaceTangle hL, ?_⟩
  have e0 : g 0 = fun x => φ (r • x) := funext fun x => by simp [g]
  have e1 : g 1 = fun x => φ 0 + (r • A) x := funext fun x => by simp [g]
  simp only [e0, e1] at h2
  simp only [sub_zero, zero_mul, add_zero, one_smul, sub_self, one_mul, zero_add] at h1
  exact h1.trans h2

/-- **All small circles beside a tangle have one class** where the complement of the tangle is
connected. -/
theorem mk_addRing_eq (hL : IsSurfaceTangle F Qin Qout L)
    (hne : (curveSet L ∪ (thickening F)ᶜ).Nonempty)
    (hU : IsPreconnected (thickening F \ curveSet L))
    {φ φ' : R3 → R3} (hφ : IsBallBeside F L φ) (h0 : 0 < (fderiv ℝ φ 0).det)
    (hφ' : IsBallBeside F L φ') (h0' : 0 < (fderiv ℝ φ' 0).det)
    (h : IsSurfaceTangle F Qin Qout (addRing L φ))
    (h' : IsSurfaceTangle F Qin Qout (addRing L φ')) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F Qin Qout)) ⟨_, h⟩ = Quot.mk _ ⟨_, h'⟩ := by
  obtain ⟨q, hq, h1, e⟩ := exists_mem_smallBalls hL hne hφ h0 h
  obtain ⟨q', hq', h1', e'⟩ := exists_mem_smallBalls hL hne hφ' h0' h'
  rw [e, e']
  exact mk_addRing_eq_of_mem hL hne hU hq hq' h1 h1'

end RefinedNotions.CrossingCurl
