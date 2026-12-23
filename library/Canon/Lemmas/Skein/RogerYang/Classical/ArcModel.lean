/-
The vectors at the ends of a lifted arc and the value of a band between two punctures.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Skein.RogerYang.Classical.Point
import Canon.Lemmas.Skein.RogerYang.Classical.SpinGroup
import Canon.Skein.BoundaryTangle

/-!
# End vectors and the values of arcs

At a puncture `v` an arc has a frame: its velocity, which is a horizontal direction of angle `θ`
plus a slope, and the vertical framing.  A model of the end at `v` is a complex coordinate of the
chart at `v`, positive for the immersion, a lift of its exponential disc, and a vector of the
horocycle at the cusp of the lift such that one turn is minus the unit shear, so this turn sends
the vector to its opposite.  One turn of `θ` changes both the lift and the sign of
the curve of frames from the angle `0` to the angle `θ`, so the vector of the lift times this sign
is determined by the lifted arc alone: this is its end vector.  The value of an arc is the sign of
the curve of frames of its band times the determinant of its two end vectors.

## Main definitions

* `Skein.RogerYang.Classical.punctureFrame`, `punctureSign`: frames at a puncture and their sign.
* `Skein.RogerYang.Classical.EndModel`: the models of the ends.
* `Skein.RogerYang.Classical.EndModel.HasEndVec`: the end vector of a lifted arc.
* `Skein.RogerYang.Classical.rectFrame`, `endSlope`, `IsArcData`: the data of an arc.
* `Skein.RogerYang.Classical.arcBandValue`: the value of an arc.

## Main statements

* `Skein.RogerYang.Classical.punctureSign_add_int_mul`: every turn changes the sign.
* `Skein.RogerYang.Classical.EndModel.HasEndVec.unique`: the end vector is unique.
* `Skein.RogerYang.Classical.arcBandValue_eq`: the value from any lift.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S]

/-! ### Frames at a puncture -/

/-- The horizontal unit vector of angle `θ` in the complex coordinate `κ` of a chart. -/
def planeDir (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  κ (Circle.exp θ : ℂ)

/-- The frame at the puncture `v` of a curve leaving it in the direction `θ` with the slope `a`,
with vertical framing. -/
def punctureFrame (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (v : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) : Frame :=
  flagFrame (immersionDeriv (𝓡 2) j v (planeDir κ θ) + a • WithLp.ofLp (N v)) (WithLp.ofLp (N v))

/-- The sign of the straight curve of frames at `v` from the flat frame of angle `0` to the frame
of angle `θ` and slope `a`. -/
def punctureSign (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (v : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) : ℤˣ :=
  seg (fun s => punctureFrame j N v κ (s * θ) (s * a)) 0 1

variable {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {v : Sbar}
  {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The slope does not matter for the independence of the pair of a frame at a puncture. -/
theorem punctureFrame_cross_ne_zero
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) (θ a : ℝ) :
    crossProduct (immersionDeriv (𝓡 2) j v (planeDir κ θ) + a • WithLp.ofLp (N v))
      (WithLp.ofLp (N v)) ≠ 0 := by
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero]
  exact immersionDeriv_cross_ne_zero hj hN fun h => Circle.coe_ne_zero (Circle.exp θ)
    (κ.map_eq_zero_iff.1 h)

/-- The frames at a puncture depend continuously on angle and slope. -/
theorem continuous_punctureFrame
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) :
    Continuous fun q : ℝ × ℝ => punctureFrame j N v κ q.1 q.2 := by
  have hL : Continuous fun w : EuclideanSpace ℝ (Fin 2) => immersionDeriv (𝓡 2) j v w :=
    (PiLp.continuous_ofLp 2 _).comp (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v).continuous
  refine continuousOn_univ.1 (continuousOn_flagFrame_comp ?_ continuousOn_const
    fun q _ => punctureFrame_cross_ne_zero hj hN q.1 q.2)
  exact ((hL.comp (κ.continuous.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_fst)))).add
      (continuous_snd.smul continuous_const)).continuousOn

/-- A whole turn gives the same frame. -/
theorem punctureFrame_add_int_mul (θ a : ℝ) (k : ℤ) :
    punctureFrame j N v κ (θ + k * (2 * Real.pi)) a = punctureFrame j N v κ θ a := by
  simp only [punctureFrame, planeDir, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- One turn of the direction has the sign `-1`. -/
theorem seg_punctureFrame_turn
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) (θ₀ : ℝ) :
    seg (fun θ => punctureFrame j N v κ θ 0) θ₀ (θ₀ + 2 * Real.pi) = -1 := by
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ := immersionDeriv (𝓡 2) j v
  let L : ℂ →ₗ[ℝ] Fin 3 → ℝ :=
    A.comp κ.toLinearIsometry.toLinearMap
  have e : (fun θ => punctureFrame j N v κ θ 0) = fun θ =>
      flagFrame (Real.cos θ • L 1 + Real.sin θ • L Complex.I) (WithLp.ofLp (N v)) := by
    funext θ
    rw [punctureFrame, zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add]
    show flagFrame (A (planeDir κ θ)) _ = flagFrame (A (κ _)) _
    rw [planeDir, Circle.coe_exp, Complex.exp_mul_I, Complex.real_smul, Complex.real_smul]
    simp
  rw [e]
  refine seg_flagFrame_turn ?_ θ₀
  refine linearIndependent_apply_triple (A := L) ((injective_immersionDeriv hj).comp
    κ.injective) (fun ⟨z, hz⟩ =>
      notMem_range_immersionDeriv hN ⟨_, hz⟩) ?_
  exact LinearIndependent.pair_iff.2 fun s t h => by
    constructor
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h

/-- The sign along any path of angles and slopes from `(0, 0)`. -/
theorem punctureSign_eq_seg
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) {c : ℝ → ℝ × ℝ}
    {a b θ s : ℝ} (hc : ContinuousOn c (uIcc a b)) (ha : c a = (0, 0)) (hb : c b = (θ, s)) :
    punctureSign j N v κ θ s = seg (fun t => punctureFrame j N v κ (c t).1 (c t).2) a b :=
  segValue_comp_eq_of_convex (φ := spin) (η := spider) (K := univ)
    (g := fun q : ℝ × ℝ => punctureFrame j N v κ q.1 q.2) (c₁ := fun r => (r * θ, r * s)) (c₂ := c)
    convex_univ (continuous_punctureFrame hj hN).continuousOn (by fun_prop) hc (mapsTo_univ _ _)
    (mapsTo_univ _ _) (by simp [ha]) (by simp [hb])

/-- Changes of angle and slope multiply the sign by the sign of their curve of frames. -/
theorem punctureSign_mul_seg
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) {c : ℝ → ℝ × ℝ}
    (hc : ContinuousOn c (Icc 0 1)) :
    punctureSign j N v κ (c 0).1 (c 0).2 *
        seg (fun t => punctureFrame j N v κ (c t).1 (c t).2) 0 1 =
      punctureSign j N v κ (c 1).1 (c 1).2 := by
  let d : ℝ → ℝ × ℝ := fun t => (min (t + 1) 1) • c (max t 0)
  have hd : ContinuousOn d (uIcc (-1) 1) := by
    have h1 : MapsTo (fun t : ℝ => max t 0) (uIcc (-1) 1) (Icc 0 1) := fun t ht => by
      rw [uIcc_of_le (by norm_num)] at ht
      exact ⟨le_max_right _ _, max_le ht.2 zero_le_one⟩
    exact (Continuous.continuousOn (f := fun t : ℝ => min (t + 1) 1) (by fun_prop)).smul
      (hc.comp (Continuous.continuousOn (f := fun t : ℝ => max t 0) (by fun_prop)) h1)
  have hC : Continuous fun q : ℝ × ℝ => punctureFrame j N v κ q.1 q.2 :=
    continuous_punctureFrame hj hN
  have hF : ContinuousOn (fun t => punctureFrame j N v κ (d t).1 (d t).2) (uIcc (-1) 1) :=
    hC.comp_continuousOn hd
  have h1 := punctureSign_eq_seg hj hN (κ := κ) (c := d) (a := -1) (b := 0) (θ := (c 0).1) (s := (c 0).2)
    (hd.mono (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                 exact Icc_subset_Icc_right zero_le_one))
    (by simp [d, Prod.mk_zero_zero]) (by simp [d])
  have h2 := punctureSign_eq_seg hj hN (κ := κ) (c := d) (a := -1) (b := 1) (θ := (c 1).1) (s := (c 1).2)
    hd (by simp [d, Prod.mk_zero_zero]) (by simp [d])
  have h3 : seg (fun t => punctureFrame j N v κ (c t).1 (c t).2) 0 1 =
      seg (fun t => punctureFrame j N v κ (d t).1 (d t).2) 0 1 :=
    segValue_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp [d, max_eq_left ht.1, min_eq_right (by linarith [ht.1] : (1 : ℝ) ≤ t + 1)]
  rw [h1, h2, h3]
  exact segValue_mul_segValue ordConnected_uIcc hF left_mem_uIcc
    (mem_uIcc_of_le (by norm_num) zero_le_one) right_mem_uIcc

/-- **Every turn changes the sign.** -/
theorem punctureSign_add_int_mul
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v))
    (hN : N v ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v)) (θ a : ℝ) (k : ℤ) :
    punctureSign j N v κ (θ + k * (2 * Real.pi)) a = (-1) ^ k * punctureSign j N v κ θ a := by
  have step : ∀ θ, punctureSign j N v κ (θ + 2 * Real.pi) a = -punctureSign j N v κ θ a := fun θ => by
    have hflat : ∀ θ₀, punctureSign j N v κ θ₀ a =
        punctureSign j N v κ θ₀ 0 * seg (fun t => punctureFrame j N v κ θ₀ (t * a)) 0 1 := fun θ₀ => by
      have h := punctureSign_mul_seg hj hN (κ := κ) (c := fun t => (θ₀, t * a)) (by fun_prop)
      simpa using h.symm
    have hturn : punctureSign j N v κ (θ + 2 * Real.pi) 0 = -punctureSign j N v κ θ 0 := by
      have h := punctureSign_mul_seg hj hN (κ := κ) (c := fun t => (θ + t * (2 * Real.pi), 0)) (by fun_prop)
      have hs := segValue_comp (φ := spin) (η := spider) (a := 0) (b := 1) ordConnected_univ
        ((continuous_punctureFrame hj hN (κ := κ)).comp
          (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).continuousOn
        (θ := fun t => θ + t * (2 * Real.pi)) (by fun_prop) (mapsTo_univ _ _)
      simp only [zero_mul, add_zero, one_mul, Function.comp_def, id] at h hs
      rw [← h, seg, hs, ← seg, seg_punctureFrame_turn hj hN, mul_neg, mul_one]
    have hper := fun t : ℝ => punctureFrame_add_int_mul (j := j) (N := N) (v := v) (κ := κ) θ (t * a) 1
    simp only [Int.cast_one, one_mul] at hper
    rw [hflat, hflat θ, hturn, funext hper, neg_mul]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) = θ + (n : ℤ) * (2 * Real.pi) + 2 * Real.pi by
      push_cast; ring, step, ih, zpow_add_one, mul_neg_one, neg_mul]
  | pred n ih =>
    have h := step (θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi))
    rw [show θ + (-(n : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
      θ + (-(n : ℤ) : ℤ) * (2 * Real.pi) by push_cast; ring, ih] at h
    rw [zpow_sub_one, mul_assoc, inv_neg, inv_one, neg_one_mul, mul_neg, h, neg_neg]

/-! ### Models of the ends -/

/-- The point with the complex coordinate `z` for `κ` in the chart centred at `v`. -/
def chartPoint (v : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : ℂ) : Sbar :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) v).symm (chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ z)

/-- A model of the end of the surface at the puncture `v` whose horocycle has length `h`: a
complex coordinate of the chart at `v`, positive for the immersion `j` with the field `N`, a lift
of its exponential disc, the element of one turn, which is minus the unit shear at the cusp of
the lift, and the vector of the horocycle there. -/
structure EndModel (ι : S → Sbar) (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (p : ℍ → S)
    (Γ : Subgroup SL(2, ℝ)) (v : Puncture ι) (h : ℝ) where
  /-- The complex coordinate. -/
  coord : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)
  /-- The radius of the disc. -/
  radius : ℝ
  /-- The lift of the exponential disc. -/
  lift : ℂ → ℍ
  /-- The element of one turn. -/
  turn : SL(2, ℝ)
  /-- The vector of the horocycle. -/
  vec : ℝ × ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The disc lies in the chart. -/
  ball_subset_target : Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1) radius ⊆
    (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).target
  /-- The lift is continuous. -/
  continuous_lift : Continuous lift
  /-- The lift lies over the disc. -/
  proj_lift : ∀ w : ℂ, w.re < Real.log radius → ι (p (lift w)) = chartPoint v.1 coord (Complex.exp w)
  /-- The element of one turn belongs to the group. -/
  turn_mem : turn ∈ Γ
  /-- One turn of the disc. -/
  lift_add : ∀ w : ℂ, lift (w + 2 * Real.pi * Complex.I) = turn • lift w
  /-- The coordinate is positive for the immersion. -/
  coord_pos : 0 < immersionDeriv (𝓡 2) j v.1 (coord 1) ⬝ᵥ
    crossProduct (immersionDeriv (𝓡 2) j v.1 (coord Complex.I)) (WithLp.ofLp (N v.1))
  /-- The lift runs into the cusp of the vector and one turn is minus the shear there. -/
  exists_coord : ∃ g, IsCuspCoordinate ι p v g ∧ vec = cuspVec g h ∧
    turn = g * -Teichmuller.trans 1 * g⁻¹ ∧
    Tendsto (fun w => g⁻¹ • lift w) (comap Complex.re atBot) atImInfty

namespace EndModel

variable {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ}

omit [TopologicalSpace S] in
/-- One turn sends the vector to its opposite. -/
theorem mobVec_turn (E : EndModel ι j N p Γ v h) : mobVec E.turn E.vec = -E.vec := by
  obtain ⟨g, -, hv, ht, -⟩ := E.exists_coord
  rw [hv, ht, cuspVec, ← mobVec_mul, inv_mul_cancel_right, mobVec_mul, ← mobVec_neg]
  congr 1
  simp [mobVec, Teichmuller.trans_apply]

omit [TopologicalSpace S] in
/-- Several turns of the disc. -/
theorem lift_add_int (E : EndModel ι j N p Γ v h) (k : ℤ) (w : ℂ) :
    E.lift (w + k * (2 * Real.pi * Complex.I)) = E.turn ^ k • E.lift w := by
  induction k using Int.induction_on generalizing w with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, mul_smul, ← E.lift_add, ← ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    have h := E.lift_add (w - 2 * Real.pi * Complex.I)
    rw [sub_add_cancel] at h
    rw [zpow_sub_one, mul_smul, h, inv_smul_smul, ← ih]
    congr 1
    push_cast
    ring

omit [TopologicalSpace S] in
/-- Several turns change the sign of the vector each time. -/
theorem mobVec_turn_zpow (E : EndModel ι j N p Γ v h) (k : ℤ) :
    mobVec (E.turn ^ k) E.vec = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) • E.vec := by
  have hinv : mobVec E.turn⁻¹ E.vec = -E.vec := by
    have e := congrArg (mobVec E.turn⁻¹) E.mobVec_turn
    rw [← mobVec_mul, inv_mul_cancel, mobVec_one, mobVec_neg] at e
    exact (neg_eq_iff_eq_neg.1 e.symm)
  have hneg : ∀ (A : SL(2, ℝ)) (σ : ℤˣ), mobVec A ((σ : ℤ) • E.vec) = (σ : ℤ) • mobVec A E.vec :=
    fun A σ => by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [mobVec_neg]
  induction k using Int.induction_on with
  | zero => simp [mobVec_one]
  | succ n ih =>
    rw [zpow_add_one, mobVec_mul, E.mobVec_turn, mobVec_neg, ih, zpow_add_one, mul_neg_one,
      Units.val_neg, _root_.neg_smul]
  | pred n ih =>
    rw [zpow_sub_one, mobVec_mul, hinv, mobVec_neg, ih, zpow_sub_one, inv_neg, inv_one,
      mul_neg_one, Units.val_neg, _root_.neg_smul]

/-- The vector `u` is the end vector of the lifted curve `α` at the time `0`, for the frame of
slope `a` in the direction of `φ` plus the angle of the curve: some translate of the lift of the
disc follows `α` with a logarithmic coordinate whose angle has a limit `θ`, and `u` is its vector
times the sign of the frame of angle `θ + φ` and slope `a`. -/
def HasEndVec (E : EndModel ι j N p Γ v h) (α : ℝ → ℍ) (φ a : ℝ) (u : ℝ × ℝ) : Prop :=
  ∃ (δ θ : ℝ) (w : ℝ → ℂ) (M : SL(2, ℝ)), 0 < δ ∧ M ∈ Γ ∧ ContinuousOn w (Ioc 0 δ) ∧
    Tendsto (fun t => (w t).im) (𝓝[>] 0) (𝓝 θ) ∧
    (∀ t ∈ Ioc 0 δ, (w t).re < Real.log E.radius ∧ α t = M • E.lift (w t)) ∧
    u = ((punctureSign j N v.1 E.coord (θ + φ) a : ℤˣ) : ℤ) • mobVec M E.vec

omit [TopologicalSpace S] in
/-- The end vector moves with the lift. -/
theorem HasEndVec.smul {E : EndModel ι j N p Γ v h} {α α' : ℝ → ℍ} {φ a : ℝ} {u : ℝ × ℝ}
    (hu : E.HasEndVec α φ a u) {K : SL(2, ℝ)} (hK : K ∈ Γ) {b : ℝ} (hb : 0 < b)
    (e : ∀ t ∈ Ioc 0 b, α' t = K • α t) : E.HasEndVec α' φ a (mobVec K u) := by
  obtain ⟨δ, θ, w, M, hδ, hM, hw, hθ, hα, rfl⟩ := hu
  refine ⟨min δ b, θ, w, K * M, lt_min hδ hb, Γ.mul_mem hK hM,
    hw.mono (Ioc_subset_Ioc_right (min_le_left _ _)), hθ, fun t ht => ⟨(hα t
      ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).1, ?_⟩, ?_⟩
  · rw [e t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩, (hα t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).2,
      mul_smul]
  · rw [mobVec_mul]
    rcases Int.units_eq_one_or (punctureSign j N v.1 E.coord (θ + φ) a) with e | e <;>
      simp [e, mobVec_neg]

omit [TopologicalSpace S] in
/-- The end vector does not change with the speed of the lifted curve. -/
theorem HasEndVec.comp_mul {E : EndModel ι j N p Γ v h} {α : ℝ → ℍ} {φ a : ℝ} {u : ℝ × ℝ}
    (hu : E.HasEndVec α φ a u) {c : ℝ} (hc : 0 < c) :
    E.HasEndVec (fun t => α (c * t)) φ a u := by
  obtain ⟨δ, θ, w, M, hδ, hM, hw, hθ, hα, rfl⟩ := hu
  have hm : MapsTo (c * ·) (Ioc 0 (δ / c)) (Ioc 0 δ) := fun t ht =>
    ⟨mul_pos hc ht.1, (le_div_iff₀' hc).1 ht.2⟩
  have ht : Tendsto (c * ·) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => mul_pos hc ht)
  exact ⟨δ / c, θ, fun t => w (c * t), M, div_pos hδ hc, hM,
    hw.comp (continuous_const_mul c).continuousOn hm, hθ.comp ht, fun t ht => hα _ (hm ht), rfl⟩

/-- **The end vector is determined by the lifted curve.** -/
theorem HasEndVec.unique {E : EndModel ι j N p Γ v h} {α : ℝ → ℍ} {φ a : ℝ} {u u' : ℝ × ℝ}
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v.1))
    (hN : N v.1 ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j v.1))
    (hu : E.HasEndVec α φ a u) (hu' : E.HasEndVec α φ a u') : u = u' := by
  obtain ⟨δ, θ, w, M, hδ, hM, hw, hθ, hα, rfl⟩ := hu
  obtain ⟨δ', θ', w', M', hδ', hM', hw', hθ', hα', rfl⟩ := hu'
  set ε := min δ δ'
  have hε : 0 < ε := lt_min hδ hδ'
  have hsub : Ioc 0 ε ⊆ Ioc 0 δ := Ioc_subset_Ioc_right (min_le_left _ _)
  have hsub' : Ioc 0 ε ⊆ Ioc 0 δ' := Ioc_subset_Ioc_right (min_le_right _ _)
  have hmem : ∀ z : ℂ, z.re < Real.log E.radius →
      chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1 +
        E.coord (Complex.exp z) ∈
          (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).target := fun z hz =>
    E.ball_subset_target <| by
      rw [mem_ball_iff_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map, Complex.norm_exp,
        ← Real.exp_log E.radius_pos]
      exact Real.exp_lt_exp.2 hz
  have hexp : ∀ t ∈ Ioc 0 ε, Complex.exp (w' t) = Complex.exp (w t) := fun t ht => by
    have h1 := hα t (hsub ht)
    have h2 := hα' t (hsub' ht)
    have e : chartPoint v.1 E.coord (Complex.exp (w' t)) =
        chartPoint v.1 E.coord (Complex.exp (w t)) := by
      rw [← E.proj_lift _ h1.1, ← E.proj_lift _ h2.1,
        ← hΓ.isUniformization.apply_smul hM (E.lift (w t)), ← h1.2, h2.2,
        hΓ.isUniformization.apply_smul hM']
    exact E.coord.injective (add_left_cancel
      ((chartAt (EuclideanSpace ℝ (Fin 2)) v.1).symm.injOn (hmem _ h2.1) (hmem _ h1.1) e))
  have hεm : ε ∈ Ioc 0 ε := right_mem_Ioc.2 hε
  obtain ⟨k, hk⟩ := ContinuousLog.exists_int_of_exp_eq (s := Ioc 0 ε) isPreconnected_Ioc
    (hw'.mono hsub') (hw.mono hsub) hexp hεm
  have hθk : θ' = θ + k * (2 * Real.pi) := by
    refine tendsto_nhds_unique (hθ'.congr' ?_) (hθ.add_const _)
    filter_upwards [Ioc_mem_nhdsGT hε] with t ht
    rw [hk t ht]
    simp
  have hMk : M' * E.turn ^ k = M := by
    refine hΓ.eq_of_smul_eq (Γ.mul_mem hM' (Γ.zpow_mem E.turn_mem k)) hM (z := E.lift (w ε)) ?_
    rw [mul_smul, ← E.lift_add_int, ← hk ε hεm, ← (hα' ε (hsub' hεm)).2, (hα ε (hsub hεm)).2]
  rw [← hMk, mobVec_mul, E.mobVec_turn_zpow, hθk,
    show θ + k * (2 * Real.pi) + φ = θ + φ + k * (2 * Real.pi) by ring,
    punctureSign_add_int_mul hj hN]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with e | e <;> simp [e, mobVec_neg]

end EndModel

/-! ### The value of an arc -/

/-- The frame of a rectangle at a point, by the derivative within the rectangle. -/
def rectFrame (τ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ) → Fin 3 → ℝ)
    (β : ℝ × ℝ → Sbar × ℝ) (q : ℝ × ℝ) : Frame :=
  flagFrame
    (τ ⟨β q, mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect q (1, 0)⟩)
    (τ ⟨β q, mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect q (0, 1)⟩)

/-- The velocity of the core of a rectangle at the time `t`. -/
def coreVelocity (β : ℝ × ℝ → Sbar × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (t, 0) ((1, 0) : ℝ × ℝ)

/-- The slope of the core of a rectangle at the time `t`. -/
def endSlope (β : ℝ × ℝ → Sbar × ℝ) (t : ℝ) : ℝ :=
  (coreVelocity β t).2 / ‖(coreVelocity β t).1‖

variable {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {Γ : Subgroup SL(2, ℝ)} {h : Puncture ι → ℝ}

/-- The pair `u` consists of the end vectors of a lift of the core of the rectangle `β` between
two punctures, at the end `t = 0` and, with the velocity pointing to the puncture, at `t = 1`. -/
def IsArcData (E : ∀ v, EndModel ι j N p Γ v (h v))
    (β : ℝ × ℝ → Sbar × ℝ) (u : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  ∃ (α : ℝ → ℍ) (v₀ v₁ : Puncture ι), v₀.1 = (β (0, 0)).1 ∧ v₁.1 = (β (1, 0)).1 ∧
    ContinuousOn α (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (β (t, 0)).1) ∧
    (E v₀).HasEndVec α 0 (endSlope β 0) u.1 ∧
    (E v₁).HasEndVec (fun t => α (1 - t)) Real.pi (endSlope β 1) u.2

open scoped _root_.Classical in
/-- The value of an arc with band `β`: the sign of the curve of frames of the band times the
determinant of the two end vectors of a lift of its core, and `0` when the core has no lift. -/
def arcBandValue (E : ∀ v, EndModel ι j N p Γ v (h v))
    (β : ℝ × ℝ → Sbar × ℝ) : ℂ :=
  if H : ∃ u, IsArcData E β u then
    (((seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) β (t, 0)) 0 1 : ℤˣ) : ℤ) : ℂ) *
      ((vecDet H.choose.1 H.choose.2 : ℝ) : ℂ)
  else 0

/-- Any two data of one arc have the same determinant. -/
theorem IsArcData.vecDet_eq {E : ∀ v, EndModel ι j N p Γ v (h v)} (hΓ : IsSpinGroup ι j N p Γ)
    (hι : Function.Injective ι)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {β : ℝ × ℝ → Sbar × ℝ} {u u' : (ℝ × ℝ) × (ℝ × ℝ)} (hu : IsArcData E β u)
    (hu' : IsArcData E β u') : vecDet u.1 u.2 = vecDet u'.1 u'.2 := by
  obtain ⟨α, v₀, v₁, e₀, e₁, hα, hp, h₀, h₁⟩ := hu
  obtain ⟨α', v₀', v₁', e₀', e₁', hα', hp', h₀', h₁'⟩ := hu'
  obtain rfl : v₀' = v₀ := Subtype.ext (e₀'.trans e₀.symm)
  obtain rfl : v₁' = v₁ := Subtype.ext (e₁'.trans e₁.symm)
  have hU := hΓ.isUniformization
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hpp : ∀ t ∈ Ioo (0 : ℝ) 1, p (α t) = p (α' t) := fun t ht =>
    hι ((hp t ht).trans (hp' t ht).symm)
  obtain ⟨K, hK, hK0⟩ := (hU.2.2.2 _ _).1 (hpp _ hmid)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  have heq : ∀ t ∈ Ioo (0 : ℝ) 1, α' t = K • α t := cov.eqOn_of_comp_eqOn isPreconnected_Ioo hα'
    ((continuous_const_smul K).comp_continuousOn hα) (fun t ht => by
      simp only [Function.comp_apply]
      rw [hU.apply_smul hK, hpp t ht]) hmid hK0.symm
  have g₀ := h₀.smul hK (α' := α') one_half_pos fun t ht => heq t ⟨ht.1, by linarith [ht.2]⟩
  have g₁ := h₁.smul hK (α' := fun t => α' (1 - t)) one_half_pos fun t ht =>
    heq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [h₀'.unique hΓ (hj _) (hN _) g₀, h₁'.unique hΓ (hj _) (hN _) g₁, vecDet_mobVec]

/-- **The value of an arc from any lift of its core.** -/
theorem arcBandValue_eq {E : ∀ v, EndModel ι j N p Γ v (h v)} (hΓ : IsSpinGroup ι j N p Γ)
    (hι : Function.Injective ι)
    (hj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hN : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    {β : ℝ × ℝ → Sbar × ℝ} {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : IsArcData E β u) :
    arcBandValue E β =
      (((seg (fun t => rectFrame (thickenedParallelization (𝓡 2) j N) β (t, 0)) 0 1 : ℤˣ) : ℤ) :
        ℂ) * ((vecDet u.1 u.2 : ℝ) : ℂ) := by
  have H : ∃ u, IsArcData E β u := ⟨u, hu⟩
  rw [arcBandValue, dif_pos H, H.choose_spec.vecDet_eq hΓ hι hj hN hu]

end Skein.RogerYang.Classical
