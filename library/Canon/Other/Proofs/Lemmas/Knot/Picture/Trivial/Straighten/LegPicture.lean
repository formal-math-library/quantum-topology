import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Annulus
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LegTable

/-!
# The annuli of a picture of legs

Over an annulus the link consists of legs with the angles of a table: the rim at each level
without meeting is numbered by the order of the angles, and between two levels with one meeting
the annulus has one crossing, of neighbours in the order, whose slots the table determines.

## Main definitions

* `Canon.Link.IsLegPicture`: the link over an annulus is a picture of legs;
* `Canon.LegTable.crossingSlot`, `Canon.LegTable.crossingSign`: the first slot and the sign.

## Main results

* `Canon.Link.IsLegPicture.isRimList`, `Canon.Link.IsLegPicture.runsThrough`.
-/

noncomputable section

open Set Filter Topology Real

namespace Canon

namespace LegTable

variable {n : ℕ} (T : LegTable n)

/-- The slot at the end of the lesser number outside, of the crossing of `x` with the next `y`. -/
def crossingSlot (x y : Fin n) : Fin 4 :=
  if T.below x y then (if T.out x then 2 else 0) else (if T.out y then 1 else 3)

/-- The sign of the crossing of `x` with the next `y`. -/
def crossingSign (x y : Fin n) : Bool :=
  if T.below x y then T.out x != T.out y else T.out x == T.out y

end LegTable

/-- Over the annulus from `ρ₀` to `ρ₁` the link consists of the legs of the table `T`: at the
level `u` the leg `k` is at the parameter `τ k u`, at the radius that divides the annulus in the
ratio of `u`, with the angle of the table. -/
structure Link.IsLegPicture (L : Link) (c : ℝ × ℝ) (α ρ₀ ρ₁ : ℝ) {n : ℕ} (T : LegTable n)
    (comp : Fin n → Fin L.numComponents) (τ : Fin n → ℝ → ℝ) : Prop where
  pos : 0 < ρ₀
  lt : ρ₀ < ρ₁
  continuousOn : ∀ k, ContinuousOn (τ k) (Icc 0 1)
  inner_mem : ∀ k, T.inner k ∈ Ioo α (α + 2 * π)
  outer_mem : ∀ k, T.outer k ∈ Ioo α (α + 2 * π)
  shadow_eq : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, L.shadow (comp k) (τ k u) =
    circlePlanePoint c (ρ₀ + u * (ρ₁ - ρ₀)) (T.angle u k)
  cover : ∀ i s, ρ₀ ^ 2 ≤ L.sqDist c i s → L.sqDist c i s ≤ ρ₁ ^ 2 →
    ∃ k, ∃ u ∈ Icc (0 : ℝ) 1, L.curve i s = L.curve (comp k) (τ k u)
  speed : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, if T.out k then 0 < L.radialSpeed c (comp k) (τ k u)
    else L.radialSpeed c (comp k) (τ k u) < 0
  higher : ∀ k l, k ≠ l → ∀ u ∈ Icc (0 : ℝ) 1, T.angle u k = T.angle u l →
    if T.below k l then L.curve (comp k) (τ k u) 2 < L.curve (comp l) (τ l u) 2
    else L.curve (comp l) (τ l u) 2 < L.curve (comp k) (τ k u) 2

namespace Link.IsLegPicture

variable {L : Link} {c : ℝ × ℝ} {α ρ₀ ρ₁ : ℝ} {n : ℕ} {T : LegTable n}
  {comp : Fin n → Fin L.numComponents} {τ : Fin n → ℝ → ℝ} {u v w : ℝ} {k l : Fin n}

/-- The radius at a level. -/
def radiusAt (ρ₀ ρ₁ u : ℝ) : ℝ := ρ₀ + u * (ρ₁ - ρ₀)

/-- The numbered ends on the rim at a level. -/
def ends (_ : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (u : ℝ) (j : Fin n) : PictureEnd :=
  (L.curve (comp (T.order u j)) (τ (T.order u j) u), T.out (T.order u j))

theorem radiusAt_pos (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < radiusAt ρ₀ ρ₁ u :=
  add_pos_of_pos_of_nonneg H.pos (mul_nonneg hu.1 (sub_pos.2 H.lt).le)

theorem radiusAt_lt (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (h : u < v) :
    radiusAt ρ₀ ρ₁ u < radiusAt ρ₀ ρ₁ v :=
  add_lt_add_right (mul_lt_mul_of_pos_right h (sub_pos.2 H.lt)) ρ₀

theorem radiusAt_inj (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ)
    (h : radiusAt ρ₀ ρ₁ u = radiusAt ρ₀ ρ₁ v) : u = v :=
  mul_right_cancel₀ (sub_pos.2 H.lt).ne' (add_left_cancel h)

theorem angle_mem (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (u : ℝ) (k : Fin n) :
    T.angle u k ∈ Ioo α (α + 2 * π) := by
  have := (convex_Ioo α (α + 2 * π)) (H.inner_mem k) (H.outer_mem k)
    (sub_nonneg.2 (smoothTransition.le_one u)) (smoothTransition.nonneg u) (sub_add_cancel 1 _)
  rw [T.angle_eq]
  convert this using 1
  simp only [smul_eq_mul]
  ring

theorem sqDist_eq (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    L.sqDist c (comp k) (τ k u) = radiusAt ρ₀ ρ₁ u ^ 2 := by
  rw [sqDist, H.shadow_eq k u hu]
  exact sqDist_circlePlanePoint c _ _

/-- Points of legs over one place have one level and one angle. -/
theorem eq_of_shadow_eq (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1)
    (h : L.shadow (comp k) (τ k u) = L.shadow (comp l) (τ l v)) :
    u = v ∧ T.angle u k = T.angle u l := by
  rw [H.shadow_eq k u hu, H.shadow_eq l v hv] at h
  have h₁ := H.angle_mem u k
  have h₂ := H.angle_mem v l
  obtain ⟨hR, hθ⟩ := circlePlanePoint_inj (H.radiusAt_pos hu) (H.radiusAt_pos hv) h
    (abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩)
  obtain rfl := H.radiusAt_inj hR
  exact ⟨rfl, hθ⟩

/-- At a level without meeting the rim is numbered by the order of the angles. -/
theorem isRimList (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Icc (0 : ℝ) 1)
    (hm : ¬T.IsMeetingLevel u) : L.IsRimList c (radiusAt ρ₀ ρ₁ u) (H.ends u) := by
  refine ⟨fun j => ⟨_, _, rfl, ?_, ?_⟩, fun i s hs => ?_, T.angle u ∘ T.order u,
    T.strictMono_order hm, fun a b => ?_, fun j => H.shadow_eq _ u hu⟩
  · have := H.speed (T.order u j) u hu
    split_ifs at this
    exacts [this.ne', this.ne]
  · have := H.speed (T.order u j) u hu
    simp only [ends]
    cases hb : T.out (T.order u j) <;> simp [hb] at this ⊢ <;> linarith
  · change L.sqDist c i s = radiusAt ρ₀ ρ₁ u ^ 2 at hs
    have hlo : ρ₀ ≤ radiusAt ρ₀ ρ₁ u :=
      le_add_of_nonneg_right (mul_nonneg hu.1 (sub_pos.2 H.lt).le)
    have hhi : radiusAt ρ₀ ρ₁ u ≤ ρ₁ := by
      unfold radiusAt
      nlinarith [hu.2, H.lt]
    obtain ⟨k, v, hv, he⟩ := H.cover i s
      (hs.symm ▸ pow_le_pow_left₀ H.pos.le hlo 2)
      (hs.symm ▸ pow_le_pow_left₀ (H.radiusAt_pos hu).le hhi 2)
    have hd := H.sqDist_eq hv k
    rw [show L.sqDist c (comp k) (τ k v) = radiusAt ρ₀ ρ₁ u ^ 2 by
      rw [← hs]
      simp only [sqDist, Link.shadow, ← he]] at hd
    obtain rfl := H.radiusAt_inj
      ((pow_left_inj₀ (H.radiusAt_pos hu).le (H.radiusAt_pos hv).le two_ne_zero).1 hd)
    exact ⟨(T.order u).symm k, by simp [ends, he]⟩
  · have h₁ := H.angle_mem u (T.order u a)
    have h₂ := H.angle_mem u (T.order u b)
    simp only [Function.comp_apply]
    linarith [h₁.1, h₂.2]

/-- The radial coordinate along a leg, as a level. -/
private theorem hasDerivAt_level (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ)
    (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    HasDerivAt (fun s => (√(L.sqDist c (comp k) s) - ρ₀) / (ρ₁ - ρ₀))
      (2 * L.radialSpeed c (comp k) (τ k u) / (2 * radiusAt ρ₀ ρ₁ u) / (ρ₁ - ρ₀)) (τ k u) := by
  have hR := H.radiusAt_pos hu
  have := ((L.hasDerivAt_sqDist_self c (comp k) (τ k u)).sqrt
    (by rw [H.sqDist_eq hu k]; positivity)).sub_const ρ₀ |>.div_const (ρ₁ - ρ₀)
  rwa [H.sqDist_eq hu k, sqrt_sq hR.le] at this

/-- The velocity of a leg in polar coordinates. -/
theorem exists_velocity (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (k : Fin n) :
    ∃ d : ℝ, (if T.out k then 0 < d else d < 0) ∧
      deriv (L.shadow (comp k)) (τ k u) = d • (((ρ₁ - ρ₀) * cos (T.angle u k) -
          radiusAt ρ₀ ρ₁ u * (deriv smoothTransition u * (T.outer k - T.inner k)) *
            sin (T.angle u k),
        (ρ₁ - ρ₀) * sin (T.angle u k) +
          radiusAt ρ₀ ρ₁ u * (deriv smoothTransition u * (T.outer k - T.inner k)) *
            cos (T.angle u k)) : ℝ × ℝ) := by
  have huI := Ioo_subset_Icc_self hu
  have hR := H.radiusAt_pos huI
  set d := 2 * L.radialSpeed c (comp k) (τ k u) / (2 * radiusAt ρ₀ ρ₁ u) / (ρ₁ - ρ₀) with hd
  have hsign : if T.out k then 0 < d else d < 0 := by
    have hρ := sub_pos.2 H.lt
    have := H.speed k u huI
    split_ifs at this ⊢
    · exact div_pos (div_pos (by linarith) (by linarith)) hρ
    · exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) hρ
  refine ⟨d, hsign, ?_⟩
  have hd0 : d ≠ 0 := by split_ifs at hsign <;> linarith
  have hcont : ContinuousAt (τ k) u := (H.continuousOn k).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hinv : HasDerivAt (τ k) d⁻¹ u := by
    refine HasDerivAt.of_local_left_inverse hcont (H.hasDerivAt_level huI k) hd0 ?_
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with x hx
    rw [H.sqDist_eq hx k, sqrt_sq (H.radiusAt_pos hx).le, radiusAt]
    field_simp [(sub_pos.2 H.lt).ne']
    ring
  have hangle : HasDerivAt (fun x => T.angle x k)
      (deriv smoothTransition u * (T.outer k - T.inner k)) u := by
    simpa [LegTable.angle] using hasDerivAt_legAngle (T.inner k) (T.outer k) 0 1 u
  have hcurve : HasDerivAt (fun x => L.shadow (comp k) (τ k x)) _ u :=
    (hasDerivAt_circlePlanePoint (c := c) (R := fun x => radiusAt ρ₀ ρ₁ x)
      (((hasDerivAt_id u).mul_const (ρ₁ - ρ₀)).const_add ρ₀) hangle).congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhds hu.1 hu.2] with x hx using H.shadow_eq k x hx)
  have hcomp := (((L.contDiff_shadow_infty (comp k)).differentiable (by simp)
    (τ k u)).hasDerivAt).scomp u hinv
  have := hcomp.unique hcurve
  rw [one_mul] at this
  rw [← this, smul_smul, mul_inv_cancel₀ hd0, one_smul]

/-- A leg runs through a part of the annulus between two of its points. -/
theorem runsThrough (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (k : Fin n) {U : Set (ℝ × ℝ)} (hU₁ : L.shadow (comp k) (τ k u) ∉ U)
    (hU₂ : L.shadow (comp k) (τ k v) ∉ U)
    (hU : ∀ x ∈ Ioo u v, L.shadow (comp k) (τ k x) ∈ U) :
    if T.out k then L.RunsThrough U (L.curve (comp k) (τ k u)) (L.curve (comp k) (τ k v))
    else L.RunsThrough U (L.curve (comp k) (τ k v)) (L.curve (comp k) (τ k u)) := by
  have hc := (H.continuousOn k).mono (Icc_subset_Icc hu hv)
  have hinjI : InjOn (τ k) (Icc 0 1) := fun x hx y hy hxy =>
    H.radiusAt_inj ((pow_left_inj₀ (H.radiusAt_pos hx).le (H.radiusAt_pos hy).le two_ne_zero).1
      (by rw [← H.sqDist_eq hx k, ← H.sqDist_eq hy k, hxy]))
  have hsub : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu hv
  have hmid : ∀ z ∈ uIcc (τ k u) (τ k v), z ≠ τ k u → z ≠ τ k v →
      L.shadow (comp k) z ∈ U := fun z hz h₁ h₂ => by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (f := τ k)
      (by rwa [uIcc_of_le huv.le]) hz
    rw [uIcc_of_le huv.le] at hx
    exact hU x ⟨lt_of_le_of_ne hx.1 fun e => h₁ (by rw [e]),
      lt_of_le_of_ne hx.2 fun e => h₂ (by rw [e])⟩
  -- the sign of the radial speed fixes the direction
  have hmono : StrictMonoOn (τ k) (Icc u v) ∨ StrictAntiOn (τ k) (Icc u v) :=
    hc.strictMonoOn_of_injOn_Icc' huv.le (hinjI.mono hsub)
  have hw : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hw' : (u + v) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hderiv : HasDerivAt (fun s => (√(L.sqDist c (comp k) s) - ρ₀) / (ρ₁ - ρ₀)) _
      (τ k ((u + v) / 2)) := H.hasDerivAt_level (Ioo_subset_Icc_self hw') k
  have hsp := H.speed k _ (Ioo_subset_Icc_self hw')
  have hlevel : ∀ x ∈ Icc (0 : ℝ) 1,
      (√(L.sqDist c (comp k) (τ k x)) - ρ₀) / (ρ₁ - ρ₀) = x := fun x hx => by
    rw [H.sqDist_eq hx k, sqrt_sq (H.radiusAt_pos hx).le, radiusAt]
    field_simp [(sub_pos.2 H.lt).ne']
    ring
  have hcw : ContinuousAt (τ k) ((u + v) / 2) :=
    (H.continuousOn k).continuousAt (Icc_mem_nhds hw'.1 hw'.2)
  have hlt : if T.out k then τ k u < τ k v else τ k v < τ k u := by
    set d := 2 * L.radialSpeed c (comp k) (τ k ((u + v) / 2)) /
      (2 * radiusAt ρ₀ ρ₁ ((u + v) / 2)) / (ρ₁ - ρ₀) with hd
    have hρ := sub_pos.2 H.lt
    have hR := H.radiusAt_pos (Ioo_subset_Icc_self hw')
    have hd0 : d ≠ 0 := div_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (by
      split_ifs at hsp <;> linarith)) (by linarith)) hρ.ne'
    have hinv : HasDerivAt (τ k) d⁻¹ ((u + v) / 2) :=
      HasDerivAt.of_local_left_inverse hcw hderiv hd0
        (by filter_upwards [Icc_mem_nhds hw'.1 hw'.2] with x hx using hlevel x hx)
    have hIu : u ∈ Icc u v := left_mem_Icc.2 huv.le
    have hIv : v ∈ Icc u v := right_mem_Icc.2 huv.le
    split_ifs at hsp ⊢
    · refine (hmono.resolve_right fun hanti => ?_) hIu hIv huv
      have : 0 < d⁻¹ := inv_pos.2 (div_pos (div_pos (by linarith) (by linarith)) hρ)
      have hle := hanti.antitoneOn.derivWithin_nonpos (x := (u + v) / 2)
      rw [(hinv.hasDerivWithinAt (s := Icc u v)).derivWithin
        (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds hw.1 hw.2))] at hle
      linarith
    · refine (hmono.resolve_left fun hmono' => ?_) hIu hIv huv
      have : d⁻¹ < 0 := inv_lt_zero.2
        (div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by linarith)) hρ)
      have hge := hmono'.monotoneOn.derivWithin_nonneg (x := (u + v) / 2)
      rw [(hinv.hasDerivWithinAt (s := Icc u v)).derivWithin
        (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds hw.1 hw.2))] at hge
      linarith
  split_ifs at hlt ⊢
  · refine ⟨comp k, τ k u, τ k v - τ k u, sub_pos.2 hlt, rfl, by rw [add_sub_cancel], hU₁,
      by rw [add_sub_cancel]; exact hU₂, fun z hz => ?_⟩
    rw [add_sub_cancel] at hz
    exact hmid z (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hz) hz.1.ne' hz.2.ne
  · refine ⟨comp k, τ k v, τ k u - τ k v, sub_pos.2 hlt, rfl, by rw [add_sub_cancel], hU₂,
      by rw [add_sub_cancel]; exact hU₁, fun z hz => ?_⟩
    rw [add_sub_cancel] at hz
    exact hmid z (by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hz) hz.2.ne hz.1.ne'

/-- A component does not stay in the annulus. -/
theorem exists_notMem (H : L.IsLegPicture c α ρ₀ ρ₁ T comp τ) (i : Fin L.numComponents) :
    ∃ s, ¬(ρ₀ ^ 2 ≤ L.sqDist c i s ∧ L.sqDist c i s ≤ ρ₁ ^ 2) := by
  by_contra! hall
  have hper : Function.Periodic (L.sqDist c i) 1 := fun s => by
    simp only [sqDist, Link.shadow, L.periodic i s]
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    (L.continuous_sqDist c i).continuousOn
  have hmax : IsLocalMax (L.sqDist c i) s := Filter.Eventually.of_forall fun x => by
    show L.sqDist c i x ≤ L.sqDist c i s
    rw [← hper.sub_int_mul_eq (x := x) ⌊x⌋, mul_one]
    exact hs ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h0 := hmax.hasDerivAt_eq_zero (L.hasDerivAt_sqDist_self c i s)
  obtain ⟨k, u, hu, he⟩ := H.cover i s (hall s).1 (hall s).2
  obtain ⟨rfl, N, hN⟩ := L.eq_imp (comp k) i (τ k u) s he.symm
  have hsp := H.speed k u hu
  have : L.radialSpeed c (comp k) s = L.radialSpeed c (comp k) (τ k u) := by
    subst hN
    simp only [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int]
  split_ifs at hsp <;> linarith

end Link.IsLegPicture

end Canon

end
