import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.ColourConnected
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafSides

/-!
# The crossing of the knot with an outer leaf

Near an outer leaf the near side is the colour into which the directed height falls at the saddle.
So the knot descends inside at a puncture just when the height along it rises into the colour
into which the height rises at the saddle, a condition on the height alone. Where it does not, the
strand rising from the puncture runs in the near side as long as it rises.

## Main definitions

* `Canon.BridgeSphere.CrossesAlike`: the knot crosses as the height does at the saddle.

## Main results

* `Canon.BridgeSphere.IsSideFun.eventually_mem_nearSide_iff`;
* `Canon.BridgeSphere.descendsInside_iff`, `Canon.BridgeSphere.descendsInside_iff_crossesAlike`;
* `Canon.BridgeSphere.mem_nearSide_of_rising`, `Canon.BridgeSphere.norm_curve_ne_one_of_rising`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E} {o : ℝ} {Z : E → ℝ}
  {t : ℝ}

/-- At `t` the height along the knot rises towards the same side of the unit sphere as the height
does at `σ`. -/
def CrossesAlike (M : Knot) (φ : AmbientIsotopy) (σ : E) (t : ℝ) : Prop :=
  (0 < deriv (fun u => ‖M.curve u‖ ^ 2) t * deriv (fun u => radialHeight φ (M.curve u)) t) ↔
    RisesOutward φ σ

/-- Parameters of one point cross alike. -/
lemma crossesAlike_iff_of_curve_eq {s : ℝ} (he : M.curve s = M.curve t) :
    CrossesAlike M φ σ s ↔ CrossesAlike M φ σ t := by
  obtain ⟨k, hk⟩ :=
    AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 (M.coe_eq_of_curve_eq he))
  simp only [zsmul_eq_mul, mul_one] at hk
  have hp : ∀ {X : Type} (F : E → X),
      (fun u => F (M.curve (u + k))) = fun u => F (M.curve u) := fun F => funext fun u => by
    rw [show M.curve (u + k) = M.curve u by simpa using (M.periodic_curve.int_mul k) u]
  have hd : ∀ F : E → ℝ, deriv (fun u => F (M.curve u)) t = deriv (fun u => F (M.curve u)) s :=
    fun F => by
      rw [show t = s + k by linarith, ← deriv_comp_add_const (f := fun u => F (M.curve u)), hp]
  simp only [CrossesAlike, hd fun x => ‖x‖ ^ 2, hd (radialHeight φ)]

/-- A puncture on the closure of a leaf of a position is on the leaf. -/
lemma IsPosition.curve_mem_of_mem_closure (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (htD : M.curve t ∈ closure D) :
    M.curve t ∈ D := by
  obtain ⟨hn, hD | hσ⟩ := hl.mem_closure_imp (contDiff_directedHeight down φ).continuous htD
  · exact hD
  · refine absurd (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (sign_mul_self down)) hσ.symm)
      (h.regular t hn σ ?_)
    rw [← sphereCritical_directedHeight down]
    exact hl.saddle

/-- The signs at the saddle agree: the height rises outwards there just when the pole side is the
colour into which the directed height rises. -/
lemma IsSideFun.risesOutward_iff (hs : IsSideFun down φ σ m D o Z)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hne : φ.toFun 1 σ ≠ 0) :
    RisesOutward φ σ ↔ 0 < sign down * o := by
  set w := φ.toFun 1 σ
  set v := fderiv ℝ (φ.toFun 1) σ σ
  have hc : σ ∈ sphereCritical (radialHeight φ) := by
    rw [← sphereCritical_directedHeight down]; exact hl.saddle
  have h1 : fderiv ℝ (insideFun φ) w v = 2 := by
    rw [fderiv_insideFun_apply, real_inner_self_eq_norm_sq, hl.norm_saddle]; norm_num
  have h2 := fderiv_insideFun_perp_of_critical hne hc (v := ‖w‖ ^ 2 • v - ⟪w, v⟫ • w)
    (by simp [w, inner_sub_right, real_inner_smul_right]; ring)
  simp only [map_sub, map_smul, smul_eq_mul] at h2
  rw [h1] at h2
  have hpos : 0 < ⟪w, v⟫ * fderiv ℝ (insideFun φ) w w := by
    have : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
    linarith
  have hup : 0 < sign down * o * fderiv ℝ (insideFun φ) w w := by
    simpa [mul_assoc] using hs.saddle_up
  rw [RisesOutward, fderiv_radialHeight_apply]
  change 0 < 2 * ⟪w, v⟫ ↔ _
  rcases mul_pos_iff.1 hup with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases mul_pos_iff.1 hpos with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    first
      | exact absurd hb hd.not_gt
      | exact absurd hb hd.not_lt
      | constructor <;> intro <;> linarith

/-- What lies beyond a level past all the placed leaf reaches the pole. -/
lemma reachesPole_of_beyondLevel_subset {L : ℝ} (hL : down = true → L < 0) {W : Set E}
    (hW : beyondLevel down L ⊆ W) : ReachesPole down W := by
  cases down
  · simp only [ReachesPole, Bool.false_eq_true, if_false]
    refine fun hb => NormedSpace.unbounded_univ ℝ E
      ((hb.union (Metric.isBounded_closedBall (x := (0 : E)) (r := |L| + 1))).subset
        fun z _ => ?_)
    refine (em (z ∈ W)).imp id fun hz => ?_
    have h1 : ¬ L < 1 * ‖z‖ ^ 2 := fun h => hz (hW (by simpa [beyondLevel, sign] using h))
    rw [mem_closedBall_zero_iff]
    nlinarith [le_abs_self L, abs_nonneg L, norm_nonneg z]
  · simp only [ReachesPole, if_true]
    exact subset_closure (hW (by simpa [beyondLevel] using hL rfl))

/-- Near a point of an outer leaf the near side is the colour on which the side function is
negative. -/
theorem IsSideFun.eventually_mem_nearSide_iff (hs : IsSideFun down φ σ m D o Z)
    (hl : IsLeaf (directedHeight down φ) σ m D) (hne : φ.toFun 1 m ≠ 0) {x : E} (hx : x ∈ D) :
    ∀ᶠ w in 𝓝 x, φ.toFun 1 w ∈ nearSide down φ σ D ↔ o * (‖w‖ ^ 2 - 1) < 0 := by
  set g := directedHeight down φ with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_directedHeight down φ
  have ho : o = 1 ∨ o = -1 := mul_self_eq_one_iff.1 hs.sign_sq
  have hcol : ∀ w : E, w ∈ colour o ↔ 0 < o * (‖w‖ ^ 2 - 1) := fun w => by
    simp [colour, mul_sub]
  set W := colour o ∩ {w | g σ < g w} with hWdef
  have hoff : ∀ w, g σ < g w → ‖w‖ ≠ 1 → φ.toFun 1 w ∈ beyond down φ σ D :=
    fun w hw hn => ⟨hw, by
      rintro ⟨d, hd, he⟩
      rw [φ.injective_at 1 he] at hd
      exact hn (hl.of_mem hd).1⟩
  have hWB : φ.toFun 1 '' W ⊆ beyond down φ σ D := by
    rintro _ ⟨w, hw, rfl⟩
    exact hoff w hw.2 fun hn => by simpa [colour, hn] using hw.1
  have hU : ∀ y, g σ < g y → {w | g σ < g w} ∈ 𝓝 y := fun y hy =>
    (isOpen_lt continuous_const hg.continuous).mem_nhds hy
  -- beyond the summit there are points of the colour next to the summit
  obtain ⟨hm1, hmlt⟩ := hl.of_mem hl.summit_mem
  obtain ⟨Nm, hNm, hpairm⟩ := exists_nhds_colour ho (mem_closure_colour ho hm1) (hU m hmlt)
  set L := g m with hL
  obtain ⟨z, hzN, hzneg, hzL⟩ := exists_beyond_neg
    (f := fun y => -(o * insideFun φ y)) (y := φ.toFun 1 m) hne
    (by simp [insideFun, φ.left_inv, hm1])
    ((((contDiff_insideFun φ).differentiable (by simp)) _).const_mul o).neg
    (sign_mul_self down) (by
      have e := ((((contDiff_insideFun φ).differentiable (by simp)) (φ.toFun 1 m)).hasFDerivAt
        |>.const_mul o).fun_neg.fderiv
      rw [e]
      simpa using hs.summit_up)
    ((φ.smooth_inv_at 1).continuous.continuousAt.preimage_mem_nhds
      (show Nm ∈ 𝓝 (φ.invFun 1 (φ.toFun 1 m)) by rwa [φ.left_inv]))
  obtain ⟨w₀, rfl⟩ : ∃ w₀, φ.toFun 1 w₀ = z := ⟨_, φ.right_inv 1 z⟩
  rw [mem_preimage, φ.left_inv] at hzN
  have hw₀ : w₀ ∈ W := ⟨(hcol _).2 (by simpa [insideFun, φ.left_inv] using hzneg),
    hl.lt_summit.trans hzL⟩
  set K := connectedComponentIn W w₀ with hKdef
  have hreach : ReachesPole down
      (connectedComponentIn (beyond down φ σ D) (φ.toFun 1 w₀)) := by
    refine reachesPole_of_beyondLevel_subset (L := L) ?_ ?_
    · rintro rfl
      simp only [hL, hgdef, directedHeight, sign, if_true, neg_one_mul, radialHeight]
      linarith [pow_pos (norm_pos_iff.2 hne) 2]
    · refine IsPreconnected.subset_connectedComponentIn (isPreconnected_beyondLevel_of_nonneg ?_)
        (show φ.toFun 1 w₀ ∈ beyondLevel down L from hzL)
        fun y (hy : L < sign down * ‖y‖ ^ 2) => ⟨hl.lt_summit.trans hy, ?_⟩
      · rw [hL, hgdef, directedHeight, ← mul_assoc, sign_mul_self, one_mul, radialHeight]
        positivity
      · rintro ⟨d, hd, rfl⟩
        exact (hl.le_summit hg (subset_closure hd)).not_gt hy
  have hmK : m ∈ closure K := mem_closure_iff_nhds.2 fun O hO => by
    have hc : m ∈ closure (interior (O ∩ Nm ∩ {w | g σ < g w}) ∩ colour o) :=
      isOpen_interior.inter_closure ⟨mem_interior_iff_mem_nhds.2
        (inter_mem (inter_mem hO hNm) (hU m hmlt)), mem_closure_colour ho hm1⟩
    obtain ⟨a, ha, hao⟩ := closure_nonempty_iff.1 ⟨m, hc⟩
    obtain ⟨⟨haO, haN⟩, hag⟩ := interior_subset ha
    exact ⟨a, haO, hpairm w₀ ⟨hw₀, hzN⟩ a ⟨⟨hao, hag⟩, haN⟩⟩
  have hxK : x ∈ closure K := mem_closure_component_of_preconnected hg.continuous ho
    hl.isPreconnected (fun y hy => hl.of_mem hy) hl.summit_mem hx hmK
  obtain ⟨hx1, hxlt⟩ := hl.of_mem hx
  obtain ⟨Nx, hNx, hpair⟩ := exists_nhds_colour ho (mem_closure_colour ho hx1) (hU x hxlt)
  obtain ⟨b, hbN, hbK⟩ := mem_closure_iff_nhds.1 hxK Nx hNx
  filter_upwards [hU x hxlt, hNx, hl.eventually_mem hg.continuous hx,
    (φ.smooth_at 1).continuous.continuousAt.eventually
      (hs.eventually_sign _ ⟨x, hx, rfl⟩)] with w hwlt hwN hwD hsign
  rw [show o * (‖w‖ ^ 2 - 1) = o * insideFun φ (φ.toFun 1 w) by simp [insideFun, φ.left_inv]]
  rcases lt_trichotomy (o * insideFun φ (φ.toFun 1 w)) 0 with hneg | hzero | hpos
  · refine iff_of_true (hs.mem_nearSide (hoff w hwlt fun hn => ?_) (hsign.2.2 hneg)) hneg
    simp [insideFun, φ.left_inv, hn] at hneg
  · refine iff_of_false (fun hn => hn.1.2 ⟨w, hwD ?_, rfl⟩) hzero.not_lt
    have : o ≠ 0 := fun e => by simpa [e] using hs.sign_sq
    simpa [insideFun, φ.left_inv, this, sub_eq_zero, pow_eq_one_iff_of_nonneg] using hzero
  · refine iff_of_false (fun hn => hn.2 ?_) hpos.not_gt
    have hwW : w ∈ W := ⟨(hcol w).2 (by simpa [insideFun, φ.left_inv] using hpos), hwlt⟩
    have hwK : w ∈ K := by
      rw [hKdef, connectedComponentIn_eq hbK]
      exact hpair b ⟨connectedComponentIn_subset _ _ hbK, hbN⟩ w ⟨hwW, hwN⟩
    have hmem : φ.toFun 1 w ∈ connectedComponentIn (beyond down φ σ D) (φ.toFun 1 w₀) :=
      (isPreconnected_connectedComponentIn.image _
        (φ.smooth_at 1).continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hw₀))
        ((image_mono (connectedComponentIn_subset _ _)).trans hWB) (mem_image_of_mem _ hwK)
    rwa [← connectedComponentIn_eq hmem]

/-- Next to a simple zero a function is negative on one side. -/
lemma eventually_neg_iff {F : ℝ → ℝ} {a : ℝ} (hF : HasDerivAt F a t) (h0 : F t = 0)
    (ha : a ≠ 0) : ∀ᶠ u in 𝓝 t, F u < 0 ↔ a * (u - t) < 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hF).eventually
    ((continuousAt_const.mul continuousAt_id).eventually
      (lt_mem_nhds (mul_self_pos.2 ha)) : ∀ᶠ s in 𝓝 a, 0 < a * s)
  filter_upwards [eventually_nhdsWithin_iff.1 h] with u hu
  rcases eq_or_ne u t with rfl | hne
  · simp [h0]
  have hq : 0 < a * ((u - t)⁻¹ * F u) := by simpa [slope, h0] using hu hne
  have hm : 0 < a * (u - t) * F u := by
    have hd : u - t ≠ 0 := sub_ne_zero.2 hne
    have := mul_pos hq (pow_two_pos_of_ne_zero hd)
    field_simp at this ⊢
    linarith
  rcases mul_pos_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> intro <;> linarith

/-- At a puncture of an outer leaf, crossed transversally, nearby the knot is on the near side
where a linear function is negative, and its directed height is below that of the puncture where
another is; their slopes agree in sign just when the knot crosses alike. -/
lemma exists_slopes (h : IsPosition M φ) (hl : IsLeaf (directedHeight down φ) σ m D)
    (ho : IsOuter down φ σ D) (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (htD : M.curve t ∈ closure D) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ (CrossesAlike M φ σ t ↔ 0 < a * b) ∧ ∀ᶠ u in 𝓝 t,
      (φ.toFun 1 (M.curve u) ∈ nearSide down φ σ D ↔ a * (u - t) < 0) ∧
      (directedHeight down φ (M.curve u) < directedHeight down φ (M.curve t) ↔
        b * (u - t) < 0) := by
  obtain ⟨o, Z, hs⟩ := exists_isSideFun h.ne_zero hl ho
  have hD := h.curve_mem_of_mem_closure hl htD
  have hn : ‖M.curve t‖ = 1 := (hl.of_mem hD).1
  have hN : HasDerivAt (fun u => ‖M.curve u‖ ^ 2) (deriv (fun u => ‖M.curve u‖ ^ 2) t) t :=
    ((M.contDiff_curve.norm_sq ℝ).differentiable (by simp) t).hasDerivAt
  have hH : HasDerivAt (fun u => radialHeight φ (M.curve u))
      (deriv (fun u => radialHeight φ (M.curve u)) t) t :=
    (((contDiff_radialHeight φ).comp M.contDiff_curve).differentiable (by simp) t).hasDerivAt
  set A := deriv (fun u => ‖M.curve u‖ ^ 2) t with hAdef
  set B := deriv (fun u => radialHeight φ (M.curve u)) t with hBdef
  have hA : A ≠ 0 := by
    rw [hAdef, ((M.contDiff_curve.differentiable (by simp) t).hasDerivAt.norm_sq).deriv]
    exact mul_ne_zero two_ne_zero (ht t hn)
  have hB : B ≠ 0 := h.deriv_ne_zero t hn
  have hsg : sign down ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self down)
  have ho0 : o ≠ 0 := left_ne_zero_of_mul_eq_one hs.sign_sq
  refine ⟨o * A, sign down * B, mul_ne_zero ho0 hA, mul_ne_zero hsg hB, ?_, ?_⟩
  · rw [CrossesAlike, hs.risesOutward_iff hl (h.ne_zero σ hl.norm_saddle), ← hAdef, ← hBdef,
      show o * A * (sign down * B) = sign down * o * (A * B) by ring]
    rcases (mul_ne_zero hsg ho0).lt_or_gt with hso | hso <;>
      rcases (mul_ne_zero hA hB).lt_or_gt with hab | hab
    · exact iff_of_true (iff_of_false hab.not_gt hso.not_gt) (mul_pos_of_neg_of_neg hso hab)
    · exact iff_of_false (fun e => hso.not_gt (e.1 hab)) (mul_neg_of_neg_of_pos hso hab).not_gt
    · exact iff_of_false (fun e => hab.not_gt (e.2 hso)) (mul_neg_of_pos_of_neg hso hab).not_gt
    · exact iff_of_true (iff_of_true hab hso) (mul_pos hso hab)
  · filter_upwards [M.contDiff_curve.continuous.continuousAt.eventually
        (hs.eventually_mem_nearSide_iff hl (h.ne_zero m (hl.of_mem hl.summit_mem).1) hD),
      eventually_neg_iff ((hN.sub_const 1).const_mul o) (by simp [hn]) (mul_ne_zero ho0 hA),
      eventually_neg_iff ((hH.sub_const (radialHeight φ (M.curve t))).const_mul (sign down))
        (by simp) (mul_ne_zero hsg hB)]
      with u h1 h2 h3
    refine ⟨h1.trans h2, Iff.trans ?_ h3⟩
    simp [directedHeight, mul_sub]

/-- From the punctures of an outer leaf the knot descends inside just when it crosses alike
there. -/
theorem descendsInside_iff (h : IsPosition M φ) (hl : IsLeaf (directedHeight down φ) σ m D)
    (ho : IsOuter down φ σ D) (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0) :
    DescendsInside down M φ σ D ↔ ∀ t, M.curve t ∈ closure D → CrossesAlike M φ σ t := by
  refine forall₂_congr fun t htD => ?_
  obtain ⟨a, b, ha, hb, hab, hev⟩ := exists_slopes h hl ho ht htD
  rw [hab, eventually_congr (hev.mono fun u hu => by rw [hu.1, hu.2] :
    ∀ᶠ u in 𝓝 t, _ ↔ (a * (u - t) < 0 ↔ b * (u - t) < 0))]
  constructor
  · intro hiff
    obtain ⟨u, hu, hu0 : t < u⟩ :=
      ((hiff.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] t, _).exists
    have hd : 0 < u - t := sub_pos.2 hu0
    rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hd, neg_pos, ← neg_pos (a := b * _),
      ← neg_mul, mul_pos_iff_of_pos_right hd, neg_pos] at hu
    rcases ha.lt_or_gt with h1 | h1
    · exact mul_pos_of_neg_of_neg h1 (hu.1 h1)
    · exact mul_pos h1 (hb.lt_or_gt.resolve_left fun h2 => h1.not_gt (hu.2 h2))
  · intro hpos
    refine Eventually.of_forall fun u => ?_
    rcases mul_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [mul_neg_iff, h1, h2, h1.not_gt, h2.not_gt]
    · simp [mul_neg_iff, h1, h2, h1.not_gt, h2.not_gt]

/-- With one puncture on the closed leaf, its crossing alone decides. -/
theorem descendsInside_iff_crossesAlike (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) (htD : M.curve t ∈ closure D) :
    DescendsInside down M φ σ D ↔ CrossesAlike M φ σ t :=
  (descendsInside_iff h hl ho ht).trans ⟨fun hd => hd t htD, fun hc s hsD =>
    (crossesAlike_iff_of_curve_eq (hp ⟨mem_range_self s, hsD⟩ ⟨mem_range_self t, htD⟩)).2 hc⟩

/-- When the only puncture of an outer leaf does not cross alike, the strand rising from it runs
in the near side as long as it rises. -/
theorem mem_nearSide_of_rising (h : IsPosition M φ) (hl : IsLeaf (directedHeight down φ) σ m D)
    (ho : IsOuter down φ σ D) (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) (htD : M.curve t ∈ closure D)
    (hbad : ¬ CrossesAlike M φ σ t) {u : ℝ}
    (hd : ∀ v ∈ uIoo t u, deriv (fun v => radialHeight φ (M.curve v)) v ≠ 0)
    (hlt : directedHeight down φ (M.curve t) < directedHeight down φ (M.curve u))
    {v : ℝ} (hv : v ∈ uIcc t u) (hvt : v ≠ t) :
    φ.toFun 1 (M.curve v) ∈ nearSide down φ σ D := by
  set f := fun v => directedHeight down φ (M.curve v) with hfdef
  have hf : ContDiff ℝ ∞ f := (contDiff_directedHeight down φ).comp M.contDiff_curve
  have hsg : sign down ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self down)
  set J := {v | v ∈ uIcc t u ∧ v ≠ t}
  have hJc : IsPreconnected J := isPreconnected_iff_ordConnected.2 ⟨fun p hp' q hq r hr => by
    refine ⟨uIcc_subset_uIcc hp'.1 hq.1 (Icc_subset_uIcc hr), fun hrt => ?_⟩
    subst hrt
    rcases le_total r u with hle | hle <;>
      simp only [J, uIcc_of_le, uIcc_of_ge, hle, mem_ofPred_eq, mem_Icc] at hp' hq
    · exact hp'.2 (le_antisymm hr.1 hp'.1.1)
    · exact hq.2 (le_antisymm hq.1.2 hr.2)⟩
  have hJne : ∀ w ∈ J, f w - f t ≠ 0 := fun w hw e => by
    obtain ⟨hwI, hwt⟩ := hw
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ uIoo t w, deriv f z = 0 := by
      rcases (Ne.symm hwt).lt_or_gt with hlt' | hlt'
      · rw [uIoo_of_le hlt'.le]
        exact exists_deriv_eq_zero hlt' hf.continuous.continuousOn (by linarith)
      · rw [uIoo_of_ge hlt'.le]
        exact exists_deriv_eq_zero hlt' hf.continuous.continuousOn (by linarith)
    refine hd z ?_ ((mul_eq_zero.1 (by
      rwa [show f = fun v => sign down * radialHeight φ (M.curve v) from rfl,
        deriv_const_mul_field'] at hz0)).resolve_left hsg)
    rcases le_total t u with hle | hle
    · rw [uIcc_of_le hle] at hwI
      rw [uIoo_of_le hle]
      rw [uIoo_of_le hwI.1] at hz
      exact ⟨hz.1, hz.2.trans_le hwI.2⟩
    · rw [uIcc_of_ge hle] at hwI
      rw [uIoo_of_ge hle]
      rw [uIoo_of_ge hwI.2] at hz
      exact ⟨hwI.1.trans_lt hz.1, hz.2⟩
  have hut : u ≠ t := fun e => by simp [e] at hlt
  have hJu : u ∈ J := ⟨right_mem_uIcc, hut⟩
  have hrise : ∀ w ∈ J, f t < f w := fun w hw => sub_pos.1 (pos_of_isPreconnected hJc
    (hf.continuous.continuousOn.sub continuousOn_const) hJne hJu hw (sub_pos.2 hlt))
  have hσ : directedHeight down φ σ < f t :=
    (hl.of_mem (h.curve_mem_of_mem_closure hl htD)).2
  set P := (fun w => φ.toFun 1 (M.curve w)) '' J
  have hP : P ⊆ beyond down φ σ D := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hσ.trans (hrise w hw), ?_⟩
    rintro ⟨d, hd', he⟩
    rw [φ.injective_at 1 he] at hd'
    have e : M.curve w = M.curve t :=
      hp ⟨mem_range_self w, subset_closure hd'⟩ ⟨mem_range_self t, htD⟩
    exact (hrise w hw).ne' (congrArg (directedHeight down φ) e)
  -- a first point
  obtain ⟨a, b, ha, hb, hab, hev⟩ := exists_slopes h hl ho ht htD
  have hab' : a * b < 0 :=
    (mul_ne_zero ha hb).lt_or_gt.resolve_right fun h' => hbad (hab.2 h')
  have htJ : t ∈ closure J := by
    rcases (Ne.symm hut).lt_or_gt with h' | h'
    · exact closure_mono (show Ioo t u ⊆ J from
        fun w hw => ⟨Icc_subset_uIcc (Ioo_subset_Icc_self hw), hw.1.ne'⟩)
        (by rw [closure_Ioo h'.ne]; exact left_mem_Icc.2 h'.le)
    · exact closure_mono (show Ioo u t ⊆ J from
        fun w hw => ⟨Icc_subset_uIcc' (Ioo_subset_Icc_self hw), hw.2.ne⟩)
        (by rw [closure_Ioo h'.ne]; exact right_mem_Icc.2 h'.le)
  obtain ⟨w, ⟨hwN, hwH⟩, hwJ⟩ := mem_closure_iff_nhds.1 htJ _ hev
  have hwb : 0 < b * (w - t) := by
    refine (mul_ne_zero hb (sub_ne_zero.2 hwJ.2)).lt_or_gt.resolve_left fun h' => ?_
    exact (hrise w hwJ).not_gt (hwH.2 h')
  have hwa : φ.toFun 1 (M.curve w) ∈ nearSide down φ σ D := hwN.2 (by
    by_contra hn
    nlinarith [mul_nonneg (not_lt.1 hn) hwb.le, mul_pos (neg_pos.2 hab')
      (pow_two_pos_of_ne_zero (sub_ne_zero.2 hwJ.2))])
  have hsub : P ⊆ connectedComponentIn (beyond down φ σ D) (φ.toFun 1 (M.curve w)) :=
    (hJc.image _ ((φ.smooth_at 1).continuous.comp
      M.contDiff_curve.continuous).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hwJ) hP
  refine ⟨hP (mem_image_of_mem _ ⟨hv, hvt⟩), ?_⟩
  rw [← connectedComponentIn_eq (hsub (mem_image_of_mem _ ⟨hv, hvt⟩))]
  exact hwa.2

/-- When moreover the near side is clean, that strand meets the sphere nowhere as long as it
rises. -/
theorem norm_curve_ne_one_of_rising (h : IsPosition M φ)
    (hl : IsLeaf (directedHeight down φ) σ m D) (ho : IsOuter down φ σ D)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0)
    (hp : (range M.curve ∩ closure D).Subsingleton) (htD : M.curve t ∈ closure D)
    (hbad : ¬ CrossesAlike M φ σ t) (hcl : IsCleanInside down φ σ D) {u : ℝ}
    (hd : ∀ v ∈ uIoo t u, deriv (fun v => radialHeight φ (M.curve v)) v ≠ 0)
    (hlt : directedHeight down φ (M.curve t) < directedHeight down φ (M.curve u))
    {v : ℝ} (hv : v ∈ uIcc t u) (hvt : v ≠ t) : ‖M.curve v‖ ≠ 1 := fun hn =>
  hcl _ hn (mem_nearSide_of_rising h hl ho ht hp htD hbad hd hlt hv hvt)

end Canon.BridgeSphere
