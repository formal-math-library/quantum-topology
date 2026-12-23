import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm

/-!
# The ends of trivial arcs

Outside the open tube of radius one half about the knot the map of a surgery pair carries the
intersection of two levels to that of the dual side. There the two ends of an arc that is trivial
on one of the levels lie on the frontier, in one component of the fibre of the two heights, and
over one point of the core of that side.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.outside`, `Canon.GordonLuecke.SurgeryPair.coreOf`
* `Canon.GordonLuecke.LevelWindow.IsKnotArcEnds`, `Canon.GordonLuecke.LevelWindow.IsDualArcEnds`

## Main results

* `Canon.GordonLuecke.LevelWindow.IsKnotArcEnds.mem_component`
* `Canon.GordonLuecke.LevelWindow.IsDualArcEnds.coreOf_eq`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

/-- An open semicircle is closed up by its two ends. -/
theorem closure_upperHalf :
    closure {w : ℂ | ‖w‖ = 1 ∧ 0 < w.im} = {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  refine subset_antisymm (closure_minimal (fun w hw => ⟨hw.1, hw.2.le⟩)
    ((isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im))) fun w hw => ?_
  have hp : ∀ t : ℝ, 0 < t → 0 < (w + t * Complex.I).im := fun t ht => by
    simp
    linarith [hw.2]
  set f : ℝ → ℂ := fun t => (w + t * Complex.I) / (‖w + t * Complex.I‖ : ℂ) with hf
  have hc : ContinuousAt f 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hw.1]
  refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · simpa [hf, hw.1] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
    have h := hp t ht
    have hn : 0 < ‖w + t * Complex.I‖ := norm_pos_iff.2 fun e => by simp [e] at h
    refine ⟨by rw [hf]; simp [hn.ne'], ?_⟩
    rw [hf]
    simp only [Complex.div_ofReal_im]
    exact div_pos h hn

namespace SurgeryPair

variable (S : SurgeryPair)

/-- The sphere outside the open tube of radius one half about the knot. -/
def outside : Set SphereThree := (S.tube '' (univ ×ˢ ball 0 (1 / 2)))ᶜ

/-- The point of the core over which a point of the tube lies. -/
def coreOf (x : SphereThree) : SphereThree :=
  haveI : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  S.tube ((invFun S.tube x).1, 0)

variable {S}

theorem tube_injective : Injective S.tube := S.seifert.1.isOpenEmbedding.injective

@[simp] theorem coreOf_tube (z : Circle) (w : ℂ) : S.coreOf (S.tube (z, w)) = S.tube (z, 0) := by
  simp [coreOf, leftInverse_invFun S.tube_injective (z, w)]

theorem tube_mem_coreCircle_iff {z : Circle} {w : ℂ} :
    S.tube (z, w) ∈ coreCircle S.tube ↔ w = 0 :=
  ⟨fun ⟨_, hu⟩ => (congrArg Prod.snd (S.tube_injective hu)).symm,
    fun h => ⟨z, by rw [h]⟩⟩

theorem isCompact_outside : IsCompact S.outside :=
  ((S.seifert.1.isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod isOpen_ball)).isClosed_compl).isCompact

theorem notMem_core_of_mem_outside {x : SphereThree} (hx : x ∈ S.outside) :
    x ∉ coreCircle S.tube := fun ⟨z, hz⟩ => hx ⟨(z, 0), ⟨trivial, by simp⟩, hz⟩

theorem tube_mem_outside_iff {z : Circle} {w : ℂ} :
    S.tube (z, w) ∈ S.outside ↔ 1 / 2 ≤ ‖w‖ := by
  simp only [outside, mem_compl_iff, tube_injective.mem_set_image, mem_prod, mem_univ, true_and,
    mem_ball_zero_iff, not_lt]

/-- Off the cores the map carries each solid tube onto the one of the dual knot. -/
theorem map_mem_dualTube_iff {A : Set ℝ} {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    S.map x ∈ S.dualTube '' {q | ‖q.2‖ ∈ A} ↔ x ∈ S.tube '' {q | ‖q.2‖ ∈ A} := by
  constructor
  · rintro ⟨⟨z, w⟩, hw, e⟩
    have hw0 : w ≠ 0 := fun h => (S.image_map.subset (mem_image_of_mem S.map hx))
      (e ▸ ⟨z, by rw [h]⟩)
    refine ⟨(z * Circle.exp w.arg ^ S.framing, w), hw, S.injOn_map
      (fun h => hw0 (S.tube_mem_coreCircle_iff.1 h)) hx ?_⟩
    rw [S.map_tube _ w hw0, ← e, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨(z * Circle.exp w.arg ^ (-S.framing), w), hw,
      (S.map_tube z w fun h => hx (S.tube_mem_coreCircle_iff.2 h)).symm⟩

theorem map_mem_outside_iff {x : SphereThree} (hx : x ∉ coreCircle S.tube) :
    S.map x ∈ S.symm.outside ↔ x ∈ S.outside := by
  have h : ∀ f : Circle × ℂ → SphereThree,
      f '' (univ ×ˢ ball (0 : ℂ) (1 / 2)) = f '' {q | ‖q.2‖ ∈ Iio (1 / 2 : ℝ)} := fun f => by
    congr 1
    ext q
    simp
  exact not_congr ((h S.dualTube).symm ▸ (h S.tube).symm ▸ S.map_mem_dualTube_iff hx)

/-- A point of the frontier outside is at radius one half in the tube. -/
theorem mem_frontier_outside_iff {x : SphereThree} :
    x ∈ frontier S.outside ↔ ∃ z w, ‖w‖ = 1 / 2 ∧ S.tube (z, w) = x := by
  have hC : IsClosed (S.tube '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      S.seifert.1.isOpenEmbedding.continuous).isClosed
  rw [outside, frontier_compl, frontier, IsOpen.interior_eq
    (S.seifert.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))]
  constructor
  · rintro ⟨hc, hn⟩
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := closure_minimal
      (image_mono (prod_mono subset_rfl ball_subset_closedBall)) hC hc
    exact ⟨z, w, le_antisymm (mem_closedBall_zero_iff.1 hw) (tube_mem_outside_iff.1 hn), rfl⟩
  · rintro ⟨z, w, hw, rfl⟩
    refine ⟨image_closure_subset_closure_image S.seifert.1.isOpenEmbedding.continuous
      (mem_image_of_mem _ ?_), tube_mem_outside_iff.2 hw.ge⟩
    rw [closure_prod_eq, closure_univ, closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact ⟨trivial, mem_closedBall_zero_iff.2 hw.le⟩

end SurgeryPair

/-! ### A trivial arc in the tube -/

namespace SphereLevel

variable {f : Circle × ℂ → SphereThree} {L : SphereLevel f} {A : Set SphereThree}
  {D : ℂ → SphereThree}

/-- The two ends of a trivial arc are over one point of the core, at radius one half. -/
theorem IsTrivialArc.exists_ends (h : L.IsTrivialArc A D) (hf : IsOpenEmbedding f) :
    ∃ (z : Circle) (v v' : ℂ), ‖v‖ = 1 / 2 ∧ ‖v'‖ = 1 / 2 ∧ v ≠ v' ∧
      D 1 = f (z, v) ∧ D (-1) = f (z, v') := by
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  set Lo : Set ℂ := {w | ‖w‖ = 1 ∧ w.im ≤ 0}
  have hLo : Lo ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hmem : ∀ w ∈ Lo, ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 / 2 ∧ f q = D w := fun w hw => by
    obtain ⟨q, ⟨-, hq⟩, e⟩ := (h.mem_tube_iff w (hLo hw)).2 hw
    exact ⟨q, mem_closedBall_zero_iff.1 hq, e⟩
  have hpre : IsPreconnected Lo := by
    have : Lo = (fun t : ℝ => Complex.exp (t * Complex.I)) '' Icc (-Real.pi) 0 := by
      ext w
      constructor
      · rintro ⟨hn, hi⟩
        rcases hi.lt_or_eq with hlt | heq
        · refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le, (Complex.arg_neg_iff.2 hlt).le⟩, ?_⟩
          simpa [hn] using Complex.norm_mul_exp_arg_mul_I w
        · have hre : w.re = 1 ∨ w.re = -1 := by
            have := Complex.sq_norm w
            rw [hn, Complex.normSq_apply, heq] at this
            exact (sq_eq_one_iff.1 (by nlinarith))
          rcases hre with hre | hre
          · exact ⟨0, ⟨by linarith [Real.pi_pos], le_rfl⟩, by
              simp [Complex.ext_iff, hre, heq]⟩
          · exact ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, by
              simp [Complex.ext_iff, hre, heq]⟩
      · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
        refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le ht₂ ht₁
    rw [this]
    exact isPreconnected_Icc.image _ (by fun_prop)
  set π₁ : ℂ → Circle := fun w => (invFun f (D w)).1
  have hπc : ContinuousOn π₁ Lo := by
    refine continuous_fst.comp_continuousOn ?_
    have hinv : ContinuousOn (invFun f) (range f) := by
      refine (hf.toOpenPartialHomeomorph f).continuousOn_symm.congr ?_
        |>.mono (by simp)
      rintro _ ⟨q, -, rfl⟩
      rw [leftInverse_invFun hf.injective q]
      exact ((hf.toOpenPartialHomeomorph f).left_inv (by simp)).symm
    exact hinv.comp (h.continuousOn.mono hLo) fun w hw =>
      (hmem w hw).elim fun q hq => ⟨q, hq.2⟩
  have hπ : MapsTo π₁ Lo L.points := fun w hw => by
    obtain ⟨⟨z, v⟩, hv, e⟩ := hmem w hw
    have : π₁ w = z := by simp [π₁, ← e, leftInverse_invFun hf.injective (z, v)]
    rw [this]
    exact Finset.mem_coe.2 ((L.tube_mem_iff z v (by linarith)).1 (e ▸ h.side_eq_zero w (hLo hw)))
  have hone : (1 : ℂ) ∈ Lo := by simp [Lo]
  have hneg : (-1 : ℂ) ∈ Lo := by simp [Lo]
  have heq : π₁ 1 = π₁ (-1) := by
    exact hpre.constant_of_mapsTo L.points.finite_toSet.isDiscrete hπc hπ hone hneg
  -- the ends are limits of points outside the tube
  have hout : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.im → D w ∉ f '' (univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
    intro w hn hi hb
    obtain ⟨u, hu, huU⟩ : ∃ u ∈ {u : ℂ | ‖u‖ = 1 ∧ 0 < u.im},
        D u ∈ f '' (univ ×ˢ ball (0 : ℂ) (1 / 2)) := by
      obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 h.continuousOn _
        (hf.isOpenMap (univ ×ˢ ball (0 : ℂ) (1 / 2)) (isOpen_univ.prod isOpen_ball))
      have hwO : w ∈ O := (hOeq.subset ⟨hb, mem_closedBall_zero_iff.2 hn.le⟩).1
      obtain ⟨u, huO, hu⟩ := mem_closure_iff.1
        (show w ∈ closure {u : ℂ | ‖u‖ = 1 ∧ 0 < u.im} by rw [closure_upperHalf]; exact ⟨hn, hi⟩)
        O hO hwO
      exact ⟨u, hu, (hOeq.symm.subset ⟨huO, mem_closedBall_zero_iff.2 hu.1.le⟩).1⟩
    exact ((h.mem_tube_iff u (mem_closedBall_zero_iff.2 hu.1.le)).1
      (image_mono (prod_mono subset_rfl ball_subset_closedBall) huU)).2.not_gt hu.2
  obtain ⟨⟨z, v⟩, hv, e⟩ := hmem 1 hone
  obtain ⟨⟨z', v'⟩, hv', e'⟩ := hmem (-1) hneg
  have hz : z = z' := by
    simpa [π₁, ← e, ← e', leftInverse_invFun hf.injective (z, v),
      leftInverse_invFun hf.injective (z', v')] using heq
  subst hz
  refine ⟨z, v, v', le_antisymm hv (not_lt.1 fun hlt => hout 1 (by simp) (by simp)
    ⟨(z, v), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, e⟩), le_antisymm hv' (not_lt.1 fun hlt =>
      hout (-1) (by simp) (by simp) ⟨(z, v'), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, e'⟩),
    ?_, e.symm, e'.symm⟩
  rintro rfl
  have := h.injOn (by simp) (by simp) (e.symm.trans e')
  norm_num at this

end SphereLevel

namespace LevelWindow

variable {S : SurgeryPair} (W : LevelWindow S)

/-- The points are the ends, on the side of the knot, of an arc over `q` that is trivial on the
level of the dual knot. -/
def IsKnotArcEnds (q : ℝ × ℝ) (x x' : SphereThree) : Prop :=
  x ∉ coreCircle S.tube ∧ x' ∉ coreCircle S.tube ∧
    ∃ (ha : q.1 ∈ Icc W.lo W.hi) (hb : q.2 ∈ Icc W.dualLo W.dualHi) (D : ℂ → SphereThree),
      (W.dual_interval.level hb).IsTrivialArc
        (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | (W.knot_interval.level ha).side x = 0})) D ∧
      S.map x = D 1 ∧ S.map x' = D (-1)

/-- The points are the ends of an arc over `q` that is trivial on the level of the knot. -/
def IsDualArcEnds (q : ℝ × ℝ) (x x' : SphereThree) : Prop :=
  ∃ (ha : q.1 ∈ Icc W.lo W.hi) (hb : q.2 ∈ Icc W.dualLo W.dualHi) (D : ℂ → SphereThree),
    (W.knot_interval.level ha).IsTrivialArc
      ((coreCircle S.tube)ᶜ ∩ {x | (W.dual_interval.level hb).side (S.map x) = 0}) D ∧
    x = D 1 ∧ x' = D (-1)

variable {W}

/-- A trivial arc on the level of the dual knot has ends on the side of the knot. -/
theorem HasKnotArc.exists_ends {q : ℝ × ℝ} (h : W.HasKnotArc q) :
    ∃ x x', W.IsKnotArcEnds q x x' := by
  obtain ⟨ha, hb, D, hD⟩ := h
  obtain ⟨z, v, v', hv, hv', -, e, e'⟩ := hD.exists_ends S.dual_seifert.1.isOpenEmbedding
  have key : ∀ u : ℂ, ‖u‖ = 1 / 2 → ∃ y ∉ coreCircle S.tube, S.map y = S.dualTube (z, u) :=
    fun u hu => S.exists_map_eq fun h => by
      obtain rfl := (SurgeryPair.tube_mem_coreCircle_iff (S := S.symm)).1 h
      norm_num at hu
  obtain ⟨x, hx, hxe⟩ := key v hv
  obtain ⟨x', hx', hxe'⟩ := key v' hv'
  exact ⟨x, x', hx, hx', ha, hb, D, hD, hxe.trans e.symm, hxe'.trans e'.symm⟩

variable {q : ℝ × ℝ} {x x' : SphereThree}

/-- The image of the closed upper half circle of a trivial arc is in the fibre outside the tube. -/
private theorem mem_fibre {B : ℂ → SphereThree}
    (hB : ContinuousOn B {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hup : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → B w ∈ S.outside ∧ S.heights (B w) = q) {w : ℂ}
    (hn : ‖w‖ = 1) (hi : 0 ≤ w.im) : B w ∈ S.outside ∩ S.heights ⁻¹' {q} := by
  have hcl : IsClosed (S.outside ∩ S.heights ⁻¹' {q}) :=
    (S.contMDiffOn_heights.continuousOn.mono fun _ h => S.notMem_core_of_mem_outside h)
      |>.preimage_isClosed_of_isClosed S.isCompact_outside.isClosed isClosed_singleton
  have hw : w ∈ closure {u : ℂ | ‖u‖ = 1 ∧ 0 < u.im} := by
    rw [closure_upperHalf]; exact ⟨hn, hi⟩
  refine hcl.closure_subset_iff.2 ?_ ((hB.mono ?_).image_closure (mem_image_of_mem B hw))
  · rintro _ ⟨u, hu, rfl⟩
    exact hup u hu.1 hu.2
  · rw [closure_upperHalf]

/-- The closed upper half circle is preconnected. -/
private theorem isPreconnected_upperHalf :
    IsPreconnected {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
  rw [← closure_upperHalf]
  refine IsPreconnected.closure ?_
  have : {w : ℂ | ‖w‖ = 1 ∧ 0 < w.im} =
      (fun t : ℝ => Complex.exp (t * Complex.I)) '' Ioo 0 Real.pi := by
    ext w
    constructor
    · rintro ⟨hn, hi⟩
      have harg : w.arg ≠ 0 ∧ w.arg ≠ Real.pi := by
        constructor <;> intro h
        · linarith [(Complex.arg_eq_zero_iff.1 h).2]
        · linarith [(Complex.arg_eq_pi_iff.1 h).2]
      exact ⟨w.arg, ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hi.le) harg.1.symm,
        lt_of_le_of_ne (Complex.arg_le_pi w) harg.2⟩,
        by simpa [hn] using Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_⟩
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [this]
  exact isPreconnected_Ioo.image _ (by fun_prop)

/-- An upper semicircle that lies in a fibre outside the tube has, with its ends, one component
of the fibre. -/
theorem mapsTo_upperHalf_component {B : ℂ → SphereThree}
    (hB : ContinuousOn B {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hup : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → B w ∈ S.outside ∧ S.heights (B w) = q) :
    MapsTo B {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
      (connectedComponentIn (S.outside ∩ S.heights ⁻¹' {q}) (B 1)) := fun w hw =>
  (isPreconnected_upperHalf.image B hB).subset_connectedComponentIn ⟨1, by simp, rfl⟩
    (image_subset_iff.2 fun _ hu => mem_fibre hB hup hu.1 hu.2) (mem_image_of_mem B hw)

/-- The ends of a trivial arc are on the frontier, over the pair. -/
theorem IsDualArcEnds.mem_component (h : W.IsDualArcEnds q x x') :
    x' ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' {q}) x := by
  obtain ⟨ha, hb, D, hD, rfl, rfl⟩ := h
  have hup : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → D w ∈ S.outside ∧ S.heights (D w) = q := by
    intro w hn hi
    obtain ⟨hc, hs⟩ := hD.upper w hn hi
    have h0 := hD.side_eq_zero w (mem_closedBall_zero_iff.2 hn.le)
    simp only [mem_ofPred_eq, IsLevelInterval.level_side] at hs h0
    refine ⟨fun hb' => ?_, Prod.ext (sub_eq_zero.1 h0) (sub_eq_zero.1 hs)⟩
    exact ((hD.mem_tube_iff w (mem_closedBall_zero_iff.2 hn.le)).1
      (image_mono (prod_mono subset_rfl ball_subset_closedBall) hb')).2.not_gt hi
  exact mapsTo_upperHalf_component
    (hD.continuousOn.mono fun u hu => mem_closedBall_zero_iff.2 hu.1.le) hup
    (show (-1 : ℂ) ∈ {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} by simp)

/-- The ends of a trivial arc on the dual level are joined in the fibre outside the tube. -/
theorem IsKnotArcEnds.mem_component (h : W.IsKnotArcEnds q x x') :
    x' ∈ connectedComponentIn (S.outside ∩ S.heights ⁻¹' {q}) x := by
  obtain ⟨hx, hx', ha, hb, D, hD, e, e'⟩ := h
  set B : ℂ → SphereThree := S.invMap ∘ D
  set Up := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  have hup0 : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im →
      B w ∈ S.outside ∧ S.heights (B w) = q ∧ D w ∉ coreCircle S.dualTube := by
    intro w hn hi
    obtain ⟨y, ⟨hy, hs⟩, hye⟩ := hD.upper w hn hi
    have h0 := hD.side_eq_zero w (mem_closedBall_zero_iff.2 hn.le)
    simp only [mem_ofPred_eq, IsLevelInterval.level_side] at hs h0
    have hB : B w = y := by simp [B, ← hye, S.invMap_map hy]
    rw [hB]
    refine ⟨(S.map_mem_outside_iff hy).1 fun hb' => ?_,
      Prod.ext (sub_eq_zero.1 hs) (by rw [← hye] at h0; exact sub_eq_zero.1 h0),
      hye ▸ S.image_map.subset (mem_image_of_mem _ hy)⟩
    exact ((hD.mem_tube_iff w (mem_closedBall_zero_iff.2 hn.le)).1
      (hye ▸ image_mono (prod_mono subset_rfl ball_subset_closedBall) hb')).2.not_gt hi
  have hoff : ∀ w ∈ Up, D w ∉ coreCircle S.dualTube := by
    rintro w ⟨hn, hi⟩
    rcases hi.lt_or_eq with hi | hi
    · exact (hup0 w hn hi).2.2
    · have hre : w = 1 ∨ w = -1 := by
        have := Complex.sq_norm w
        rw [hn, Complex.normSq_apply, ← hi] at this
        rcases sq_eq_one_iff.1 (show w.re ^ 2 = 1 by nlinarith) with h | h
        exacts [.inl (Complex.ext h hi.symm), .inr (Complex.ext (by simpa using h)
          (by simpa using hi.symm))]
      rcases hre with rfl | rfl
      · exact e ▸ S.image_map.subset (mem_image_of_mem _ hx)
      · exact e' ▸ S.image_map.subset (mem_image_of_mem _ hx')
  have hDc : ContinuousOn D Up :=
    hD.continuousOn.mono fun u (hu : u ∈ Up) => mem_closedBall_zero_iff.2 hu.1.le
  have hinv : ContinuousOn S.invMap (coreCircle S.dualTube)ᶜ := fun y hy =>
    (S.contMDiffAt_invMap hy).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B Up := hinv.comp hDc hoff
  have h := mapsTo_upperHalf_component hBc
    (fun u hn hi => ⟨(hup0 u hn hi).1, (hup0 u hn hi).2.1⟩) (show (-1 : ℂ) ∈ Up by simp [Up])
  simpa [B, ← e, ← e', S.invMap_map hx, S.invMap_map hx'] using h

/-- The ends of a trivial arc on the level of the knot are two points of the frontier over one
point of the core. -/
theorem IsDualArcEnds.coreOf_eq (h : W.IsDualArcEnds q x x') :
    x ∈ frontier S.outside ∧ x' ∈ frontier S.outside ∧ x ≠ x' ∧ S.coreOf x = S.coreOf x' := by
  obtain ⟨ha, hb, D, hD, rfl, rfl⟩ := h
  obtain ⟨z, v, v', hv, hv', hne, e, e'⟩ := hD.exists_ends S.seifert.1.isOpenEmbedding
  refine ⟨SurgeryPair.mem_frontier_outside_iff.2 ⟨z, v, hv, e.symm⟩,
    SurgeryPair.mem_frontier_outside_iff.2 ⟨z, v', hv', e'.symm⟩, fun h => ?_, by simp [e, e']⟩
  rw [e, e'] at h
  exact hne (congrArg Prod.snd (SurgeryPair.tube_injective h))

/-- The ends of a trivial arc on the level of the dual knot are two points of the frontier whose
images are over one point of the dual core. -/
theorem IsKnotArcEnds.coreOf_eq (h : W.IsKnotArcEnds q x x') :
    x ∈ frontier S.outside ∧ x' ∈ frontier S.outside ∧ x ≠ x' ∧
      S.symm.coreOf (S.map x) = S.symm.coreOf (S.map x') := by
  obtain ⟨hx, hx', ha, hb, D, hD, e, e'⟩ := h
  obtain ⟨z, v, v', hv, hv', hne, f₁, f₂⟩ := hD.exists_ends S.dual_seifert.1.isOpenEmbedding
  have key : ∀ {y : SphereThree} {u : ℂ}, y ∉ coreCircle S.tube → ‖u‖ = 1 / 2 →
      S.map y = S.dualTube (z, u) → y ∈ frontier S.outside := fun {y u} hy hu hye => by
    obtain ⟨⟨z', u'⟩, hu', he⟩ := (S.map_mem_dualTube_iff (A := {1 / 2}) hy).1
      ⟨(z, u), hu, hye.symm⟩
    exact SurgeryPair.mem_frontier_outside_iff.2 ⟨z', u', hu', he⟩
  refine ⟨key hx hv (e.trans f₁), key hx' hv' (e'.trans f₂), fun h => hne ?_, ?_⟩
  · subst h
    exact congrArg Prod.snd (S.symm.tube_injective
      (show S.dualTube (z, v) = S.dualTube (z, v') from (e.trans f₁).symm.trans (e'.trans f₂)))
  · rw [e.trans f₁, e'.trans f₂]
    exact (SurgeryPair.coreOf_tube (S := S.symm) z v).trans
      (SurgeryPair.coreOf_tube (S := S.symm) z v').symm

end LevelWindow

end Canon.GordonLuecke

end
