import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Circles

/-!
# The Seifert circles as closed curves

The pieces of a cycle of `seifertNext` close up to a smooth Jordan curve, and so does the shadow
of a component without a crossing. Different circles are disjoint; in the middle part of a window
they are exactly the two curves `p = ± width q`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon.LinkDiagram.ProjectionFrame

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The Seifert circles: the cycles of the successor and the components without a crossing. -/
abbrev SeifertCircle : Type :=
  D.SeifertCycle ⊕ {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i}

/-- The circle that leaves a crossing by a strand. -/
def circleThrough (v : Fin D.numCrossings × Bool) : F.SeifertCircle := .inl ⟦v⟧

lemma circleThrough_seifertNext (v : Fin D.numCrossings × Bool) :
    F.circleThrough (D.seifertNext v) = F.circleThrough v :=
  congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))

/-- The pieces that follow one another from a strand. -/
def loopFrom (v : Fin D.numCrossings × Bool) (τ : ℝ) : ℝ × ℝ :=
  F.piece ((D.seifertNext ^ ⌊τ⌋) v) (Int.fract τ)

lemma loopFrom_int_add (v : Fin D.numCrossings × Bool) (j : ℤ) {x : ℝ}
    (hx : x ∈ Ioo (-1 / 4 : ℝ) 1) :
    F.loopFrom v (j + x) = F.piece ((D.seifertNext ^ j) v) x := by
  rcases le_or_gt 0 x with h | h
  · rw [loopFrom, show ⌊(j : ℝ) + x⌋ = j by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨h, hx.2⟩, add_zero],
      Int.fract_intCast_add, Int.fract_eq_self.2 ⟨h, hx.2⟩]
  · have hfl : ⌊(j : ℝ) + x⌋ = j - 1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hx.1], by linarith⟩
    rw [loopFrom, hfl, Int.fract, hfl, show ((j : ℝ) + x - ((j - 1 : ℤ) : ℝ)) = 1 + x by
      push_cast; ring, F.piece_one_add _ (abs_lt.2 ⟨by linarith [hx.1], by linarith⟩),
      ← Equiv.Perm.mul_apply, ← zpow_one_add]
    simp

lemma eventually_loopFrom (v : Fin D.numCrossings × Bool) (τ : ℝ) :
    F.loopFrom v =ᶠ[𝓝 τ] fun σ => F.piece ((D.seifertNext ^ ⌊τ⌋) v) (σ - ⌊τ⌋) := by
  filter_upwards [eventually_gt_nhds (show (⌊τ⌋ : ℝ) - 1 / 4 < τ by linarith [Int.floor_le τ]),
    eventually_lt_nhds (Int.lt_floor_add_one τ)] with σ h₁ h₂
  have := F.loopFrom_int_add v ⌊τ⌋ (x := σ - ⌊τ⌋) ⟨by linarith, by linarith⟩
  rwa [add_sub_cancel] at this

lemma contDiff_loopFrom (v : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.loopFrom v) :=
  contDiff_iff_contDiffAt.2 fun τ =>
    (((F.contDiff_piece _).comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (F.eventually_loopFrom v τ)

lemma deriv_loopFrom (v : Fin D.numCrossings × Bool) (τ : ℝ) :
    deriv (F.loopFrom v) τ = deriv (F.piece ((D.seifertNext ^ ⌊τ⌋) v)) (Int.fract τ) := by
  rw [(F.eventually_loopFrom v τ).deriv_eq, deriv_comp_sub_const, Int.fract]

/-- The number of pieces of the circle through a strand. -/
def circleLength (v : Fin D.numCrossings × Bool) : ℕ := minimalPeriod D.seifertNext v

lemma circleLength_pos (_F : ProjectionFrame D L) (v : Fin D.numCrossings × Bool) :
    0 < circleLength v :=
  minimalPeriod_pos_of_mem_periodicPts (D.seifertNext.injective.mem_periodicPts v)

lemma zpow_circleLength (_F : ProjectionFrame D L) (v : Fin D.numCrossings × Bool) (n : ℤ) :
    (D.seifertNext ^ ((circleLength v : ℤ) * n)) v = v := by
  rw [zpow_mul]
  refine Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ?_ n
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  exact iterate_minimalPeriod

lemma circleLength_dvd (F : ProjectionFrame D L) {v : Fin D.numCrossings × Bool} {a b : ℤ}
    (h : (D.seifertNext ^ a) v = (D.seifertNext ^ b) v) : (circleLength v : ℤ) ∣ b - a := by
  have hm := F.circleLength_pos v
  set m := (circleLength v : ℤ)
  have hfix : (D.seifertNext ^ (b - a)) v = v := by
    apply (D.seifertNext ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
    exact h.symm
  rw [← Int.emod_add_mul_ediv (b - a) m, zpow_add, Equiv.Perm.mul_apply,
    F.zpow_circleLength] at hfix
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (b - a) (b := m) (by omega))
  have hlt : r < circleLength v := by
    have := Int.emod_lt_of_pos (b - a) (b := m) (by omega)
    omega
  rw [hr, zpow_natCast, Equiv.Perm.coe_pow] at hfix
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact Int.dvd_of_emod_eq_zero hr
  · exact absurd (IsPeriodicPt.minimalPeriod_le hr0 hfix) (not_le.2 hlt)

lemma periodic_loopFrom (v : Fin D.numCrossings × Bool) :
    Periodic (F.loopFrom v) (circleLength v : ℝ) := by
  intro τ
  rw [loopFrom, loopFrom, show (circleLength v : ℝ) = ((circleLength v : ℤ) : ℝ) by simp,
    Int.floor_add_intCast, Int.fract_add_intCast, zpow_add, Equiv.Perm.mul_apply]
  rw [show (D.seifertNext ^ (circleLength v : ℤ)) v = v by
    simpa using F.zpow_circleLength v 1]

/-- A Seifert circle as a curve of period one. -/
def loop : F.SeifertCircle → ℝ → ℝ × ℝ
  | .inl q => fun t => F.loopFrom q.out (circleLength q.out * t)
  | .inr i => L.shadow i

lemma not_isDoublePoint_free (i : {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i}) (t : ℝ) :
    ¬ L.IsDoublePoint (i.1, t) := fun h => by
  obtain ⟨x, hx⟩ := (F.isVia.2.1 (i.1, Int.fract t)).2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    (L.isDoublePoint_iff_of_eq_add_int i.1 _ ⌊t⌋).1 (by rw [Int.fract_add_floor]; exact h)⟩
  exact i.2 x (by rw [hx])

/-- A component without a crossing meets no window. -/
lemma shadow_free_ne_chart (i : {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i}) (t : ℝ)
    (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    L.shadow i t ≠ F.chart c w := fun he => by
  rcases F.eq_axis c w hw (i.1, t) he with ⟨-, h, -⟩ | ⟨-, h, -⟩
  exacts [i.2 (c, true) h.symm, i.2 (c, false) h.symm]

lemma isSmoothJordanCurve_loop (k : F.SeifertCircle) : IsSmoothJordanCurve (F.loop k) := by
  rcases k with q | i
  · set v := q.out
    have hm : (0 : ℝ) < circleLength v := Nat.cast_pos.2 (F.circleLength_pos v)
    refine ⟨(F.contDiff_loopFrom v).comp (contDiff_const.mul contDiff_id), fun t => ?_,
      fun t => ?_, fun s t h => ?_⟩
    · show F.loopFrom v _ = F.loopFrom v _
      rw [mul_add, mul_one, F.periodic_loopFrom]
    · show deriv (fun t => F.loopFrom v ((circleLength v : ℝ) * t)) t ≠ 0
      rw [deriv_comp_mul_left, smul_ne_zero_iff, F.deriv_loopFrom]
      exact ⟨hm.ne', F.deriv_piece_ne_zero _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    · obtain ⟨hv, hu⟩ := F.piece_injective ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
      obtain ⟨n, hn⟩ := F.circleLength_dvd hv
      refine ⟨n, mul_left_cancel₀ hm.ne' ?_⟩
      have h1 := Int.fract_add_floor ((circleLength v : ℝ) * s)
      have h2 := Int.fract_add_floor ((circleLength v : ℝ) * t)
      have h3 : ((⌊(circleLength v : ℝ) * t⌋ : ℤ) : ℝ) - ⌊(circleLength v : ℝ) * s⌋ =
          (circleLength v : ℝ) * n := by exact_mod_cast hn
      rw [hu] at h1
      linarith
  · refine ⟨L.contDiff_shadow_infty _, L.shadow_periodic _, fun t => F.isGeneric.immersed _ t,
      fun s t h => ?_⟩
    obtain ⟨-, n, hn⟩ := sameParam_of_shadow_eq (x := (i.1, s)) (y := (i.1, t))
      (F.not_isDoublePoint_free i s) h
    exact ⟨n, hn⟩

/-- Every piece lies on its circle, with a parameter at which the velocities agree up to a
positive factor. -/
lemma exists_loop_eq_piece (v : Fin D.numCrossings × Bool) {u : ℝ}
    (hu : u ∈ Ioo (-1 / 4 : ℝ) 1) :
    ∃ t, F.loop (F.circleThrough v) t = F.piece v u ∧
      ∃ a : ℝ, 0 < a ∧ deriv (F.loop (F.circleThrough v)) t = a • deriv (F.piece v) u := by
  set w := (⟦v⟧ : D.SeifertCycle).out
  obtain ⟨j, hj⟩ : Equiv.Perm.SameCycle D.seifertNext w v :=
    Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid D.seifertNext) v
  have hm : (0 : ℝ) < circleLength w := Nat.cast_pos.2 (F.circleLength_pos w)
  have hev : ∀ x ∈ Ioo (-1 / 4 : ℝ) 1, F.loopFrom w (j + x) = F.piece v x := fun x hx => by
    rw [F.loopFrom_int_add w j hx, hj]
  refine ⟨((j : ℝ) + u) / circleLength w, ?_, circleLength w, hm, ?_⟩
  · show F.loopFrom w _ = _
    rw [mul_div_cancel₀ _ hm.ne', hev u hu]
  · show deriv (fun t => F.loopFrom w ((circleLength w : ℝ) * t)) _ = _
    rw [deriv_comp_mul_left, mul_div_cancel₀ _ hm.ne']
    congr 1
    have h1 : (fun x : ℝ => F.loopFrom w (j + x)) =ᶠ[𝓝 u] F.piece v := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx using hev x hx
    rw [← h1.deriv_eq, deriv_comp_const_add]

/-- A point of a circle is on one of its pieces or, for a circle without a crossing, on the
shadow. -/
lemma mem_range_loop (k : F.SeifertCircle) {x : ℝ × ℝ} (hx : x ∈ range (F.loop k)) :
    (∃ v, k = F.circleThrough v ∧ ∃ u ∈ Ico (0 : ℝ) 1, x = F.piece v u) ∨
      ∃ i, k = .inr i ∧ x ∈ range (L.shadow i.1) := by
  rcases k with q | i
  · obtain ⟨t, rfl⟩ := hx
    refine Or.inl ⟨_, ?_, _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
    conv_lhs => rw [← Quotient.out_eq q]
    exact congrArg Sum.inl (Quotient.sound (Equiv.Perm.sameCycle_zpow_right.2 (.refl _ _)))
  · exact Or.inr ⟨i, rfl, hx⟩

/-- A point of a piece is in a window only at its ends. -/
lemma piece_eq_chart {v : Fin D.numCrossings × Bool} {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    {c : Fin D.numCrossings} {w : ℝ × ℝ} (hw : w ∈ openSquare 3) (hw2 : |w.2| < 2)
    (h : F.piece v u = F.chart c w) :
    ∃ b, F.circleThrough v = F.circleThrough (c, b) ∧
      w.1 = branchSign b * SeifertBand.width w.2 := by
  have key : ∀ (v' : Fin D.numCrossings × Bool) (q : ℝ), |q| ≤ 2 → F.arc v' q = F.chart c w →
      ∃ b, v' = (c, b) ∧ w.1 = branchSign b * SeifertBand.width w.2 := by
    rintro ⟨c', b⟩ q hq he
    have hc : c' = c := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_window c' c hne) ⟨_, window_mem hq, rfl⟩ ⟨w, hw, he.symm⟩
    subst hc
    obtain rfl := F.injOn_window c' (window_mem hq) hw he
    exact ⟨b, rfl, rfl⟩
  rcases lt_or_ge u (1 / 4) with h1 | h1
  · rw [F.piece_of_lt v h1] at h
    obtain ⟨b, hb, hb'⟩ := key v _ (abs_le.2 ⟨by linarith [hu.1], by linarith⟩) h
    exact ⟨b, by rw [hb], hb'⟩
  rcases lt_or_ge u (3 / 4) with h2 | h2
  · rw [F.piece_of_mem v ⟨h1, h2⟩] at h
    exact absurd h (F.shadow_ne_chart v (F.travel_mem_Icc v ⟨h1, h2.le⟩) c hw hw2)
  · rw [F.piece_of_ge v h2] at h
    obtain ⟨b, hb, hb'⟩ := key _ _ (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩) h
    exact ⟨b, by rw [← hb, F.circleThrough_seifertNext], hb'⟩

lemma shadow_free_ne_piece (i : {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i}) (t : ℝ)
    (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    L.shadow i t ≠ F.piece v u := fun he => by
  rcases lt_or_ge u (1 / 4) with h1 | h1
  · rw [F.piece_of_lt v h1] at he
    exact F.shadow_free_ne_chart i t _
      (window_mem (abs_le.2 ⟨by linarith [hu.1], by linarith⟩)) he
  rcases lt_or_ge u (3 / 4) with h2 | h2
  · rw [F.piece_of_mem v ⟨h1, h2⟩] at he
    exact i.2 v (sameParam_of_shadow_eq (x := (i.1, t))
      (y := ((F.strand v).1, (F.strand v).2 + F.travel v u)) (F.not_isDoublePoint_free i t)
      he).1.symm
  · rw [F.piece_of_ge v h2] at he
    exact F.shadow_free_ne_chart i t _
      (window_mem (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩)) he

/-- Different circles are disjoint. -/
lemma disjoint_range_loop {k k' : F.SeifertCircle} (h : k ≠ k') :
    Disjoint (range (F.loop k)) (range (F.loop k')) := by
  refine disjoint_left.2 fun x hx hx' => h ?_
  rcases F.mem_range_loop k hx with ⟨v, rfl, u, hu, rfl⟩ | ⟨i, rfl, s, rfl⟩ <;>
    rcases F.mem_range_loop k' hx' with ⟨v', rfl, u', hu', he⟩ | ⟨i', rfl, s', he⟩
  · rw [(F.piece_injective hu hu' he).1]
  · exact absurd he (F.shadow_free_ne_piece i' s' v hu)
  · exact absurd he (F.shadow_free_ne_piece i s v' hu')
  · exact congrArg Sum.inr (Subtype.ext (sameParam_of_shadow_eq (x := (i.1, s)) (y := (i'.1, s'))
      (F.not_isDoublePoint_free i s) he.symm).1)

lemma hasDerivAt_arc (v : Fin D.numCrossings × Bool) (q : ℝ) :
    HasDerivAt (F.arc v) (F.chartDeriv v.1 (branchSign v.2 * SeifertBand.width q, q)
      (branchSign v.2 * deriv SeifertBand.width q, 1)) q :=
  (F.hasFDerivAt_chart v.1 _).comp_hasDerivAt q
    ((((SeifertBand.contDiff_width.differentiable (by simp)) q).hasDerivAt.const_mul _).prodMk
      (hasDerivAt_id q))

/-- The corner by a strand is on the circle through it, run with `q` increasing. -/
lemma exists_loop_eq_arc (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 2) :
    ∃ t, F.loop (F.circleThrough (c, b)) t = F.arc (c, b) q ∧
      ∃ a : ℝ, 0 < a ∧ deriv (F.loop (F.circleThrough (c, b))) t =
        a • F.chartDeriv c (branchSign b * SeifertBand.width q, q)
          (branchSign b * deriv SeifertBand.width q, 1) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hq
  obtain ⟨t, ht, a, ha, hd⟩ :=
    F.exists_loop_eq_piece (c, b) (u := q / 8) ⟨by linarith, by linarith⟩
  have hev : F.piece (c, b) =ᶠ[𝓝 (q / 8)] fun x => F.arc (c, b) (8 * x) := by
    filter_upwards [eventually_lt_nhds (show q / 8 < 1 / 4 by linarith)] with x hx
      using F.piece_of_lt _ hx
  refine ⟨t, ?_, a * 8, by positivity, ?_⟩
  · rw [ht, hev.eq_of_nhds]; congr 1; ring
  · rw [hd, hev.deriv_eq, deriv_comp_mul_left, show 8 * (q / 8) = q by ring,
      (F.hasDerivAt_arc (c, b) q).deriv, smul_smul]

/-- The middle of an edge is on the circle through it, run forwards. -/
lemma exists_loop_eq_edgeShadow (v : Fin D.numCrossings × Bool) {u : ℝ}
    (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ t, F.loop (F.circleThrough v) t = F.edgeShadow v u ∧
      ∃ a : ℝ, 0 < a ∧ deriv (F.loop (F.circleThrough v)) t =
        a • deriv (L.shadow (F.strand v).1) ((F.strand v).2 + F.travel v u) := by
  obtain ⟨t, ht, a, ha, hd⟩ :=
    F.exists_loop_eq_piece v (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hev : F.piece v =ᶠ[𝓝 u] F.edgeShadow v := by
    filter_upwards [eventually_gt_nhds (show 1 / 8 < u by linarith [hu.1]),
      eventually_lt_nhds (show u < 7 / 8 by linarith [hu.2])] with x hx₁ hx₂
    rcases lt_or_ge x (1 / 4) with hx | hx
    · rw [F.piece_of_lt v hx, F.edgeShadow_eq_arc v hx₁.le (by linarith)]
    rcases lt_or_ge x (3 / 4) with hx' | hx'
    · exact F.piece_of_mem v ⟨hx, hx'⟩
    · rw [F.piece_of_ge v hx', F.edgeShadow_eq_arc_next v (by linarith) hx₂.le]
  have h1 := (((L.contDiff_shadow_infty (F.strand v).1).differentiable (by simp)
    ((F.strand v).2 + F.travel v u)).hasDerivAt).scomp u
    (((F.contDiff_travel v).differentiable (by simp) u).hasDerivAt.const_add (F.strand v).2)
  refine ⟨t, by rw [ht, hev.eq_of_nhds], a * deriv (F.travel v) u,
    mul_pos ha (F.deriv_travel_pos v u), ?_⟩
  rw [hd, (h1.congr_of_eventuallyEq hev).deriv, smul_smul]

/-- In the middle part of a window the circles are the two corners. -/
lemma chart_mem_range_loop_iff (k : F.SeifertCircle) (c : Fin D.numCrossings) {w : ℝ × ℝ}
    (hw : w ∈ openSquare 3) (hw2 : |w.2| < 2) :
    F.chart c w ∈ range (F.loop k) ↔
      ∃ b, k = F.circleThrough (c, b) ∧ w.1 = branchSign b * SeifertBand.width w.2 := by
  constructor
  · intro h
    rcases F.mem_range_loop k h with ⟨v, rfl, u, hu, he⟩ | ⟨i, rfl, s, he⟩
    · exact F.piece_eq_chart hu hw hw2 he.symm
    · exact absurd he (F.shadow_free_ne_chart i s c hw)
  · rintro ⟨b, rfl, hb⟩
    obtain ⟨t, ht, -⟩ := F.exists_loop_eq_arc c b hw2
    exact ⟨t, ht.trans (congrArg (F.chart c) (Prod.ext hb.symm rfl))⟩

/-- Every parameter of the link is in a window, in the middle of an edge, or on a component
without a crossing. -/
lemma param_cases (i : Fin L.numComponents) (t : ℝ) :
    (∃ x q, |q| < 2 ∧ (F.strand x).1 = i ∧ ∃ k : ℤ, t = (F.strand x).2 + F.size * q + k) ∨
    (∃ v u, u ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ (F.strand v).1 = i ∧
      ∃ k : ℤ, t = (F.strand v).2 + F.travel v u + k) ∨
    ∀ x, (F.strand x).1 ≠ i := by
  classical
  by_cases hfree : ∀ x, (F.strand x).1 ≠ i
  · exact Or.inr (Or.inr hfree)
  push Not at hfree
  obtain ⟨x₀, hx₀⟩ := hfree
  obtain ⟨v, hv, hmin⟩ := (Finset.univ.filter fun x => (F.strand x).1 = i).exists_min_image
    (fun x => Int.fract (t - (F.strand x).2)) ⟨x₀, by simp [hx₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hmin
  set a := Int.fract (t - (F.strand v).2) with ha
  have ht : t = (F.strand v).2 + a + ⌊t - (F.strand v).2⌋ := by
    linarith [Int.fract_add_floor (t - (F.strand v).2)]
  have ha0 : 0 ≤ a := Int.fract_nonneg _
  have ha1 : a < 1 := Int.fract_lt_one _
  have hs := F.size_pos
  have hgap := F.size_lt_gap v
  obtain ⟨k, hk⟩ := F.next_snd v
  have hlt : a < F.gap v := by
    by_contra! hge
    have h := hmin ((D.seifertNext v).1, !(D.seifertNext v).2) ((F.next_fst v).trans hv)
    rw [show t - (F.strand ((D.seifertNext v).1, !(D.seifertNext v).2)).2 =
      (a - F.gap v) + ((⌊t - (F.strand v).2⌋ + k : ℤ) : ℝ) by push_cast; linarith,
      Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h
    linarith
  rcases lt_or_ge a (2 * F.size) with h₁ | h₁
  · refine Or.inl ⟨v, a / F.size, ?_, hv, ⌊t - (F.strand v).2⌋, ?_⟩
    · rw [abs_of_nonneg (by positivity), div_lt_iff₀ hs]
      exact h₁
    · rw [mul_div_cancel₀ _ hs.ne']
      exact ht
  rcases lt_or_ge (F.gap v - 2 * F.size) a with h₂ | h₂
  · refine Or.inl ⟨((D.seifertNext v).1, !(D.seifertNext v).2), (a - F.gap v) / F.size, ?_,
      (F.next_fst v).trans hv, ⌊t - (F.strand v).2⌋ + k, ?_⟩
    · rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs, abs_lt]
      constructor <;> linarith
    · rw [mul_div_cancel₀ _ hs.ne']
      push_cast
      linarith
  · obtain ⟨u, hu, hua⟩ := F.exists_travel_eq v ⟨h₁, h₂⟩
    exact Or.inr (Or.inl ⟨v, u, hu, hv, _, hua ▸ ht⟩)

/-- A function cutting out a Seifert circle. -/
def level (k : F.SeifertCircle) : ℝ × ℝ → ℝ :=
  (F.isSmoothJordanCurve_loop k).exists_isJordanLevel.choose

/-- The side of a Seifert circle on which its level function increases, as a sign. -/
def levelSign (k : F.SeifertCircle) : ℝ :=
  (F.isSmoothJordanCurve_loop k).exists_isJordanLevel.choose_spec.choose

lemma isJordanLevel (k : F.SeifertCircle) :
    IsJordanLevel (F.loop k) (F.level k) (F.levelSign k) :=
  (F.isSmoothJordanCurve_loop k).exists_isJordanLevel.choose_spec.choose_spec

open Classical in
/-- The number of circles inside a circle. -/
def rank (k : F.SeifertCircle) : ℕ :=
  Nat.card {k' : F.SeifertCircle // ∀ t, 0 < F.level k (F.loop k' t)}

/-- A circle inside another has the smaller rank, and its closed domain is inside. -/
lemma rank_lt_or_disjoint {k k' : F.SeifertCircle} (h : k ≠ k') :
    (F.rank k' < F.rank k ∧ ∀ x, 0 ≤ F.level k' x → 0 < F.level k x) ∨
    (F.rank k < F.rank k' ∧ ∀ x, 0 ≤ F.level k x → 0 < F.level k' x) ∨
    ∀ x, 0 ≤ F.level k x → F.level k' x < 0 := by
  have key : ∀ a b : F.SeifertCircle, a ≠ b → (∀ t, 0 < F.level a (F.loop b t)) →
      F.rank b < F.rank a ∧ ∀ x, 0 ≤ F.level b x → 0 < F.level a x := by
    intro a b hab hin
    have hsub : ∀ x, 0 ≤ F.level b x → 0 < F.level a x := fun x =>
      (F.isJordanLevel a).pos_of_nonneg (F.isJordanLevel b) hin
    refine ⟨?_, hsub⟩
    have hss : {k'' | ∀ t, 0 < F.level b (F.loop k'' t)} ⊂
        {k'' | ∀ t, 0 < F.level a (F.loop k'' t)} := by
      refine ssubset_iff_subset_ne.2 ⟨fun k'' hk t => hsub _ (hk t).le, fun he => ?_⟩
      have hmem : b ∈ {k'' | ∀ t, 0 < F.level b (F.loop k'' t)} := he ▸ hin
      exact (hmem 0).ne' (((F.isJordanLevel b).eq_zero_iff _).2 (mem_range_self 0))
    exact Set.ncard_lt_ncard hss
  rcases (F.isJordanLevel k).pos_or_neg_on (F.isSmoothJordanCurve_loop k')
    (F.disjoint_range_loop h) with hin | hout
  · exact Or.inl (key k k' h hin)
  rcases (F.isJordanLevel k').pos_or_neg_on (F.isSmoothJordanCurve_loop k)
    (F.disjoint_range_loop h.symm) with hin' | hout'
  · exact Or.inr (Or.inl (key k' k h.symm hin'))
  · exact Or.inr (Or.inr fun x =>
      (F.isJordanLevel k').neg_of_nonneg (F.isJordanLevel k) hout' hout)

end Canon.LinkDiagram.ProjectionFrame
