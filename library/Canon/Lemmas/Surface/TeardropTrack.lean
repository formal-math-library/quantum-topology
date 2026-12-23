import Canon.Lemmas.Surface.BranchTrack
import Canon.Lemmas.Surface.TrackTransverse

/-!
# A track with a loop that returns from behind

In the plane without `(-2, 0)`, `(-1, 0)` and `(1, 0)` take the loop `y ^ 2 = x ^ 4 (4 - x)`,
`0 ≤ x ≤ 4`, which leaves the origin and comes back to it along the axis, with the tails
`y = 0`, `x ≤ 0` and `x = 4`, `0 ≤ y`.  Three arcs meet tangentially at the origin and at the tip
`(4, 0)` of the loop.

## Main results

* `TeardropTrack.exists_hasArcs`: the local shape of the carrier.
* `TeardropTrack.isTransverse_of_mem`: vectors that cross the carrier.
-/

open Filter Set Topology Real

noncomputable section

namespace TeardropTrack

open AxisTrack BranchTrack Surface.TrackDouble

/-- Half the height of the loop. -/
def bulge (s : ℝ) : ℝ := height s * √(4 - s)

theorem continuous_bulge : Continuous bulge :=
  continuous_height.mul (continuous_const.sub continuous_id).sqrt

theorem bulge_nonneg (s : ℝ) : 0 ≤ bulge s := mul_nonneg (height_nonneg s) (sqrt_nonneg _)

theorem bulge_of_nonpos {s : ℝ} (h : s ≤ 0) : bulge s = 0 := by
  rw [bulge, height_of_nonpos h, zero_mul]

theorem bulge_of_le {s : ℝ} (h : 4 ≤ s) : bulge s = 0 := by
  rw [bulge, sqrt_eq_zero'.2 (by linarith), mul_zero]

/-- The loop with its two tails. -/
def carrier : Set space :=
  {x | ((x : Plane) 0 ≤ 4 ∧ |(x : Plane) 1| = bulge ((x : Plane) 0)) ∨
    ((x : Plane) 0 = 4 ∧ 0 ≤ (x : Plane) 1)}

theorem isClosed_carrier : IsClosed carrier :=
  ((isClosed_le (continuous_coord 0) continuous_const).inter
    (isClosed_eq (continuous_coord 1).abs (continuous_bulge.comp (continuous_coord 0)))).union
    ((isClosed_eq (continuous_coord 0) continuous_const).inter
      (isClosed_le continuous_const (continuous_coord 1)))

/-- The switch at the other end of the loop. -/
def tip : space := ⟨pt 4, mem_space_of_height (Or.inr (by norm_num [pt]))⟩

/-- The loop as a curve. -/
def loop (s : ℝ) : Plane := !₂[4 - s ^ 2, (4 - s ^ 2) ^ 2 * s]

/-- The parameter of the loop. -/
def param (q : Plane) : ℝ := q 1 / q 0 ^ 2

theorem param_loop {s : ℝ} (h : (loop s) 0 ≠ 0) : param (loop s) = s := by
  have h' : 4 - s ^ 2 ≠ 0 := by simpa [loop] using h
  simp [param, loop]; field_simp

theorem loop_param_eq_iff {q : Plane} (h : 0 < q 0) :
    loop (param q) = q ↔ q 0 = 4 - param q ^ 2 := by
  constructor
  · intro e
    simpa [loop] using (congrArg (fun r : Plane => r 0) e).symm
  · intro e
    ext i
    fin_cases i
    · simp [loop, ← e]
    · simp [loop, ← e]; simp [param]; field_simp

theorem abs_eq_bulge_iff {q : Plane} (h : 0 < q 0) :
    (q 0 ≤ 4 ∧ |q 1| = bulge (q 0)) ↔ loop (param q) = q := by
  rw [loop_param_eq_iff h, bulge, height_of_nonneg h.le]
  have hp : q 1 = param q * q 0 ^ 2 := by rw [param]; field_simp
  have h2 : 0 < q 0 ^ 2 := by positivity
  constructor
  · rintro ⟨h4, e⟩
    rw [hp, abs_mul, abs_of_pos h2, mul_comm] at e
    have e' := mul_left_cancel₀ h2.ne' e
    rw [← sq_abs, e', sq_sqrt (by linarith)]; ring
  · intro e
    refine ⟨by nlinarith [sq_nonneg (param q)], ?_⟩
    rw [hp, abs_mul, abs_of_pos h2, mul_comm, show 4 - q 0 = param q ^ 2 by linarith,
      sqrt_sq_eq_abs]

theorem hasDerivAt_loop (s : ℝ) :
    HasDerivAt loop !₂[-(2 * s), (4 - s ^ 2) ^ 2 - 4 * s ^ 2 * (4 - s ^ 2)] s := by
  have h0 : HasDerivAt (fun s : ℝ => 4 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 4
  have h1 : HasDerivAt (fun s : ℝ => (4 - s ^ 2) ^ 2 * s)
      ((4 - s ^ 2) ^ 2 - 4 * s ^ 2 * (4 - s ^ 2)) s :=
    ((h0.pow 2).mul (hasDerivAt_id' s)).congr_deriv (by simp; ring)
  have h : HasDerivAt (fun s : ℝ => ![4 - s ^ 2, (4 - s ^ 2) ^ 2 * s])
      ![-(2 * s), (4 - s ^ 2) ^ 2 - 4 * s ^ 2 * (4 - s ^ 2)] s :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  have h2 := (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h
  exact h2

theorem deriv_loop_ne_zero (s : ℝ) : deriv loop s ≠ 0 := fun h => by
  rw [(hasDerivAt_loop s).deriv] at h
  have h0 : s = 0 := by simpa using congrArg (fun q : Plane => q 0) h
  have h1 := congrArg (fun q : Plane => q 1) h
  norm_num [h0] at h1

theorem contDiff_loop : ContDiff ℝ 1 loop := contDiff_euclidean.2 fun i => by
  fin_cases i
  · exact contDiff_const.sub (contDiff_id.pow 2)
  · exact ((contDiff_const.sub (contDiff_id.pow 2)).pow 2).mul contDiff_id

/-! ### Local shape -/

/-- Near the point `x` the carrier consists of `n` arcs from `x` that are tangent to `v`, some of
them opposite, and no other switch is near. -/
def HasArcs (x : space) (n : ℕ) (v : Plane) : Prop :=
  ∃ (U : Set space) (c : Fin n → ℝ → Plane),
    IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ {origin, tip} ⊆ {x} ∧
    chartAt Plane x '' (carrier ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
    (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
      InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
    Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
    ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)

/-- Where the carrier is a regular curve it has two arcs. -/
theorem hasArcs_of_curve {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ) (hγ' : ∀ s, deriv γ s ≠ 0)
    {O : Set Plane} (hO : IsOpen O) {p : Plane → ℝ} (hp : ContinuousOn p O)
    (hpγ : ∀ s, γ s ∈ O → p (γ s) = s)
    (hK : ∀ y : space, (y : Plane) ∈ O → (y ∈ carrier ↔ γ (p y) = y))
    (h0 : pt 0 ∉ O) (h4 : pt 4 ∉ O) {x : space} (hxO : (x : Plane) ∈ O) (hxK : x ∈ carrier) :
    HasArcs x 2 (deriv γ (p x)) := by
  obtain ⟨U, c, h1, h2, h3, hUO, h5⟩ := exists_arcs_of_curve (K := carrier) hγ hγ'
    (hO.inter space.isOpen) inter_subset_right (hp.mono inter_subset_left)
    (fun s hs => hpγ s hs.1) (fun y hy => hK y hy.1) (x := x) ⟨hxO, x.2⟩ hxK
  refine ⟨U, c, h1, h2, h3, ?_, h5⟩
  rintro y ⟨hy, rfl | rfl⟩
  · exact absurd (hUO hy).1 h0
  · exact absurd (hUO hy).1 h4

theorem isOpen_pos (i : Fin 2) : IsOpen {q : Plane | 0 < q i} :=
  isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

theorem continuousOn_param : ContinuousOn param {q | 0 < q 0} :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn.div
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2).continuousOn
    fun _ hq => pow_ne_zero 2 (ne_of_gt hq)

/-- On the left tail there are two arcs. -/
theorem hasArcs_left {x : space} (hx : x ∈ carrier) (h : (x : Plane) 0 < 0) :
    HasArcs x 2 !₂[1, 0] := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => (!₂[s, 0] : Plane)) !₂[1, 0] s := by
    have h : HasDerivAt (fun s : ℝ => ![s, 0]) ![1, 0] s :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_id' s
        · exact hasDerivAt_const s 0
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h
  rw [← (hd ((x : Plane) 0)).deriv]
  refine hasArcs_of_curve (γ := fun s => !₂[s, 0]) (p := fun q => q 0) (O := {q | q 0 < 0})
    (contDiff_euclidean.2 fun i => ?_) (fun s e => ?_)
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn (fun s _ => by simp)
    (fun y hy => ?_) (by simp [pt]) (by simp [pt]) h hx
  · fin_cases i
    exacts [contDiff_id, contDiff_const]
  · rw [(hd s).deriv] at e
    simpa using congrArg (fun q : Plane => q 0) e
  · have hy' : (y : Plane) 0 < 0 := hy
    have hb := bulge_of_nonpos hy'.le
    constructor
    · rintro (⟨-, e⟩ | ⟨e, -⟩)
      · rw [hb, abs_eq_zero] at e
        ext i; fin_cases i <;> simp [e]
      · linarith
    · intro e
      have e1 : (y : Plane) 1 = 0 := by simpa using (congrArg (fun q : Plane => q 1) e).symm
      exact Or.inl ⟨by linarith, by rw [hb, e1, abs_zero]⟩

/-- On the loop there are two arcs. -/
theorem hasArcs_loop {x : space} (hx : x ∈ carrier) (h : 0 < (x : Plane) 0)
    (h4 : (x : Plane) 0 < 4) : HasArcs x 2 (deriv loop (param x)) := by
  refine hasArcs_of_curve (O := {q | 0 < q 0} ∩ {q | q 0 < 4}) contDiff_loop deriv_loop_ne_zero
    ((isOpen_pos 0).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const))
    (continuousOn_param.mono inter_subset_left) (fun s hs => param_loop (ne_of_gt hs.1))
    (fun y hy => ?_) (by simp [pt]) (by simp [pt]) ⟨h, h4⟩ hx
  rw [← abs_eq_bulge_iff hy.1]
  exact ⟨fun h => h.resolve_right fun h' => (ne_of_lt hy.2) h'.1, Or.inl⟩

/-- On the right tail there are two arcs. -/
theorem hasArcs_right {x : space} (hx : (x : Plane) 0 = 4) (h : 0 < (x : Plane) 1) :
    HasArcs x 2 !₂[0, 1] := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => (!₂[4, s] : Plane)) !₂[0, 1] s := by
    have h : HasDerivAt (fun s : ℝ => ![4, s]) ![0, 1] s :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const s 4
        · exact hasDerivAt_id' s
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h
  rw [← (hd ((x : Plane) 1)).deriv]
  refine hasArcs_of_curve (γ := fun s => !₂[4, s]) (p := fun q => q 1)
    (O := {q | 0 < q 1} ∩ ({q | 0 < q 0} ∩ (fun q => param q ^ 2 + q 0) ⁻¹' Ioi 4))
    (contDiff_euclidean.2 fun i => ?_) (fun s e => ?_)
    ((isOpen_pos 1).inter ((((continuousOn_param.pow 2).add
      (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn).isOpen_inter_preimage
        (isOpen_pos 0) isOpen_Ioi)))
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn (fun s _ => by simp)
    (fun y hy => ?_) (by simp [pt]) (by simp [pt])
    ⟨h, by simp [hx], ?_⟩ (Or.inr ⟨hx, h.le⟩)
  · fin_cases i
    exacts [contDiff_const, contDiff_id]
  · rw [(hd s).deriv] at e
    simpa using congrArg (fun q : Plane => q 1) e
  · obtain ⟨h1, h0, h2⟩ := hy
    have h2' : 4 < param y ^ 2 + (y : Plane) 0 := h2
    constructor
    · rintro (e | ⟨e, -⟩)
      · rw [abs_eq_bulge_iff h0, loop_param_eq_iff h0] at e
        linarith
      · ext i; fin_cases i <;> simp [e]
    · intro e
      exact Or.inr ⟨by simpa using (congrArg (fun q : Plane => q 0) e).symm, le_of_lt h1⟩
  · have hp : 0 < param x := by rw [param, hx]; positivity
    show 4 < param x ^ 2 + (x : Plane) 0
    rw [hx]
    linarith [pow_pos hp 2]

theorem deriv_loop_arc (a b t : ℝ) :
    deriv (fun t => loop (a + b * t)) t = b • deriv loop (a + b * t) :=
  ((contDiff_loop.differentiable one_ne_zero _).hasDerivAt.scomp t
    (((hasDerivAt_id' t).const_mul b).const_add a |>.congr_deriv (mul_one _))).deriv

/-- A piece of the loop, run through with constant speed in the parameter. -/
theorem loop_arc {a b : ℝ} (hb : b ≠ 0) (hab : InjOn (fun t => loop (a + b * t)) (Icc 0 1))
    {v : Plane} (hv : ∃ k : ℝ, deriv loop a = k • v) {x : space} (hx : (x : Plane) = loop a) :
    loop (a + b * 0) = chartAt Plane x x ∧ ContDiff ℝ 1 (fun t => loop (a + b * t)) ∧
      (∀ t, deriv (fun t => loop (a + b * t)) t ≠ 0) ∧
      InjOn (fun t => loop (a + b * t)) (Icc 0 1) ∧
      ∃ k : ℝ, deriv (fun t => loop (a + b * t)) 0 = k • v := by
  refine ⟨by rw [mul_zero, add_zero, chartAt_apply, hx],
    contDiff_loop.comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun t h => ?_, hab,
    ?_⟩
  · rw [deriv_loop_arc] at h
    exact (smul_ne_zero hb (deriv_loop_ne_zero _)) h
  · obtain ⟨k, hk⟩ := hv
    exact ⟨b * k, by rw [deriv_loop_arc, mul_zero, add_zero, hk, smul_smul]⟩

/-- The points of the carrier over a positive first coordinate below `4` lie on the loop. -/
theorem mem_carrier_iff_loop {y : space} (h : 0 < (y : Plane) 0) (h4 : (y : Plane) 0 < 4) :
    y ∈ carrier ↔ loop (param y) = y := by
  rw [← abs_eq_bulge_iff h]
  exact ⟨fun h => h.resolve_right fun h' => h4.ne h'.1, Or.inl⟩

/-- At the origin there are three arcs. -/
theorem hasArcs_origin : HasArcs origin 3 !₂[1, 0] := by
  let c : Fin 3 → ℝ → Plane :=
    ![fun t => !₂[-(1 / 2) * t, 0], fun t => loop (2 + -1 * t), fun t => loop (-2 + 1 * t)]
  have hd (s : ℝ) : HasDerivAt (c 0) ((-(1 / 2) : ℝ) • !₂[1, 0]) s := by
    have h : HasDerivAt (fun s : ℝ => ![-(1 / 2) * s, 0]) ![-(1 / 2), 0] s :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using (hasDerivAt_id' s).const_mul (-(1 / 2) : ℝ)
        · exact hasDerivAt_const s 0
    refine ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
    ext i; fin_cases i <;> simp
  have h2 : deriv loop 2 = (-4 : ℝ) • !₂[1, 0] := by
    rw [(hasDerivAt_loop 2).deriv]; ext i; fin_cases i <;> norm_num
  have h2' : deriv loop (-2) = (4 : ℝ) • !₂[1, 0] := by
    rw [(hasDerivAt_loop (-2)).deriv]; ext i; fin_cases i <;> norm_num
  have e1 (t : ℝ) : c 1 t = !₂[4 - (2 - t) ^ 2, (4 - (2 - t) ^ 2) ^ 2 * (2 - t)] := by
    simp [c, loop, ← sub_eq_add_neg]
  have e2 (t : ℝ) : c 2 t = !₂[4 - (2 - t) ^ 2, -((4 - (2 - t) ^ 2) ^ 2 * (2 - t))] := by
    have h1 : (-2 + 1 * t : ℝ) = -(2 - t) := by ring
    simp only [c, Matrix.cons_val, loop, h1, neg_sq, mul_neg]
  have key {s : ℝ} (h0 : 0 < 4 - s ^ 2) (h3 : 4 - s ^ 2 < 3) : loop s ∈
      chartAt Plane origin '' (carrier ∩ {y | -(1 / 2) < (y : Plane) 0 ∧ (y : Plane) 0 < 3}) := by
    have h1 : (loop s) 1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 h0.ne') fun e => by rw [e] at h3; norm_num at h3
    exact ⟨⟨loop s, mem_space_of_height (Or.inl h1)⟩,
      ⟨(mem_carrier_iff_loop (y := ⟨loop s, _⟩) h0 (h3.trans (by norm_num))).2
        (by rw [param_loop h0.ne']), (by norm_num : -(1 / 2 : ℝ) < 0).trans h0, h3⟩, rfl⟩
  refine ⟨{y | -(1 / 2) < (y : Plane) 0 ∧ (y : Plane) 0 < 3}, c,
    (isOpen_lt continuous_const (continuous_coord 0)).inter
      (isOpen_lt (continuous_coord 0) continuous_const), by simp [origin, pt],
    by rw [chartAt_source]; exact subset_univ _, ?_, ?_, fun i => ?_, ?_, 0, 1, ?_⟩
  · rintro y ⟨hy, rfl | rfl⟩
    · rfl
    · have := hy.2; norm_num [tip, pt] at this
  · ext q
    constructor
    · rintro ⟨y, ⟨hy, hl, hr⟩, rfl⟩
      rw [chartAt_apply, chartAt_apply]
      rcases le_or_gt ((y : Plane) 0) 0 with hn | hn
      · have hy1 : (y : Plane) 1 = 0 := by
          rcases hy with ⟨-, e⟩ | ⟨e, -⟩
          · rwa [bulge_of_nonpos hn, abs_eq_zero] at e
          · linarith
        rcases hn.eq_or_lt with hn | hn
        · refine mem_insert_iff.2 (Or.inl ?_)
          ext j; fin_cases j <;> simp [origin, pt, hn, hy1]
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, -2 * (y : Plane) 0,
            ⟨by linarith, by linarith⟩, ?_⟩)
          ext j; fin_cases j <;> simp [c, hy1]
      · have e := (mem_carrier_iff_loop hn (hr.trans (by norm_num))).1 hy
        have e0 := (loop_param_eq_iff hn).1 e
        rcases le_or_gt 0 (param y) with hp | hp
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, 2 - param y,
            ⟨by nlinarith, by nlinarith⟩, ?_⟩)
          show loop (2 + -1 * (2 - param y)) = y
          rw [show (2 + -1 * (2 - param y) : ℝ) = param y by ring, e]
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨2, 2 + param y,
            ⟨by nlinarith, by nlinarith⟩, ?_⟩)
          show loop (-2 + 1 * (2 + param y)) = y
          rw [show (-2 + 1 * (2 + param y) : ℝ) = param y by ring, e]
    · intro hq
      rw [chartAt_apply] at hq
      rcases mem_insert_iff.1 hq with rfl | hq
      · exact ⟨origin, ⟨Or.inl (by simp [origin, pt, bulge_of_nonpos]), by simp [origin, pt]⟩, rfl⟩
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        fin_cases i
        · have hb : (c 0 t) 0 = -(1 / 2) * t := rfl
          have hb1 : (c 0 t) 1 = 0 := rfl
          have h0 : -(1 / 2) < (c 0 t) 0 ∧ (c 0 t) 0 < 0 := by
            rw [hb]; constructor <;> linarith [ht.1, ht.2]
          refine ⟨⟨c 0 t, mem_space_of_height (Or.inr ⟨by linarith, by linarith, by linarith⟩)⟩,
            ⟨Or.inl ⟨by linarith [h0.2], ?_⟩, h0.1, by show (c 0 t) 0 < 3; linarith [h0.2]⟩, rfl⟩
          show |(c 0 t) 1| = bulge ((c 0 t) 0)
          rw [hb1, abs_zero, bulge_of_nonpos h0.2.le]
        · exact key (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
        · exact key (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
  · fin_cases i
    · refine ⟨?_, contDiff_euclidean.2 fun i => ?_, fun t h => ?_, fun t _ t' _ h => ?_, -(1 / 2),
        (hd 0).deriv⟩
      · ext j; fin_cases j <;> simp [c, chartAt_apply, origin, pt]
      · fin_cases i
        exacts [contDiff_const.mul contDiff_id, contDiff_const]
      · simpa using congrArg (fun q : Plane => q 0) ((hd t).deriv.symm.trans h)
      · simpa [c] using congrArg (fun q : Plane => q 0) h
    · refine loop_arc (by norm_num) (fun t ht t' ht' h => ?_) ⟨-4, h2⟩ ?_
      · have h' : 4 - (2 + -1 * t) ^ 2 = 4 - (2 + -1 * t') ^ 2 := congrArg (fun q : Plane => q 0) h
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      · ext j; fin_cases j <;> norm_num [origin, pt, loop]
    · refine loop_arc (by norm_num) (fun t ht t' ht' h => ?_) ⟨4, h2'⟩ ?_
      · have h' : 4 - (-2 + 1 * t) ^ 2 = 4 - (-2 + 1 * t') ^ 2 := congrArg (fun q : Plane => q 0) h
        nlinarith [ht.1, ht.2, ht'.1, ht'.2]
      · ext j; fin_cases j <;> norm_num [origin, pt, loop]
  · let f : Plane → Fin 3 := fun q => if q 0 < 0 then 0 else if 0 < q 1 then 1 else 2
    have hf : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f (c i t) = i := fun i t ht => by
      have h0 : 0 < 4 - (2 - t) ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 : 0 < (4 - (2 - t) ^ 2) ^ 2 * (2 - t) :=
        mul_pos (pow_pos h0 2) (by linarith [ht.2])
      fin_cases i
      · exact if_pos (by show -(1 / 2) * t < 0; linarith [ht.1])
      · show f (c 1 t) = 1
        rw [e1]
        exact (if_neg h0.le.not_gt).trans (if_pos h1)
      · show f (c 2 t) = 2
        rw [e2]
        exact (if_neg h0.le.not_gt).trans (if_neg (neg_neg_of_pos h1).le.not_gt)
    refine fun i j hij => Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    exact hij ((hf i t ht).symm.trans ((congrArg f h.symm).trans (hf j t' ht')))
  · have h := deriv_loop_arc 2 (-1) 0
    rw [mul_zero, add_zero, h2] at h
    rw [(hd 0).deriv, show deriv (c 1) 0 = _ from h,
      show -((-1 : ℝ) • (-4 : ℝ) • (!₂[1, 0] : Plane)) = (8 : ℝ) • (-(1 / 2) : ℝ) • !₂[1, 0] by
        rw [← neg_smul, smul_smul, smul_smul]; norm_num]
    exact SameRay.sameRay_nonneg_smul_right _ (by norm_num)

/-- At the tip of the loop there are three arcs. -/
theorem hasArcs_tip : HasArcs tip 3 !₂[0, 1] := by
  let c : Fin 3 → ℝ → Plane :=
    ![fun t => !₂[4, 16 * t], fun t => loop (0 + 1 * t), fun t => loop (0 + -1 * t)]
  have hd (s : ℝ) : HasDerivAt (c 0) ((16 : ℝ) • !₂[0, 1]) s := by
    have h : HasDerivAt (fun s : ℝ => ![4, 16 * s]) ![0, 16] s :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const s 4
        · simpa using (hasDerivAt_id' s).const_mul (16 : ℝ)
    refine ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
    ext i; fin_cases i <;> simp
  have h2 : deriv loop 0 = (16 : ℝ) • !₂[0, 1] := by
    rw [(hasDerivAt_loop 0).deriv]; ext i; fin_cases i <;> norm_num
  have hsq {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : 0 < 4 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hinj {b : ℝ} (hb : b = 1 ∨ b = -1) : InjOn (fun t => loop (0 + b * t)) (Icc 0 1) := by
    intro t ht t' ht' h
    have hm {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 + b * u ∈ Icc (-1 : ℝ) 1 := by
      rcases hb with rfl | rfl <;> constructor <;> linarith [hu.1, hu.2]
    have h' := congrArg param h
    dsimp only at h'
    rw [param_loop (hsq (hm ht)).ne', param_loop (hsq (hm ht')).ne'] at h'
    rcases hb with rfl | rfl <;> linarith
  have key {s : ℝ} (h1 : -1 < s) (h1' : s < 1) : loop s ∈
      chartAt Plane tip '' (carrier ∩ {y | 0 < (y : Plane) 0 ∧ |param y| < 1}) := by
    have h0 : (loop s) 0 = 4 - s ^ 2 := rfl
    have h3 : 3 < (loop s) 0 := by rw [h0]; nlinarith
    have hp : 0 < (loop s) 0 := by linarith
    exact ⟨⟨loop s, mem_space_of_height (Or.inr ⟨by linarith, by linarith, by linarith⟩)⟩,
      ⟨Or.inl ((abs_eq_bulge_iff hp).2 (by rw [param_loop hp.ne'])), hp,
        by show |param (loop s)| < 1; rw [param_loop hp.ne']; exact abs_lt.2 ⟨h1, h1'⟩⟩, rfl⟩
  refine ⟨{y | 0 < (y : Plane) 0 ∧ |param y| < 1}, c, ?_, by simp [tip, pt, param],
    by rw [chartAt_source]; exact subset_univ _, ?_, ?_, fun i => ?_, ?_, 1, 2, ?_⟩
  · exact (continuousOn_param.abs.isOpen_inter_preimage (isOpen_pos 0) isOpen_Iio).preimage
      continuous_subtype_val
  · rintro y ⟨hy, rfl | rfl⟩
    · have := hy.1; norm_num [origin, pt] at this
    · rfl
  · ext q
    constructor
    · rintro ⟨y, ⟨hy, h0, hp⟩, rfl⟩
      rw [chartAt_apply, chartAt_apply]
      obtain ⟨hp, hp'⟩ := abs_lt.1 hp
      rcases hy with hy | ⟨h4, h1⟩
      · have e := (abs_eq_bulge_iff h0).1 hy
        rcases lt_trichotomy (param y) 0 with hn | hn | hn
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨2, -param y, ⟨by linarith, by linarith⟩, ?_⟩)
          show loop (0 + -1 * -param y) = y
          rw [show (0 + -1 * -param y : ℝ) = param y by ring, e]
        · refine mem_insert_iff.2 (Or.inl ?_)
          rw [← e, hn]
          ext j; fin_cases j <;> simp [loop, tip, pt]
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, param y, ⟨hn, hp'⟩, ?_⟩)
          show loop (0 + 1 * param y) = y
          rw [zero_add, one_mul, e]
      · have e : (y : Plane) 1 = 16 * param y := by rw [param, h4]; ring
        rcases h1.eq_or_lt with h1 | h1
        · refine mem_insert_iff.2 (Or.inl ?_)
          ext j; fin_cases j <;> simp [tip, pt, h4, ← h1]
        · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, param y, ⟨by linarith, hp'⟩, ?_⟩)
          ext j; fin_cases j <;> simp [c, h4, e]
    · intro hq
      rw [chartAt_apply] at hq
      rcases mem_insert_iff.1 hq with rfl | hq
      · exact ⟨tip, ⟨Or.inr ⟨rfl, le_rfl⟩, by simp [tip, pt, param]⟩, rfl⟩
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        fin_cases i
        · refine ⟨⟨c 0 t, mem_space_of_height (Or.inr ?_)⟩, ⟨Or.inr ⟨rfl, ?_⟩, ?_, ?_⟩, rfl⟩
          · norm_num [c]
          · show 0 ≤ 16 * t; linarith [ht.1]
          · show (0 : ℝ) < 4; norm_num
          · show |16 * t / 4 ^ 2| < 1
            rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        · exact key (by linarith [ht.1]) (by linarith [ht.2])
        · exact key (by linarith [ht.2]) (by linarith [ht.1])
  · fin_cases i
    · refine ⟨?_, contDiff_euclidean.2 fun i => ?_, fun t h => ?_, fun t _ t' _ h => ?_, 16,
        (hd 0).deriv⟩
      · ext j; fin_cases j <;> simp [c, chartAt_apply, tip, pt]
      · fin_cases i
        exacts [contDiff_const, contDiff_const.mul contDiff_id]
      · simpa using congrArg (fun q : Plane => q 1) ((hd t).deriv.symm.trans h)
      · simpa [c] using congrArg (fun q : Plane => q 1) h
    · exact loop_arc (by norm_num) (hinj (Or.inl rfl)) ⟨16, h2⟩
        (by ext j; fin_cases j <;> norm_num [tip, pt, loop])
    · exact loop_arc (by norm_num) (hinj (Or.inr rfl)) ⟨16, h2⟩
        (by ext j; fin_cases j <;> norm_num [tip, pt, loop])
  · let f : Plane → Fin 3 := fun q => if q 0 = 4 then 0 else if 0 < q 1 then 1 else 2
    have hf : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f (c i t) = i := fun i t ht => by
      have h2 : 0 < t ^ 2 := pow_pos ht.1 2
      have h0 : 0 < (4 - t ^ 2) ^ 2 := pow_pos (hsq ⟨by linarith [ht.1], ht.2.le⟩) 2
      fin_cases i
      · exact if_pos rfl
      · refine (if_neg ?_).trans (if_pos ?_)
        · show 4 - (0 + 1 * t) ^ 2 ≠ 4
          rw [zero_add, one_mul]; linarith
        · show 0 < (4 - (0 + 1 * t) ^ 2) ^ 2 * (0 + 1 * t)
          rw [zero_add, one_mul]; exact mul_pos h0 ht.1
      · refine (if_neg ?_).trans (if_neg ?_)
        · show 4 - (0 + -1 * t) ^ 2 ≠ 4
          rw [zero_add, neg_one_mul, neg_sq]; linarith
        · show ¬0 < (4 - (0 + -1 * t) ^ 2) ^ 2 * (0 + -1 * t)
          rw [zero_add, neg_one_mul, neg_sq, mul_neg]
          exact (neg_neg_of_pos (mul_pos h0 ht.1)).le.not_gt
    refine fun i j hij => Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    exact hij ((hf i t ht).symm.trans ((congrArg f h.symm).trans (hf j t' ht')))
  · have h := deriv_loop_arc 0 1 0
    have h' := deriv_loop_arc 0 (-1) 0
    rw [mul_zero, add_zero, h2] at h h'
    rw [show deriv (c 1) 0 = _ from h, show deriv (c 2) 0 = _ from h', neg_smul, neg_neg]

/-- The local shape of the carrier: three arcs at the two switches and two elsewhere, horizontal in
no point over `4` and vertical only there. -/
theorem exists_hasArcs {x : space} (hx : x ∈ carrier) : ∃ (n : ℕ) (v : Plane), HasArcs x n v ∧
    ((x : Plane) 0 = 4 ↔ v 0 = 0) ∧ (x ∉ ({origin, tip} : Set space) → n = 2) := by
  rcases lt_trichotomy ((x : Plane) 0) 0 with h | h | h
  · exact ⟨2, _, hasArcs_left hx h, iff_of_false (by linarith) (by simp), fun _ => rfl⟩
  · have h1 : (x : Plane) 1 = 0 := by
      rcases hx with ⟨-, e⟩ | ⟨e, -⟩
      · rwa [bulge_of_nonpos h.le, abs_eq_zero] at e
      · linarith
    obtain rfl : x = origin := Subtype.ext (by ext i; fin_cases i <;> simp [origin, pt, h, h1])
    exact ⟨3, _, hasArcs_origin, iff_of_false (by simp [origin, pt]) (by simp),
      fun h => by simp at h⟩
  rcases lt_trichotomy ((x : Plane) 0) 4 with h' | h' | h'
  · refine ⟨2, _, hasArcs_loop hx h h', iff_of_false h'.ne fun e => ?_, fun _ => rfl⟩
    rw [(hasDerivAt_loop _).deriv] at e
    have e0 : param x = 0 := by simpa using e
    have := (loop_param_eq_iff h).1 ((mem_carrier_iff_loop h h').1 hx)
    rw [e0] at this; linarith
  · have h1 : 0 ≤ (x : Plane) 1 := by
      rcases hx with ⟨-, e⟩ | ⟨-, e⟩
      · rw [bulge_of_le h'.ge, abs_eq_zero] at e; exact e.ge
      · exact e
    rcases h1.eq_or_lt with h1 | h1
    · obtain rfl : x = tip := Subtype.ext (by ext i; fin_cases i <;> simp [tip, pt, h', ← h1])
      exact ⟨3, _, hasArcs_tip, iff_of_true h' (by simp), fun h => by simp at h⟩
    · exact ⟨2, _, hasArcs_right h' h1, iff_of_true h' (by simp), fun _ => rfl⟩
  · rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

/-- Vertical vectors cross the carrier where its tangent is not vertical, and horizontal ones where
it is. -/
theorem isTransverse_of_mem {x : space} (hx : x ∈ carrier) {w : Plane} (hw : w ≠ 0)
    (h : if (x : Plane) 0 = 4 then w 1 = 0 else w 0 = 0) : IsTransverse carrier x w := by
  obtain ⟨n, v, ⟨U, c, hU, hxU, hs, -, heq, harc, -⟩, h4, -⟩ := exists_hasArcs hx
  refine isTransverse_of_arcs hU hxU hs heq harc fun hm => hw ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hm
  split_ifs at h with hx4
  · have h0 := h4.1 hx4
    ext i; fin_cases i
    · simp [h0]
    · exact h
  · have h0 : a = 0 := (mul_eq_zero.1 h).resolve_right fun e => hx4 (h4.2 e)
    rw [h0, zero_smul]

end TeardropTrack
