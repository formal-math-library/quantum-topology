/-
The tent move of a triangle.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Triangle

/-!
# The tent move

A piecewise affine homeomorphism of the plane with five pieces pushes the base of a triangle onto
the other two sides, and moves nothing of finitely many given segments, none of which has more
than an end of the base in the triangle.

## Main definitions

* `LowDimensionalTopology.Tower.Plane.tentUp`, `tentDown`: the move along one line.

## Main results

* `LowDimensionalTopology.Tower.Plane.exists_tent`.
-/

open Set Filter Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- The push up along a line: `w` is the height of the tent and `q` the ratio of its slopes. -/
def tentUp (q w y : ℝ) : ℝ :=
  max y (min (q * y) (q⁻¹ * y) + w)

/-- The push down along a line. -/
def tentDown (q w y : ℝ) : ℝ :=
  min y (max (q * (y - w)) (q⁻¹ * (y - w)))

variable {q : ℝ}

/-- The two products with a number below one and its inverse, by sign. -/
theorem min_max_mul (hq : 0 < q) (hq1 : q < 1) (y : ℝ) :
    (0 ≤ y → min (q * y) (q⁻¹ * y) = q * y ∧ max (q * y) (q⁻¹ * y) = q⁻¹ * y) ∧
      (y ≤ 0 → min (q * y) (q⁻¹ * y) = q⁻¹ * y ∧ max (q * y) (q⁻¹ * y) = q * y) := by
  have h : q ≤ q⁻¹ := hq1.le.trans (one_le_inv₀ hq |>.2 hq1.le)
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have := mul_le_mul_of_nonneg_right h hy
    exact ⟨min_eq_left this, max_eq_right this⟩
  · have := mul_le_mul_of_nonpos_right h hy
    exact ⟨min_eq_right this, max_eq_left this⟩

/-- Down after up. -/
theorem tentDown_tentUp (hq : 0 < q) (hq1 : q < 1) (w y : ℝ) :
    tentDown q w (tentUp q w y) = y := by
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hqi : 0 < q⁻¹ := inv_pos.2 hq
  rcases le_total 0 y with hy | hy
  · have e := ((min_max_mul hq hq1 y).1 hy).1
    rcases le_total (q * y + w) y with h | h
    · rw [tentUp, e, max_eq_left h, tentDown, ((min_max_mul hq hq1 (y - w)).1 (by nlinarith)).2]
      refine min_eq_left ?_
      have := mul_le_mul_of_nonneg_left (show q * y ≤ y - w by linarith) hqi.le
      nlinarith
    · rw [tentUp, e, max_eq_right h, tentDown, add_sub_cancel_right,
        ((min_max_mul hq hq1 (q * y)).1 (by positivity)).2, ← mul_assoc, mul_comm q⁻¹, hqq, one_mul]
      exact min_eq_right h
  · have e := ((min_max_mul hq hq1 y).2 hy).1
    rcases le_total (q⁻¹ * y + w) y with h | h
    · rw [tentUp, e, max_eq_left h, tentDown]
      refine min_eq_left (le_max_of_le_left ?_)
      have := mul_le_mul_of_nonneg_left (show q⁻¹ * y ≤ y - w by linarith) hq.le
      nlinarith
    · rw [tentUp, e, max_eq_right h, tentDown, add_sub_cancel_right,
        ((min_max_mul hq hq1 (q⁻¹ * y)).2 (mul_nonpos_of_nonneg_of_nonpos hqi.le hy)).2,
        ← mul_assoc, hqq, one_mul]
      exact min_eq_right h

/-- Up after down. -/
theorem tentUp_tentDown (hq : 0 < q) (hq1 : q < 1) (w y : ℝ) :
    tentUp q w (tentDown q w y) = y := by
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hqi : 0 < q⁻¹ := inv_pos.2 hq
  rcases le_total 0 (y - w) with hy | hy
  · have e := ((min_max_mul hq hq1 (y - w)).1 hy).2
    rcases le_total y (q⁻¹ * (y - w)) with h | h
    · rw [tentDown, e, min_eq_left h, tentUp]
      refine max_eq_left ?_
      have := min_le_left (q * y) (q⁻¹ * y)
      have := mul_le_mul_of_nonneg_left h hq.le
      nlinarith
    · rw [tentDown, e, min_eq_right h, tentUp,
        ((min_max_mul hq hq1 (q⁻¹ * (y - w))).1 (by positivity)).1, ← mul_assoc, hqq, one_mul,
        sub_add_cancel]
      exact max_eq_right h
  · have e := ((min_max_mul hq hq1 (y - w)).2 hy).2
    rcases le_total y (q * (y - w)) with h | h
    · rw [tentDown, e, min_eq_left h, tentUp]
      refine max_eq_left ?_
      have := min_le_right (q * y) (q⁻¹ * y)
      have := mul_le_mul_of_nonneg_left h hqi.le
      nlinarith
    · rw [tentDown, e, min_eq_right h, tentUp,
        ((min_max_mul hq hq1 (q * (y - w))).2 (mul_nonpos_of_nonneg_of_nonpos hq.le hy)).1,
        ← mul_assoc, mul_comm q⁻¹, hqq, one_mul, sub_add_cancel]
      exact max_eq_right h

/-- A push from nowhere lower than the foot of the tent is none. -/
theorem tentUp_eq_self (hq : 0 < q) {w y : ℝ} (h : w ≤ (1 - q) * y ∨ (1 - q) * y + q * w ≤ 0) :
    tentUp q w y = y := by
  refine max_eq_left ?_
  rcases h with h | h
  · linarith [min_le_left (q * y) (q⁻¹ * y)]
  · have := min_le_right (q * y) (q⁻¹ * y)
    have := mul_le_mul_of_nonneg_left h (inv_pos.2 hq).le
    have e : q⁻¹ * ((1 - q) * y + q * w) = q⁻¹ * y - y + w := by field_simp
    linarith

variable (B : AffineBasis (Fin 3) ℝ ℂ)

/-- The two linear heights of the tent. -/
def tentSide : Bool → ℂ →ᵃ[ℝ] ℝ
  | true => (2 : ℝ) • B.coord 0 + B.coord 1
  | false => (2 : ℝ) • B.coord 2 + B.coord 1

/-- The height of the tent. -/
def tentHeight (z : ℂ) : ℝ :=
  min (tentSide B true z) (tentSide B false z)

/-- The direction of the push. -/
def tentDir : ℂ :=
  B 1 - (1 / 2 : ℝ) • (B 0 + B 2)

/-- The coordinates along the push. -/
theorem coord_add_tentDir (z : ℂ) (s : ℝ) :
    B.coord 1 (z + s • tentDir B) = B.coord 1 z + s ∧
      B.coord 0 (z + s • tentDir B) = B.coord 0 z - s / 2 ∧
      B.coord 2 (z + s • tentDir B) = B.coord 2 z - s / 2 := by
  have hlin : ∀ l, B.coord l (z + s • tentDir B) =
      B.coord l z + s * (B.coord l (B 1) - (B.coord l (B 0) + B.coord l (B 2)) / 2) := fun l => by
    have h₁ := (B.coord l).map_vadd z (s • tentDir B)
    have hsub : ∀ p r : ℂ, (B.coord l).linear (p - r) = B.coord l p - B.coord l r := fun p r => by
      simpa using (B.coord l).linearMap_vsub p r
    simp only [vadd_eq_add] at h₁
    rw [add_comm z, h₁, map_smul, tentDir, show B 1 - (1 / 2 : ℝ) • (B 0 + B 2) =
      (1 / 2 : ℝ) • (B 1 - B 0) + (1 / 2 : ℝ) • (B 1 - B 2) by module, map_add, map_smul,
      map_smul, hsub, hsub]
    simp only [smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hlin] <;> simp [B.coord_apply] <;> ring

/-- The height does not change along the push. -/
theorem tentHeight_add_tentDir (z : ℂ) (s : ℝ) :
    tentHeight B (z + s • tentDir B) = tentHeight B z := by
  obtain ⟨h₁, h₀, h₂⟩ := coord_add_tentDir B z s
  simp only [tentHeight, tentSide, AffineMap.coe_add, AffineMap.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, h₁, h₀, h₂]
  ring_nf

/-- A move along the lines has the pieces of its choices. -/
theorem hasPiecesOn_five (f : ℂ → ℝ) (c : Bool → Bool → ℂ →ᵃ[ℝ] ℝ)
    (h : ∀ z, f z = 0 ∨ ∃ i j, f z = c i j z) :
    HasPiecesOn 5 (fun z => z + f z • tentDir B) univ := by
  let A : Option (Bool × Bool) → ℂ →ᵃ[ℝ] ℂ
    | none => AffineMap.id ℝ ℂ
    | some p => AffineMap.id ℝ ℂ +
        (LinearMap.toSpanSingleton ℝ ℂ (tentDir B)).toAffineMap.comp (c p.1 p.2)
  refine ⟨A ∘ (Fintype.equivFinOfCardEq (α := Option (Bool × Bool)) (n := 5) (by simp)).symm,
    fun z _ => ?_⟩
  rcases h z with e | ⟨i, j, e⟩
  · exact ⟨_, by rw [Function.comp_apply, Equiv.symm_apply_apply _ none]; simp [A, e]⟩
  · exact ⟨_, by rw [Function.comp_apply, Equiv.symm_apply_apply _ (some (i, j))]; simp [A, e]⟩

/-- Segments with no more than an end of the base in the triangle stay clear of a flat tent. -/
theorem eventually_fixed {p d : ℂ}
    (h : (∀ x ∈ segment ℝ p d, ∃ l, B.coord l x < 0) ∨
      (p = B 0 ∨ p = B 2) ∧ ∀ x ∈ segment ℝ p d, x = p ∨ ∃ l, B.coord l x < 0) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ x ∈ segment ℝ p d,
      tentHeight B x ≤ (1 - q) * B.coord 1 x ∨ (1 - q) * B.coord 1 x + q * tentHeight B x ≤ 0 := by
  have hc : ∀ l, Continuous (B.coord l) := fun l => (B.coord l).continuous_of_finiteDimensional
  have hH : Continuous (tentHeight B) :=
    ((tentSide B true).continuous_of_finiteDimensional).min
      (tentSide B false).continuous_of_finiteDimensional
  rcases h with h | ⟨hp, h⟩
  · refine nhdsWithin_le_nhds (IsCompact.eventually_forall_of_forall_eventually ?_ fun x hx => ?_)
    · rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    · obtain ⟨l, hl⟩ := h x hx
      have hneg : B.coord 1 x < 0 ∨ tentHeight B x < B.coord 1 x := by
        fin_cases l
        · refine .inr (min_lt_iff.2 (.inl ?_))
          simp [tentSide] at hl ⊢; linarith
        · exact .inl hl
        · refine .inr (min_lt_iff.2 (.inr ?_))
          simp [tentSide] at hl ⊢; linarith
      rcases hneg with hneg | hneg
      · refine Eventually.mono (IsOpen.mem_nhds (isOpen_lt (g := fun _ => (0 : ℝ)) (?_ : Continuous
          fun r : ℝ × ℂ => (1 - r.1) * B.coord 1 r.2 + r.1 * tentHeight B r.2) continuous_const)
          (by simpa using hneg)) fun r hr => .inr (le_of_lt hr)
        fun_prop
      · refine Eventually.mono (IsOpen.mem_nhds (isOpen_lt (hH.comp continuous_snd)
          (?_ : Continuous fun r : ℝ × ℂ => (1 - r.1) * B.coord 1 r.2))
          (by simpa using hneg)) fun r hr => .inl (le_of_lt hr)
        fun_prop
  · -- the function vanishing at the corner
    obtain ⟨l, b, hl, hside, hlp, hp1⟩ : ∃ (l : Fin 3) (b : Bool), (l = 0 ∨ l = 2) ∧
        (∀ x, tentSide B b x = 2 * B.coord l x + B.coord 1 x) ∧ B.coord l p = 0 ∧
        B.coord 1 p = 0 := by
      rcases hp with rfl | rfl
      · exact ⟨2, false, .inr rfl, fun x => by simp [tentSide], by simp [B.coord_apply],
          by simp [B.coord_apply]⟩
      · exact ⟨0, true, .inl rfl, fun x => by simp [tentSide], by simp [B.coord_apply],
          by simp [B.coord_apply]⟩
    have hd : B.coord l d < 0 ∨ B.coord 1 d < 0 ∨ d = p := by
      by_contra hno
      push Not at hno
      obtain ⟨hl0, h10, hne⟩ := hno
      set o : Fin 3 := if l = 0 then 2 else 0
      have hop : B.coord o p = 1 := by
        have := coord_sum B p
        rcases hl with rfl | rfl <;> simp [o] at this ⊢ <;> linarith
      obtain ⟨t, ht, ht1, htd⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 ≤ (1 - t) + t * B.coord o d := by
        refine ⟨1 / (1 + |B.coord o d|), by positivity, by
          rw [div_le_one (by positivity)]; linarith [abs_nonneg (B.coord o d)], ?_⟩
        field_simp
        linarith [neg_abs_le (B.coord o d)]
      rcases h _ ⟨1 - t, t, by linarith, ht.le, by ring, rfl⟩ with e | ⟨i, hi⟩
      · have h' : t • (d - p) = 0 := by rw [← sub_eq_zero.2 e]; module
        exact hne (sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left ht.ne'))
      · rw [coord_combo B i p d (sub_add_cancel 1 t)] at hi
        rcases (show i = l ∨ i = 1 ∨ i = o by
          rcases hl with rfl | rfl <;> fin_cases i <;> simp [o]) with rfl | rfl | rfl
        · rw [hlp] at hi; nlinarith
        · rw [hp1] at hi; nlinarith
        · rw [hop] at hi; linarith
    have key : ∀ q : ℝ, 0 < q → (2 * B.coord l d + B.coord 1 d ≤ (1 - q) * B.coord 1 d ∨
        (1 - q) * B.coord 1 d + q * (2 * B.coord l d + B.coord 1 d) ≤ 0) →
        ∀ x ∈ segment ℝ p d, tentHeight B x ≤ (1 - q) * B.coord 1 x ∨
          (1 - q) * B.coord 1 x + q * tentHeight B x ≤ 0 := by
      rintro q hq hG _ ⟨s, t, -, ht, hst, rfl⟩
      have hH : tentHeight B (s • p + t • d) ≤ t * (2 * B.coord l d + B.coord 1 d) := by
        have hle : tentHeight B (s • p + t • d) ≤ tentSide B b (s • p + t • d) := by
          cases b
          exacts [min_le_right _ _, min_le_left _ _]
        rw [hside, coord_combo B l p d hst, coord_combo B 1 p d hst, hlp, hp1] at hle
        linarith
      rw [coord_combo B 1 p d hst, hp1, mul_zero, zero_add]
      rcases hG with hG | hG
      · exact .inl (hH.trans ((mul_le_mul_of_nonneg_left hG ht).trans_eq (by ring)))
      · refine .inr ?_
        have := mul_le_mul_of_nonneg_left hH hq.le
        have := mul_le_mul_of_nonneg_left hG ht
        linarith
    rcases hd with hd | hd | hd
    · have : ∀ᶠ q : ℝ in 𝓝 0, 2 * B.coord l d + B.coord 1 d < (1 - q) * B.coord 1 d :=
        continuousAt_const.eventually_lt (by fun_prop) (by simp; linarith)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with q hG hq
      exact key q hq (.inl hG.le)
    · have : ∀ᶠ q : ℝ in 𝓝 0,
          (1 - q) * B.coord 1 d + q * (2 * B.coord l d + B.coord 1 d) < 0 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hd)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with q hG hq
      exact key q hq (.inr hG.le)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact key q hq (.inr (by rw [hd, hlp, hp1]; simp))

/-- **The tent move.** -/
theorem exists_tent (S : Finset (ℂ × ℂ))
    (hS : ∀ e ∈ S, (∀ x ∈ segment ℝ e.1 e.2, ∃ l, B.coord l x < 0) ∨
      (e.1 = B 0 ∨ e.1 = B 2) ∧ ∀ x ∈ segment ℝ e.1 e.2, x = e.1 ∨ ∃ l, B.coord l x < 0) :
    ∃ T : ℂ ≃ₜ ℂ, HasPiecesOn 5 T univ ∧ HasPiecesOn 5 T.symm univ ∧
      (∀ e ∈ S, ∀ x ∈ segment ℝ e.1 e.2, T x = x) ∧
      T '' segment ℝ (B 0) (B 2) = segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∧
      Bornology.IsBounded {z | T z ≠ z} := by
  obtain ⟨q, ⟨hq, hq1⟩, hfix⟩ :=
    ((show ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Ioo 0 1 from Ioo_mem_nhdsGT (zero_lt_one' ℝ)).and
      ((S.finite_toSet.eventually_all).2 fun e he => eventually_fixed B (hS e he))).exists
  have hc : ∀ l, Continuous (B.coord l) := fun l => (B.coord l).continuous_of_finiteDimensional
  have hH : Continuous (tentHeight B) :=
    ((tentSide B true).continuous_of_finiteDimensional).min
      (tentSide B false).continuous_of_finiteDimensional
  let U : ℂ → ℝ := fun z => tentUp q (tentHeight B z) (B.coord 1 z) - B.coord 1 z
  let W : ℂ → ℝ := fun z => tentDown q (tentHeight B z) (B.coord 1 z) - B.coord 1 z
  let T : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z + U z • tentDir B
      invFun := fun z => z + W z • tentDir B
      left_inv := fun z => by
        simp only [W, tentHeight_add_tentDir, (coord_add_tentDir B z (U z)).1]
        simp only [U, add_sub_cancel, tentDown_tentUp hq hq1]
        module
      right_inv := fun z => by
        simp only [U, tentHeight_add_tentDir, (coord_add_tentDir B z (W z)).1]
        simp only [W, add_sub_cancel, tentUp_tentDown hq hq1]
        module
      continuous_toFun := by simp only [U, tentUp]; fun_prop
      continuous_invFun := by simp only [W, tentDown]; fun_prop }
  refine ⟨T, hasPiecesOn_five B U
    (fun i j => ((if i then q else q⁻¹) - 1) • B.coord 1 + tentSide B j) fun z => ?_,
    hasPiecesOn_five B W (fun i j => ((if i then q else q⁻¹) - 1) • B.coord 1 +
      (-(if i then q else q⁻¹)) • tentSide B j) fun z => ?_, fun e he x hx => ?_, ?_⟩
  · simp only [U, tentUp]
    rcases max_choice (B.coord 1 z) (min (q * B.coord 1 z) (q⁻¹ * B.coord 1 z) + tentHeight B z)
      with e | e <;> rw [e]
    · exact .inl (sub_self _)
    · right
      rcases min_choice (q * B.coord 1 z) (q⁻¹ * B.coord 1 z) with e₁ | e₁ <;>
        rcases min_choice (tentSide B true z) (tentSide B false z) with e₂ | e₂
      exacts [⟨true, true, by simp [tentHeight, e₁, e₂]; ring⟩,
        ⟨true, false, by simp [tentHeight, e₁, e₂]; ring⟩,
        ⟨false, true, by simp [tentHeight, e₁, e₂]; ring⟩,
        ⟨false, false, by simp [tentHeight, e₁, e₂]; ring⟩]
  · simp only [W, tentDown]
    rcases min_choice (B.coord 1 z) (max (q * (B.coord 1 z - tentHeight B z))
      (q⁻¹ * (B.coord 1 z - tentHeight B z))) with e | e <;> rw [e]
    · exact .inl (sub_self _)
    · right
      rcases max_choice (q * (B.coord 1 z - tentHeight B z))
          (q⁻¹ * (B.coord 1 z - tentHeight B z)) with e₁ | e₁ <;> rw [e₁] <;>
        rcases min_choice (tentSide B true z) (tentSide B false z) with e₂ | e₂
      exacts [⟨true, true, by simp [tentHeight, e₂]; ring⟩,
        ⟨true, false, by simp [tentHeight, e₂]; ring⟩,
        ⟨false, true, by simp [tentHeight, e₂]; ring⟩,
        ⟨false, false, by simp [tentHeight, e₂]; ring⟩]
  · show x + U x • tentDir B = x
    simp [U, tentUp_eq_self hq (hfix e he x hx)]
  constructor
  · -- the base goes onto the sides
    have hbase : ∀ x, B.coord 1 x = 0 → 0 ≤ tentHeight B x →
        T x = x + tentHeight B x • tentDir B := fun x h0 hw => by
      show x + U x • tentDir B = _
      simp [U, tentUp, h0, hw]
    have hline : ∀ p r : ℂ, ∀ x ∈ segment ℝ p r, ∀ l, B.coord l p = 0 → B.coord l r = 0 →
        B.coord l x = 0 := by
      rintro p r _ ⟨s, t, -, -, hst, rfl⟩ l hp hr
      rw [coord_combo B l p r hst, hp, hr, mul_zero, mul_zero, add_zero]
    have hpos : ∀ p r : ℂ, (∀ l, 0 ≤ B.coord l p) → (∀ l, 0 ≤ B.coord l r) →
        ∀ x ∈ segment ℝ p r, ∀ l, 0 ≤ B.coord l x := by
      rintro p r hp hr _ ⟨s, t, hs, ht, hst, rfl⟩ l
      rw [coord_combo B l p r hst]
      exact add_nonneg (mul_nonneg hs (hp l)) (mul_nonneg ht (hr l))
    have hB : ∀ i l, 0 ≤ B.coord l (B i) := fun i l => by rw [B.coord_apply]; split <;> norm_num
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hline _ _ x hx 1 (by simp [B.coord_apply]) (by simp [B.coord_apply])
      have h := hpos _ _ (hB 0) (hB 2) x hx
      have hw0 : 0 ≤ tentHeight B x := by
        simp [tentHeight, tentSide, h1, h 0, h 2]
      rw [hbase x h1 hw0]
      obtain ⟨c1, c0, c2⟩ := coord_add_tentDir B x (tentHeight B x)
      rw [h1, zero_add] at c1
      rcases le_total (B.coord 0 x) (B.coord 2 x) with hle | hle
      · have hw : tentHeight B x = 2 * B.coord 0 x := by
          simp [tentHeight, tentSide, h1, hle]
        exact .inr (mem_segment_of_coord_zero₀ B (by rw [c0, hw]; ring) (hw0.trans_eq c1.symm)
          (by rw [c2, hw]; linarith))
      · have hw : tentHeight B x = 2 * B.coord 2 x := by
          simp [tentHeight, tentSide, h1, hle]
        exact .inl (mem_segment_of_coord_zero₂ B (by rw [c2, hw]; ring) (by rw [c0, hw]; linarith)
          (hw0.trans_eq c1.symm))
    · intro hz
      have h : ∀ l, 0 ≤ B.coord l z := hz.elim (fun e => hpos _ _ (hB 0) (hB 1) z e)
        fun e => hpos _ _ (hB 1) (hB 2) z e
      have hzero : B.coord 0 z = 0 ∨ B.coord 2 z = 0 := hz.symm.imp
        (fun e => hline _ _ z e 0 (by simp [B.coord_apply]) (by simp [B.coord_apply]))
        fun e => hline _ _ z e 2 (by simp [B.coord_apply]) (by simp [B.coord_apply])
      set x := z + (-B.coord 1 z) • tentDir B
      obtain ⟨c1, c0, c2⟩ := coord_add_tentDir B z (-B.coord 1 z)
      rw [add_neg_cancel] at c1
      have hw : tentHeight B x = B.coord 1 z := by
        rw [tentHeight_add_tentDir]
        rcases hzero with e | e <;> simp [tentHeight, tentSide, e, h 0, h 2]
      refine ⟨x, mem_segment_of_coord_zero₁ B c1 (by rw [c0]; linarith [h 0, h 1])
        (by rw [c2]; linarith [h 1, h 2]), ?_⟩
      rw [hbase x c1 (hw ▸ h 1), hw]
      simp [x]
  · -- only points with small coordinates move
    set r := 1 / (1 - q) with hr
    have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
    refine isBounded_iff_forall_norm_le.2 ⟨∑ i, 3 * r * ‖B i‖, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ : (1 - q) * B.coord 1 z < tentHeight B z ∧
        0 < (1 - q) * B.coord 1 z + q * tentHeight B z := by
      by_contra hno
      refine hz ?_
      show z + U z • tentDir B = z
      simp [U, tentUp_eq_self hq (w := tentHeight B z) (y := B.coord 1 z)
        ((not_and_or.1 hno).imp le_of_not_gt le_of_not_gt)]
    have hs := coord_sum B z
    have hw0 : tentHeight B z ≤ 2 * B.coord 0 z + B.coord 1 z :=
      (min_le_left _ _).trans_eq (by simp [tentSide])
    have hw2 : tentHeight B z ≤ 2 * B.coord 2 z + B.coord 1 z :=
      (min_le_right _ _).trans_eq (by simp [tentSide])
    have hw : 0 < tentHeight B z := by nlinarith
    have hy : |B.coord 1 z| ≤ r := by
      rw [hr, abs_le, le_div_iff₀ (by linarith), neg_le, le_div_iff₀ (by linarith)]
      constructor <;> nlinarith
    obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
    have hall : ∀ i, |B.coord i z| ≤ 3 * r := fun i => by
      fin_cases i <;> rw [abs_le] <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> linarith
    calc ‖z‖ = ‖∑ i, B.coord i z • B i‖ := by rw [B.linear_combination_coord_eq_self]
      _ ≤ ∑ i, ‖B.coord i z • B i‖ := norm_sum_le _ _
      _ ≤ ∑ i, 3 * r * ‖B i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hall i) (norm_nonneg _)

end LowDimensionalTopology.Tower.Plane
