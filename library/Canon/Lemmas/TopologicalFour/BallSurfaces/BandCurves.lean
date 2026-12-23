/-
The two closed curves that a band leaves of a knot with two parallel straight strands.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.TopologicalFour.BallSurfaces.BandSurface

/-!
# The top of a band

The band on two antiparallel strands of a knot cuts it into two closed curves.  Each follows one of
the two arcs between the strands and closes up by one of the turns of the level at the time `1`.
On the parameters `[π / 2, 3π / 2]` it is the arc, reparametrised, and on `[-π / 2, π / 2]` it is
the turn.

## Main results

* `TopologicalFour.BallSurfaces.exists_bandCurve`: one of the two curves.
* `TopologicalFour.BallSurfaces.IsBandPair.exists_isBandTop`: the link of the two curves.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace TopologicalFour.BallSurfaces

/-- The turn of the band on the side `e = ±1`. -/
def bandTurn (c e s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (-(e * (c * turnSide s))) (-(e * turnHeight s)) 0

theorem contDiff_bandTurn (c e : ℝ) : ContDiff ℝ ∞ (bandTurn c e) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul (contDiff_const.mul contDiff_turnSide)).neg
  · exact (contDiff_const.mul contDiff_turnHeight).neg
  · exact contDiff_const

theorem turnHeight_neg (s : ℝ) : turnHeight (-s) = turnHeight s := by
  rw [turnHeight, turnHeight, neg_sq]

theorem abs_turnSide_le_one (s : ℝ) : |turnSide s| ≤ 1 := by
  have h := bandShape_le_one (turnHeight s ^ 2 - 1 / 16)
  rw [← turnSide_sq] at h
  exact (sq_le_one_iff_abs_le_one _).1 h

theorem turnHeight_le_of_abs_le_one {s : ℝ} (h : |s| ≤ 1) : turnHeight s ≤ 3 / 4 := by
  have hm := strictMonoOn_mul_turnFactor.monotoneOn (Set.mem_Ici.2 (sq_nonneg s))
    (Set.mem_Ici.2 zero_le_one) ((sq_le_one_iff_abs_le_one s).2 h)
  have h1 := turnHeight_of_sq_ge (s := 1) (by norm_num)
  rw [abs_one, mul_one, turnHeight, one_pow] at h1
  unfold turnHeight
  linarith

/-- The turn has no double point. -/
theorem bandTurn_injective {c e : ℝ} (hc : c ≠ 0) (he : e ≠ 0) :
    Function.Injective (bandTurn c e) := by
  intro s t h
  have hx : turnSide s = turnSide t := by
    simpa [bandTurn, hc, he] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have hy : turnHeight s = turnHeight t := by
    simpa [bandTurn, he] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have habs : |s| = |t| := by
    refine turnHeight_injOn_nonneg (abs_nonneg s) (abs_nonneg t) ?_
    have key : ∀ u, turnHeight |u| = turnHeight u := fun u => by
      rcases abs_choice u with h | h <;> rw [h]
      exact turnHeight_neg u
    rw [key, key, hy]
  rcases abs_eq_abs.1 habs with h | rfl
  · exact h
  · rw [turnSide_neg] at hx
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := turnSide_pos (show 0 < -t by linarith)
      rw [turnSide_neg] at this
      linarith
    · exact neg_zero
    · linarith [turnSide_pos ht]

/-- The turn lies on the level of the band at the time `1`. -/
theorem bandFun_bandTurn (c : ℝ) {e : ℝ} (he : e ^ 2 = 1) (s : ℝ) :
    bandFun c (bandTurn c e s 0, bandTurn c e s 1, 1) = 0 := by
  have h : bandLevel (-(e * turnHeight s)) 1 = turnSide s ^ 2 := by
    rw [bandLevel_of_ge _ (by norm_num), turnSide_sq, neg_sq, mul_pow, he, one_mul]
  simp only [bandFun, bandTurn, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, neg_sq, mul_pow, he]
  ring

/-- The velocity of the turn is a positive multiple of the field of the band. -/
theorem exists_deriv_bandTurn {c e : ℝ} (hc : 0 < c) (he : e ^ 2 = 1) (s : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      deriv (bandTurn c e) s = a • levelField c (bandTurn c e s 0, bandTurn c e s 1, 1) := by
  have hS : HasDerivAt turnSide (deriv turnSide s) s :=
    ((contDiff_turnSide.differentiable (by simp)) s).hasDerivAt
  set P := deriv (fun v => v * turnFactor v) (s ^ 2) with hP
  have hH : HasDerivAt turnHeight (2 * s * P) s := by
    have hu : HasDerivAt (fun v => v * turnFactor v) P (s ^ 2) :=
      (((contDiff_id.mul contDiff_turnFactor).differentiable (by simp)) _).hasDerivAt
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have := (hu.comp (h := fun x : ℝ => x ^ 2) s hp).const_add (1 / 4)
    rwa [mul_comm (2 * s)]
  -- the two components of the velocity
  have hv : deriv (bandTurn c e) s =
      point (-(e * (c * deriv turnSide s))) (-(e * (2 * s * P))) 0 := by
    have hd := (((contDiff_bandTurn c e).differentiable (by simp)) s).hasDerivAt
    ext i
    have hi := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hd
    fin_cases i
    · exact hi.unique ((hS.const_mul c).const_mul e).neg
    · exact hi.unique (hH.const_mul e).neg
    · exact hi.unique (hasDerivAt_const s (0 : ℝ))
  -- the level along the turn
  set q := -(e * turnHeight s) with hq
  set D := deriv (fun q => bandLevel q 1) q with hD
  have hchain : D * -(e * (2 * s * P)) = 2 * turnSide s * deriv turnSide s := by
    have hl : HasDerivAt (fun q => bandLevel q 1) D q :=
      (((contDiff_bandLevel.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)) q).hasDerivAt
    have h1 := hl.comp s (hH.const_mul e).neg
    have h2 : ((fun q => bandLevel q 1) ∘ (-fun s => e * turnHeight s)) =
        fun s => turnSide s ^ 2 := by
      funext u
      rw [Function.comp_apply, Pi.neg_apply, bandLevel_of_ge _ (by norm_num), turnSide_sq, neg_sq,
        mul_pow, he,
        one_mul]
    rw [h2] at h1
    simpa [mul_assoc] using h1.unique (hS.pow 2)
  suffices h : ∃ a : ℝ, 0 < a ∧ -(e * (c * deriv turnSide s)) = a * (c ^ 2 * D) ∧
      -(e * (2 * s * P)) = a * (2 * -(e * (c * turnSide s))) by
    obtain ⟨a, ha, h0, h1⟩ := h
    refine ⟨a, ha, ?_⟩
    rw [hv]
    ext i
    fin_cases i <;> simp [levelField, bandTurn, h0, h1, ← hq, hD]
  rcases eq_or_ne s 0 with rfl | hs
  · -- at the tip
    have hD0 : D = -(2 * e) := by
      have hq0 : q = -(e * (1 / 4)) := by rw [hq, turnHeight]; norm_num
      have hev : (fun q => bandLevel q 1) =ᶠ[𝓝 q] fun q => 4 * (q ^ 2 - 1 / 16) := by
        filter_upwards [(isOpen_lt ((continuous_pow 2).sub continuous_const)
          continuous_const).mem_nhds (show q ^ 2 - 1 / 16 < (1 / 8 : ℝ) by
            rw [hq0, neg_sq, mul_pow, he]; norm_num)] with x hx
        rw [bandLevel_of_ge _ (by norm_num)]
        exact bandShape_of_le (le_of_lt hx)
      have hd : HasDerivAt (fun q => 4 * (q ^ 2 - 1 / 16)) (4 * (2 * q)) q := by
        exact ((((hasDerivAt_pow 2 q).sub_const (1 / 16)).const_mul 4)).congr_deriv (by norm_num)
      rw [hD, hev.deriv_eq, hd.deriv, hq0]
      ring
    have hX : 0 < deriv turnSide 0 := by
      have h0 : 0 < Real.sqrt (sideFactor 0) := Real.sqrt_pos.2 (sideFactor_pos le_rfl)
      have hg : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (sideFactor (s ^ 2))) 0 :=
        ((((contDiff_turnSquare.mul (contDiff_shapeFactor.comp
          (contDiff_id.mul contDiff_turnSquare))).comp (contDiff_id.pow 2)).sqrt
            fun s => (sideFactor_pos (sq_nonneg s)).ne').differentiable (by simp)) 0
      rw [show turnSide = id * fun s => Real.sqrt (sideFactor (s ^ 2)) from rfl,
        ((hasDerivAt_id (0 : ℝ)).mul hg.hasDerivAt).deriv]
      simpa using h0
    refine ⟨deriv turnSide 0 / (2 * c), by positivity, ?_, by simp [turnSide]⟩
    rw [hD0]
    field_simp
  · have hP0 : 0 < P := deriv_mul_turnFactor_pos (by positivity)
    have hR : 0 < Real.sqrt (sideFactor (s ^ 2)) := Real.sqrt_pos.2 (sideFactor_pos (sq_nonneg s))
    have hXs : turnSide s = s * Real.sqrt (sideFactor (s ^ 2)) := rfl
    set R := Real.sqrt (sideFactor (s ^ 2))
    rw [hXs] at hchain
    refine ⟨P / (c * R), by positivity, ?_, ?_⟩
    · field_simp
      have : D * P = -(e * (R * deriv turnSide s)) := by
        refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) ?_
        linear_combination (-e) * hchain + (-(2 * s * D * P)) * he
      linear_combination -this
    · rw [hXs]
      field_simp

/-- The points of the level at the time `1` in the lower or upper half of the square lie on the
turn of that side. -/
theorem exists_bandTurn_eq {c e : ℝ} (hc : 0 < c) (he : e ^ 2 = 1) {x : EuclideanSpace ℝ (Fin 3)}
    (h2 : x 2 = 0) (hH : bandFun c (x 0, x 1, 1) = 0) (h0 : 0 ≤ -(e * x 1))
    (h1 : -(e * x 1) ≤ 3 / 4) : ∃ s ∈ Set.Icc (-1 : ℝ) 1, bandTurn c e s = x := by
  set m := -(e * x 1) with hm
  have hm2 : m ^ 2 = x 1 ^ 2 := by rw [hm, neg_sq, mul_pow, he, one_mul]
  rw [bandFun, bandLevel_of_ge _ (by norm_num), sub_eq_zero, ← hm2] at hH
  have hlow : 1 / 4 ≤ m := by
    by_contra hcon
    have := bandShape_neg (show m ^ 2 - 1 / 16 < 0 by nlinarith)
    nlinarith [sq_nonneg (x 0), pow_pos hc 2]
  obtain ⟨s₀, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    contDiff_turnHeight.continuous.continuousOn
    (show m ∈ Set.Icc (turnHeight 0) (turnHeight 1) by
      rw [turnHeight_of_sq_ge (s := 1) (by norm_num), abs_one, mul_one]
      exact ⟨by rw [turnHeight]; norm_num; linarith, h1⟩)
  have hy : ∀ u, turnHeight u = m → -(e * turnHeight u) = x 1 := fun u hu => by
    rw [hu, hm]
    linear_combination x 1 * he
  have hx : x 0 ^ 2 = (c * turnSide s₀) ^ 2 := by
    rw [mul_pow, turnSide_sq, hs, hH]
  have hee : e * e = 1 := by rw [← sq, he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with h | h
  · rcases sq_eq_one_iff.1 he with rfl | rfl
    · refine ⟨-s₀, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [bandTurn, turnSide_neg, turnHeight_neg, h, h2]
      simpa using hy _ hs
    · refine ⟨s₀, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [bandTurn, h, h2]
      simpa using hy _ hs
  · rcases sq_eq_one_iff.1 he with rfl | rfl
    · refine ⟨s₀, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [bandTurn, h, h2]
      simpa using hy _ hs
    · refine ⟨-s₀, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [bandTurn, turnSide_neg, turnHeight_neg, h, h2]
      simpa using hy _ hs

/-- One side of a band pair: the strand entered at `a` and the one left at `b`. -/
structure IsBandSide (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (c e a b va vb : ℝ) : Prop where
  /-- The side is `±1`. -/
  sq_eq : e ^ 2 = 1
  /-- The entering strand is run through. -/
  va_pos : 0 < va
  /-- The leaving strand is run through. -/
  vb_pos : 0 < vb
  /-- The entering strand. -/
  entering : ∀ σ, |va * σ| ≤ 3 / 2 → L 0 (a + σ) = point (e * c) (e * (va * σ)) 0
  /-- The leaving strand. -/
  leaving : ∀ σ, |vb * σ| ≤ 3 / 2 → L 0 (b + σ) = point (-(e * c)) (-(e * (vb * σ))) 0
  /-- The arc runs from the leaving to the entering strand. -/
  arc : b + 3 / 2 / vb ≤ a - 3 / 2 / va
  /-- It takes less than a turn. -/
  back : a + 3 / 2 / va ≤ b + 2 * Real.pi - 3 / 2 / vb

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {c α β v w e a b va vb : ℝ}

theorem IsBandPair.isBandSide_lower (hL : IsBandPair L c α β v w) :
    IsBandSide L c 1 (α + 2 * Real.pi) β v w where
  sq_eq := one_pow 2
  va_pos := hL.v_pos
  vb_pos := hL.w_pos
  entering σ hσ := by
    rw [add_right_comm, L.periodic 0 (α + σ), hL.first σ hσ]
    simp
  leaving σ hσ := by
    rw [hL.second σ hσ]
    simp
  arc := hL.second_lt
  back := by linarith [hL.first_lt]

theorem IsBandPair.isBandSide_upper (hL : IsBandPair L c α β v w) :
    IsBandSide L c (-1) β α w v where
  sq_eq := by norm_num
  va_pos := hL.w_pos
  vb_pos := hL.v_pos
  entering σ hσ := by
    rw [hL.second σ hσ]
    simp
  leaving σ hσ := by
    rw [hL.first σ hσ]
    simp
  arc := hL.first_lt
  back := by linarith [hL.second_lt]

/-- The arc of a side meets the window only beyond `3 / 4` on that side. -/
theorem IsBandSide.le_neg_of_mem_window (hS : IsBandSide L c e a b va vb)
    (hL : IsBandPair L c α β v w) {θ : ℝ} (h1 : b + 3 / 4 / vb ≤ θ) (h2 : θ ≤ a - 3 / 4 / va)
    (h0 : |L 0 θ 0| ≤ 1) (hy : |L 0 θ 1| ≤ 3 / 2) : e * L 0 θ 1 ≤ -(3 / 4) := by
  obtain ⟨hz, hc'⟩ := hL.window _ ((mem_carrier_iff L).2 ⟨0, θ, rfl⟩) h0 hy
  have habs : |e| = 1 := by
    rcases sq_eq_one_iff.1 hS.sq_eq with h | h <;> simp [h]
  have hπ := Real.pi_pos
  have hcases : ∀ k : ℤ, (k : ℝ) ≤ -1 ∨ k = 0 ∨ (1 : ℝ) ≤ k := fun k => by
    rcases lt_trichotomy k 0 with h | h | h
    · exact Or.inl (by exact_mod_cast (show k ≤ -1 by linarith [Int.le_sub_one_of_lt h]))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  have hb0 := div_pos (show (0 : ℝ) < 3 / 4 by norm_num) hS.vb_pos
  have ha0 := div_pos (show (0 : ℝ) < 3 / 4 by norm_num) hS.va_pos
  have ha2 : 3 / 2 / va = 2 * (3 / 4 / va) := by ring
  have hb2 : 3 / 2 / vb = 2 * (3 / 4 / vb) := by ring
  have hs : |e * L 0 θ 1| ≤ 3 / 2 := by rwa [abs_mul, habs, one_mul]
  have hsign : L 0 θ 0 = e * c ∨ L 0 θ 0 = -(e * c) := by
    rcases sq_eq_one_iff.1 hS.sq_eq with h | h <;> rcases (abs_eq hL.c_pos.le).1 hc' with h' | h'
      <;> simp [h, h']
  have hee : e * e = 1 := by rw [← sq, hS.sq_eq]
  rcases hsign with hx | hx
  · set σ := e * L 0 θ 1 / va
    have hσ : va * σ = e * L 0 θ 1 := mul_div_cancel₀ _ hS.va_pos.ne'
    have heq : L 0 (a + σ) = L 0 θ := by
      rw [hS.entering σ (by rwa [hσ]), hσ, ← mul_assoc, hee, one_mul]
      ext i
      fin_cases i <;> simp [hx, hz]
    obtain ⟨-, k, hk⟩ := L.injective heq
    have hσ1 : σ ≤ 3 / 2 / va := div_le_div_of_nonneg_right (abs_le.1 hs).2 hS.va_pos.le
    have hσ2 : -(3 / 2 / va) ≤ σ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.1 hs).1 hS.va_pos.le
    rcases hcases k with hk' | hk' | hk'
    · nlinarith [hS.arc, hS.back]
    · subst hk'
      have : σ ≤ -(3 / 4 / va) := by push_cast at hk; linarith
      rw [← hσ]
      calc va * σ ≤ va * -(3 / 4 / va) := mul_le_mul_of_nonneg_left this hS.va_pos.le
        _ = -(3 / 4) := by rw [mul_neg, mul_div_cancel₀ _ hS.va_pos.ne']
    · nlinarith [hS.arc, hS.back]
  · set σ := -(e * L 0 θ 1) / vb
    have hσ : vb * σ = -(e * L 0 θ 1) := mul_div_cancel₀ _ hS.vb_pos.ne'
    have heq : L 0 (b + σ) = L 0 θ := by
      rw [hS.leaving σ (by rwa [hσ, abs_neg]), hσ, mul_neg, neg_neg, ← mul_assoc, hee, one_mul]
      ext i
      fin_cases i <;> simp [hx, hz]
    obtain ⟨-, k, hk⟩ := L.injective heq
    have hσ1 : σ ≤ 3 / 2 / vb :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.1 hs).1]) hS.vb_pos.le
    have hσ2 : -(3 / 2 / vb) ≤ σ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.1 hs).2]) hS.vb_pos.le
    rcases hcases k with hk' | hk' | hk'
    · nlinarith [hS.arc, hS.back]
    · subst hk'
      have : 3 / 4 / vb ≤ σ := by push_cast at hk; linarith
      have h' : 3 / 4 ≤ vb * σ := by
        calc (3 / 4 : ℝ) = vb * (3 / 4 / vb) := (mul_div_cancel₀ _ hS.vb_pos.ne').symm
          _ ≤ vb * σ := mul_le_mul_of_nonneg_left this hS.vb_pos.le
      linarith
    · nlinarith [hS.arc, hS.back]

/-- The turn is inside the square. -/
theorem abs_bandTurn_zero_le {c e : ℝ} (hc : 0 < c) (he : e ^ 2 = 1) (s : ℝ) :
    |bandTurn c e s 0| ≤ c := by
  have habs : |e| = 1 := by rcases sq_eq_one_iff.1 he with h | h <;> simp [h]
  simp only [bandTurn, PiLp.toLp_apply, Matrix.cons_val_zero, abs_neg, abs_mul, habs, one_mul,
    abs_of_pos hc]
  nlinarith [abs_turnSide_le_one s]

theorem abs_bandTurn_one {c e : ℝ} (he : e ^ 2 = 1) (s : ℝ) :
    |bandTurn c e s 1| = turnHeight s := by
  have habs : |e| = 1 := by rcases sq_eq_one_iff.1 he with h | h <;> simp [h]
  simp only [bandTurn, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg, abs_mul,
    habs, one_mul]
  rw [abs_of_pos (by linarith [quarter_le_turnHeight s])]

/-- Beyond `3 / 5` the field of the band is that of the strands. -/
theorem levelField_of_lt_abs {c x y : ℝ} (hy : 3 / 5 < |y|) :
    levelField c (x, y, 1) = point 0 (2 * x) 0 := by
  rw [levelField, deriv_bandLevel_eq_zero (by
    rw [bandShift_of_ge (by norm_num : (5 / 8 : ℝ) ≤ 1)]
    nlinarith [sq_abs y]), mul_zero]

namespace IsBandSide

theorem bandTurn_eq_leaving (hS : IsBandSide L c e a b va vb) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    bandTurn c e s = L 0 (3 / (4 * vb) * s + b) := by
  have := hS.vb_pos
  have h : vb * (3 / (4 * vb) * s) = 3 / 4 * s := by field_simp
  rw [add_comm _ b, hS.leaving _ (by rw [h, abs_of_nonneg (by linarith)]; linarith), h, bandTurn,
    turnSide_of_one_le h1, turnHeight_of_sq_ge (by nlinarith), abs_of_nonneg (by linarith),
    mul_one]

theorem bandTurn_eq_entering (hS : IsBandSide L c e a b va vb) {s : ℝ} (h1 : -2 ≤ s)
    (h2 : s ≤ -1) : bandTurn c e s = L 0 (3 / (4 * va) * (s + 4) + (a - 3 / va)) := by
  have := hS.va_pos
  have h : va * (3 / (4 * va) * s) = 3 / 4 * s := by field_simp
  have h' : 3 / (4 * va) * (s + 4) + (a - 3 / va) = a + 3 / (4 * va) * s := by field_simp; ring
  rw [h', hS.entering _ (by rw [h, abs_of_nonpos (by linarith)]; linarith), h, bandTurn,
    turnSide_of_le_neg_one h2, turnHeight_of_sq_ge (by nlinarith),
    abs_of_nonpos (show s ≤ 0 by linarith)]
  simp

theorem length_lt (hS : IsBandSide L c e a b va vb) :
    a - 3 / 4 / va - (b + 3 / 4 / vb) < 2 * Real.pi := by
  have := hS.va_pos
  have := hS.vb_pos
  have ha0 : 0 < 3 / 4 / va := by positivity
  have hb0 : 0 < 3 / 4 / vb := by positivity
  have ha2 : 0 < 3 / 2 / va := by positivity
  have hb2 : 0 < 3 / 2 / vb := by positivity
  linarith [hS.back]

/-- The turn and the inside of the arc do not meet. -/
theorem bandTurn_ne (hS : IsBandSide L c e a b va vb) (hL : IsBandPair L c α β v w) {s θ : ℝ}
    (hs : |s| ≤ 1) (h1 : b + 3 / 4 / vb < θ) (h2 : θ < a - 3 / 4 / va) :
    bandTurn c e s ≠ L 0 θ := by
  intro heq
  have hΦ := turnHeight_le_of_abs_le_one hs
  have hw := hS.le_neg_of_mem_window hL h1.le h2.le
    (by rw [← heq]; linarith [abs_bandTurn_zero_le hL.c_pos hS.sq_eq s, hL.c_lt])
    (by rw [← heq, abs_bandTurn_one hS.sq_eq]; linarith)
  rw [← heq] at hw
  have hy : e * bandTurn c e s 1 = -turnHeight s := by
    simp only [bandTurn, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_neg, ← mul_assoc, ← sq, hS.sq_eq, one_mul]
  rw [hy] at hw
  have hs1 : |s| = 1 := by
    by_contra hne
    have := strictMonoOn_mul_turnFactor (Set.mem_Ici.2 (sq_nonneg s)) (Set.mem_Ici.2 zero_le_one)
      ((sq_lt_one_iff_abs_lt_one s).2 (lt_of_le_of_ne hs hne))
    have h1' := turnHeight_of_sq_ge (s := 1) (by norm_num)
    rw [abs_one, mul_one, turnHeight, one_pow] at h1'
    unfold turnHeight at hw
    linarith
  have hlen := hS.length_lt
  have hend : ∀ θ', (θ' = b + 3 / 4 / vb ∨ θ' = a - 3 / 4 / va) → L 0 θ' ≠ L 0 θ := by
    intro θ' hθ' h
    obtain ⟨-, k, hk⟩ := L.injective h
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      rcases hθ' with rfl | rfl <;> nlinarith [Real.pi_pos]
    · push_cast at hk
      rcases hθ' with rfl | rfl <;> linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      rcases hθ' with rfl | rfl <;> nlinarith [Real.pi_pos]
  rcases (abs_eq zero_le_one).1 hs1 with rfl | rfl
  · refine hend _ (Or.inl rfl) ?_
    rw [← heq, hS.bandTurn_eq_leaving le_rfl one_le_two]
    congr 1
    field_simp [hS.vb_pos.ne']
    ring
  · refine hend _ (Or.inr rfl) ?_
    rw [← heq, hS.bandTurn_eq_entering (by norm_num) le_rfl]
    congr 1
    field_simp [hS.va_pos.ne']
    ring

end IsBandSide

/-- The curve of a side, with the period `4`. -/
theorem IsBandSide.exists_curve_four (hS : IsBandSide L c e a b va vb) :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 3), ∃ r : ℝ → ℝ, ContDiff ℝ ∞ C ∧ Function.Periodic C 4 ∧
      ContDiff ℝ ∞ r ∧ (∀ s, 0 < deriv r s) ∧ r 1 = b + 3 / 4 / vb ∧ r 3 = a - 3 / 4 / va ∧
      (∀ s ∈ Set.Icc (-7 / 4 : ℝ) (3 / 2), C s = bandTurn c e s) ∧
      ∀ s ∈ Set.Icc (1 : ℝ) 3, C s = L 0 (r s) := by
  have hva := hS.va_pos
  have hvb := hS.vb_pos
  obtain ⟨r, hrs, hrd, hr0, hr1⟩ :=
    SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 3 / 2) (b := 2) (α₀ := 3 / (4 * vb))
      (β₀ := b) (α₁ := 3 / (4 * va)) (β₁ := a - 3 / va) (by norm_num) (by positivity)
      (by positivity) (by
        have e0 : 3 / (4 * vb) * (3 / 2) + b = b + 9 / 8 / vb := by field_simp; ring
        have e1 : 3 / (4 * va) * 2 + (a - 3 / va) = a - 3 / 2 / va := by field_simp; ring
        rw [e0, e1]
        have h := div_lt_div_of_pos_right (show (9 / 8 : ℝ) < 3 / 2 by norm_num) hvb
        linarith [hS.arc])
  set F : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => if s < 5 / 4 then bandTurn c e s else L 0 (r s)
    with hF
  have hFturn : ∀ s, s ≤ 3 / 2 → F s = bandTurn c e s := fun s hs => by
    by_cases h : s < 5 / 4
    · exact if_pos h
    · simp only [hF, if_neg h, hr0 s hs]
      exact (hS.bandTurn_eq_leaving (by linarith) (by linarith)).symm
  have hFarc : ∀ s, 1 ≤ s → F s = L 0 (r s) := fun s hs => by
    by_cases h : s < 5 / 4
    · simp only [hF, if_pos h, hr0 s (by linarith)]
      exact hS.bandTurn_eq_leaving hs (by linarith)
    · exact if_neg h
  have hFs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun s => by
    rcases lt_or_ge s (5 / 4) with h | h
    · refine (contDiff_bandTurn c e).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      exact hFturn u (by linarith [Set.mem_Iio.1 hu])
    · refine ((L.contDiff 0).comp hrs).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < s by linarith)] with u hu
      exact hFarc u (le_of_lt hu)
  obtain ⟨G, hGs, hGp, hG⟩ := Function.exists_contDiff_periodic_eqOn
    (F := fun t => F (t - 3 / 2)) (hFs.comp (contDiff_id.sub contDiff_const)) (T := 4)
    (η := 1 / 4) (by norm_num) (by norm_num) fun t ht => by
      obtain ⟨t1, t2⟩ := abs_le.1 ht
      rw [hFarc _ (by linarith), hr1 _ (by linarith), hFturn _ (by linarith),
        hS.bandTurn_eq_entering (by linarith) (by linarith)]
      congr 1
      ring
  have hp : ∀ s, G (s + 4 + 3 / 2) = G (s + 3 / 2) := fun s => by
    rw [add_right_comm]
    exact hGp _
  have hGF : ∀ s, -7 / 4 ≤ s → s ≤ 11 / 4 → G (s + 3 / 2) = F s := fun s h1 h2 => by
    rw [hG _ ⟨by linarith, by linarith⟩, add_sub_cancel_right]
  refine ⟨fun s => G (s + 3 / 2), r, hGs.comp (contDiff_id.add contDiff_const), hp, hrs, hrd,
    ?_, ?_, fun s hs => (hGF s hs.1 (by linarith [hs.2])).trans (hFturn s hs.2), fun s hs => ?_⟩
  · rw [hr0 1 (by norm_num)]
    field_simp
    ring
  · rw [hr1 3 (by norm_num)]
    field_simp
    ring
  · show G (s + 3 / 2) = L 0 (r s)
    rcases le_or_gt s (11 / 4) with h | h
    · rw [hGF s (by linarith [hs.1]) h, hFarc s hs.1]
    · have h4 := hp (s - 4)
      rw [sub_add_cancel] at h4
      rw [h4, hGF _ (by linarith) (by linarith [hs.2]), hFturn _ (by linarith [hs.2]),
        hS.bandTurn_eq_entering (by linarith) (by linarith [hs.2]), hr1 s (by linarith),
        sub_add_cancel]

/-- The velocity of the turn on the side `e` does not vanish. -/
theorem deriv_bandTurn_ne_zero {c e : ℝ} (hc : 0 < c) (he : e ^ 2 = 1) (s : ℝ) :
    deriv (bandTurn c e) s ≠ 0 := by
  obtain ⟨x, hx, hxd⟩ := exists_deriv_bandTurn hc he s
  rw [hxd]
  refine smul_ne_zero hx.ne' fun h => ?_
  have h0 : c ^ 2 * deriv (fun q => bandLevel q 1) (bandTurn c e s 1) = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h1 : 2 * bandTurn c e s 0 = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have := sq_add_sq_pos (P := (bandTurn c e s 0, bandTurn c e s 1, 1)) hc (bandFun_bandTurn c he s)
    fun hN => by
      have h2 : |(1 : ℝ) - 1 / 2| < 1 / 16 := hN.2
      norm_num at h2
  simp [h0, h1] at this

/-- The turn runs as the knot where it is straight, and nowhere stands still. -/
theorem exists_deriv_bandTurn_eq (hL : IsBandPair L c α β v w) (he : e ^ 2 = 1) {s θ : ℝ}
    (hs : |s| ≤ 1) (hθ : bandTurn c e s = L 0 θ)
    (h : c < |bandTurn c e s 0| ∨ 3 / 5 < |bandTurn c e s 1|) :
    ∃ x : ℝ, 0 < x ∧ deriv (bandTurn c e) s = x • deriv (L 0) θ := by
  have hx0 := abs_bandTurn_zero_le hL.c_pos he s
  have hy := h.resolve_left (not_lt.2 hx0)
  obtain ⟨x, hx, hxd⟩ := exists_deriv_bandTurn hL.c_pos he s
  obtain ⟨z, hz, hzd⟩ := hL.exists_deriv_eq (θ := θ) (by rw [← hθ]; linarith [hL.c_lt])
    (by rw [← hθ, abs_bandTurn_one he]; linarith [turnHeight_le_of_abs_le_one hs])
  refine ⟨x / z, div_pos hx hz, ?_⟩
  rw [hxd, levelField_of_lt_abs hy, hzd, ← hθ, smul_smul, div_mul_cancel₀ _ hz.ne']

/-- **One curve of the band.**  The curve of a side is the turn on `[-π / 2, π / 2]` and the arc,
reparametrised by `ρ`, on `[π / 2, 3π / 2]`. -/
theorem exists_bandCurve (hL : IsBandPair L c α β v w) (hS : IsBandSide L c e a b va vb) :
    ∃ C : ℝ → EuclideanSpace ℝ (Fin 3), ∃ ρ : ℝ → ℝ,
      (ContDiff ℝ ∞ C ∧ Function.Periodic C (2 * Real.pi) ∧ (∀ s, deriv C s ≠ 0) ∧
        ∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (ContDiff ℝ ∞ ρ ∧ (∀ s, 0 < deriv ρ s) ∧ ρ (Real.pi / 2) = b + 3 / 4 / vb ∧
        ρ (3 * Real.pi / 2) = a - 3 / 4 / va ∧
        ∀ s ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), C s = L 0 (ρ s)) ∧
      (∀ s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), C s = bandTurn c e (2 * s / Real.pi)) ∧
      (∀ s, |C s 0| < 1 → |C s 1| < 1 →
        ∃ x : ℝ, 0 < x ∧ deriv C s = x • levelField c (C s 0, C s 1, 1)) ∧
      ∀ s θ, C s = L 0 θ → (c < |C s 0| ∨ 3 / 5 < |C s 1|) →
        ∃ x : ℝ, 0 < x ∧ deriv C s = x • deriv (L 0) θ := by
  obtain ⟨C, r, hCs, hCp, hrs, hrd, hr_one, hr_three, hT, hA⟩ := hS.exists_curve_four
  have hπ := Real.pi_pos
  have hrmono : StrictMono r := strictMono_of_deriv_pos hrd
  have hred : ∀ s : ℝ, ∃ k : ℤ, -1 ≤ s - k * 4 ∧ s - k * 4 < 3 := fun s =>
    ⟨⌊(s + 1) / 4⌋, by linarith [Int.floor_le ((s + 1) / 4)],
      by linarith [Int.lt_floor_add_one ((s + 1) / 4)]⟩
  have hk : ∀ (s : ℝ) (k : ℤ), C (s - k * 4) = C s := fun s k => hCp.sub_int_mul_eq k
  have hdk : ∀ (s : ℝ) (k : ℤ), deriv C (s - k * 4) = deriv C s := fun s k => by
    rw [← deriv_comp_sub_const]
    congr 1
    funext u
    exact hk u k
  -- no double point in a period
  have hinj : ∀ s t, -1 ≤ s → s < 3 → -1 ≤ t → t < 3 → C s = C t → s = t := by
    intro s t s1 s2 t1 t2 h
    have hmeet : ∀ p q, -1 ≤ p → p ≤ 1 → 1 < q → q < 3 → C p ≠ C q := fun p q p1 p2 q1 q2 => by
      rw [hT p ⟨by linarith, by linarith⟩, hA q ⟨q1.le, q2.le⟩]
      exact hS.bandTurn_ne hL (abs_le.2 ⟨p1, p2⟩) (hr_one ▸ hrmono q1) (hr_three ▸ hrmono q2)
    rcases le_or_gt s 1 with hs | hs <;> rcases le_or_gt t 1 with ht | ht
    · rw [hT s ⟨by linarith, by linarith⟩, hT t ⟨by linarith, by linarith⟩] at h
      refine bandTurn_injective hL.c_pos.ne' ?_ h
      intro he
      simpa [he] using hS.sq_eq
    · exact absurd h (hmeet s t s1 hs ht t2)
    · exact absurd h.symm (hmeet t s t1 ht hs s2)
    · rw [hA s ⟨hs.le, s2.le⟩, hA t ⟨ht.le, t2.le⟩] at h
      obtain ⟨-, n, hn⟩ := L.injective h
      have := hrmono hs
      have := hrmono s2
      have := hrmono ht
      have := hrmono t2
      have hlen := hS.length_lt
      refine hrmono.injective ?_
      rcases lt_trichotomy n 0 with hn0 | rfl | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        nlinarith
      · push_cast at hn
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        nlinarith
  have hdir : ∀ s, -1 ≤ s → s < 3 → deriv C s ≠ 0 ∧ (|C s 0| < 1 → |C s 1| < 1 →
      ∃ x : ℝ, 0 < x ∧ deriv C s = x • levelField c (C s 0, C s 1, 1)) ∧
      ∀ θ, C s = L 0 θ → (c < |C s 0| ∨ 3 / 5 < |C s 1|) →
        ∃ x : ℝ, 0 < x ∧ deriv C s = x • deriv (L 0) θ := by
    intro s s1 s2
    rcases le_or_gt s 1 with hs | hs
    · have hev : C =ᶠ[𝓝 s] bandTurn c e := by
        filter_upwards [Ioo_mem_nhds (show -(3 / 2 : ℝ) < s by linarith)
          (show s < 3 / 2 by linarith)] with u hu
        exact hT u ⟨by linarith [hu.1], hu.2.le⟩
      rw [hev.deriv_eq, hT s ⟨by linarith, by linarith⟩]
      exact ⟨deriv_bandTurn_ne_zero hL.c_pos hS.sq_eq s,
        fun _ _ => exists_deriv_bandTurn hL.c_pos hS.sq_eq s,
        fun θ hθ h => exists_deriv_bandTurn_eq hL hS.sq_eq (abs_le.2 ⟨s1, hs⟩) hθ h⟩
    · have hev : C =ᶠ[𝓝 s] L 0 ∘ r := by
        filter_upwards [Ioo_mem_nhds hs s2] with u hu
        exact hA u ⟨hu.1.le, hu.2.le⟩
      rw [hev.deriv_eq, hA s ⟨hs.le, s2.le⟩,
        ((((L.contDiff 0).differentiable (by simp)) (r s)).hasDerivAt.scomp s
          ((hrs.differentiable (by simp)) s).hasDerivAt).deriv]
      refine ⟨smul_ne_zero (hrd s).ne' (L.deriv_ne_zero 0 _), fun h0 h1 => ?_,
        fun θ hθ _ => ⟨deriv r s, hrd s, by rw [L.deriv_eq_of_apply_eq hθ]⟩⟩
      obtain ⟨z, hz, hzd⟩ := hL.exists_deriv_eq h0.le (by linarith)
      have hy := hS.le_neg_of_mem_window hL (hr_one ▸ hrmono.monotone hs.le)
        (hr_three ▸ hrmono.monotone s2.le) h0.le (by linarith)
      refine ⟨deriv r s * z, mul_pos (hrd s) hz, ?_⟩
      have habs : 3 / 4 ≤ |L 0 (r s) 1| := by
        have h' := neg_abs_le (e * L 0 (r s) 1)
        rw [abs_mul] at h'
        rcases sq_eq_one_iff.1 hS.sq_eq with h'' | h'' <;> rw [h''] at h' hy <;>
          simp at h' <;> linarith
      rw [levelField_of_lt_abs (by linarith), hzd, smul_smul]
  -- the period `2π`
  have hd : ∀ s, deriv (fun u => C (2 * u / Real.pi)) s =
      (2 / Real.pi) • deriv C (2 * s / Real.pi) := fun s => by
    have h : HasDerivAt (fun u : ℝ => 2 * u / Real.pi) (2 / Real.pi) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).div_const Real.pi
    exact (((hCs.differentiable (by simp)) _).hasDerivAt.scomp s h).deriv
  have hlo : ∀ s k : ℝ, k * Real.pi / 2 ≤ s → k ≤ 2 * s / Real.pi := fun s k h => by
    rw [le_div_iff₀ hπ]
    linarith
  have hhi : ∀ s k : ℝ, s ≤ k * Real.pi / 2 → 2 * s / Real.pi ≤ k := fun s k h => by
    rw [div_le_iff₀ hπ]
    linarith
  have hlin : ContDiff ℝ ∞ fun u : ℝ => 2 * u / Real.pi :=
    (contDiff_const.mul contDiff_id).div_const _
  refine ⟨fun u => C (2 * u / Real.pi), fun u => r (2 * u / Real.pi),
    ⟨hCs.comp hlin, fun s => ?_, fun s => ?_, fun s t h => ?_⟩,
    ⟨hrs.comp hlin, fun s => ?_, ?_, ?_, fun s hs => ?_⟩,
    fun s hs => ?_, fun s h0 h1 => ?_, fun s θ h hout => ?_⟩
  · show C (2 * (s + 2 * Real.pi) / Real.pi) = C (2 * s / Real.pi)
    rw [show 2 * (s + 2 * Real.pi) / Real.pi = 2 * s / Real.pi + 4 by field_simp; ring]
    exact hCp _
  · rw [hd]
    obtain ⟨k, k1, k2⟩ := hred (2 * s / Real.pi)
    rw [← hdk _ k]
    exact smul_ne_zero (by positivity) (hdir _ k1 k2).1
  · obtain ⟨k, k1, k2⟩ := hred (2 * s / Real.pi)
    obtain ⟨l, l1, l2⟩ := hred (2 * t / Real.pi)
    have := hinj _ _ k1 k2 l1 l2 (by rw [hk, hk]; exact h)
    refine ⟨k - l, ?_⟩
    field_simp at this
    push_cast
    linarith
  · have h : HasDerivAt (fun u : ℝ => 2 * u / Real.pi) (2 / Real.pi) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).div_const Real.pi
    rw [show deriv (fun u => r (2 * u / Real.pi)) s = deriv r (2 * s / Real.pi) * (2 / Real.pi)
      from (((hrs.differentiable (by simp)) _).hasDerivAt.comp s h).deriv]
    exact mul_pos (hrd _) (by positivity)
  · show r (2 * (Real.pi / 2) / Real.pi) = _
    rw [show 2 * (Real.pi / 2) / Real.pi = 1 by field_simp, hr_one]
  · show r (2 * (3 * Real.pi / 2) / Real.pi) = _
    rw [show 2 * (3 * Real.pi / 2) / Real.pi = 3 by field_simp, hr_three]
  · exact hA _ ⟨hlo s 1 (by linarith [hs.1]), hhi s 3 hs.2⟩
  · exact hT _ ⟨by linarith [hlo s (-1) (by linarith [hs.1])],
      by linarith [hhi s 1 (by linarith [hs.2])]⟩
  · obtain ⟨k, k1, k2⟩ := hred (2 * s / Real.pi)
    obtain ⟨x, hx, hxd⟩ := (hdir _ k1 k2).2.1 (by rw [hk]; exact h0) (by rw [hk]; exact h1)
    rw [hk, hdk] at hxd
    exact ⟨2 / Real.pi * x, by positivity, by rw [hd, hxd, smul_smul]⟩
  · obtain ⟨k, k1, k2⟩ := hred (2 * s / Real.pi)
    obtain ⟨x, hx, hxd⟩ := (hdir _ k1 k2).2.2 θ (by rw [hk]; exact h) (by rw [hk]; exact hout)
    rw [hdk] at hxd
    exact ⟨2 / Real.pi * x, by positivity, by rw [hd, hxd, smul_smul]⟩

/-- A point of the knot off the middle of the strands is on one of the two arcs. -/
theorem IsBandPair.exists_mem_arc (hL : IsBandPair L c α β v w) (θ : ℝ)
    (h : 1 ≤ |L 0 θ 0| ∨ 3 / 4 < |L 0 θ 1|) :
    (∃ θ' ∈ Set.Icc (β + 3 / 4 / w) (α + 2 * Real.pi - 3 / 4 / v), L 0 θ' = L 0 θ) ∨
      ∃ θ' ∈ Set.Icc (α + 3 / 4 / v) (β - 3 / 4 / w), L 0 θ' = L 0 θ := by
  have hv := hL.v_pos
  have hw := hL.w_pos
  have hπ := Real.two_pi_pos
  set k := ⌊(θ - (α - 3 / 4 / v)) / (2 * Real.pi)⌋
  have k1 := mul_le_mul_of_nonneg_right (Int.floor_le ((θ - (α - 3 / 4 / v)) / (2 * Real.pi))) hπ.le
  have k2 := mul_lt_mul_of_pos_right
    (Int.lt_floor_add_one ((θ - (α - 3 / 4 / v)) / (2 * Real.pi))) hπ
  rw [div_mul_cancel₀ _ hπ.ne'] at k1 k2
  have hθ : L 0 (θ - k * (2 * Real.pi)) = L 0 θ := (L.periodic 0).sub_int_mul_eq k
  rw [← hθ] at h ⊢
  have hlo : α - 3 / 4 / v ≤ θ - k * (2 * Real.pi) := by linarith
  have hhi : θ - k * (2 * Real.pi) < α - 3 / 4 / v + 2 * Real.pi := by linarith
  generalize θ - (k : ℝ) * (2 * Real.pi) = θ₁ at h hlo hhi ⊢
  have hstrand : ∀ u σ : ℝ, 0 < u → -(3 / 4 / u) ≤ σ → σ ≤ 3 / 4 / u → |u * σ| ≤ 3 / 4 := by
    intro u σ hu h1 h2
    rw [abs_le]
    rw [le_div_iff₀ hu] at h2
    rw [← neg_div, div_le_iff₀ hu] at h1
    constructor <;> linarith
  rcases le_or_gt θ₁ (α + 3 / 4 / v) with h1 | h1
  · exfalso
    have hb := hstrand v (θ₁ - α) hv (by linarith) (by linarith)
    have hp := hL.first (θ₁ - α) (by linarith)
    rw [add_sub_cancel] at hp
    rw [hp] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hL.c_pos] at h
    rcases h with h | h <;> linarith [hL.c_lt]
  rcases le_or_gt θ₁ (β - 3 / 4 / w) with h2 | h2
  · exact Or.inr ⟨θ₁, ⟨h1.le, h2⟩, rfl⟩
  rcases le_or_gt θ₁ (β + 3 / 4 / w) with h3 | h3
  · exfalso
    have hb := hstrand w (θ₁ - β) hw (by linarith) (by linarith)
    have hp := hL.second (θ₁ - β) (by linarith)
    rw [add_sub_cancel] at hp
    rw [hp] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
      abs_of_pos hL.c_pos] at h
    rcases h with h | h <;> linarith [hL.c_lt]
  exact Or.inl ⟨θ₁, ⟨h3.le, by linarith⟩, rfl⟩

/-- **The top of a band.**  The two curves of a band pair make up a link at the top of the band. -/
theorem IsBandPair.exists_isBandTop (hL : IsBandPair L c α β v w) :
    ∃ (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (ρ : Fin 2 → ℝ → ℝ), IsBandTop L c L' ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i s, 0 < deriv (ρ i) s) ∧
      ρ 0 (Real.pi / 2) = β + 3 / 4 / w ∧
      ρ 0 (3 * Real.pi / 2) = α + 2 * Real.pi - 3 / 4 / v ∧
      ρ 1 (Real.pi / 2) = α + 3 / 4 / v ∧ ρ 1 (3 * Real.pi / 2) = β - 3 / 4 / w ∧
      (∀ i, ∀ s ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), L' i s = L 0 (ρ i s)) ∧
      ∀ i, ∀ s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        L' i s 2 = 0 ∧ |L' i s 0| ≤ c ∧ |L' i s 1| ≤ 3 / 4 := by
  have hπ := Real.pi_pos
  obtain ⟨A, ρA, ⟨hAs, hAp, hAd, hAi⟩, ⟨hrA, hrAd, hA1, hA3, hAarc⟩, hAT, hAin, hAout⟩ :=
    exists_bandCurve hL hL.isBandSide_lower
  obtain ⟨B, ρB, ⟨hBs, hBp, hBd, hBi⟩, ⟨hrB, hrBd, hB1, hB3, hBarc⟩, hBT, hBin, hBout⟩ :=
    exists_bandCurve hL hL.isBandSide_upper
  -- every point is on a turn or an arc
  have key : ∀ (C ρ : ℝ → _) (e a b va vb : ℝ), IsBandSide L c e a b va vb →
      Function.Periodic C (2 * Real.pi) → StrictMono ρ → ρ (Real.pi / 2) = b + 3 / 4 / vb →
      ρ (3 * Real.pi / 2) = a - 3 / 4 / va →
      (∀ s ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2), C s = L 0 (ρ s)) →
      (∀ s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), C s = bandTurn c e (2 * s / Real.pi)) →
      ∀ s, (∃ u, |u| ≤ 1 ∧ C s = bandTurn c e u) ∨
        ∃ θ ∈ Set.Icc (b + 3 / 4 / vb) (a - 3 / 4 / va), C s = L 0 θ := by
    intro C ρ e a b va vb hS hp hm h1 h3 harc hturn s
    set k := ⌊(s + Real.pi / 2) / (2 * Real.pi)⌋
    have k1 := mul_le_mul_of_nonneg_right (Int.floor_le ((s + Real.pi / 2) / (2 * Real.pi)))
      Real.two_pi_pos.le
    have k2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((s + Real.pi / 2) / (2 * Real.pi)))
      Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at k1 k2
    rw [← hp.sub_int_mul_eq k]
    rcases le_or_gt (s - k * (2 * Real.pi)) (Real.pi / 2) with h | h
    · refine Or.inl ⟨_, abs_le.2 ⟨?_, ?_⟩, hturn _ ⟨by linarith, h⟩⟩
      · rw [le_div_iff₀ hπ]
        linarith
      · rw [div_le_iff₀ hπ]
        linarith
    · have hmem : s - k * (2 * Real.pi) ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2) :=
        ⟨h.le, by linarith⟩
      exact Or.inr ⟨_, ⟨h1 ▸ hm.monotone hmem.1, h3 ▸ hm.monotone hmem.2⟩, harc _ hmem⟩
  have hA' := key A ρA _ _ _ _ _ hL.isBandSide_lower hAp (strictMono_of_deriv_pos hrAd) hA1 hA3
    hAarc hAT
  have hB' := key B ρB _ _ _ _ _ hL.isBandSide_upper hBp (strictMono_of_deriv_pos hrBd) hB1 hB3
    hBarc hBT
  -- the two curves are apart
  have hcross : ∀ e' a' b' va' vb', IsBandSide L c e' a' b' va' vb' → ∀ u θ, |u| ≤ 1 →
      θ ∈ Set.Icc (b' + 3 / 4 / vb') (a' - 3 / 4 / va') → bandTurn c (-e') u ≠ L 0 θ := by
    intro e' a' b' va' vb' hS u θ hu hθ heq
    have he : (-e') ^ 2 = 1 := by rw [neg_sq, hS.sq_eq]
    have hw := hS.le_neg_of_mem_window hL hθ.1 hθ.2
      (by rw [← heq]; linarith [abs_bandTurn_zero_le hL.c_pos he u, hL.c_lt])
      (by rw [← heq, abs_bandTurn_one he]; linarith [turnHeight_le_of_abs_le_one hu])
    rw [← heq] at hw
    have hy : e' * bandTurn c (-e') u 1 = turnHeight u := by
      simp only [bandTurn, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [neg_mul, neg_neg, ← mul_assoc, ← sq, hS.sq_eq, one_mul]
    linarith [quarter_le_turnHeight u]
  have hdisj : ∀ s t, A s ≠ B t := by
    intro s t h
    rcases hA' s with ⟨u, hu, hs⟩ | ⟨θ, hθ, hs⟩ <;> rcases hB' t with ⟨u', hu', ht⟩ | ⟨θ', hθ', ht⟩
    all_goals rw [hs, ht] at h
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      simp [bandTurn] at this
      linarith [quarter_le_turnHeight u, quarter_le_turnHeight u']
    · refine hcross _ _ _ _ _ hL.isBandSide_upper u θ' hu hθ' ?_
      rw [neg_neg]
      exact h
    · exact hcross _ _ _ _ _ hL.isBandSide_lower u' θ hu' hθ h.symm
    · obtain ⟨-, n, hn⟩ := L.injective h
      obtain ⟨a1, a2⟩ := hθ
      obtain ⟨b1, b2⟩ := hθ'
      have hv := div_pos (show (0 : ℝ) < 3 / 4 by norm_num) hL.v_pos
      have hw := div_pos (show (0 : ℝ) < 3 / 4 by norm_num) hL.w_pos
      rcases lt_trichotomy n 0 with hn0 | rfl | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        nlinarith
      · push_cast at hn
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        nlinarith
  let L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    { toFun := ![A, B]
      contMDiff' := Fin.forall_fin_two.2
        ⟨contMDiff_iff_contDiff.2 hAs, contMDiff_iff_contDiff.2 hBs⟩
      periodic' := Fin.forall_fin_two.2 ⟨hAp, hBp⟩
      mfderiv_ne_zero' := by
        have key : ∀ (C : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ), deriv C s ≠ 0 →
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) C s ≠ 0 := fun C s hs h => by
          rw [mfderiv_eq_fderiv] at h
          exact hs (by rw [← fderiv_apply_one_eq_deriv, h]; rfl)
        exact Fin.forall_fin_two.2 ⟨fun s => key A s (hAd s), fun s => key B s (hBd s)⟩
      injective' := Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨fun s t h => ⟨rfl, hAi s t h⟩,
          fun s t h => absurd h (hdisj s t)⟩,
        Fin.forall_fin_two.2 ⟨fun s t h => absurd h.symm (hdisj t s),
          fun s t h => ⟨rfl, hBi s t h⟩⟩⟩ }
  have hturn1 : ∀ e u, e ^ 2 = 1 → |u| ≤ 1 →
      bandTurn c e u 2 = 0 ∧ |bandTurn c e u 0| ≤ c ∧ |bandTurn c e u 1| ≤ 3 / 4 := fun e u he hu =>
    ⟨rfl, abs_bandTurn_zero_le hL.c_pos he u, by
      rw [abs_bandTurn_one he]; exact turnHeight_le_of_abs_le_one hu⟩
  refine ⟨L', ![ρA, ρB],
    ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, Fin.forall_fin_two.2 ⟨hAout, hBout⟩,
    Fin.forall_fin_two.2 ⟨hAin, hBin⟩⟩, Fin.forall_fin_two.2 ⟨hrA, hrB⟩,
    Fin.forall_fin_two.2 ⟨hrAd, hrBd⟩, hA1, hA3, hB1, hB3, Fin.forall_fin_two.2 ⟨hAarc, hBarc⟩,
    Fin.forall_fin_two.2 ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · have hturn : ∀ e u, e ^ 2 = 1 → |u| ≤ 1 → (bandTurn c e u, (1 : ℝ)) ∈ bandCarrier L c := by
      intro e u he hu
      obtain ⟨h2, h0, h1⟩ := hturn1 e u he hu
      exact (hL.mem_bandCarrier_iff_of_inside (p := (bandTurn c e u, 1)) (h0.trans_lt hL.c_lt)
        (by linarith)).2 ⟨h2, bandFun_bandTurn c he u⟩
    have harc : ∀ e a b va vb θ, IsBandSide L c e a b va vb →
        θ ∈ Set.Icc (b + 3 / 4 / vb) (a - 3 / 4 / va) → (L 0 θ, (1 : ℝ)) ∈ bandCarrier L c := by
      intro e a b va vb θ hS hθ
      have hmem := (mem_carrier_iff L).2 ⟨0, θ, rfl⟩
      by_cases hin : |L 0 θ 0| < 1 ∧ |L 0 θ 1| < 1
      · have hy := hS.le_neg_of_mem_window hL hθ.1 hθ.2 hin.1.le (by linarith [hin.2])
        have habs : 3 / 4 ≤ |L 0 θ 1| := by
          rcases sq_eq_one_iff.1 hS.sq_eq with h | h <;> rw [h] at hy <;>
            linarith [le_abs_self (L 0 θ 1), neg_abs_le (L 0 θ 1)]
        exact (hL.mem_bandCarrier_iff_of_outside (p := (L 0 θ, 1)) (Or.inr (by linarith))).2 hmem
      · refine (hL.mem_bandCarrier_iff_of_outside (p := (L 0 θ, 1)) ?_).2 hmem
        rcases not_and_or.1 hin with h | h
        · exact Or.inl (hL.c_lt.trans_le (not_lt.1 h))
        · exact Or.inr (by linarith [not_lt.1 h])
    obtain ⟨i, s, rfl⟩ := (mem_carrier_iff L').1 hx
    revert i
    refine Fin.forall_fin_two.2 ⟨fun _ => ?_, fun _ => ?_⟩
    · rcases hA' s with ⟨u, hu, hs⟩ | ⟨θ, hθ, hs⟩
      · show (A s, (1 : ℝ)) ∈ _
        rw [hs]; exact hturn _ _ (one_pow 2) hu
      · show (A s, (1 : ℝ)) ∈ _
        rw [hs]; exact harc _ _ _ _ _ _ hL.isBandSide_lower hθ
    · rcases hB' s with ⟨u, hu, hs⟩ | ⟨θ, hθ, hs⟩
      · show (B s, (1 : ℝ)) ∈ _
        rw [hs]; exact hturn _ _ (by norm_num) hu
      · show (B s, (1 : ℝ)) ∈ _
        rw [hs]; exact harc _ _ _ _ _ _ hL.isBandSide_upper hθ
  · have harc : ∀ θ, (1 ≤ |L 0 θ 0| ∨ 3 / 4 < |L 0 θ 1|) → L 0 θ ∈ L'.carrier := by
      intro θ h
      rcases hL.exists_mem_arc θ h with ⟨θ', hθ', he⟩ | ⟨θ', hθ', he⟩
      · obtain ⟨σ, hσ, hσ'⟩ := intermediate_value_Icc (by linarith : Real.pi / 2 ≤ 3 * Real.pi / 2)
          hrA.continuous.continuousOn (show θ' ∈ Set.Icc (ρA _) (ρA _) by rwa [hA1, hA3])
        exact (mem_carrier_iff L').2 ⟨0, σ, (hAarc σ hσ).trans (by rw [hσ', he])⟩
      · obtain ⟨σ, hσ, hσ'⟩ := intermediate_value_Icc (by linarith : Real.pi / 2 ≤ 3 * Real.pi / 2)
          hrB.continuous.continuousOn (show θ' ∈ Set.Icc (ρB _) (ρB _) by rwa [hB1, hB3])
        exact (mem_carrier_iff L').2 ⟨1, σ, (hBarc σ hσ).trans (by rw [hσ', he])⟩
    by_cases hin : |x 0| < 1 ∧ |x 1| < 1
    · obtain ⟨h2, hH⟩ := (hL.mem_bandCarrier_iff_of_inside (p := (x, 1)) hin.1 hin.2).1 hx
      rcases le_or_gt |x 1| (3 / 4) with hy | hy
      · have hscale : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
            u * Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
              2 * (u * Real.pi / 2) / Real.pi = u := fun u hu =>
          ⟨⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, by field_simp⟩
        rcases le_total (x 1) 0 with hy0 | hy0
        · obtain ⟨u, hu, hux⟩ := exists_bandTurn_eq hL.c_pos (one_pow 2) h2 hH (by linarith)
            (by rw [one_mul]; linarith [neg_abs_le (x 1)])
          refine (mem_carrier_iff L').2 ⟨0, u * Real.pi / 2, ?_⟩
          show A _ = x
          rw [hAT _ (hscale u hu).1, (hscale u hu).2, hux]
        · obtain ⟨u, hu, hux⟩ := exists_bandTurn_eq hL.c_pos (e := -1) (by norm_num) h2 hH
            (by linarith) (by linarith [le_abs_self (x 1)])
          refine (mem_carrier_iff L').2 ⟨1, u * Real.pi / 2, ?_⟩
          show B _ = x
          rw [hBT _ (hscale u hu).1, (hscale u hu).2, hux]
      · have hmem := (hL.mem_bandCarrier_iff_of_outside (p := (x, 1)) (Or.inr (by linarith))).1 hx
        obtain ⟨i, θ, rfl⟩ := (mem_carrier_iff L).1 hmem
        rw [Subsingleton.elim i 0] at hy ⊢
        exact harc θ (Or.inr hy)
    · have hout : c < |x 0| ∨ 3 / 5 < |x 1| := by
        rcases not_and_or.1 hin with h | h
        · exact Or.inl (hL.c_lt.trans_le (not_lt.1 h))
        · exact Or.inr (by linarith [not_lt.1 h])
      obtain ⟨i, θ, rfl⟩ := (mem_carrier_iff L).1
        ((hL.mem_bandCarrier_iff_of_outside (p := (x, 1)) hout).1 hx)
      rw [Subsingleton.elim i 0] at hin ⊢
      refine harc θ ?_
      rcases not_and_or.1 hin with h | h
      · exact Or.inl (not_lt.1 h)
      · exact Or.inr (by linarith [not_lt.1 h])
  · show A s 2 = 0 ∧ |A s 0| ≤ c ∧ |A s 1| ≤ 3 / 4
    rw [show (A s) = bandTurn c 1 (2 * s / Real.pi) from hAT s hs]
    refine hturn1 _ _ (one_pow 2) (abs_le.2 ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hπ]; linarith [hs.1]
    · rw [div_le_iff₀ hπ]; linarith [hs.2]
  · show B s 2 = 0 ∧ |B s 0| ≤ c ∧ |B s 1| ≤ 3 / 4
    rw [show (B s) = bandTurn c (-1) (2 * s / Real.pi) from hBT s hs]
    refine hturn1 _ _ (by norm_num) (abs_le.2 ⟨?_, ?_⟩)
    · rw [le_div_iff₀ hπ]; linarith [hs.1]
    · rw [div_le_iff₀ hπ]; linarith [hs.2]

end TopologicalFour.BallSurfaces

end
