/-
A frame with infinity away from a quasiconvex orbit, and roots of axis translations.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ClosedCase.Frame
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.Orbit
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CrossingInvariance

/-!
# Frames for the closed case

A point far from a quasiconvex orbit can be moved up the imaginary axis; then the orbit is bounded
in `ℂ`.  In the frame of an axis the translations of a discrete group along it are powers of one of
them, and an axis that crosses none of its translates gives a sign to the entries of the group.

## Main results

* `LowDimensionalTopology.Lerf.exists_frame_bounded`: infinity away from the orbit.
* `LowDimensionalTopology.Lerf.exists_primitive_diagonal`: the root of the translations along an axis.
* `LowDimensionalTopology.Lerf.entries_mul_nonneg_of_not_crosses`: the sign of the entries.
-/

open Set Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- A turn about `i` takes any point to the upper part of the imaginary axis. -/
theorem exists_turn_up (w : ℍ) :
    ∃ T : SL(2, ℝ), T • UpperHalfPlane.I = UpperHalfPlane.I ∧ (T • w).re = 0 ∧ 1 ≤ (T • w).im := by
  obtain ⟨θ, hθ⟩ := Teichmuller.exists_rot_re_eq_zero w
  rcases le_total 1 (Teichmuller.rot θ • w).im with h | h
  · exact ⟨_, Teichmuller.rot_smul_I θ, hθ, h⟩
  set v := Teichmuller.rot θ • w with hv
  obtain ⟨hre, him⟩ := re_im_smul (Teichmuller.rot (Real.pi / 2)) v
  simp [Teichmuller.rot_apply, hθ] at hre him
  refine ⟨Teichmuller.rot (Real.pi / 2) * Teichmuller.rot θ,
    by rw [mul_smul, Teichmuller.rot_smul_I, Teichmuller.rot_smul_I], ?_, ?_⟩
  · rw [mul_smul, ← hv, hre]
  · rw [mul_smul, ← hv, him, sq, div_mul_cancel_left₀ v.im_pos.ne']
    exact one_le_inv_iff₀.2 ⟨v.im_pos, h⟩

/-- **Infinity away from the orbit.**  If the segments from `p` to points of `O` stay within `R` of
`O` and some point is far from `O`, in some frame at `p` the set `O` is bounded in `ℂ`. -/
theorem exists_frame_bounded {O : Set ℍ} {p : ℍ} {R : ℝ}
    (hqc : ∀ w ∈ O, ∀ x : ℍ, dist p x + dist x w = dist p w → ∃ c ∈ O, dist x c ≤ R)
    (hfar : ∃ z, ∀ c ∈ O, R + 1 < dist z c) :
    ∃ (P : SL(2, ℝ)) (M : ℝ), 0 ≤ M ∧ P • UpperHalfPlane.I = p ∧
      ∀ w ∈ O, Complex.normSq ((P⁻¹ • w : ℍ) : ℂ) ≤ M ^ 2 := by
  obtain ⟨z, hz⟩ := hfar
  obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I p
  obtain ⟨T, hTI, hTre, hTim⟩ := exists_turn_up (Q⁻¹ • z)
  set P := Q * T⁻¹ with hPdef
  have hPI : P • UpperHalfPlane.I = p := by
    rw [hPdef, mul_smul, show T⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I by
      rw [inv_smul_eq_iff, hTI], hQ]
  have hPz : P⁻¹ • z = T • Q⁻¹ • z := by rw [hPdef, _root_.mul_inv_rev, inv_inv, mul_smul]
  rw [← hPz] at hTre hTim
  set y := (P⁻¹ • z).im
  refine ⟨P, 4 * y, by positivity, hPI, fun w hw => ?_⟩
  by_contra hbig
  rw [not_le] at hbig
  set w' := P⁻¹ • w with hw'
  obtain ⟨f, hf0, hf1, hf⟩ := UpperHalfPlane.exists_segment_dist UpperHalfPlane.I w'
  set d := dist UpperHalfPlane.I w'
  have hcont : ContinuousOn (fun t => Complex.normSq ((f t : ℍ) : ℂ)) (Icc 0 d) :=
    (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe).comp_continuousOn
      (Metric.continuousOn_iff.2 fun a ha ε hε =>
        ⟨ε, hε, fun b hb hab => by rw [hf b hb a ha]; exact hab⟩)
  have hy2 : y ^ 2 ≤ Complex.normSq ((w' : ℍ) : ℂ) := by nlinarith
  obtain ⟨t, ht, htn⟩ := intermediate_value_Icc (dist_nonneg) hcont
    (show y ^ 2 ∈ Icc (Complex.normSq ((f 0 : ℍ) : ℂ)) (Complex.normSq ((f d : ℍ) : ℂ)) by
      rw [hf0, hf1]
      exact ⟨by simpa [Complex.normSq_apply] using hTim.trans (le_abs_self y), hy2⟩)
  set x := f t
  have hsum : dist UpperHalfPlane.I x + dist x w' = d := by
    have e1 := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
    have e2 := hf t ht d ⟨dist_nonneg, le_rfl⟩
    rw [hf0, zero_sub, abs_neg, abs_of_nonneg ht.1] at e1
    rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
    linarith
  obtain ⟨a, b, ha, hb, hab, he⟩ := mem_segment_of_dist_add hsum
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp only [parabolaPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    UpperHalfPlane.I_re, UpperHalfPlane.I_im, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_pow, mul_one] at e1 e2
  have hn : ∀ v : ℍ, Complex.normSq (v : ℂ) = v.re ^ 2 + v.im ^ 2 := fun v => by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  rw [hn] at hbig
  replace htn : x.re ^ 2 + x.im ^ 2 = y ^ 2 := (hn x).symm.trans htn
  set N := w'.re ^ 2 + w'.im ^ 2
  have hbN : b * N ≤ y ^ 2 := by
    rw [← htn, ← e2]; linarith
  have hx2 : x.re ^ 2 * 16 ≤ y ^ 2 := by
    rw [← e1]
    have h1 : (b * w'.re) ^ 2 * N ≤ y ^ 2 * y ^ 2 := by
      refine le_trans ?_ (mul_le_mul hbN hbN (by positivity) (sq_nonneg y))
      have h2 : (b * w'.re) ^ 2 ≤ b ^ 2 * N := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg w'.im]) (sq_nonneg b)
      calc (b * w'.re) ^ 2 * N ≤ b ^ 2 * N * N :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = b * N * (b * N) := by ring
    have h3 : (b * w'.re) ^ 2 * ((4 * y) ^ 2) ≤ (b * w'.re) ^ 2 * N :=
      mul_le_mul_of_nonneg_left hbig.le (sq_nonneg _)
    refine le_of_mul_le_mul_left ?_ (pow_pos (lt_of_lt_of_le one_pos hTim) 2)
    linarith
  have hxim : 9 / 10 * y ≤ x.im := by
    nlinarith [x.im_pos, mul_pos (lt_of_lt_of_le one_pos hTim) x.im_pos]
  have hd1 : dist x (P⁻¹ • z) ≤ 1 := by
    have hc : Real.cosh (dist x (P⁻¹ • z)) = y / x.im := by
      rw [UpperHalfPlane.cosh_dist', hTre, sub_zero, htn]
      field_simp
      ring
    by_contra hlt
    rw [not_le] at hlt
    have h1 := Real.self_le_sinh_iff.2 (dist_nonneg (x := x) (y := P⁻¹ • z))
    have h2 := Real.cosh_sq_sub_sinh_sq (dist x (P⁻¹ • z))
    have h3 : y / x.im ≤ 10 / 9 := by rw [div_le_iff₀ x.im_pos]; linarith
    have h4 : Real.cosh (dist x (P⁻¹ • z)) ^ 2 ≤ (10 / 9) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (hc ▸ h3) 2
    nlinarith
  obtain ⟨c, hc, hcd⟩ := hqc w hw (P • x) (by
    rw [← hPI, ← smul_inv_smul P w, dist_smul, dist_smul, dist_smul, ← hw']
    exact hsum)
  have h := hz c hc
  have h' : dist z (P • x) ≤ 1 := by rwa [← smul_inv_smul P z, dist_smul, dist_comm]
  linarith [dist_triangle z (P • x) c]

/-- A diagonal matrix moves along the imaginary axis. -/
theorem smul_imAxis_of_diagonal {N : SL(2, ℝ)} {a : ℝ} (ha : a ≠ 0)
    (hN : (N : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, a⁻¹]) (t : ℝ) :
    N • UpperHalfPlane.imAxis t = UpperHalfPlane.imAxis (t + 2 * Real.log |a|) := by
  obtain ⟨hre, him⟩ := re_im_smul N (UpperHalfPlane.imAxis t)
  simp [hN] at hre him
  refine UpperHalfPlane.ext (Complex.ext (by simpa using hre) ?_)
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, him, UpperHalfPlane.im_imAxis, Real.exp_add,
    show 2 * Real.log |a| = Real.log |a| + Real.log |a| by ring, Real.exp_add,
    Real.exp_log (abs_pos.2 ha)]
  field_simp
  rw [sq_abs]

/-- **The sign of the entries.**  If a moved imaginary axis does not cross its translate by `x`,
the product of the entries of `x` in its frame is not negative. -/
theorem entries_mul_nonneg_of_not_crosses {γ : ℝ → ℍ} {Q x : SL(2, ℝ)}
    (hγ : range γ = range fun t => Q • UpperHalfPlane.imAxis t) {f : ℍ → ℍ}
    (hf : ∀ z, f z = x • z) (hx : ¬ Crosses γ fun t => f (γ t)) {p q r t : ℝ}
    (hN : ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![p, q; r, t]) :
        0 ≤ p * q * r * t := by
  by_contra hlt
  rw [not_le] at hlt
  set N := Q⁻¹ * x * Q with hNdef
  -- the real part along the image
  have hre : ∀ s, (N • UpperHalfPlane.imAxis s).re = 0 ↔
      p * r * Real.exp s ^ 2 + q * t = 0 := by
    intro s
    rw [(re_im_smul N _).1]
    simp [hN]
    have : t ≠ 0 := fun h => by simp [h] at hlt
    rw [or_iff_left (by positivity)]
    constructor <;> intro h <;> linarith
  -- a meeting point
  have hpr : p * r ≠ 0 := fun h => by
    rw [show p * q * r * t = p * r * (q * t) by ring, h, zero_mul] at hlt; linarith
  set Y := -(q * t) / (p * r) with hY
  have hY0 : 0 < Y := by
    have : Y * (p * r) ^ 2 = -(p * q * r * t) := by rw [hY]; field_simp
    by_contra h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg (p * r))]
  have hs : (N • UpperHalfPlane.imAxis (Real.log Y / 2)).re = 0 := by
    rw [hre, sq, ← Real.exp_add, add_halves, Real.exp_log hY0, hY, mul_div_cancel₀ _ hpr]
    ring
  have hmeet : (range γ ∩ range fun t => f (γ t)).Nonempty := by
    obtain ⟨u, hu⟩ : Q • UpperHalfPlane.imAxis (Real.log Y / 2) ∈ range γ :=
      hγ.ge ⟨_, rfl⟩
    refine ⟨f (γ u), ?_, u, rfl⟩
    rw [hγ, hf, hu]
    refine ⟨Real.log (N • UpperHalfPlane.imAxis (Real.log Y / 2)).im, ?_⟩
    show Q • _ = _
    rw [← UpperHalfPlane.eq_imAxis_of_re_eq_zero hs, hNdef, mul_smul, mul_smul, smul_inv_smul]
  refine hx ⟨fun heq => ?_, hmeet⟩
  have hall : ∀ s, (N • UpperHalfPlane.imAxis s).re = 0 := fun s => by
    obtain ⟨u, hu⟩ : Q • UpperHalfPlane.imAxis s ∈ range γ := hγ.ge ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : f (γ u) ∈ range fun t => Q • UpperHalfPlane.imAxis t :=
      hγ.le (heq ▸ ⟨u, rfl⟩)
    have e : N • UpperHalfPlane.imAxis s = UpperHalfPlane.imAxis v := by
      rw [hNdef, mul_smul, mul_smul, ← hu, ← hf, ← hv, inv_smul_smul]
    rw [e, UpperHalfPlane.re_imAxis]
  have h1 := (hre 0).1 (hall 0)
  have h2 := (hre 1).1 (hall 1)
  rw [Real.exp_zero, one_pow, mul_one] at h1
  have h3 : p * r * (Real.exp 1 ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact hpr h
  · nlinarith [Real.one_lt_exp_iff.2 one_pos]

/-- **The root.**  Among the elements diagonal in a frame those moving along the axis are powers
of one of them. -/
theorem exists_primitive_diagonal {B : Subgroup SL(2, ℝ)} {g Q : SL(2, ℝ)} {l : ℝ}
    (hfin : ∀ (w : ℍ) (r : ℝ), {x : SL(2, ℝ) | x ∈ B ∧ dist (x • w) w ≤ r}.Finite) (hg : g ∈ B)
    (hl : 1 < |l|) (hD : ((Q⁻¹ * g * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![l, 0; 0, l⁻¹]) :
    ∃ g₀ ∈ B, ∃ a : ℝ, 1 < |a| ∧
        ((Q⁻¹ * g₀ * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, a⁻¹] ∧
      (∀ x ∈ B, ∀ e, ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e, 0; 0, e⁻¹] →
        e ^ 2 = 1 ∨ a ^ 2 ≤ e ^ 2 ∨ e ^ 2 * a ^ 2 ≤ 1) ∧
      ∃ n : ℕ, 0 < n ∧ |l| = |a| ^ n ∧ (g = g₀ ^ n ∨ g = -g₀ ^ n) := by
  set S : Set (SL(2, ℝ)) := {x | x ∈ B ∧
      ∃ e, ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e, 0; 0, e⁻¹] ∧
    1 < |e| ∧ |e| ≤ |l|} with hSdef
  have hS : S.Finite := by
    refine (hfin (Q • UpperHalfPlane.imAxis 0) (2 * Real.log |l|)).subset ?_
    rintro x ⟨hx, e, he, he1, he2⟩
    refine ⟨hx, ?_⟩
    rw [show x • Q • UpperHalfPlane.imAxis 0 = Q • (Q⁻¹ * x * Q) • UpperHalfPlane.imAxis 0 by
      rw [← mul_smul Q, ← mul_smul x]; congr 1; group,
      dist_smul, smul_imAxis_of_diagonal (fun h => by simp [h] at he1; linarith) he,
      UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq, zero_add, sub_zero,
      abs_of_nonneg (mul_nonneg two_pos.le (Real.log_nonneg he1.le))]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) he2) two_pos.le
  obtain ⟨g₀, ⟨hg₀, a, ha, ha1, hal⟩, hmin⟩ := Set.exists_min_image S
    (fun x => |(Q⁻¹ * x * Q : SL(2, ℝ)) 0 0|) hS ⟨g, hg, l, hD, hl, le_rfl⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha1; linarith
  have hinvd : ∀ {x : SL(2, ℝ)} {e : ℝ},
      ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e, 0; 0, e⁻¹] →
      ((Q⁻¹ * x⁻¹ * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e⁻¹, 0; 0, e⁻¹⁻¹] :=
      fun {x e} he => by
    rw [show Q⁻¹ * x⁻¹ * Q = (Q⁻¹ * x * Q)⁻¹ by group, coe_inv_two, he]; simp
  have hge : ∀ x ∈ B, ∀ e,
      ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e, 0; 0, e⁻¹] → 1 < |e| →
      |a| ≤ |e| := fun x hx e he he1 => by
    by_contra h
    rw [not_le] at h
    have h2 := hmin x ⟨hx, e, he, he1, h.le.trans hal⟩
    simp only [ha, he] at h2
    simp at h2
    linarith
  have hprim : ∀ x ∈ B, ∀ e,
      ((Q⁻¹ * x * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![e, 0; 0, e⁻¹] →
      e ^ 2 = 1 ∨ a ^ 2 ≤ e ^ 2 ∨ e ^ 2 * a ^ 2 ≤ 1 := fun x hx e he => by
    have he0 : e ≠ 0 := fun h => by
      have h' := (Q⁻¹ * x * Q : SL(2, ℝ)).2
      rw [he, Matrix.det_fin_two] at h'
      simp [h] at h'
    rcases lt_trichotomy |e| 1 with h | h | h
    · have h1 := hge _ (B.inv_mem hx) e⁻¹ (hinvd he)
        (by rw [abs_inv]; exact (one_lt_inv_iff₀).2 ⟨abs_pos.2 he0, h⟩)
      rw [abs_inv] at h1
      refine Or.inr (Or.inr ?_)
      have h2 : |a| * |e| ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (abs_nonneg e)
        rwa [inv_mul_cancel₀ (abs_ne_zero.2 he0)] at this
      rw [← mul_pow, ← sq_abs, abs_mul, mul_comm]
      exact pow_le_one₀ (by positivity) h2
    · exact Or.inl (by rw [← sq_abs, h, one_pow])
    · exact Or.inr (Or.inl (sq_le_sq.2 (hge x hx e he h)))
  refine ⟨g₀, hg₀, a, ha1, ha, hprim, ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hl.le ha1
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_add, pow_one] at hn2; linarith
  have hpow : ∀ m : ℕ, ((Q⁻¹ * g₀ ^ m * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a ^ m, 0; 0, (a ^ m)⁻¹] := by
    intro m
    induction m with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [show Q⁻¹ * g₀ ^ (k + 1) * Q = (Q⁻¹ * g₀ ^ k * Q) * (Q⁻¹ * g₀ * Q) by
        rw [pow_succ]; group, Matrix.SpecialLinearGroup.coe_mul, ih, ha]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two, pow_succ, mul_comm]
  set h := g * (g₀ ^ n)⁻¹ with hh
  have he : ((Q⁻¹ * h * Q : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![l / a ^ n, 0; 0, (l / a ^ n)⁻¹] := by
    rw [show Q⁻¹ * h * Q = (Q⁻¹ * g * Q) * (Q⁻¹ * (g₀ ^ n)⁻¹ * Q) by rw [hh]; group,
      Matrix.SpecialLinearGroup.coe_mul, hD, hinvd (hpow n)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply_two, div_eq_mul_inv, mul_comm]
  have habs : |l / a ^ n| = 1 := by
    have hp : 0 < |a| ^ n := pow_pos (abs_pos.2 ha0) n
    have h1 : 1 ≤ |l / a ^ n| := by rw [abs_div, abs_pow, le_div_iff₀ hp, one_mul]; exact hn1
    refine le_antisymm ?_ h1
    by_contra hlt
    have h2 := hge h (B.mul_mem hg (B.inv_mem (B.pow_mem hg₀ n))) _ he (not_le.1 hlt)
    rw [abs_div, abs_pow, le_div_iff₀ hp, ← pow_succ'] at h2
    linarith
  refine ⟨n, hn0, ?_, ?_⟩
  · rw [abs_div, abs_pow, div_eq_one_iff_eq (pow_ne_zero _ (abs_ne_zero.2 ha0))] at habs
    exact habs
  · rcases (abs_eq one_pos.le).1 habs with e1 | e1 <;> rw [e1] at he
    · refine Or.inl (mul_inv_eq_one.1 (show h = 1 from ?_))
      have : Q⁻¹ * h * Q = 1 := by
        refine Subtype.ext ?_
        rw [Matrix.SpecialLinearGroup.coe_one, he]
        simp [Matrix.one_fin_two]
      rw [show h = Q * (Q⁻¹ * h * Q) * Q⁻¹ by group, this]; group
    · refine Or.inr ?_
      have : Q⁻¹ * h * Q = -1 := by
        refine Subtype.ext ?_
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, he]
        simp [Matrix.one_fin_two]
      have hh1 : h = -1 := by
        rw [show h = Q * (Q⁻¹ * h * Q) * Q⁻¹ by group, this, mul_neg_one, neg_mul, mul_inv_cancel]
      rw [hh, mul_inv_eq_iff_eq_mul, neg_one_mul] at hh1
      exact hh1

end LowDimensionalTopology.Lerf
