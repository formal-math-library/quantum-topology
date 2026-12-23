import Canon.Lemmas.Port.Manifold.PlaneCurves.RoundedEmbedded
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rounded simple polygons are isotopic to a rounded triangle

An ear is flattened by moving its vertex onto the chord, after which the vertex is invisible and
is dropped. So every rounded simple polygon is isotopic to one of two standard rounded triangles.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology ContDiff ComplexConjugate

namespace Port.PlanePolygon

open PlaneCurves

/-- The triangle `0`, `1`, `±I`. -/
def standardTriangle (b : Bool) : ℤ → ℂ := triPolygon 0 1 (if b then I else -I)

/-- The knots at the multiples of a third. -/
def standardKnots (i : ℤ) : ℝ := (i : ℝ) / 3

/-- A triangle is a polygon of period three. -/
lemma triPolygon_periodic (u v w : ℂ) (i : ℤ) :
    triPolygon u v w (i + ((3 : ℕ) : ℤ)) = triPolygon u v w i := by
  simp [triPolygon]

/-- A nondegenerate triangle is a simple polygon. -/
lemma isSimple_triPolygon {u v w : ℂ} (h : cross (u - v) (w - v) ≠ 0) :
    IsSimple 3 (triPolygon u v w) where
  three_le := le_rfl
  periodic := triPolygon_periodic u v w
  inj i j hi0 hi3 hj0 hj3 s hs t ht he := by
    push_cast at hi3 hj3
    have hc : ∀ a : ℤ, 0 ≤ a → a < 3 → ∀ r : ℝ,
        coordU u v w (pt (triPolygon u v w) a r) =
          (if a = 0 then 1 - r else if a = 1 then 0 else r) ∧
        coordW u v w (pt (triPolygon u v w) a r) =
          (if a = 0 then 0 else if a = 1 then r else 1 - r) := by
      intro a ha0 ha3 r
      obtain ⟨uU, uW, -⟩ := coord_corner_u h
      obtain ⟨vU, vW, -⟩ := coord_corner_v (u := u) (v := v) (w := w)
      obtain ⟨wU, wW, -⟩ := coord_corner_w h
      interval_cases a <;> simp [pt, triPolygon, coordU_combo, coordW_combo, uU, uW, vU, vW, wU, wW]
    obtain ⟨a1, a2⟩ := hc i hi0 hi3 s
    obtain ⟨b1, b2⟩ := hc j hj0 hj3 t
    rw [he, b1] at a1
    rw [he, b2] at a2
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    interval_cases i <;> interval_cases j <;> norm_num at a1 a2 ⊢ <;> linarith

/-- The standard triangles are simple polygons. -/
lemma standardTriangle_isSimple (b : Bool) : IsSimple 3 (standardTriangle b) :=
  isSimple_triPolygon (by cases b <;> norm_num [cross])

/-- Rounded polygons of a smooth family of simple polygons are isotopic at small scales. -/
lemma exists_isotopic_of_family {n : ℕ} {P : ℝ → ℤ → ℂ} {T : ℝ → ℤ → ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ fun s => P s i) (hT : ∀ i, ContDiff ℝ ∞ fun s => T s i)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsSimple n (P s)) (hper : ∀ s i, T s (i + n) = T s i + 1)
    (hmono : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, T s i < T s (i + 1)) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ₀,
      LoopIsotopic (roundedLoop (P 0) (T 0) κ) (roundedLoop (P 1) (T 1) κ') := by
  obtain ⟨κ₀, hκ₀, hk⟩ := exists_isLoop_roundedLoop (fun i => (hP i).continuous)
    (fun i => (hT i).continuous) hs hper hmono
  refine ⟨κ₀, hκ₀, fun κ hκ κ' hκ' => ?_⟩
  set σ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hmem : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let lam : ℝ → ℝ := fun s => (1 - σ s) * κ + σ s * κ'
  have hlam : ∀ s, lam s ∈ Ioc 0 κ₀ := fun s => (convex_Ioc 0 κ₀).segment_subset hκ hκ'
    ⟨1 - σ s, σ s, by linarith [(hmem s).2], (hmem s).1, by ring, rfl⟩
  have hsmooth : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      roundedLoop (P (σ p.1)) (T (σ p.1)) (lam p.1) p.2 :=
    contDiff_roundedLoop (P := fun s => P (σ s)) (T := fun s => T (σ s)) (κ := lam)
      (fun i => (hP i).comp hσs) (fun i => (hT i).comp hσs)
      (((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const))
      fun s => (hk _ (hlam s) _ (hmem s)).1
  refine ⟨fun s => roundedLoop (P (σ s)) (T (σ s)) (lam s), hsmooth,
    fun s => (hk _ (hlam s) _ (hmem s)).2, ?_, ?_⟩ <;> simp [lam, hσ]

/-- A vertex at an ear is moved onto the chord through simple polygons. -/
lemma isSimple_flatten {n : ℕ} {P : ℤ → ℂ} (h : IsSimple n P) (hn : 4 ≤ n) (hear : IsEar n P 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSimple n fun i => if (n : ℤ) ∣ i then
      P 0 + (s : ℂ) * (P (-1) + (r : ℂ) * (P 1 - P (-1)) - P 0) else P i := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · convert h using 1
    funext i
    split_ifs with hd
    · rw [ofReal_zero, zero_mul, add_zero]
      exact (h.apply_eq_apply_of_dvd (by simpa using hd)).symm
    · rfl
  have hc : cross (P (-1) - P 0) (P 1 - P 0) ≠ 0 := by simpa using hear.cross_ne
  set u := P (-1) with hu
  set v := P 0 with hv
  set w := P 1 with hw
  set x := v + (s : ℂ) * (u + (r : ℂ) * (w - u) - v) with hx
  set Q : ℤ → ℂ := fun i => if (n : ℤ) ∣ i then x else P i with hQ
  obtain ⟨uU, uW, -⟩ := coord_corner_u hc
  obtain ⟨vU, vW, -⟩ := coord_corner_v (u := u) (v := v) (w := w)
  obtain ⟨wU, wW, -⟩ := coord_corner_w hc
  have xU : coordU u v w x = s * (1 - r) := by
    rw [hx, coordU_combo, coordU_combo, vU, uU, wU]; ring
  have xW : coordW u v w x = s * r := by
    rw [hx, coordW_combo, coordW_combo, vW, uW, wW]; ring
  have xUpos : 0 < s * (1 - r) := mul_pos hs0 (by linarith [hr.2])
  have xWpos : 0 < s * r := mul_pos hs0 hr.1
  have hnot : ∀ q, 0 < coordU u v w q → 0 < coordW u v w q →
      coordU u v w q + coordW u v w q ≤ 1 → q ∉ boundary n P := by
    intro q hU hW hV hm
    have hqT : q ∈ cornerTriangle P 0 := by
      simp only [cornerTriangle, zero_sub, zero_add, ← hu, ← hv, ← hw]
      exact ⟨hU.le, hW.le, by simp only [coordV]; linarith⟩
    rcases hear.triangle_inter q hqT hm with he | he <;> rw [edge_eq_segment] at he <;>
      simp only [zero_sub, zero_add, neg_add_cancel, ← hu, ← hv, ← hw] at he
    · exact hW.ne' (coordW_eq_zero_of_mem hc he)
    · exact hU.ne' (coordU_eq_zero_of_mem hc he)
  have hper : ∀ i, Q (i + n) = Q i := fun i => by
    simp only [hQ]
    rw [if_congr (dvd_add_self_right) rfl rfl, h.periodic]
  have hQ0 : Q 0 = x := by simp [hQ]
  have hnd : ∀ i : ℤ, 0 < i → i < n → Q i = P i := fun i h1 h2 =>
    if_neg fun hd => absurd (Int.le_of_dvd h1 hd) (not_le.2 h2)
  have hQn : Q n = x := by simpa [hQ0] using hper 0
  have hlast : Q ((n : ℤ) - 1) = u := by
    rw [hnd _ (by omega) (by omega), hu,
      h.apply_eq_apply_of_dvd (i := -1) (j := (n : ℤ) - 1) ⟨1, by ring⟩]
  have hfirst : Q 1 = w := hnd 1 one_pos (by omega)
  -- the two new edges
  have e0 : ∀ t, pt Q 0 t = x + (t : ℂ) * (w - x) := fun t => by simp [pt, hQ0, hfirst]
  have e1 : ∀ t, pt Q ((n : ℤ) - 1) t = u + (t : ℂ) * (x - u) := fun t => by
    rw [pt, hlast, sub_add_cancel, hQn]
  have eold : ∀ i : ℤ, 0 < i → i < (n : ℤ) - 1 → ∀ t, pt Q i t = pt P i t := fun i h1 h2 t => by
    simp only [pt, hnd i h1 (by omega), hnd (i + 1) (by omega) (by omega)]
  have hU0 : ∀ t : ℝ, coordU u v w (x + (t : ℂ) * (w - x)) = (1 - t) * (s * (1 - r)) := fun t => by
    rw [coordU_combo, xU, wU]; ring
  have hW0 : ∀ t : ℝ, coordW u v w (x + (t : ℂ) * (w - x)) = (1 - t) * (s * r) + t := fun t => by
    rw [coordW_combo, xW, wW]; ring
  have hU1 : ∀ t : ℝ, coordU u v w (u + (t : ℂ) * (x - u)) = (1 - t) + t * (s * (1 - r)) :=
    fun t => by rw [coordU_combo, xU, uU]; ring
  have hW1 : ∀ t : ℝ, coordW u v w (u + (t : ℂ) * (x - u)) = t * (s * r) := fun t => by
    rw [coordW_combo, xW, uW]; ring
  have new0 : ∀ t ∈ Ico (0 : ℝ) 1, x + (t : ℂ) * (w - x) ∉ boundary n P := fun t ht =>
    hnot _ (by rw [hU0]; nlinarith [ht.2]) (by rw [hW0]; nlinarith [ht.1, ht.2])
      (by rw [hU0, hW0]; nlinarith [hs.2, ht.1, ht.2])
  have new1 : ∀ t ∈ Ioc (0 : ℝ) 1, u + (t : ℂ) * (x - u) ∉ boundary n P := fun t ht =>
    hnot _ (by rw [hU1]; nlinarith [ht.1, ht.2]) (by rw [hW1]; nlinarith [ht.1])
      (by rw [hU1, hW1]; nlinarith [hs.2, ht.1, ht.2])
  have old_mem : ∀ (i : ℤ) (t : ℝ), t ∈ Ico (0 : ℝ) 1 → pt P i t ∈ boundary n P := fun i t ht =>
    h.mem_boundary_iff.2 ⟨i, pt_mem_edge P i ⟨ht.1, ht.2.le⟩⟩
  have hmix01 : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1,
      x + (a : ℂ) * (w - x) ≠ u + (b : ℂ) * (x - u) := by
    intro a ha b hb e
    have hu' := congrArg (coordU u v w) e
    have hw' := congrArg (coordW u v w) e
    rw [hU0, hU1] at hu'
    rw [hW0, hW1] at hw'
    have key : (1 - a - b) * (s - 1) = 0 := by linear_combination hu' + hw'
    rcases mul_eq_zero.1 key with h' | h'
    · rw [show b = 1 - a by linarith] at hw'
      nlinarith [ha.1, hb.2]
    · rw [show s = 1 by linarith] at hu'
      nlinarith [ha.1, ha.2, hb.1, hb.2, hr.1, hr.2]
  refine ⟨h.three_le, hper, fun i j hi0 hin hj0 hjn a ha b hb he => ?_⟩
  have cls : ∀ i : ℤ, 0 ≤ i → i < n → i = 0 ∨ i = (n : ℤ) - 1 ∨ (0 < i ∧ i < (n : ℤ) - 1) :=
    fun i _ _ => by omega
  rcases cls i hi0 hin with rfl | rfl | ⟨hi1, hi2⟩ <;>
    rcases cls j hj0 hjn with rfl | rfl | ⟨hj1, hj2⟩
  · rw [e0, e0, add_right_inj] at he
    refine ⟨rfl, ofReal_inj.1 (mul_right_cancel₀ (sub_ne_zero.2 fun e => ?_) he)⟩
    have := xU; rw [← e, wU] at this; linarith
  · rw [e0, e1] at he; exact absurd he (hmix01 a ha b hb)
  · rw [e0, eold j hj1 hj2] at he
    exact absurd (he ▸ old_mem j b hb) (new0 a ha)
  · rw [e0, e1] at he; exact absurd he.symm (hmix01 b hb a ha)
  · rw [e1, e1, add_right_inj] at he
    refine ⟨rfl, ofReal_inj.1 (mul_right_cancel₀ (sub_ne_zero.2 fun e => ?_) he)⟩
    have := xW; rw [e, uW] at this; linarith
  · rw [e1, eold j hj1 hj2] at he
    rcases ha.1.eq_or_lt with rfl | ha0
    · exact h.inj ((n : ℤ) - 1) j (by omega) (by omega) hj0 hjn 0 ha b hb
        (by rw [← he]; simp [pt, hu, h.apply_eq_apply_of_dvd (i := -1) (j := (n : ℤ) - 1)
          ⟨1, by ring⟩])
    · exact absurd (he ▸ old_mem j b hb) (new1 a ⟨ha0, ha.2.le⟩)
  · rw [e0, eold i hi1 hi2] at he
    exact absurd (he.symm ▸ old_mem i a ha) (new0 b hb)
  · rw [e1, eold i hi1 hi2] at he
    rcases hb.1.eq_or_lt with rfl | hb0
    · exact h.inj i ((n : ℤ) - 1) hi0 hin (by omega) (by omega) a ha 0 hb
        (by rw [he]; simp [pt, hu, h.apply_eq_apply_of_dvd (i := -1) (j := (n : ℤ) - 1)
          ⟨1, by ring⟩])
    · exact absurd (he.symm ▸ old_mem i a ha) (new1 b ⟨hb0, hb.2.le⟩)
  · rw [eold i hi1 hi2, eold j hj1 hj2] at he
    exact h.inj i j hi0 hin hj0 hjn a ha b hb he

/-- A rounded triangle is isotopic to a standard one. -/
lemma exists_isotopic_standard_of_three {P : ℤ → ℂ} (h : IsSimple 3 P) {T : ℤ → ℝ}
    (hper : ∀ i, T (i + ((3 : ℕ) : ℤ)) = T i + 1) (hmono : ∀ i, T i < T (i + 1)) :
    ∃ b, ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ₀,
      LoopIsotopic (roundedLoop P T κ) (roundedLoop (standardTriangle b) standardKnots κ') := by
  have hc := h.cross_ne_zero_of_three 1
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hc
  set a := P 1 - P 0 with ha
  have ha0 : a ≠ 0 := fun e => hc (by simp [sub_eq_zero.1 e, cross])
  set z := (P 2 - P 0) / a with hz
  have hzim : z.im ≠ 0 := by
    rw [hz, Complex.div_im, ← sub_div]
    refine div_ne_zero (fun e => hc ?_) (normSq_pos.2 ha0).ne'
    simp only [cross, ha, sub_re, sub_im] at e ⊢
    linear_combination -e
  set b : Bool := decide (0 < z.im) with hb
  let zs : ℝ → ℂ := fun s => z + (s : ℂ) * ((if b then I else -I) - z)
  let as : ℝ → ℂ := fun s => exp (((1 - s : ℝ) : ℂ) * log a)
  let os : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * P 0
  let Ps : ℝ → ℤ → ℂ := fun s => triPolygon (os s) (os s + as s) (os s + as s * zs s)
  let Ts : ℝ → ℤ → ℝ := fun s i => (1 - s) * T i + s * standardKnots i
  have hsimple : ∀ s ∈ Icc (0 : ℝ) 1, IsSimple 3 (Ps s) := fun s hs => by
    refine isSimple_triPolygon ?_
    have e : cross (os s - (os s + as s)) (os s + as s * zs s - (os s + as s)) =
        -(normSq (as s) * (zs s).im) := by
      simp [cross, normSq_apply]; ring
    rw [e, neg_ne_zero]
    refine mul_ne_zero (normSq_pos.2 (exp_ne_zero _)).ne' ?_
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · have : b = false := by simp [hb, hneg.le]
      simp [zs, this]
      intro e
      rcases hs.1.eq_or_lt with rfl | h0 <;> nlinarith [hs.2]
    · have : b = true := by simp [hb, hpos]
      simp [zs, this]
      intro e
      rcases hs.1.eq_or_lt with rfl | h0 <;> nlinarith [hs.2]
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun s => Ps s i := by
    have hc : ContDiff ℝ ∞ fun s : ℝ => (((1 - s : ℝ)) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
    have h1 : ContDiff ℝ ∞ os := hc.mul contDiff_const
    have h2 : ContDiff ℝ ∞ as := (hc.mul contDiff_const).cexp
    have h3 : ContDiff ℝ ∞ zs :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    intro i
    simp only [Ps, triPolygon]
    split_ifs
    exacts [h1, h1.add h2, h1.add (h2.mul h3)]
  obtain ⟨κ₀, hκ₀, hiso⟩ := exists_isotopic_of_family hsmooth
    (T := Ts) (fun i => ((contDiff_const.sub contDiff_id).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)) hsimple
    (fun s i => by simp only [Ts, hper, standardKnots]; push_cast; ring)
    fun s hs i => by
      simp only [Ts, standardKnots]
      push_cast
      rcases hs.1.eq_or_lt with rfl | h0
      · linarith [hmono i]
      · nlinarith [hmono i, hs.2]
  refine ⟨b, κ₀, hκ₀, fun κ hκ κ' hκ' => ?_⟩
  have := hiso κ hκ κ' hκ'
  have e0 : Ps 0 = P := funext fun i => by
    have hi : P i = P (i % 3) := by simpa using (h.apply_emod i).symm
    simp only [Ps, os, as, zs, triPolygon, sub_zero, ofReal_one, one_mul, exp_log ha0, ofReal_zero,
      zero_mul, add_zero]
    rw [hi]
    have := Int.emod_nonneg i (show (3 : ℤ) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < 3 by norm_num)
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2, ha]; ring
    · rw [show i % 3 = 2 by omega, hz, mul_div_cancel₀ _ ha0]; ring
  have e1 : Ps 1 = standardTriangle b := by
    funext i
    simp [Ps, os, as, zs, standardTriangle]
  have e2 : Ts 0 = T := funext fun i => by simp [Ts]
  have e3 : Ts 1 = standardKnots := funext fun i => by simp [Ts]
  rwa [e0, e1, e2, e3] at this

/-- A rounded simple polygon is isotopic to a standard rounded triangle at small scales. -/
theorem exists_isotopic_standard {n : ℕ} {P : ℤ → ℂ} (h : IsSimple n P) {T : ℤ → ℝ}
    (hper : ∀ i, T (i + n) = T i + 1) (hmono : ∀ i, T i < T (i + 1)) :
    ∃ b, ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ κ' ∈ Ioc 0 κ₀,
      LoopIsotopic (roundedLoop P T κ) (roundedLoop (standardTriangle b) standardKnots κ') := by
  induction n using Nat.strong_induction_on generalizing P T with
  | _ n ih =>
  rcases (show 3 ≤ n from h.three_le).eq_or_lt with rfl | hn
  · exact exists_isotopic_standard_of_three h hper hmono
  obtain ⟨x, -, hx, -⟩ := h.exists_two_ears hn
  set P₁ : ℤ → ℂ := fun i => P (i + x) with hP₁
  set T₁ : ℤ → ℝ := fun i => T (i + x) with hT₁
  have h₁ : IsSimple n P₁ := h.shift x
  have hper₁ : ∀ i, T₁ (i + n) = T₁ i + 1 := fun i => by
    simp only [hT₁, add_right_comm i (n : ℤ) x, hper]
  have hmono₁ : ∀ i, T₁ i < T₁ (i + 1) := fun i => by
    simp only [hT₁, add_right_comm i (1 : ℤ) x]; exact hmono _
  have hb : boundary n P₁ = boundary n P := by
    ext q
    rw [h₁.mem_boundary_iff, h.mem_boundary_iff]
    have : ∀ i, edge P₁ i = edge P (i + x) := fun i => by
      simp only [edge_eq_segment, hP₁, add_right_comm i (1 : ℤ) x]
    exact ⟨fun ⟨i, hi⟩ => ⟨i + x, this i ▸ hi⟩,
      fun ⟨i, hi⟩ => ⟨i - x, by rwa [this, sub_add_cancel]⟩⟩
  have hear : IsEar n P₁ 0 := by
    refine ⟨?_, fun q hq hm => ?_, fun q hq => ?_⟩
    · simpa [hP₁, neg_add_eq_sub, add_comm (1 : ℤ) x] using hx.cross_ne
    · have hq' : q ∈ cornerTriangle P x := by
        simpa [cornerTriangle, hP₁, neg_add_eq_sub, add_comm (1 : ℤ) x] using hq
      have := hx.triangle_inter q hq' (hb ▸ hm)
      simpa [edge_eq_segment, hP₁, neg_add_eq_sub, add_comm (1 : ℤ) x] using this
    · have hq' : q ∈ cornerInside P x := by
        simpa [cornerInside, hP₁, neg_add_eq_sub, add_comm (1 : ℤ) x] using hq
      have := hx.winding_ne q hq'
      rwa [← h.arcSum_full x, show arcSum P x n q = winding n P₁ q by
        simp [arcSum, winding, hP₁, add_comm x, add_right_comm _ (1 : ℤ) x]] at this
  set r : ℝ := (T₁ 0 - T₁ (-1)) / (T₁ 1 - T₁ (-1)) with hr
  have g1 := hmono₁ (-1)
  have g2 := hmono₁ 0
  rw [neg_add_cancel] at g1
  rw [zero_add] at g2
  have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), by rw [hr, div_lt_one (by linarith)]; linarith⟩
  set Q : ℝ → ℤ → ℂ := fun s i => if (n : ℤ) ∣ i then
    P₁ 0 + (s : ℂ) * (P₁ (-1) + (r : ℂ) * (P₁ 1 - P₁ (-1)) - P₁ 0) else P₁ i with hQ
  have hQs : ∀ s ∈ Icc (0 : ℝ) 1, IsSimple n (Q s) := fun s hs =>
    isSimple_flatten h₁ hn hear hr01 hs
  obtain ⟨κ₁, hκ₁, hmove⟩ := exists_isotopic_of_family (P := Q) (T := fun _ => T₁)
    (fun i => by
      simp only [hQ]
      split_ifs
      · exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
      · exact contDiff_const) (fun _ => contDiff_const) hQs (fun _ => hper₁) fun _ _ => hmono₁
  have h1 := hQs 1 (by simp)
  have hQ1 : Q 1 0 = P₁ (-1) + (r : ℂ) * (P₁ 1 - P₁ (-1)) := by simp [hQ]
  have hQnd : ∀ i : ℤ, (0 < i ∧ i < n ∨ i = -1) → Q 1 i = P₁ i := fun i hi => if_neg fun hd => by
    rcases hi with ⟨h1, h2⟩ | rfl
    · exact absurd (Int.le_of_dvd h1 hd) (not_le.2 h2)
    · exact absurd (Int.le_of_dvd one_pos (dvd_neg.1 hd)) (by omega)
  have hstr : slope (Q 1) T₁ 0 = slope (Q 1) T₁ (-1) := by
    simp only [slope, zero_add, neg_add_cancel, hQ1, hQnd 1 (.inl ⟨one_pos, by omega⟩),
      hQnd (-1) (.inr rfl), Complex.real_smul, hr]
    push_cast
    have n1 : (T₁ 1 : ℂ) - T₁ 0 ≠ 0 := sub_ne_zero.2 fun e => g2.ne' (ofReal_inj.1 e)
    have n2 : (T₁ 0 : ℂ) - T₁ (-1) ≠ 0 := sub_ne_zero.2 fun e => g1.ne' (ofReal_inj.1 e)
    have n3 : (T₁ 1 : ℂ) - T₁ (-1) ≠ 0 :=
      sub_ne_zero.2 fun e => (g1.trans g2).ne' (ofReal_inj.1 e)
    field_simp
    ring
  have hcut : IsSimple (n - 2 + 1) (PlanePolygon.cut (Q 1) 1 (n - 2)) := by
    refine h1.cut (by omega) (by omega) fun s hs hm => ?_
    have he : (1 : ℤ) + ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [he] at hm
    have hu : Q 1 ((n : ℤ) - 1) = P₁ (-1) := by
      rw [hQnd _ (.inl ⟨by omega, by omega⟩),
        h₁.apply_eq_apply_of_dvd (i := -1) (j := (n : ℤ) - 1) ⟨1, by ring⟩]
    rw [hu, hQnd 1 (.inl ⟨one_pos, by omega⟩)] at hm
    have hmP : P₁ (-1) + (s : ℂ) * (P₁ 1 - P₁ (-1)) ∈ boundary n P₁ := by
      obtain ⟨j, ⟨hj0, hj1⟩, hj⟩ := mem_arc.1 hm
      refine h₁.edge_subset_boundary (1 + j) ?_
      have hl : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
      rw [hl] at hj1
      rwa [edge_eq_segment, hQnd _ (.inl ⟨by omega, by omega⟩),
        hQnd _ (.inl ⟨by omega, by omega⟩), ← edge_eq_segment] at hj
    have hc := hear.cross_ne
    simp only [zero_sub, zero_add] at hc
    obtain ⟨uU, uW, uV⟩ := coord_corner_u hc
    obtain ⟨wU, wW, wV⟩ := coord_corner_w hc
    have hT : P₁ (-1) + (s : ℂ) * (P₁ 1 - P₁ (-1)) ∈ cornerTriangle P₁ 0 := by
      simp only [cornerTriangle, zero_sub, zero_add]
      exact ⟨by rw [coordU_combo, uU, wU]; linarith [hs.2],
        by rw [coordW_combo, uW, wW]; linarith [hs.1], by rw [coordV_combo, uV, wV]; linarith⟩
    rcases hear.triangle_inter _ hT hmP with he | he <;> rw [edge_eq_segment] at he <;>
      simp only [zero_sub, zero_add, neg_add_cancel] at he
    · have := coordW_eq_zero_of_mem hc he
      rw [coordW_combo, uW, wW] at this
      linarith [hs.1]
    · have := coordU_eq_zero_of_mem hc he
      rw [coordU_combo, uU, wU] at this
      linarith [hs.2]
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ i, g ≤ T₁ (i + 1) - T₁ i := by
    have hne : (Finset.Ico (0 : ℤ) n).Nonempty := ⟨0, by simp; omega⟩
    refine ⟨(Finset.Ico (0 : ℤ) n).inf' hne fun i => T₁ (i + 1) - T₁ i,
      (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hmono₁ i), fun i => ?_⟩
    have hsucc : ∀ i k : ℤ, T₁ (i + k * n) = T₁ i + k := fun i k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [add_mul, one_mul, ← add_assoc, hper₁, ih]; push_cast; ring
      | pred k ih =>
        have := hper₁ (i + (-(k : ℤ) - 1) * n)
        rw [show i + (-(k : ℤ) - 1) * n + n = i + -(k : ℤ) * n by ring, ih] at this
        push_cast at this ⊢
        linarith
    have he := Int.emod_add_ediv_mul i (n : ℤ)
    refine (Finset.inf'_le _ (Finset.mem_Ico.2 ⟨Int.emod_nonneg i (by omega),
      Int.emod_lt_of_pos i (by omega)⟩)).trans (le_of_eq ?_)
    conv_rhs => rw [← he, add_right_comm, hsucc, hsucc]
    ring
  have hk : ∀ κ ∈ Ioc 0 (g / 4), IsKnots n T₁ κ := fun κ hκ =>
    ⟨hκ.1, by omega, hper₁, fun i => by linarith [hκ.2, hgap i]⟩
  obtain ⟨hk', -⟩ := (hk (g / 4) ⟨by linarith, le_rfl⟩).roundedLoop_remove (Q 1) h1.periodic
    (by omega) hstr
  rw [show n - 2 + 1 = n - 1 by omega] at hcut
  obtain ⟨b, κ₂, hκ₂, hrest⟩ := ih (n - 1) (by omega) hcut hk'.period hk'.lt_succ
  refine ⟨b, min κ₁ (min κ₂ (g / 4)), lt_min hκ₁ (lt_min hκ₂ (by linarith)),
    fun κ hκ κ' hκ' => ?_⟩
  obtain ⟨h₁κ, h₂κ⟩ := le_min_iff.1 hκ.2
  obtain ⟨h₃κ, h₄κ⟩ := le_min_iff.1 h₂κ
  have hkn : IsKnots n T κ := ⟨hκ.1, by omega, hper, fun i => by
    have := (hk κ ⟨hκ.1, h₄κ⟩).gap (i - x)
    simpa [hT₁, sub_add_cancel, sub_add_eq_add_sub] using this⟩
  have start : roundedLoop (Q 0) T₁ κ = roundedLoop P T κ := by
    have : Q 0 = P₁ := funext fun i => by
      simp only [hQ]
      split_ifs with hd
      · simpa using (h₁.apply_eq_apply_of_dvd (i := 0) (j := i) (by simpa using hd)).symm
      · rfl
    rw [this]
    exact funext (hkn.roundedLoop_shift P x)
  have h12 := hmove κ ⟨hκ.1, h₁κ⟩ κ ⟨hκ.1, h₁κ⟩
  rw [start, ← ((hk κ ⟨hκ.1, h₄κ⟩).roundedLoop_remove (Q 1) h1.periodic (by omega) hstr).2] at h12
  exact h12.trans (hrest κ ⟨hκ.1, h₃κ⟩ κ'
    ⟨hκ'.1, (le_min_iff.1 (le_min_iff.1 hκ'.2).2).1⟩)

end Port.PlanePolygon

end
