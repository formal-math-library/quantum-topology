/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.KleinDevelopment
import Canon.Lemmas.Teichmuller.Penner.Tiling

/-!
# Small horoballs of a tessellation by ideal triangles of vectors

In a tessellation whose lambda lengths lie between two positive bounds, a point deep in the
horoball of a vector lies in a triangle with this vertex, and there the horocycle height and the
defect of the weight at the vertex bound each other.  So the neighbourhoods of a cusp of the
glued space are the small horoballs of its vector.

## Main statements

* `Teichmuller.two_mul_le_horoHeight_mul`: a point beyond the side opposite to a vertex is far
  from the horoball of the vertex.
* `Teichmuller.exists_triangle_at_of_horoHeight_lt`: a point deep in a horoball lies in a
  triangle at its centre.
* `Teichmuller.horoHeight_kleinFace_bounds`: the height and the weight at a vertex.
* `Teichmuller.map_cusp_eq_comap_horoHeight`: cusps correspond to small horoballs.
-/

open UpperHalfPlane Topology Filter Surface Surface.IdealRealization

namespace Teichmuller

/-- A point on the far side of the side opposite to a vertex has height at this vertex bounded
below by the lambda lengths of the triangle. -/
theorem two_mul_le_horoHeight_mul (z : ℍ) {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    (hs : 0 ≤ horoSide z V W) :
    2 * (|vecDet U V| * |vecDet U W|) ≤ horoHeight z U * |vecDet V W| := by
  obtain ⟨-, hVW, -⟩ := vecDet3_ne_zero h
  have key : vecDet V W ^ 2 * horoHeight z U = vecDet U W ^ 2 * horoHeight z V +
      vecDet U V ^ 2 * horoHeight z W + 2 * (vecDet W U * vecDet U V * horoPair z V W) := by
    have := z.im_pos.ne'
    simp only [horoHeight, horoPair, vecDet]
    field_simp
    ring
  have hcross : 0 ≤ vecDet W U * vecDet U V * horoPair z V W := by
    have h1 : 0 ≤ vecDet3 U V W * horoSide z V W := mul_nonneg h.le hs
    have e : vecDet3 U V W * horoSide z V W =
        vecDet W U * vecDet U V * horoPair z V W * vecDet V W ^ 2 := by
      simp only [vecDet3, horoSide]; ring
    rw [e] at h1
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hQ := horoHeight_mul_horoHeight z V W
  have hV := horoHeight_nonneg z V
  have hW := horoHeight_nonneg z W
  set X := vecDet U W ^ 2 * horoHeight z V with hX
  set Y := vecDet U V ^ 2 * horoHeight z W with hY
  have hXY : (|vecDet U V| * |vecDet U W| * |vecDet V W|) ^ 2 ≤ X * Y := by
    calc (|vecDet U V| * |vecDet U W| * |vecDet V W|) ^ 2
        = vecDet U W ^ 2 * vecDet U V ^ 2 * vecDet V W ^ 2 := by
          simp only [mul_pow, sq_abs]; ring
      _ ≤ vecDet U W ^ 2 * vecDet U V ^ 2 * (horoHeight z V * horoHeight z W) := by
          rw [hQ]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
      _ = X * Y := by rw [hX, hY]; ring
  have hle : 2 * (|vecDet U V| * |vecDet U W| * |vecDet V W|) ≤ X + Y := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    nlinarith [sq_nonneg (X - Y)]
  refine le_of_mul_le_mul_right (a := |vecDet V W|) ?_ (abs_pos.2 hVW)
  rw [mul_assoc (horoHeight z U), abs_mul_abs_self, ← sq, mul_comm (horoHeight z U), key]
  linarith

variable {C : Type*} {u : C → ℝ × ℝ} {E : C → C → Prop} {m M : ℝ}

/-- **A point deep in a horoball lies in a triangle at its centre.** -/
theorem exists_triangle_at_of_horoHeight_lt
    (hface : ∀ p q, E p q → ∃ c, E p c ∧ E c q ∧ 0 < vecDet3 (u q) (u p) (u c))
    (hm : 0 < m) (hlo : ∀ p q, E p q → m ≤ |vecDet (u p) (u q)|)
    (hhi : ∀ p q, E p q → |vecDet (u p) (u q)| ≤ M) (z : ℍ) {v x : C} (hvx : E v x)
    (hxv : E x v) (hv : horoHeight z (u v) * M < 2 * m ^ 2) :
    ∃ a b c, E b a ∧ E b c ∧ E c a ∧ (a = v ∨ b = v) ∧ 0 < vecDet3 (u a) (u b) (u c) ∧
      horoSide z (u a) (u b) ≤ 0 ∧ horoSide z (u b) (u c) ≤ 0 ∧
      horoSide z (u c) (u a) ≤ 0 := by
  let k : C → C → ℝ := fun p q => horoPair z (u p) (u q) / vecDet (u p) (u q)
  have hne : ∀ p q, E p q → vecDet (u p) (u q) ≠ 0 := fun p q h =>
    abs_pos.1 (hm.trans_le (hlo p q h))
  have hk : ∀ p q, E p q → horoSide z (u p) (u q) = k p q * vecDet (u p) (u q) ^ 2 := by
    intro p q h
    have := hne p q h
    simp only [k, horoSide]
    field_simp
  have hk0 : ∀ p q, E p q → 0 ≤ horoSide z (u p) (u q) → 0 ≤ k p q := by
    intro p q h h0
    rw [hk p q h] at h0
    exact nonneg_of_mul_nonneg_left h0 (by have := hne p q h; positivity)
  have hM : 0 < M := hm.trans_le ((hlo v x hvx).trans (hhi v x hvx))
  have hv0 : 0 < horoHeight z (u v) :=
    horoHeight_pos z fun e => hne v x hvx (by simp [e, vecDet])
  set ε := m / (M * M) with hεdef
  have hε : 0 < ε * horoHeight z (u v) := by positivity
  have hratio : ∀ a b d e f g, E a b → E d e → E f g →
      ε ≤ |vecDet (u a) (u b)| / (|vecDet (u d) (u e)| * |vecDet (u f) (u g)|) := by
    intro a b d e f g h1 h2 h3
    have := hm.trans_le (hlo d e h2)
    have := hm.trans_le (hlo f g h3)
    rw [hεdef]
    exact div_le_div₀ (abs_nonneg _) (hlo a b h1) (by positivity)
      (mul_le_mul (hhi d e h2) (hhi f g h3) (abs_nonneg _) hM.le)
  -- the side opposite to the pivot is never crossed
  have hopp : ∀ b c, E b c → ∀ s t : ℝ × ℝ, s = u b → t = u c → 0 < vecDet3 (u v) s t →
      m ≤ |vecDet (u v) s| → m ≤ |vecDet (u v) t| → horoSide z s t ≤ 0 := by
    rintro b c hbc s t rfl rfl hpos h1 h2
    by_contra hle
    have e := two_mul_le_horoHeight_mul z hpos (not_le.1 hle).le
    have e1 : m * m ≤ |vecDet (u v) (u b)| * |vecDet (u v) (u c)| :=
      mul_le_mul h1 h2 hm.le (abs_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left (hhi b c hbc) hv0.le
    rw [sq] at hv
    linarith
  have hfst : ∀ (n : ℕ) (q : C), E v q → 0 ≤ horoSide z (u v) (u q) →
      k v q < n * (ε * horoHeight z (u v)) →
      ∃ a b c, E b a ∧ E b c ∧ E c a ∧ (a = v ∨ b = v) ∧ 0 < vecDet3 (u a) (u b) (u c) ∧
        horoSide z (u a) (u b) ≤ 0 ∧ horoSide z (u b) (u c) ≤ 0 ∧
        horoSide z (u c) (u a) ≤ 0 := by
    intro n
    induction n with
    | zero => intro q h h0 hn; simp at hn; linarith [hk0 v q h h0]
    | succ n ih =>
      intro q h h0 hn
      obtain ⟨c, hvc, hcq, hor⟩ := hface v q h
      by_cases hA : 0 < horoSide z (u v) (u c)
      · refine ih c hvc hA.le ?_
        have h1 := sub_horoPair_div_fst z hor
        have h2 := mul_le_mul_of_nonneg_left (hratio c q v c v q hcq hvc h) hv0.le
        push_cast at hn
        simp only [k] at hn ⊢
        linarith
      · refine ⟨q, v, c, h, hvc, hcq, Or.inr rfl, hor, by rw [horoSide_swap]; linarith,
          not_lt.1 hA, hopp c q hcq _ _ rfl rfl ?_ (hlo v c hvc) (hlo v q h)⟩
        rw [← vecDet3_rotate] at hor
        exact hor
  have hsnd : ∀ (n : ℕ) (p : C), E p v → 0 ≤ horoSide z (u p) (u v) →
      k p v < n * (ε * horoHeight z (u v)) →
      ∃ a b c, E b a ∧ E b c ∧ E c a ∧ (a = v ∨ b = v) ∧ 0 < vecDet3 (u a) (u b) (u c) ∧
        horoSide z (u a) (u b) ≤ 0 ∧ horoSide z (u b) (u c) ≤ 0 ∧
        horoSide z (u c) (u a) ≤ 0 := by
    intro n
    induction n with
    | zero => intro p h h0 hn; simp at hn; linarith [hk0 p v h h0]
    | succ n ih =>
      intro p h h0 hn
      obtain ⟨c, hpc, hcv, hor⟩ := hface p v h
      by_cases hA : 0 < horoSide z (u c) (u v)
      · refine ih c hcv hA.le ?_
        have h1 := sub_horoPair_div_snd z hor
        have h2 := mul_le_mul_of_nonneg_left (hratio p c c v p v hpc hcv h) hv0.le
        push_cast at hn
        simp only [k] at hn ⊢
        linarith
      · refine ⟨v, p, c, h, hpc, hcv, Or.inl rfl, hor, by rw [horoSide_swap]; linarith,
          hopp p c hpc _ _ rfl rfl hor ?_ ?_, not_lt.1 hA⟩
        · rw [vecDet_swap, abs_neg]; exact hlo p v h
        · rw [vecDet_swap, abs_neg]; exact hlo c v hcv
  rcases le_total 0 (horoSide z (u v) (u x)) with h0 | h0
  · obtain ⟨n, hn⟩ := exists_nat_gt (k v x / (ε * horoHeight z (u v)))
    exact hfst n x hvx h0 ((div_lt_iff₀ hε).1 hn)
  · obtain ⟨n, hn⟩ := exists_nat_gt (k x v / (ε * horoHeight z (u v)))
    exact hsnd n x hxv (by rw [horoSide_swap]; linarith) ((div_lt_iff₀ hε).1 hn)

section Face

variable {F : Type*} {P : F → Fin 3 → ℝ × ℝ} (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2))
include hP

/-- The square of the positive factor of `Teichmuller.horoPair_kleinFace`. -/
theorem sq_kleinCoeff_mul_im (f : F) (y : idealTriangle) (k : Fin 3) :
    (kleinCoeff P (fun U => U.2 ^ 2) f y * (kleinFace P hP f y).im) ^ 2 =
      (y : Fin 3 → ℝ) k * (y : Fin 3 → ℝ) (k + 1) * vecDet (P f k) (P f (k + 1)) ^ 2 +
        (y : Fin 3 → ℝ) (k + 1) * (y : Fin 3 → ℝ) (k + 2) *
          vecDet (P f (k + 1)) (P f (k + 2)) ^ 2 +
        (y : Fin 3 → ℝ) (k + 2) * (y : Fin 3 → ℝ) k * vecDet (P f (k + 2)) (P f k) ^ 2 := by
  have hC := kleinCoeff_snd_sq_pos hP f y
  rw [kleinCoeff_cyclic _ f k] at hC ⊢
  have hz := coe_kleinFace hP f k y
  rw [kleinTri] at hz
  obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff hC _).1 hz
  rw [coe_re] at h1
  rw [Complex.normSq_apply, coe_re, coe_im] at h2
  rw [← kleinTri_disc, ← h1, ← h2]
  ring

/-- **The height at a vertex and the weight at it bound each other**, when the lambda lengths of
the triangle lie between `m` and `M`. -/
theorem horoHeight_kleinFace_bounds {m M : ℝ} (f : F) (y : idealTriangle) (k : Fin 3) (hm : 0 < m)
    (hlo : ∀ i, m ≤ |vecDet (P f i) (P f (i + 1))|)
    (hhi : ∀ i, |vecDet (P f i) (P f (i + 1))| ≤ M) :
    m ^ 4 * (1 - (y : Fin 3 → ℝ) k) ≤ M ^ 2 * horoHeight (kleinFace P hP f y) (P f k) ^ 2 ∧
      horoHeight (kleinFace P hP f y) (P f k) ^ 2 * (m ^ 2 * (y : Fin 3 → ℝ) k) ≤
        M ^ 4 * (1 - (y : Fin 3 → ℝ) k) := by
  set Q := horoHeight (kleinFace P hP f y) (P f k) with hQ
  have hN := horoPair_kleinFace hP f y (P f k) (P f k)
  have hD := sq_kleinCoeff_mul_im hP f y k
  set N := kleinCoeff P (fun U => U.2 ^ 2) f y * (kleinFace P hP f y).im with hNdef
  have hB : horoPair (kleinFace P hP f y) (P f k) (P f k) = Q := by
    simp only [hQ, horoPair, horoHeight]; ring
  rw [hB, kleinCoeff_cyclic _ f k] at hN
  obtain ⟨d₀, d₁, d₂, hd₀, hd₁, hd₂⟩ : ∃ d₀ d₁ d₂ : ℝ, d₀ = vecDet (P f k) (P f (k + 1)) ^ 2 ∧
      d₁ = vecDet (P f (k + 1)) (P f (k + 2)) ^ 2 ∧ d₂ = vecDet (P f (k + 2)) (P f k) ^ 2 :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hbd : ∀ i, m ^ 2 ≤ vecDet (P f i) (P f (i + 1)) ^ 2 ∧
      vecDet (P f i) (P f (i + 1)) ^ 2 ≤ M ^ 2 := fun i => by
    rw [← sq_abs (vecDet (P f i) (P f (i + 1)))]
    exact ⟨pow_le_pow_left₀ hm.le (hlo i) 2, pow_le_pow_left₀ (abs_nonneg _) (hhi i) 2⟩
  have b₀ := hbd k
  have b₁ := hbd (k + 1)
  have b₂ := hbd (k + 2)
  rw [show k + 1 + 1 = k + 2 by rw [add_assoc]; rfl] at b₁
  rw [show k + 2 + 1 = k by rw [add_assoc]; simp] at b₂
  rw [← hd₀] at b₀ hD
  rw [← hd₁] at b₁ hD
  rw [← hd₂] at b₂ hD
  have hN' : N * Q = (y : Fin 3 → ℝ) (k + 1) * d₀ + (y : Fin 3 → ℝ) (k + 2) * d₂ := by
    rw [hN, hd₀, hd₂]
    simp only [vecDet]
    ring
  have hsum := idealTriangle_sum y.2 k
  have ha := idealTriangle_nonneg y.2 k
  have hb := idealTriangle_nonneg y.2 (k + 1)
  have hc := idealTriangle_nonneg y.2 (k + 2)
  set a := (y : Fin 3 → ℝ) k
  set b := (y : Fin 3 → ℝ) (k + 1)
  set c := (y : Fin 3 → ℝ) (k + 2)
  have hr : 0 < 1 - a := by have := idealTriangle_lt_one y.2 k; linarith
  have h1 : m ^ 2 * (1 - a) ≤ N * Q := by rw [hN']; nlinarith
  have h2 : N * Q ≤ M ^ 2 * (1 - a) := by rw [hN']; nlinarith
  have h3 : m ^ 2 * (a * (1 - a)) ≤ N ^ 2 := by
    rw [hD]
    nlinarith [mul_nonneg ha hb, mul_nonneg hc ha, mul_nonneg (mul_nonneg hb hc)
      ((sq_nonneg m).trans b₁.1)]
  have h4 : N ^ 2 ≤ M ^ 2 * (1 - a) := by
    have e : a * b + b * c + c * a ≤ 1 - a := by nlinarith
    calc N ^ 2 ≤ a * b * M ^ 2 + b * c * M ^ 2 + c * a * M ^ 2 := by
          rw [hD]
          gcongr <;> first | exact b₀.2 | exact b₁.2 | exact b₂.2
      _ = M ^ 2 * (a * b + b * c + c * a) := by ring
      _ ≤ M ^ 2 * (1 - a) := mul_le_mul_of_nonneg_left e (sq_nonneg M)
  have h5 : (m ^ 2 * (1 - a)) ^ 2 ≤ (N * Q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h6 : (N * Q) ^ 2 ≤ (M ^ 2 * (1 - a)) ^ 2 :=
    pow_le_pow_left₀ (le_trans (by positivity) h1) h2 2
  constructor
  · refine le_of_mul_le_mul_right ?_ hr
    calc m ^ 4 * (1 - a) * (1 - a) = (m ^ 2 * (1 - a)) ^ 2 := by ring
      _ ≤ N ^ 2 * Q ^ 2 := by rw [← mul_pow]; exact h5
      _ ≤ M ^ 2 * (1 - a) * Q ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = M ^ 2 * Q ^ 2 * (1 - a) := by ring
  · refine le_of_mul_le_mul_right ?_ hr
    calc Q ^ 2 * (m ^ 2 * a) * (1 - a) = m ^ 2 * (a * (1 - a)) * Q ^ 2 := by ring
      _ ≤ N ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ (M ^ 2 * (1 - a)) ^ 2 := by rw [← mul_pow]; exact h6
      _ = M ^ 4 * (1 - a) * (1 - a) := by ring

end Face

variable {F E' : Type*} {side : F → Fin 3 → E'} {vert : F → Fin 3 → C}

/-- **Cusps are small horoballs.**  When every point deep in the horoball of the vector of a cusp
lies in a triangle at this cusp and the lambda lengths are bounded on both sides, the
homeomorphism onto the upper half-plane carries the neighbourhoods of the cusp to the small
horoballs. -/
theorem map_cusp_eq_comap_horoHeight (h : IsVertexLabelling side vert)
    (hpos : ∀ f, 0 < vecDet3 (u (vert f 0)) (u (vert f 1)) (u (vert f 2)))
    (Φ : IdealRealization side ≃ₜ ℍ)
    (hΦ : ∀ f y, Φ (IdealRealization.mk side f y) = kleinFace (fun f k => u (vert f k)) hpos f y)
    (hm : 0 < m) (hlo : ∀ f k, m ≤ |vecDet (u (vert f k)) (u (vert f (k + 1)))|)
    (hhi : ∀ f k, |vecDet (u (vert f k)) (u (vert f (k + 1)))| ≤ M) {v : C} {δ : ℝ} (hδ : 0 < δ)
    (hnear : ∀ z, horoHeight z (u v) < δ → ∃ f k, vert f k = v ∧
      ∀ i, horoSide z (u (vert f i)) (u (vert f (i + 1))) ≤ 0) :
    map Φ (h.cusp v) = comap (fun z => horoHeight z (u v)) (𝓝 0) := by
  refine le_antisymm ?_ ?_
  · rw [← tendsto_iff_comap, tendsto_map'_iff]
    have hh : Tendsto (h.cuspHeight v) (h.cusp v) (𝓝 1) := tendsto_comap
    have hb : Tendsto (fun x => Real.sqrt (2 * (M ^ 4 / m ^ 2) * (1 - h.cuspHeight v x)))
        (h.cusp v) (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).const_mul (2 * (M ^ 4 / m ^ 2))
      rw [sub_self, mul_zero] at this
      simpa using this.sqrt
    refine squeeze_zero' (Eventually.of_forall fun x => horoHeight_nonneg _ _) ?_ hb
    filter_upwards [hh.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with x hx
    obtain ⟨f, y, rfl⟩ := exists_rep x
    obtain ⟨k, hk⟩ : ∃ k, vert f k = v := by
      by_contra hcon
      push Not at hcon
      rw [h.cuspHeight_mk_of_ne hcon] at hx
      norm_num at hx
    rw [h.cuspHeight_mk_of_eq hk] at hx ⊢
    rw [Function.comp_apply, hΦ]
    refine Real.le_sqrt_of_sq_le ?_
    have := (horoHeight_kleinFace_bounds (P := fun f k => u (vert f k)) hpos f y k hm (hlo f)
      (hhi f)).2
    simp only [hk] at this
    have hle : horoHeight (kleinFace (fun f k => u (vert f k)) hpos f y) (u v) ^ 2 * (m ^ 2 / 2) ≤
        M ^ 4 * (1 - (y : Fin 3 → ℝ) k) :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)) this
    have e : 2 * (M ^ 4 / m ^ 2) * (1 - (y : Fin 3 → ℝ) k) =
        M ^ 4 * (1 - (y : Fin 3 → ℝ) k) / (m ^ 2 / 2) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact hle
  · rw [map_eq_comap_of_inverse Φ.self_comp_symm Φ.symm_comp_self, ← map_le_iff_le_comap]
    refine tendsto_comap_iff.2 ?_
    have hq : Tendsto (fun z => horoHeight z (u v))
        (comap (fun z => horoHeight z (u v)) (𝓝 0)) (𝓝 0) := tendsto_comap
    have hb := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hq.pow 2).const_mul (M ^ 2 / m ^ 4))
    rw [zero_pow two_ne_zero, mul_zero, sub_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_
      (Eventually.of_forall fun z => h.cuspHeight_le_one _ _)
    filter_upwards [hq.eventually (gt_mem_nhds hδ)] with z hz
    obtain ⟨f, k, hk, hin⟩ := hnear z hz
    obtain ⟨ψ, -, hψ⟩ := exists_kleinFace_inverse (P := fun f k => u (vert f k)) hpos f
    have e : Φ.symm z = IdealRealization.mk side f (ψ ⟨z, hin⟩) := by
      rw [Homeomorph.symm_apply_eq, hΦ]
      exact (hψ ⟨z, hin⟩).symm
    rw [Function.comp_apply, e, h.cuspHeight_mk_of_eq hk]
    have := (horoHeight_kleinFace_bounds (P := fun f k => u (vert f k)) hpos f (ψ ⟨z, hin⟩) k hm
      (hlo f) (hhi f)).1
    rw [hψ, hk] at this
    dsimp only at this ⊢
    have e2 : M ^ 2 / m ^ 4 * horoHeight z (u v) ^ 2 = M ^ 2 * horoHeight z (u v) ^ 2 / m ^ 4 := by
      ring
    rw [e2, sub_le_comm, le_div_iff₀ (by positivity)]
    linarith

end Teichmuller
