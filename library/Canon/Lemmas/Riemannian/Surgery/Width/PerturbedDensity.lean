/-
The density of the perturbed energy and its first variation at a point.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Perturbed
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The perturbed energy density at a point

At a point of the sphere of conformal factor `σ`, a map into a space with a field `G` of inner
products is seen as a point `x` and the pair `P` of its two partial derivatives.  The density of
the perturbed energy of exponent `a = 1 + ε` is `σ ((1 + S / σ) ^ a - 1) / (2 a)`, `S` the squared
length of `P`, and `variation` is its derivative along `(ξ, R)`.

* `Riemannian.Width.variation_sub_ge`: strong monotonicity of the derivative, up to the distance
  of the base points.
* `Riemannian.Width.perturbedDensity_add_le`: the expansion to second order along a segment.

Both only use the bounds of `Riemannian.Width.IsBoundedForm` on the set where the points lie.
-/

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The squared norm of a pair. -/
def pairSq (P : E × E) : ℝ := ‖P.1‖ ^ 2 + ‖P.2‖ ^ 2

/-- The sum of the values of a bilinear form on a pair of vectors, entry by entry. -/
def pairForm (b : E →L[ℝ] E →L[ℝ] ℝ) (P Q : E × E) : ℝ := b P.1 Q.1 + b P.2 Q.2

/-- The weight `(1 + S / σ) ^ ε` at the squared length `S`. -/
def weight (σ ε S : ℝ) : ℝ := (1 + S / σ) ^ ε

/-- The density of the perturbed energy at the squared length `S`, which is twice the energy
density. -/
def perturbedDensity (σ ε S : ℝ) : ℝ := σ * perturb (1 + ε) (S / 2 / σ)

/-- The derivative of the density at `(x, P)` along `(ξ, R)`, for the field `G` with derivative
`D`. -/
def variation (G : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (σ ε : ℝ) (x : E)
    (P : E × E) (ξ : E) (R : E × E) : ℝ :=
  weight σ ε (pairForm (G x) P P) * (pairForm (G x) P R + pairForm (D x ξ) P P / 2)

/-- Bounds for a field `G` of inner products on `K`, with `D` as derivative: comparison with the
norm, a bound `L` for `D`, the Lipschitz bound, and the bound of the second order. -/
structure IsBoundedForm (G : E → E →L[ℝ] E →L[ℝ] ℝ) (D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (K : Set E) (c L : ℝ) : Prop where
  /-- The constant below is positive. -/
  pos : 0 < c
  /-- The constant above is at least the one below. -/
  le : c ≤ L
  /-- The forms are symmetric. -/
  symm : ∀ x ∈ K, ∀ v w, G x v w = G x w v
  /-- The forms are bounded below. -/
  lower : ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ G x v v
  /-- The forms are bounded above. -/
  upper : ∀ x ∈ K, ∀ v w, |G x v w| ≤ L * (‖v‖ * ‖w‖)
  /-- The forms are Lipschitz. -/
  lipschitz : ∀ x ∈ K, ∀ y ∈ K, ∀ v w, |G x v w - G y v w| ≤ L * ‖x - y‖ * (‖v‖ * ‖w‖)
  /-- The derivative is bounded. -/
  deriv : ∀ x ∈ K, ∀ ξ v w, |D x ξ v w| ≤ L * ‖ξ‖ * (‖v‖ * ‖w‖)
  /-- The derivative approximates the field to second order. -/
  taylor : ∀ x ∈ K, ∀ y ∈ K, ∀ v, |G y v v - G x v v - D x (y - x) v v| ≤
    L * ‖y - x‖ ^ 2 * ‖v‖ ^ 2

omit [NormedSpace ℝ E] in
theorem pairSq_nonneg (P : E × E) : 0 ≤ pairSq P := by
  unfold pairSq; positivity

omit [NormedSpace ℝ E] in
/-- The difference of two pairs has at most twice the sum of the squared norms. -/
theorem pairSq_sub_le (P Q : E × E) : pairSq (P - Q) ≤ 2 * (pairSq P + pairSq Q) := by
  simp only [pairSq, Prod.fst_sub, Prod.snd_sub]
  nlinarith [norm_sub_le P.1 Q.1, norm_sub_le P.2 Q.2, sq_nonneg (‖P.1‖ - ‖Q.1‖),
    sq_nonneg (‖P.2‖ - ‖Q.2‖), norm_nonneg (P.1 - Q.1), norm_nonneg (P.2 - Q.2)]

/-- A bound on the entries bounds the sum over a pair. -/
theorem abs_pairForm_le {b : E →L[ℝ] E →L[ℝ] ℝ} {k : ℝ}
    (hb : ∀ v w, |b v w| ≤ k * (‖v‖ * ‖w‖)) (hk : 0 ≤ k) {P Q : E × E} {p q : ℝ}
    (hp : 0 < p) (hpq : p * q = 1 / 4) :
    |pairForm b P Q| ≤ k * (p * pairSq P + q * pairSq Q) := by
  have key : ∀ s t : ℝ, s * t ≤ p * s ^ 2 + q * t ^ 2 := fun s t => by
    have e : p * (s - 2 * q * t) ^ 2 = p * s ^ 2 + q * t ^ 2 - s * t := by
      linear_combination (4 * q * t ^ 2 - 4 * s * t) * hpq
    linarith [mul_nonneg hp.le (sq_nonneg (s - 2 * q * t))]
  calc |pairForm b P Q| ≤ |b P.1 Q.1| + |b P.2 Q.2| := abs_add_le _ _
    _ ≤ k * (‖P.1‖ * ‖Q.1‖) + k * (‖P.2‖ * ‖Q.2‖) := add_le_add (hb _ _) (hb _ _)
    _ ≤ k * (p * ‖P.1‖ ^ 2 + q * ‖Q.1‖ ^ 2) + k * (p * ‖P.2‖ ^ 2 + q * ‖Q.2‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (key _ _) hk)
          (mul_le_mul_of_nonneg_left (key _ _) hk)
    _ = k * (p * pairSq P + q * pairSq Q) := by simp only [pairSq]; ring

/-- The powers with exponent in `[0, 1]` are Lipschitz with constant the derivative at the larger
point. -/
theorem abs_rpow_sub_rpow_le {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |a ^ ε - b ^ ε| ≤ |a - b| * max a b ^ (ε - 1) := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a, max_comm]
    exact this hb ha (le_of_not_ge hba)
  rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb.le hba hε)),
    abs_of_nonneg (sub_nonneg.2 hba)]
  have hr : b / a ≤ (b / a) ^ ε :=
    Real.self_le_rpow_of_le_one (by positivity) ((div_le_one ha).2 hba) hε1
  rw [Real.div_rpow hb.le ha.le, le_div_iff₀ (Real.rpow_pos_of_pos ha _)] at hr
  rw [Real.rpow_sub_one ha.ne', sub_mul]
  have : b * (a ^ ε / a) ≤ b ^ ε := by rwa [mul_div, ← div_mul_eq_mul_div] 
  have h2 : a * (a ^ ε / a) = a ^ ε := by field_simp
  linarith

/-- The density is convex in the squared length. -/
theorem perturbedDensity_sub_le {σ ε S S' : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hS' : 0 ≤ S') :
    perturbedDensity σ ε S' - perturbedDensity σ ε S ≤ weight σ ε S' * (S' - S) / 2 := by
  have h := add_mul_le_perturb (a := 1 + ε) (e := S' / 2 / σ) (e' := S / 2 / σ) (by linarith)
    (by positivity) (by positivity)
  have he : 1 + 2 * (S' / 2 / σ) = 1 + S' / σ := by ring
  rw [he, add_sub_cancel_left, ← weight] at h
  have hm := mul_le_mul_of_nonneg_left h hσ.le
  simp only [perturbedDensity]
  have hid : σ * (weight σ ε S' * (S / 2 / σ - S' / 2 / σ)) = weight σ ε S' * (S - S') / 2 := by
    field_simp
  linarith

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} {c L : ℝ}

theorem IsBoundedForm.pairForm_nonneg (h : IsBoundedForm G D K c L) {x : E} (hx : x ∈ K)
    (P : E × E) : 0 ≤ pairForm (G x) P P :=
  add_nonneg ((mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower x hx _))
    ((mul_nonneg h.pos.le (sq_nonneg _)).trans (h.lower x hx _))

theorem IsBoundedForm.lower_pair (h : IsBoundedForm G D K c L) {x : E} (hx : x ∈ K) (P : E × E) :
    c * pairSq P ≤ pairForm (G x) P P := by
  simp only [pairSq, pairForm, mul_add]
  exact add_le_add (h.lower x hx _) (h.lower x hx _)

theorem IsBoundedForm.upper_pair (h : IsBoundedForm G D K c L) {x : E} (hx : x ∈ K) (P : E × E) :
    pairForm (G x) P P ≤ L * pairSq P := by
  refine (le_abs_self _).trans ((abs_pairForm_le (h.upper x hx) (h.pos.le.trans h.le)
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)).trans_eq (by ring))

/-- The squared norm of a pair is controlled by `1 + S / σ`. -/
theorem IsBoundedForm.pairSq_le (h : IsBoundedForm G D K c L) {x : E} (hx : x ∈ K) {σ : ℝ}
    (hσ : 0 < σ) (P : E × E) : pairSq P ≤ σ / c * (1 + pairForm (G x) P P / σ) := by
  have := h.lower_pair hx P
  rw [div_mul_eq_mul_div, le_div_iff₀ h.pos, mul_add, mul_one, mul_div_cancel₀ _ hσ.ne']
  linarith

/-- The weights of two base points are comparable. -/
theorem IsBoundedForm.abs_weight_sub_le (h : IsBoundedForm G D K c L) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (Q : E × E) :
    |weight σ ε (pairForm (G x) Q Q) - weight σ ε (pairForm (G y) Q Q)| ≤
      L ^ 2 / c ^ 2 * ‖x - y‖ * weight σ ε (pairForm (G y) Q Q) := by
  set a := 1 + pairForm (G x) Q Q / σ with ha_def
  set b := 1 + pairForm (G y) Q Q / σ with hb_def
  have ha1 : 1 ≤ a := le_add_of_nonneg_right (div_nonneg (h.pairForm_nonneg hx Q) hσ.le)
  have hb1 : 1 ≤ b := le_add_of_nonneg_right (div_nonneg (h.pairForm_nonneg hy Q) hσ.le)
  have hLc : 1 ≤ L / c := (one_le_div h.pos).2 h.le
  have hL : 0 < L := h.pos.trans_le h.le
  have hab : |a - b| ≤ L / c * ‖x - y‖ * b := by
    have h1 : |pairForm (G x) Q Q - pairForm (G y) Q Q| ≤ L * ‖x - y‖ * pairSq Q := by
      have := abs_pairForm_le (b := G x - G y) (P := Q) (Q := Q)
        (fun v w => by simpa using h.lipschitz x hx y hy v w) (by positivity)
        (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
      simp only [pairForm, sub_apply] at this
      simp only [pairForm]
      refine (le_of_eq ?_).trans (this.trans_eq (by ring))
      ring_nf
    calc |a - b| = |pairForm (G x) Q Q - pairForm (G y) Q Q| / σ := by
          rw [ha_def, hb_def, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hσ]
      _ ≤ L * ‖x - y‖ * (σ / c * b) / σ := div_le_div_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left (h.pairSq_le hy hσ Q) (by positivity))) hσ.le
      _ = _ := by field_simp
  have hm : max a b ^ (ε - 1) ≤ b ^ (ε - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_right _ _) (by linarith)
  calc |weight σ ε (pairForm (G x) Q Q) - weight σ ε (pairForm (G y) Q Q)|
      = |a ^ ε - b ^ ε| := rfl
    _ ≤ L / c * ‖x - y‖ * b * b ^ (ε - 1) := (abs_rpow_sub_rpow_le (by linarith) (by linarith) hε
        hε1).trans (mul_le_mul hab hm (Real.rpow_nonneg (by linarith [le_max_right a b]) _)
          (by positivity))
    _ = L / c * ‖x - y‖ * b ^ ε := by
        rw [Real.rpow_sub_one (by linarith)]; field_simp
    _ ≤ L ^ 2 / c ^ 2 * ‖x - y‖ * b ^ ε := by
        have : L / c ≤ L ^ 2 / c ^ 2 := by
          rw [← div_pow, sq]; exact le_mul_of_one_le_left (by positivity) hLc
        gcongr

/-- **Strong monotonicity.** The variations at `(x, P)` and `(y, Q)` along `(x - y, P - Q)` differ
at least by a multiple of `|P - Q|² + σ ^ (-ε) |P - Q| ^ (2 + 2 ε)`, less a multiple of the
distance of the base points times the densities. -/
theorem IsBoundedForm.variation_sub_ge (h : IsBoundedForm G D K c L) :
    ∃ k > 0, ∃ A ≥ 0, ∀ σ > (0 : ℝ), ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ y ∈ K, ∀ P Q : E × E,
      k * (pairSq (P - Q) * (1 + (pairSq (P - Q) / σ) ^ ε)) ≤
        variation G D σ ε x P (x - y) (P - Q) - variation G D σ ε y Q (x - y) (P - Q) +
          A * ‖x - y‖ * (σ * ((1 + pairForm (G x) P P / σ) ^ (1 + ε) +
            (1 + pairForm (G y) Q Q / σ) ^ (1 + ε))) := by
  have hc := h.pos
  have hL : 0 < L := hc.trans_le h.le
  refine ⟨c / 2 / (2 + 4 / c), by positivity,
    2 * (L ^ 3 / c ^ 3 + L / c) * 3 + L / c, by positivity, ?_⟩
  intro σ hσ ε ⟨hε, hε1⟩ x hx y hy P Q
  set R := P - Q with hR
  set sP := pairForm (G x) P P
  set sQ' := pairForm (G x) Q Q
  set sQ := pairForm (G y) Q Q
  set wP := weight σ ε sP
  set wQ' := weight σ ε sQ'
  set wQ := weight σ ε sQ
  set aP := 1 + sP / σ
  set aQ := 1 + sQ / σ
  set aQ' := 1 + sQ' / σ
  have haP : 1 ≤ aP := le_add_of_nonneg_right (div_nonneg (h.pairForm_nonneg hx P) hσ.le)
  have haQ : 1 ≤ aQ := le_add_of_nonneg_right (div_nonneg (h.pairForm_nonneg hy Q) hσ.le)
  have haQ' : 1 ≤ aQ' := le_add_of_nonneg_right (div_nonneg (h.pairForm_nonneg hx Q) hσ.le)
  set M := max aP aQ
  set T := σ * (aP ^ (1 + ε) + aQ ^ (1 + ε))
  have hM : 1 ≤ M := haP.trans (le_max_left _ _)
  have hP : pairSq P ≤ σ / c * M :=
    (h.pairSq_le hx hσ P).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have hQ : pairSq Q ≤ σ / c * M :=
    (h.pairSq_le hy hσ Q).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hMT : σ * (M ^ ε * M) ≤ T := by
    rw [← Real.rpow_add_one (by linarith), add_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ hσ.le
    rcases max_cases aP aQ with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [M, e]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
  -- the monotone part
  have hmono : c / 2 * (wP + wQ') * pairSq R ≤
      wP * pairForm (G x) P R - wQ' * pairForm (G x) Q R := by
    have hid : wP * pairForm (G x) P R - wQ' * pairForm (G x) Q R =
        (wP + wQ') / 2 * pairForm (G x) R R + (wP - wQ') / 2 * (sP - sQ') := by
      simp only [sP, sQ', R, pairForm, Prod.fst_sub, Prod.snd_sub, map_sub, sub_apply,
        h.symm x hx Q.1 P.1, h.symm x hx Q.2 P.2]
      ring
    have hsame : 0 ≤ (wP - wQ') * (sP - sQ') := by
      rcases le_total sQ' sP with hle | hle
      · exact mul_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (by linarith) (by gcongr) hε))
          (sub_nonneg.2 hle)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2
          (Real.rpow_le_rpow (by linarith) (by gcongr) hε)) (sub_nonpos.2 hle)
    have hw : 0 ≤ wP + wQ' := add_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _)
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left (h.lower_pair hx R) hw]
  have hpow : pairSq R * (1 + (pairSq R / σ) ^ ε) ≤ (2 + 4 / c) * ((wP + wQ') * pairSq R) := by
    have h1 : pairSq R / σ ≤ (4 / c + 1) * max aP aQ' := by
      rw [div_le_iff₀ hσ]
      have e1 := h.pairSq_le hx hσ P
      have e2 := h.pairSq_le hx hσ Q
      have e3 := pairSq_sub_le P Q
      calc pairSq R ≤ 2 * (σ / c * aP + σ / c * aQ') := e3.trans (by gcongr)
        _ ≤ 2 * (σ / c * max aP aQ' + σ / c * max aP aQ') := by
            gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
        _ ≤ (4 / c + 1) * max aP aQ' * σ := by
            have : 0 ≤ max aP aQ' * σ := by positivity
            ring_nf
            nlinarith
    have h2 : (pairSq R / σ) ^ ε ≤ (4 / c + 1) * max aP aQ' ^ ε := by
      refine (Real.rpow_le_rpow (div_nonneg (pairSq_nonneg R) hσ.le) h1 hε).trans ?_
      rw [Real.mul_rpow (by positivity) (by linarith [le_max_left aP aQ'])]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [le_max_left aP aQ']) _)
      exact Real.rpow_le_self_of_one_le (le_add_of_nonneg_left (by positivity)) hε1
    have h3 : max aP aQ' ^ ε ≤ wP + wQ' := by
      rcases max_cases aP aQ' with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _)
      · exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
    have h4 : 1 ≤ wP + wQ' := (Real.one_le_rpow haP hε).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (by linarith) _))
    have h5 : 1 + (pairSq R / σ) ^ ε ≤ (2 + 4 / c) * (wP + wQ') := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 4 / c + 1 by positivity)
      nlinarith
    calc _ ≤ pairSq R * ((2 + 4 / c) * (wP + wQ')) :=
          mul_le_mul_of_nonneg_left h5 (pairSq_nonneg R)
      _ = _ := by ring
  -- the change of base point
  have hbase : |wQ' * pairForm (G x) Q R - wQ * pairForm (G y) Q R| ≤
      2 * (L ^ 3 / c ^ 3 + L / c) * 3 * ‖x - y‖ * T := by
    have h1 : |pairForm (G x) Q R| ≤ L * (3 * (σ / c * M)) := by
      refine (abs_pairForm_le (h.upper x hx) hL.le (p := 1 / 2) (q := 1 / 2) (by norm_num)
        (by norm_num)).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
      have := pairSq_sub_le P Q
      have : 0 ≤ σ / c * M := by positivity
      simp only [R]
      linarith
    have h2 : |pairForm (G x) Q R - pairForm (G y) Q R| ≤ L * ‖x - y‖ * (3 * (σ / c * M)) := by
      have := abs_pairForm_le (b := G x - G y) (P := Q) (Q := R)
        (fun v w => by simpa using h.lipschitz x hx y hy v w) (by positivity)
        (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
      simp only [pairForm, sub_apply] at this
      simp only [pairForm]
      refine (le_of_eq ?_).trans (this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      · ring_nf
      · have := pairSq_sub_le P Q
        have : 0 ≤ σ / c * M := by positivity
        simp only [R]
        linarith
    have hw := h.abs_weight_sub_le hx hy hσ hε hε1 Q
    have hwQ : wQ ≤ M ^ ε := Real.rpow_le_rpow (by linarith) (le_max_right _ _) hε
    have hwQ0 : 0 ≤ wQ := Real.rpow_nonneg (by linarith) _
    calc |wQ' * pairForm (G x) Q R - wQ * pairForm (G y) Q R|
        = |(wQ' - wQ) * pairForm (G x) Q R +
            wQ * (pairForm (G x) Q R - pairForm (G y) Q R)| := by ring_nf
      _ ≤ L ^ 2 / c ^ 2 * ‖x - y‖ * M ^ ε * (L * (3 * (σ / c * M))) +
            M ^ ε * (L * ‖x - y‖ * (3 * (σ / c * M))) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hwQ0]
          refine add_le_add (mul_le_mul (hw.trans (mul_le_mul_of_nonneg_left hwQ (by positivity)))
            h1 (abs_nonneg _) (by positivity)) (mul_le_mul hwQ h2 (abs_nonneg _) (by positivity))
      _ = 3 * (L ^ 3 / c ^ 3 + L / c) * ‖x - y‖ * (σ * (M ^ ε * M)) := by
          field_simp
      _ ≤ 3 * (L ^ 3 / c ^ 3 + L / c) * ‖x - y‖ * T :=
          mul_le_mul_of_nonneg_left hMT (by positivity)
      _ ≤ _ := by
          have : 0 ≤ (L ^ 3 / c ^ 3 + L / c) * ‖x - y‖ * T := by positivity
          linarith
  -- the terms with the derivative of the field
  have hD : ∀ z ∈ K, ∀ S : E × E, |weight σ ε (pairForm (G z) S S) *
      (pairForm (D z (x - y)) S S / 2)| ≤
      L / c * ‖x - y‖ * (σ * (1 + pairForm (G z) S S / σ) ^ (1 + ε)) / 2 := by
    intro z hz S
    have hb := abs_pairForm_le (P := S) (Q := S) (h.deriv z hz (x - y)) (by positivity)
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
    have h1 : 0 < 1 + pairForm (G z) S S / σ :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg (h.pairForm_nonneg hz S) hσ.le)
    rw [abs_mul, abs_div, abs_two, weight, abs_of_nonneg (Real.rpow_nonneg h1.le ε),
      add_comm 1 ε, Real.rpow_add_one h1.ne', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    calc (1 + pairForm (G z) S S / σ) ^ ε * |pairForm (D z (x - y)) S S|
        ≤ (1 + pairForm (G z) S S / σ) ^ ε *
          (L * ‖x - y‖ * (σ / c * (1 + pairForm (G z) S S / σ))) := by
          refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
            (Real.rpow_nonneg h1.le ε)
          have := h.pairSq_le hz hσ S
          linarith
      _ = _ := by ring
  have hD1 := abs_le.1 (hD x hx P)
  have hD2 := abs_le.1 (hD y hy Q)
  have hb := abs_le.1 hbase
  have hfin : c / 2 / (2 + 4 / c) * (pairSq R * (1 + (pairSq R / σ) ^ ε)) ≤
      wP * pairForm (G x) P R - wQ' * pairForm (G x) Q R := by
    refine le_trans ?_ hmono
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hxy : 0 ≤ L / c * ‖x - y‖ * T := by positivity
  simp only [variation, mul_add]
  simp only [T, aP, aQ, wP, wQ, sP, sQ] at *
  linarith

/-- The squared length along a segment differs from its linearisation by the square of the
parameter. -/
theorem IsBoundedForm.abs_pairForm_line_sub_linear_le (h : IsBoundedForm G D K c L) {x ξ : E}
    {τ N : ℝ} (hx : x ∈ K) (hy : x + τ • ξ ∈ K) (hN : ‖ξ‖ ≤ |N|) (P R : E × E) :
    |pairForm (G (x + τ • ξ)) (P + τ • R) (P + τ • R) - pairForm (G x) P P -
        2 * τ * (pairForm (G x) P R + pairForm (D x ξ) P P / 2)| ≤
      τ ^ 2 * (2 * (L * (1 + |N|) ^ 2) * (pairSq P + pairSq R)) := by
  have hL : 0 < L := h.pos.trans_le h.le
  set B := 2 * (L * (1 + |N|) ^ 2)
  set y := x + τ • ξ
  set P' := P + τ • R
  set S := pairForm (G x) P P
  set S' := pairForm (G y) P' P'
  set l := pairForm (G x) P R + pairForm (D x ξ) P P / 2
  have e : ∀ v w : E, |G y (v + τ • w) (v + τ • w) - G x v v - 2 * τ * (G x v w + D x ξ v v / 2)|
      ≤ τ ^ 2 * (B * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    intro v w
    have h1 := h.taylor x hx y hy v
    have h2 := h.lipschitz y hy x hx v w
    have h3 := h.upper y hy w w
    have hyx : y - x = τ • ξ := add_sub_cancel_left x _
    rw [hyx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, map_smul, smul_apply, smul_apply,
      smul_eq_mul] at h1
    rw [hyx, norm_smul, Real.norm_eq_abs] at h2
    have hid : G y (v + τ • w) (v + τ • w) - G x v v - 2 * τ * (G x v w + D x ξ v v / 2) =
        (G y v v - G x v v - τ * D x ξ v v) + 2 * τ * (G y v w - G x v w) +
          τ ^ 2 * G y w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.symm y hy w v]
      ring
    rw [hid]
    refine (abs_add_three _ _ _).trans ?_
    have h2' : |2 * τ * (G y v w - G x v w)| ≤ τ ^ 2 * (L * |N| * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |τ| * |G y v w - G x v w| ≤ 2 * |τ| * (L * (|τ| * ‖ξ‖) * (‖v‖ * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = τ ^ 2 * (L * ‖ξ‖ * (2 * ‖v‖ * ‖w‖)) := by rw [← sq_abs τ]; ring
        _ ≤ _ := by
            gcongr
            exact two_mul_le_add_sq _ _
    have h1' : |G y v v - G x v v - τ * D x ξ v v| ≤ τ ^ 2 * (L * |N| ^ 2 * ‖v‖ ^ 2) :=
      h1.trans (by rw [← mul_assoc (τ ^ 2)]; calc L * (τ ^ 2 * ‖ξ‖ ^ 2) * ‖v‖ ^ 2
            ≤ L * (τ ^ 2 * |N| ^ 2) * ‖v‖ ^ 2 := by gcongr
          _ = _ := by ring)
    have h3' : |τ ^ 2 * G y w w| ≤ τ ^ 2 * (L * ‖w‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg τ), sq ‖w‖]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg τ)
    refine (add_le_add (add_le_add h1' h2') h3').trans ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
    simp only [B]
    nlinarith [sq_nonneg ‖v‖, sq_nonneg ‖w‖, abs_nonneg N,
      mul_nonneg hL.le (mul_nonneg (abs_nonneg N) (sq_nonneg ‖v‖)),
      mul_nonneg hL.le (mul_nonneg (abs_nonneg N) (sq_nonneg ‖w‖)),
      mul_nonneg hL.le (mul_nonneg (sq_nonneg |N|) (sq_nonneg ‖w‖))]
  have hid : S' - S - 2 * τ * l =
      (G y P'.1 P'.1 - G x P.1 P.1 - 2 * τ * (G x P.1 R.1 + D x ξ P.1 P.1 / 2)) +
      (G y P'.2 P'.2 - G x P.2 P.2 - 2 * τ * (G x P.2 R.2 + D x ξ P.2 P.2 / 2)) := by
    simp only [S', S, l, pairForm]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add (e P.1 R.1) (e P.2 R.2)).trans_eq ?_)
  simp only [pairSq]
  ring

/-- The squared length along a segment moves by the parameter. -/
theorem IsBoundedForm.sq_pairForm_line_sub_le (h : IsBoundedForm G D K c L) {x ξ : E}
    {τ N : ℝ} (hx : x ∈ K) (hy : x + τ • ξ ∈ K) (hN : ‖ξ‖ ≤ |N|) (P R : E × E) :
    |pairForm (G (x + τ • ξ)) (P + τ • R) (P + τ • R) - pairForm (G x) P P| *
        |pairForm (G (x + τ • ξ)) (P + τ • R) (P + τ • R) - pairForm (G x) P P| ≤
      8 * (L * (2 + |N|)) ^ 2 * τ ^ 2 *
        ((pairSq P + pairSq R) * (pairSq P + τ ^ 2 * pairSq R)) := by
  have hL : 0 < L := h.pos.trans_le h.le
  set k := L * (2 + |N|)
  set Z := pairSq P + τ ^ 2 * pairSq R
  set y := x + τ • ξ
  set P' := P + τ • R
  set S := pairForm (G x) P P
  set S' := pairForm (G y) P' P'
  have e : ∀ v w : E, |G y (v + τ • w) (v + τ • w) - G x v v| ≤
      k * (|τ| * ((‖v‖ + ‖w‖) * (‖v‖ + |τ| * ‖w‖))) := by
    intro v w
    have h1 := h.lipschitz y hy x hx v v
    have h2 := h.upper y hy v w
    have h3 := h.upper y hy w w
    rw [show y - x = τ • ξ from add_sub_cancel_left x _, norm_smul, Real.norm_eq_abs] at h1
    have hid : G y (v + τ • w) (v + τ • w) - G x v v =
        (G y v v - G x v v) + 2 * τ * G y v w + τ ^ 2 * G y w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.symm y hy w v]
      ring
    rw [hid]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_mul, abs_of_nonneg (sq_nonneg τ), ← sq_abs τ]
    calc _ ≤ L * (|τ| * |N|) * (‖v‖ * ‖v‖) + 2 * |τ| * (L * (‖v‖ * ‖w‖)) +
          |τ| ^ 2 * (L * (‖w‖ * ‖w‖)) := by
          refine add_le_add (add_le_add (h1.trans ?_) ?_) ?_ <;> gcongr
      _ ≤ _ := by
          have p0 := mul_nonneg (mul_nonneg hL.le (abs_nonneg N))
            (mul_nonneg (abs_nonneg τ) (mul_nonneg (norm_nonneg v) (norm_nonneg w)))
          have p1 := mul_nonneg (mul_nonneg hL.le (abs_nonneg τ))
            (mul_nonneg (norm_nonneg v) (norm_nonneg v))
          have p2 := mul_nonneg (mul_nonneg hL.le (sq_nonneg |τ|))
            (mul_nonneg (norm_nonneg v) (norm_nonneg w))
          have p3 := mul_nonneg (mul_nonneg hL.le (sq_nonneg |τ|))
            (mul_nonneg (norm_nonneg w) (norm_nonneg w))
          have p4 := mul_nonneg (mul_nonneg (mul_nonneg hL.le (abs_nonneg N)) (sq_nonneg |τ|))
            (mul_nonneg (norm_nonneg v) (norm_nonneg w))
          have p5 := mul_nonneg (mul_nonneg (mul_nonneg hL.le (abs_nonneg N)) (sq_nonneg |τ|))
            (mul_nonneg (norm_nonneg w) (norm_nonneg w))
          simp only [k]
          linarith
  have e2 : ∀ v w : E, ((‖v‖ + ‖w‖) * (‖v‖ + |τ| * ‖w‖)) ^ 2 ≤
      4 * ((‖v‖ ^ 2 + ‖w‖ ^ 2) * (‖v‖ ^ 2 + τ ^ 2 * ‖w‖ ^ 2)) := fun v w => by
    rw [mul_pow, ← sq_abs τ, ← mul_pow |τ|]
    refine (mul_le_mul add_sq_le add_sq_le (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hsub : S' - S = (G y P'.1 P'.1 - G x P.1 P.1) + (G y P'.2 P'.2 - G x P.2 P.2) := by
    simp only [S', S, pairForm]; ring
  have h0 : |S' - S| ≤ k * (|τ| * ((‖P.1‖ + ‖R.1‖) * (‖P.1‖ + |τ| * ‖R.1‖))) +
      k * (|τ| * ((‖P.2‖ + ‖R.2‖) * (‖P.2‖ + |τ| * ‖R.2‖))) :=
    hsub ▸ (abs_add_le _ _).trans (add_le_add (e P.1 R.1) (e P.2 R.2))
  refine (mul_self_le_mul_self (abs_nonneg _) h0).trans ?_
  rw [← sq]
  refine add_sq_le.trans ?_
  simp only [mul_pow k, mul_pow |τ| _ 2, sq_abs]
  rw [← mul_add (k ^ 2), ← mul_add (τ ^ 2)]
  have hc2 : ∀ v w : E, 0 ≤ ‖v‖ ^ 2 + τ ^ 2 * ‖w‖ ^ 2 := fun v w => by positivity
  calc 2 * (k ^ 2 * (τ ^ 2 * (((‖P.1‖ + ‖R.1‖) * (‖P.1‖ + |τ| * ‖R.1‖)) ^ 2 +
        ((‖P.2‖ + ‖R.2‖) * (‖P.2‖ + |τ| * ‖R.2‖)) ^ 2)))
      ≤ 2 * (k ^ 2 * (τ ^ 2 * (4 * ((pairSq P + pairSq R) * Z)))) := by
        gcongr
        refine (add_le_add (e2 P.1 R.1) (e2 P.2 R.2)).trans ?_
        simp only [pairSq, Z]
        nlinarith [mul_nonneg (add_nonneg (sq_nonneg ‖P.1‖) (sq_nonneg ‖R.1‖)) (hc2 P.2 R.2),
          mul_nonneg (add_nonneg (sq_nonneg ‖P.2‖) (sq_nonneg ‖R.2‖)) (hc2 P.1 R.1)]
    _ = _ := by ring

/-- **Expansion to second order.** Along a segment of the base point and of the derivatives the
density exceeds its linear part by at most the square of the parameter times densities. -/
theorem IsBoundedForm.perturbedDensity_add_le (h : IsBoundedForm G D K c L) (N : ℝ) :
    ∃ A ≥ 0, ∀ σ > (0 : ℝ), ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 → ∀ x ∈ K, ∀ ξ : E,
      ‖ξ‖ ≤ N → x + τ • ξ ∈ K → ∀ P R : E × E,
      perturbedDensity σ ε (pairForm (G (x + τ • ξ)) (P + τ • R) (P + τ • R)) ≤
        perturbedDensity σ ε (pairForm (G x) P P) + τ * variation G D σ ε x P ξ R +
          A * τ ^ 2 * (σ * (1 + (pairSq P + pairSq R) / σ) ^ (1 + ε)) := by
  have hc := h.pos
  have hL : 0 < L := hc.trans_le h.le
  set B := 2 * (L * (1 + |N|) ^ 2)
  refine ⟨(1 + 2 * L) * B / 2 + 20 * (L * (2 + |N|)) ^ 2 / c * (1 + 2 * L), by positivity, ?_⟩
  intro σ hσ ε ⟨hε, hε1⟩ τ hτ x hx ξ hξ hy P R
  set y := x + τ • ξ
  set P' := P + τ • R
  set S := pairForm (G x) P P
  set S' := pairForm (G y) P' P'
  set l := pairForm (G x) P R + pairForm (D x ξ) P P / 2
  set T := (pairSq P + pairSq R) / σ
  set U := σ * T
  have hN : ‖ξ‖ ≤ |N| := hξ.trans (le_abs_self N)
  have hU : U = pairSq P + pairSq R := mul_div_cancel₀ _ hσ.ne'
  have hP0 := pairSq_nonneg P
  have hR0 := pairSq_nonneg R
  have hT : 0 ≤ T := by positivity
  have hP' : pairSq P' ≤ 2 * U := by
    rw [hU]
    have e : ∀ v w : E, ‖v + τ • w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun v w => by
      have h1 : ‖τ • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hτ
      nlinarith [norm_add_le v (τ • w), norm_nonneg (v + τ • w), sq_nonneg (‖v‖ - ‖τ • w‖),
        norm_nonneg (τ • w), norm_nonneg v]
    have := add_le_add (e P.1 R.1) (e P.2 R.2)
    simp only [pairSq, P', Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at this ⊢
    linarith
  -- second order expansion of the squared length
  have hsq : |S' - S - 2 * τ * l| ≤ τ ^ 2 * (B * U) :=
    hU ▸ h.abs_pairForm_line_sub_linear_le hx hy hN P R
  have hS : 0 ≤ S := h.pairForm_nonneg hx P
  have hS' : 0 ≤ S' := h.pairForm_nonneg hy P'
  -- the first order bound of the increment
  set k := L * (2 + |N|)
  set Z := pairSq P + τ ^ 2 * pairSq R
  have hlin : |S' - S| * |S' - S| ≤ 8 * k ^ 2 * τ ^ 2 * (U * Z) :=
    hU ▸ h.sq_pairForm_line_sub_le hx hy hN P R
  -- comparison of the weights
  set a := 1 + S / σ
  set b := 1 + S' / σ
  set M := max a b
  set W := (1 + T) ^ ε
  have hMup : M ≤ (1 + 2 * L) * (1 + T) := by
    have e1 : S ≤ 2 * L * U :=
      (h.upper_pair hx P).trans (by rw [hU]; nlinarith)
    have e2 : S' ≤ 2 * L * U := (h.upper_pair hy P').trans (by nlinarith)
    have e3 : ∀ s : ℝ, s ≤ 2 * L * U → 1 + s / σ ≤ (1 + 2 * L) * (1 + T) := fun s hs => by
      have : s / σ ≤ 2 * L * T := by
        rw [div_le_iff₀ hσ]
        simp only [U] at hs
        linarith
      nlinarith
    exact max_le (e3 S e1) (e3 S' e2)
  have hW : ∀ s, 0 ≤ s → s ≤ M → s ^ ε ≤ (1 + 2 * L) * W := fun s hs hsM => by
    refine (Real.rpow_le_rpow hs (hsM.trans hMup) hε).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith) hε1) (by positivity)
  have ha : 1 ≤ a := le_add_of_nonneg_right (div_nonneg hS hσ.le)
  have hb : 1 ≤ b := le_add_of_nonneg_right (div_nonneg hS' hσ.le)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (ha.trans (le_max_left _ _))
  have hUT : U ≤ σ * (1 + T) := mul_le_mul_of_nonneg_left (by linarith) hσ.le
  have hZ : Z ≤ 5 / c * (σ * M) := by
    have e1 := (h.pairSq_le hx hσ P).trans
      (mul_le_mul_of_nonneg_left (le_max_left a b) (by positivity))
    have e2 := (h.pairSq_le hy hσ P').trans
      (mul_le_mul_of_nonneg_left (le_max_right a b) (by positivity))
    have e3 := pairSq_sub_le P' P
    have e4 : pairSq (P' - P) = τ ^ 2 * pairSq R := by
      simp only [P', add_sub_cancel_left, pairSq, Prod.smul_fst, Prod.smul_snd, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [e4] at e3
    rw [show 5 / c * (σ * M) = 5 * (σ / c * M) by ring]
    simp only [Z]
    linarith
  have hw : |weight σ ε S' - weight σ ε S| * |S' - S| ≤
      τ ^ 2 * (40 * k ^ 2 / c * (1 + 2 * L) * (σ * ((1 + T) * W))) := by
    have h1 : |weight σ ε S' - weight σ ε S| ≤ |S' - S| / σ * M ^ (ε - 1) := by
      refine (abs_rpow_sub_rpow_le (zero_lt_one.trans_le hb) (zero_lt_one.trans_le ha) hε
        hε1).trans_eq ?_
      rw [max_comm, show b - a = (S' - S) / σ by simp only [a, b]; ring, abs_div,
        abs_of_pos hσ]
    calc |weight σ ε S' - weight σ ε S| * |S' - S|
        ≤ |S' - S| / σ * M ^ (ε - 1) * |S' - S| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (|S' - S| * |S' - S|) * (M ^ (ε - 1) / σ) := by ring
      _ ≤ 8 * k ^ 2 * τ ^ 2 * (U * (5 / c * (σ * M))) * (M ^ (ε - 1) / σ) := by
          refine mul_le_mul_of_nonneg_right (hlin.trans ?_) (by positivity)
          gcongr
      _ = τ ^ 2 * (40 * k ^ 2 / c * (U * M ^ ε)) := by
          rw [Real.rpow_sub_one hM0.ne']
          field_simp
          ring
      _ ≤ τ ^ 2 * (40 * k ^ 2 / c * ((σ * (1 + T)) * ((1 + 2 * L) * W))) := by
          gcongr
          exact hW M hM0.le le_rfl
      _ = _ := by ring
  have hmain : weight σ ε S * (S' - S) ≤ 2 * τ * variation G D σ ε x P ξ R +
      τ ^ 2 * ((1 + 2 * L) * B * (σ * ((1 + T) * W))) := by
    have hwS : weight σ ε S ≤ (1 + 2 * L) * W := hW a (by linarith) (le_max_left _ _)
    have hwS0 : 0 ≤ weight σ ε S := Real.rpow_nonneg (by linarith) _
    have e1 : weight σ ε S * (S' - S - 2 * τ * l) ≤
        (1 + 2 * L) * W * (τ ^ 2 * (B * (σ * (1 + T)))) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsq) hwS0).trans
        (mul_le_mul hwS (by gcongr) (by positivity) (by positivity))
    have e2 : variation G D σ ε x P ξ R = weight σ ε S * l := rfl
    rw [e2]
    linarith
  have hWT : σ * ((1 + T) * W) = σ * (1 + T) ^ (1 + ε) := by
    simp only [W]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [← hWT]
  have hb' := perturbedDensity_sub_le hσ hε hS hS'
  have hsplit : (weight σ ε S' - weight σ ε S) * (S' - S) ≤
      |weight σ ε S' - weight σ ε S| * |S' - S| := by
    rw [← abs_mul]; exact le_abs_self _
  linear_combination hb' + hsplit / 2 + hmain / 2 + hw / 2

end Riemannian.Width
