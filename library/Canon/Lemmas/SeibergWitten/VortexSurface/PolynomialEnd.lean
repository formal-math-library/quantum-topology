/-
Ends of currents with many sheets are given by polynomials.
-/
import Canon.Lemmas.EmbeddedContact.Ends.RootProducts
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Ends with many sheets

The sheets of a surface in the tubes about closed orbits are the roots of monic polynomials in the
tubes, whose lower coefficients decay exponentially.

## Main results

* `SeibergWitten.VortexSurface.eventually_norm_lt_of_endPolynomial_eq_zero`: the zeros of such
  polynomials.
* `SeibergWitten.VortexSurface.exists_isPolynomialEnd`
-/

open Complex EmbeddedContact.Ends Filter Manifold Polynomial Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {J ι : Type*} {i : J → ι} {q : J → ℕ} {ζ : J → ℝ × ℝ → ℂ}

/-- The sheets in a tube, with all their turns. -/
private def turns [Fintype J] [DecidableEq ι] (i : J → ι) (q : J → ℕ) (i' : ι) :
    Finset (Σ _ : J, ℕ) := (Finset.univ.filter (i · = i')).sigma fun j => Finset.range (q j)

private theorem mem_turns [Fintype J] [DecidableEq ι] {i' : ι} {a : Σ _ : J, ℕ} :
    a ∈ turns i q i' ↔ i a.1 = i' ∧ a.2 < q a.1 := by
  simp [turns]

/-- The values of a sheet after some turns. -/
private def turned (l : ℝ) (ζ : J → ℝ × ℝ → ℂ) (a : Σ _ : J, ℕ) (x : ℝ × ℝ) : ℂ :=
  ζ a.1 (x.1, x.2 + a.2 * l)

/-- The polynomial with these roots. -/
private def turnPolynomial [Fintype J] [DecidableEq ι] (k : ℕ) (l : ℝ) (i : J → ι) (q : J → ℕ)
    (ζ : J → ℝ × ℝ → ℂ) (i' : ι) (x : ℝ × ℝ) : ℂ[X] :=
  X ^ k * ∏ a ∈ turns i q i', (X - C (turned l ζ a x))

/-- Its lower coefficients. -/
private def turnCoeff [Fintype J] [DecidableEq ι] (k : ℕ) (l : ℝ) (i : J → ι) (q : J → ℕ)
    (ζ : J → ℝ × ℝ → ℂ) (i' : ι) (n : Fin (k + ∑ j with i j = i', q j)) (x : ℝ × ℝ) : ℂ :=
  (turnPolynomial k l i q ζ i' x).coeff n

private theorem contDiffAt_turned {ε l : ℝ} {a : Σ _ : J, ℕ} {x : ℝ × ℝ}
    (h : ∀ t, ContDiffAt ℝ ∞ (ζ a.1) (ε * x.1, t)) :
    ContDiffAt ℝ ∞ (fun x => turned l ζ a (ε * x.1, x.2)) x :=
  ContDiffAt.comp (g := ζ a.1) x (h _) ((contDiff_const.mul contDiff_fst).prodMk
    (contDiff_snd.add contDiff_const)).contDiffAt

private theorem prod_range_add_one {M : Type*} [CommMonoid M] {F : ℕ → M} {m : ℕ} (h : F m = F 0) :
    ∏ n ∈ Finset.range m, F (n + 1) = ∏ n ∈ Finset.range m, F n := by
  cases m with
  | zero => rfl
  | succ m => rw [Finset.prod_range_succ, Finset.prod_range_succ', h]

section Polynomial

variable [Fintype J] [DecidableEq ι] {k : ℕ} {l : ℝ} {i' : ι} {x : ℝ × ℝ}

private theorem monic_turnPolynomial : (turnPolynomial k l i q ζ i' x).Monic :=
  (monic_X_pow k).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

private theorem natDegree_turnPolynomial :
    (turnPolynomial k l i q ζ i' x).natDegree = k + ∑ j with i j = i', q j := by
  rw [turnPolynomial, (monic_X_pow k).natDegree_mul (monic_prod_of_monic _ _ fun _ _ =>
    monic_X_sub_C _), natDegree_X_pow, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp [turns, Finset.card_sigma]

/-- The values of the polynomial. -/
private theorem eval_turnPolynomial (z : ℂ) : (turnPolynomial k l i q ζ i' x).eval z =
    z ^ (k + ∑ j with i j = i', q j) + ∑ n, turnCoeff k l i q ζ i' n x * z ^ (n : ℕ) := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, monic_turnPolynomial.coeff_natDegree,
    natDegree_turnPolynomial, one_mul, add_comm]
  exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range (fun j =>
    (turnPolynomial k l i q ζ i' x).coeff j * z ^ j) _).symm

private theorem turnPolynomial_add (h : ∀ j s t, i j = i' → ζ j (s, t + q j * l) = ζ j (s, t))
    (s t : ℝ) : turnPolynomial k l i q ζ i' (s, t + l) = turnPolynomial k l i q ζ i' (s, t) := by
  simp only [turnPolynomial, turns, Finset.prod_sigma, turned]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  refine .trans (Finset.prod_congr rfl fun n _ => ?_) (prod_range_add_one
    (F := fun n : ℕ => X - C (ζ j (s, t + n * l))) (by simp [h j s t (Finset.mem_filter.1 hj).2]))
  push_cast
  ring_nf

/-- The roots are simple. -/
private theorem eval_derivative_turnPolynomial_ne_zero (hq' : ∀ j j' t, ∀ n : ℤ, i j = i j' →
      i j = i' → ζ j (x.1, t) = ζ j' (x.1, t + n * l) → j = j' ∧ (q j : ℤ) ∣ n) {a : Σ _ : J, ℕ}
    (ha : a ∈ turns i q i') (hk : k ≠ 0 → turned l ζ a x ≠ 0) :
    (derivative (turnPolynomial k l i q ζ i' x)).eval (turned l ζ a x) ≠ 0 := by
  refine eval_derivative_prod_ne_zero (r := fun a => turned l ζ a x) ha (fun b hb h => ?_) hk
  obtain ⟨j, n⟩ := a
  obtain ⟨j', n'⟩ := b
  obtain ⟨hb1, hb2 : n' < q j'⟩ := mem_turns.1 hb
  obtain ⟨ha1, ha2 : n < q j⟩ := mem_turns.1 ha
  obtain ⟨rfl, h1⟩ := hq' j' j (x.2 + n' * l) (n - n') (hb1.trans ha1.symm) hb1
    (h.trans (by simp only [turned]; push_cast; ring_nf))
  obtain rfl : n = n' := by
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  rfl

end Polynomial

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **The zeros of the polynomials** tend to the core. -/
theorem eventually_norm_lt_of_endPolynomial_eq_zero {T : LinearTube e} {m : ℕ}
    {c : Fin m → ℝ × ℝ → ℂ} (hc : ∀ j, ∃ δ > 0, HasDecay δ (c j)) : ∀ᶠ s in atTop, ∀ p : ℝ × ℂ,
      ‖p.2‖ < T.radius → endPolynomial T c s p = 0 → ‖p.2‖ < T.radius / 6 := by
  have h : Tendsto (fun x => ∑ j, ‖c j x‖ * T.radius ^ (j : ℕ)) (comap Prod.fst atTop) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      ((hc j).choose_spec.2.tendsto (hc j).choose_spec.1).norm.mul_const (T.radius ^ (j : ℕ))
  filter_upwards [eventually_comap.1 (h.eventually_lt_const
    (pow_pos (by linarith [T.radius_pos] : 0 < T.radius / 6) m))] with s hs p hp h0
  by_contra h1
  have h2 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_neg, norm_smul, norm_pow, Real.norm_of_nonneg (T.cutoff_mem_Icc _).1] at h2
  refine (pow_le_pow_left₀ (by linarith [T.radius_pos]) (not_lt.1 h1) m).not_gt
    (lt_of_le_of_lt ?_ (hs (s, p.1) rfl))
  refine h2.trans_le ((mul_le_of_le_one_left (norm_nonneg _) (T.cutoff_mem_Icc _).2).trans
    (norm_sum_le_of_le _ fun j _ => ?_))
  rw [norm_mul, norm_pow]
  gcongr

/-- Near the core the polynomial is not cut off. -/
private theorem endPolynomial_eq_eval [Fintype J] [DecidableEq ι] {T : LinearTube e} {k : ℕ} {l : ℝ}
    {i' : ι} {s : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ T.radius / 6) :
    endPolynomial T (turnCoeff k l i q ζ i') s p =
      (turnPolynomial k l i q ζ i' (s, p.1)).eval p.2 := by
  rw [endPolynomial, T.cutoff_eq_one (by simpa using (by linarith : 2 * ‖p.2‖ ≤ T.radius / 3)),
    one_smul, eval_turnPolynomial]

/-- The zeros of the polynomial that is cut off in the tube. -/
private theorem endPolynomial_eq_zero_iff [Fintype J] [DecidableEq ι] {T : LinearTube e} {k : ℕ}
    {i' : ι} {s : ℝ} {p : ℝ × ℂ}
    (hζ : ∀ a ∈ turns i q i', ‖turned T.period ζ a (s, p.1)‖ ≤ T.radius / 6)
    (hp : endPolynomial T (turnCoeff k T.period i q ζ i') s p = 0 → ‖p.2‖ < T.radius / 6) :
    endPolynomial T (turnCoeff k T.period i q ζ i') s p = 0 ↔
      (∃ a ∈ turns i q i', turned T.period ζ a (s, p.1) = p.2) ∨ k ≠ 0 ∧ p.2 = 0 := by
  rcases le_or_gt ‖p.2‖ (T.radius / 6) with h | h
  · rw [endPolynomial_eq_eval h, turnPolynomial, eval_mul, mul_eq_zero, eval_prod,
      Finset.prod_eq_zero_iff, or_comm]
    refine or_congr (exists_congr fun a => and_congr_right fun _ => ?_) (by simp [and_comm])
    rw [eval_sub, eval_X, eval_C, sub_eq_zero, eq_comm]
  · refine iff_of_false (fun h1 => (hp h1).not_gt h) ?_
    rintro (⟨a, ha, h1⟩ | h1)
    · exact ((hζ a ha).trans_lt h).ne (congrArg norm h1)
    · rw [h1.2, norm_zero] at h
      linarith [T.radius_pos]

variable {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)} [Fintype J] [DecidableEq ι] {ε : ℝ}

section Sheets

variable {s₀ : ℝ} (hε : ε ^ 2 = 1)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hq0 : ∀ j, 0 < q j) (hq : ∀ j s t, ζ j (s, t + q j * (T (i j)).period) = ζ j (s, t))
  (hζ : ∀ s, s₀ < s → ∀ j t, ‖ζ j (s, t)‖ < (T (i j)).radius / 8)
  (hCζ : ∀ s, s₀ < s → ∀ y, (ε * s, y) ∈ C ↔ ∃ j t, y = T (i j) (t, ζ j (s, t)))

include hε hd hq0 hq hζ hCζ

/-- The surface in the coordinates of a tube. -/
private theorem mem_iff_exists_turned {i' : ι} {r t : ℝ} {z : ℂ} (hr : s₀ < ε * r)
    (hz : ‖z‖ < (T i').radius) : (r, T i' (t, z)) ∈ C ↔
      ∃ a ∈ turns i q i', turned (T i').period ζ a (ε * r, t) = z := by
  have h1 := hCζ (ε * r) hr (T i' (t, z))
  rw [← mul_assoc, ← sq, hε, one_mul] at h1
  rw [h1]
  constructor
  · rintro ⟨j, t', h2⟩
    have h3 : ‖ζ j (ε * r, t')‖ < (T (i j)).radius :=
      (hζ _ hr j t').trans (by linarith [(T (i j)).radius_pos])
    obtain rfl : i j = i' := by
      by_contra h4
      exact disjoint_left.1 (hd h4) ⟨(t', _), h3, h2.symm⟩ ⟨(t, z), hz, rfl⟩
    obtain ⟨h5, n, h6⟩ := ((T (i j)).eq_iff _ _ hz h3).1 h2
    have h7 : (0 : ℤ) < q j := by exact_mod_cast hq0 j
    refine ⟨⟨j, (n % q j).toNat⟩, mem_turns.2 ⟨rfl, ?_⟩, ?_⟩
    · exact (Int.toNat_lt (Int.emod_nonneg n h7.ne')).2 (Int.emod_lt_of_pos n h7)
    · have h8 : Function.Periodic (fun t => ζ j (ε * r, t)) (q j * (T (i j)).period) :=
        hq j (ε * r)
      have h9 : ((n % q j).toNat : ℝ) = n - q j * (n / q j : ℤ) := by
        have h10 := (Int.toNat_of_nonneg (Int.emod_nonneg n h7.ne')).trans (Int.emod_def n (q j))
        exact_mod_cast h10
      refine (h8.int_mul (n / q j) _).symm.trans (.trans ?_ h5.symm)
      rw [show t' = t + n * (T (i j)).period from h6, h9]
      ring_nf
  · rintro ⟨a, ha, h2⟩
    obtain ⟨rfl, -⟩ := mem_turns.1 ha
    refine ⟨a.1, t + a.2 * (T (i a.1)).period, ?_⟩
    refine ((T (i a.1)).apply_add_int_mul (p := (t, z)) a.2 hz).symm.trans ?_
    rw [Int.cast_natCast, ← h2]
    rfl

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- The polynomial in one tube. -/
private theorem isSectionAt_turnPolynomial
    (hC : ∀ s, s₀ < s → ∀ y, (ε * s, y) ∈ C → ∃ τ, IsSectionAt he u v T k C τ (ε * s, y))
    (hk : ∀ p ∈ C, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0))
    (hζ' : ∀ s, s₀ < s → ∀ j t, ContDiffAt ℝ ∞ (ζ j) (s, t))
    (hq' : ∀ s, s₀ < s → ∀ j j' t, ∀ n : ℤ, i j = i j' →
      ζ j (s, t) = ζ j' (s, t + n * (T (i j)).period) → j = j' ∧ (q j : ℤ) ∣ n) {i' : ι}
    (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < (T i').radius →
      v (T i' p) = ![1, 0, 0] ∧ direction he u (T i' p) = ![-1, 0, 0])
    (hc : ∀ s, s₀ < s → ∀ t n,
      ContDiffAt ℝ ∞ (turnCoeff (k i') (T i').period i q ζ i' n) (s, t))
    (hc0 : ∀ s, s₀ < s → ∀ p : ℝ × ℂ, ‖p.2‖ < (T i').radius → endPolynomial (T i')
      (turnCoeff (k i') (T i').period i q ζ i') s p = 0 → ‖p.2‖ < (T i').radius / 6)
    {s : ℝ} (hs : s₀ < s) {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i').radius) :
    IsSectionAt he u v T k C (fun s' => (T i').extend fun p => orbitSpinor (endPolynomial (T i')
      (turnCoeff (k i') (T i').period i q ζ i') (ε * s') p)) (ε * s, T i' p) := by
  have hR := (T i').radius_pos
  have hεε (s : ℝ) : ε * (ε * s) = s := by rw [← mul_assoc, ← sq, hε, one_mul]
  have h1 {s t : ℝ} (hs : s₀ < s) {a : Σ _ : J, ℕ} (ha : a ∈ turns i q i') :
      ‖turned (T i').period ζ a (s, t)‖ < (T i').radius / 8 := by
    obtain ⟨rfl, -⟩ := mem_turns.1 ha
    exact hζ s hs _ _
  have h2 {x : ℝ × ℝ × ℂ} (h : s₀ < ε * x.1) : ∀ᶠ y in 𝓝 x, s₀ < ε * y.1 :=
    (continuous_const.mul continuous_fst).continuousAt.eventually_const_lt h
  have h3 {r : ℝ} {x : ℝ × ℝ × ℂ} (h : ‖x.2.2‖ < r) : ∀ᶠ y in 𝓝 x, ‖y.2.2‖ < r :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const h
  have hC' {r t : ℝ} {z : ℂ} :=
    mem_iff_exists_turned (i' := i') (r := r) (t := t) (z := z) hε hd hq0 hq hζ hCζ
  have hP {x : ℝ × ℝ × ℂ} (hx : ‖x.2.2‖ < (T i').radius / 6) : ∀ᶠ y in 𝓝 x, endPolynomial (T i')
      (turnCoeff (k i') (T i').period i q ζ i') (ε * y.1) y.2 =
      (turnPolynomial (k i') (T i').period i q ζ i' (ε * y.1, y.2.1)).eval y.2.2 :=
    (h3 hx).mono fun y hy => endPolynomial_eq_eval hy.le
  have hq1 (j s t) (hj : i j = i') : ζ j (s, t + q j * (T i').period) = ζ j (s, t) := by
    rw [← hj, hq]
  refine isSectionAt_of_tube (q := (ε * s, p)) hd hp hT ?_ (g := fun x =>
    endPolynomial (T i') (turnCoeff (k i') (T i').period i q ζ i') (ε * x.1) x.2) ?_ ?_ ?_ ?_
  · filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually_const_lt
      (show s₀ < ε * (ε * s, T i' p).1 by rwa [hεε])] with x hx hxC
    have h4 := hC (ε * x.1) hx x.2
    rw [hεε] at h4
    exact h4 hxC
  · filter_upwards [h2 (x := (ε * s, p)) (by rwa [hεε]), h3 (x := (ε * s, p)) hp] with x hx hx'
    refine ⟨?_, (T i').extend_apply (fun t z => ?_) hx'⟩
    · have h4 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => x.2.2) x :=
        (contDiff_snd.comp contDiff_snd).contDiffAt
      refine (h4.pow _).add (((T i').contDiff_cutoff.contDiffAt.comp x
        (contDiffAt_const.mul h4)).smul (ContDiffAt.sum fun l _ => ?_))
      exact ((hc _ hx _ l).comp x ((contDiff_const.mul contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd)).contDiffAt).mul (h4.pow _)
    · simp only [endPolynomial, turnCoeff, turnPolynomial_add hq1]
  · filter_upwards [h2 (x := (ε * s, p)) (by rwa [hεε]), h3 (x := (ε * s, p)) hp] with x hx hx'
    rw [hC' hx hx']
    exact endPolynomial_eq_zero_iff (fun a ha => (h1 hx ha).le.trans (by linarith))
      (hc0 _ hx _ hx')
  · filter_upwards [h2 (x := (ε * s, p)) (by rwa [hεε]), h3 (x := (ε * s, p)) hp]
      with x hx hx' hxC
    obtain ⟨a, ha, h4⟩ := (hC' hx hx').1 hxC
    have h5 := h1 hx ha (t := x.2.1)
    rw [h4] at h5
    have h6 : Tendsto (fun z : ℂ => (x.1, x.2.1, z)) (𝓝 x.2.2) (𝓝 x) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    refine ⟨⟨_, ?_, ((turnPolynomial (k i') (T i').period i q ζ i' (ε * x.1, x.2.1)).hasDerivAt
      x.2.2).congr_of_eventuallyEq (h6.eventually (hP (h5.trans (by linarith))))⟩,
      fun y => turned (T i').period ζ a (ε * y.1, y.2),
      (contDiffAt_turned (x := (x.1, x.2.1)) (hζ' _ hx a.1)).differentiableAt (by simp), h4, ?_⟩
    · rw [← h4]
      refine eval_derivative_turnPolynomial_ne_zero (fun j j' t n hj hj' => ?_) ha fun hk' h7 => ?_
      · rw [← hj']
        exact hq' _ hx j j' t n hj
      · exact hk _ hxC i' x.2.1 hk' (by rw [← h7, h4])
    · filter_upwards [(continuous_const.mul continuous_fst).continuousAt.eventually_const_lt
        (show s₀ < ε * (x.1, x.2.1).1 from hx)] with y hy
      exact (hC' hy ((h1 hy ha).trans (by linarith))).2 ⟨a, ha, rfl⟩
  · intro t hk' ht
    have h4 : ‖((ε * s, t, 0) : ℝ × ℝ × ℂ).2.2‖ < (T i').radius / 6 := by
      simpa using (by linarith : 0 < (T i').radius / 6)
    refine ⟨fun x => ∏ a ∈ turns i q i', (x.2.2 - turned (T i').period ζ a (ε * x.1, x.2.1)),
      Finset.prod_ne_zero_iff.2 fun a ha h4 => ?_, ?_⟩
    · have h5 : turned (T i').period ζ a (ε * (ε * s), t) = 0 := by simpa using h4
      exact hk _ ((hC' (by rwa [hεε]) (by simpa)).2 ⟨a, ha, h5⟩) i' t hk' rfl
    · filter_upwards [h2 (x := (ε * s, t, 0)) (by rwa [hεε]), h3 h4, hP h4] with x hx hx' h5
      refine ⟨contDiffAt_prod fun a _ => (contDiff_snd.comp contDiff_snd).contDiffAt.sub
        (ContDiffAt.comp (g := fun x : ℝ × ℝ => turned (T i').period ζ a (ε * x.1, x.2)) x
          (contDiffAt_turned (x := (x.1, x.2.1)) (hζ' _ hx a.1))
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt), ?_⟩
      refine ((T i').extend_apply (fun t z => ?_) (hx'.trans (by linarith))).trans
        (congrArg _ (h5.trans ?_))
      · simp only [endPolynomial, turnCoeff, turnPolynomial_add hq1]
      · simp [turnPolynomial, eval_prod, mul_comm]

end Sheets

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}

/-- **Ends with many sheets** are roots of polynomials. -/
theorem exists_isPolynomialEnd (hε : ε ^ 2 = 1)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
    (hC : ∀ᶠ s in atTop, ∀ y, (ε * s, y) ∈ C → ∃ τ, IsSectionAt he u v T k C τ (ε * s, y))
    (hk : ∀ p ∈ C, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) (hq0 : ∀ j, 0 < q j)
    (hζ : ∀ j, ∃ δ > 0, HasDecay δ (ζ j))
    (hq : ∀ j s t, ζ j (s, t + q j * (T (i j)).period) = ζ j (s, t))
    (hq' : ∀ᶠ s in atTop, ∀ j j' t, ∀ n : ℤ, i j = i j' →
      ζ j (s, t) = ζ j' (s, t + n * (T (i j)).period) → j = j' ∧ (q j : ℤ) ∣ n)
    (hCζ : ∀ᶠ s in atTop, ∀ y, (ε * s, y) ∈ C ↔ ∃ j t, y = T (i j) (t, ζ j (s, t))) :
    ∃ c : (i' : ι) → Fin (k i' + ∑ j with i j = i', q j) → ℝ × ℝ → ℂ,
      IsPolynomialEnd he u v T k C ε c ∧ ∀ i' x z,
        z ^ (k i' + ∑ j with i j = i', q j) + ∑ l, c i' l x * z ^ (l : ℕ) =
          z ^ k i' * ∏ j with i j = i', ∏ n ∈ Finset.range (q j),
            (z - ζ j (x.1, x.2 + n * (T i').period)) := by
  have h1 : ∀ᶠ s in atTop, ∀ j t, ‖ζ j (s, t)‖ < (T (i j)).radius / 8 ∧
      ContDiffAt ℝ ∞ (ζ j) (s, t) := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, h⟩ := hζ j
    have h1 := (h.tendsto hδ).norm.eventually_lt_const
      (by simpa using (T (i j)).radius_pos : ‖(0 : ℂ)‖ < (T (i j)).radius / 8)
    exact (eventually_comap.1 (h1.and h.eventually_contDiffAt)).mono fun s hs t => hs (s, t) rfl
  have h2 (i' n) : ∃ δ > 0, HasDecay δ (turnCoeff (k i') (T i').period i q ζ i' n) := by
    refine exists_hasDecay_coeff (r := turned (T i').period ζ) (fun a _ => ?_) ?_
    · obtain ⟨δ, hδ, h⟩ := hζ a.1
      exact ⟨δ, hδ, h.comp (ψ := fun x => (x.1, x.2 + a.2 * (T i').period))
        ((hasDecay_const ((0, a.2 * (T i').period) : ℝ × ℝ)).congr (.of_forall fun x => by
          ext <;> simp))⟩
    · simp [turns, Finset.card_sigma]
  refine ⟨fun i' => turnCoeff (k i') (T i').period i q ζ i', ⟨h2, fun i' n s t => ?_, ?_,
    fun i' => ?_⟩, fun i' x z => ?_⟩
  · have h3 (j s t) (hj : i j = i') : ζ j (s, t + q j * (T i').period) = ζ j (s, t) := by
      rw [← hj, hq]
    rw [turnCoeff, turnCoeff, turnPolynomial_add h3]
  · filter_upwards [h1, hCζ] with s hs hs' y hy hy'
    obtain ⟨j, t, rfl⟩ := (hs' y).1 hy'
    exact hy (i j) ⟨_, (hs j t).1.trans (by linarith [(T (i j)).radius_pos]), rfl⟩
  · have h3 := eventually_comap.1 (eventually_all.2 fun n =>
      (h2 i' n).choose_spec.2.eventually_contDiffAt)
    obtain ⟨s₀, h4⟩ := eventually_atTop.1 (((((h1.and hq').and hCζ).and h3).and
      (eventually_norm_lt_of_endPolynomial_eq_zero (T := T i') (h2 i'))).and hC)
    filter_upwards [eventually_gt_atTop s₀] with s hs p hp
    exact isSectionAt_turnPolynomial hε hd hq0 hq (fun s hs j t => ((h4 s hs.le).1.1.1.1.1 j t).1)
      (fun s hs => (h4 s hs.le).1.1.1.2) (fun s hs => (h4 s hs.le).2) hk
      (fun s hs j t => ((h4 s hs.le).1.1.1.1.1 j t).2) (fun s hs => (h4 s hs.le).1.1.1.1.2) (hT i')
      (fun s hs t => (h4 s hs.le).1.1.2 (s, t) rfl) (fun s hs => (h4 s hs.le).1.2) hs hp
  · rw [← eval_turnPolynomial]
    simp [turnPolynomial, turns, turned, eval_prod, Finset.prod_sigma]

end SeibergWitten.VortexSurface
