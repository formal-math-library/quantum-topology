/-
Two polygons joined along a common edge.
-/
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc
import Mathlib.Data.Fintype.Option

/-!
# Merging polygons

Two different polygons with a common edge become one polygon: the two halves of a disc.  Repeating
this, a connected presentation becomes one with a single polygon and the same Euler number.

* `Surface.PolygonPresentation.exists_single`.
-/

open Set Metric
open scoped Real ComplexConjugate

namespace Surface

/-- An index modulo the number of sides determines the shift. -/
theorem eq_of_add_mod_eq {n c x y : ℕ} (hx : x < n) (hy : y < n) (h : (c + x) % n = (c + y) % n) :
    x = y :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' c h) hx hy

/-- Every index is a shift of a given one. -/
theorem exists_add_mod_eq {n : ℕ} (c : ℕ) {k : ℕ} (hk : k < n) : ∃ x < n, (c + x) % n = k := by
  have hi : Function.Injective fun x : Fin n =>
      (⟨(c + x) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) :=
    fun x y h => Fin.ext (eq_of_add_mod_eq x.2 y.2 (congrArg Fin.val h))
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hi) ⟨k, hk⟩
  exact ⟨x, x.2, congrArg Fin.val hx⟩

/-- The turn of the lower half disc onto the upper. -/
noncomputable def turnHalf (b : Bool) (z : ℂ) : ℂ :=
  if b then -z else conj z

/-- The turn is an involution. -/
theorem turnHalf_turnHalf (b : Bool) (z : ℂ) : turnHalf b (turnHalf b z) = z := by
  cases b <;> simp [turnHalf]

/-- The turn changes the sign of the height. -/
theorem im_turnHalf (b : Bool) (z : ℂ) : (turnHalf b z).im = -z.im := by
  cases b <;> simp [turnHalf]

/-- The turn keeps the norm. -/
theorem norm_turnHalf (b : Bool) (z : ℂ) : ‖turnHalf b z‖ = ‖z‖ := by
  cases b <;> simp [turnHalf]

/-- The turn is continuous. -/
theorem continuous_turnHalf (b : Bool) : Continuous (turnHalf b) := by
  cases b
  · exact Complex.continuous_conj.congr fun z => by simp [turnHalf]
  · exact continuous_neg.congr fun z => by simp [turnHalf]

/-- The turn on the diameter follows the turn of the parameters. -/
theorem turnHalf_diameter (b : Bool) (u : ℝ) :
    turnHalf b ((2 * u - 1 : ℝ) : ℂ) = ((2 * turnParam b u - 1 : ℝ) : ℂ) := by
  cases b
  · simp only [turnHalf, turnParam, Bool.false_eq_true, if_false, Complex.conj_ofReal]
  · simp [turnHalf, turnParam]; ring

/-- The turn of the lower half circle, in the times of the upper one. -/
theorem turnHalf_neg_rim {k : ℕ} (hk : k ≠ 0) (b : Bool) (u : ℝ) :
    turnHalf b (-rim (2 * k) u) = rim (2 * k) (if b then u else k - u) := by
  cases b
  · simp only [turnHalf, Bool.false_eq_true, if_false]
    rw [sub_eq_add_neg, rim_two_mul_add hk, map_neg]
    congr 1
    rw [rim, rim, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
    congr 2
    ring
  · simp [turnHalf]

/-- The height of an inner point of the half rim. -/
theorem im_rim_two_mul_pos {k : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) k) :
    0 < (rim (2 * k) t).im := by
  have hk' : (0 : ℝ) < k := by linarith [ht.1, ht.2]
  rw [im_rim]
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos ht.1) hk') ?_
  rw [div_lt_iff₀ hk']
  exact mul_lt_mul_of_pos_left ht.2 Real.pi_pos

/-- The disc whose rim runs through two half circles of given numbers of equal arcs. -/
theorem exists_twoArc_model {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) :
    ∃ f g : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧
      MapsTo f (closedBall 0 1) (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = z) ∧ (∀ w ∈ closedBall (0 : ℂ) 1, f (g w) = w) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ = 1 ↔ ‖z‖ = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) k, f (rim (k + l) t) = rim (2 * k) t) ∧
      ∀ u ∈ Icc (0 : ℝ) l, f (rim (k + l) (k + u)) = -rim (2 * l) u := by
  set γ : ℝ → ℂ := fun t => if t ≤ k then rim (2 * k) t else -rim (2 * l) (t - k) with hγdef
  have hhalf : ∀ {m : ℕ}, m ≠ 0 → rim (2 * m) m = -1 := fun {m} hm => by
    rw [← add_zero (m : ℝ), rim_two_mul_add hm, rim_zero]
  have hγc : Continuous γ := by
    refine Continuous.if_le (continuous_rim _) ((continuous_rim _).comp (by fun_prop)).neg
      continuous_id continuous_const ?_
    intro t ht
    obtain rfl : t = k := ht
    simp [hhalf hk, rim_zero]
  have hupper : ∀ t ∈ Icc (0 : ℝ) k, γ t = rim (2 * k) t := fun t ht => if_pos ht.2
  have hlower : ∀ u ∈ Icc (0 : ℝ) l, γ (k + u) = -rim (2 * l) u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · simp [hγdef, hhalf hk, rim_zero]
    · simp [hγdef, not_le.2 h]
  have hn : ((k + l : ℕ) : ℝ) = k + l := by push_cast; rfl
  have h0 : γ 0 = γ ((k + l : ℕ) : ℝ) := by
    rw [hn, hlower l ⟨Nat.cast_nonneg l, le_rfl⟩, hupper 0 ⟨le_rfl, Nat.cast_nonneg k⟩, hhalf hl,
      rim_zero, neg_neg]
  have himg : γ '' Icc (0 : ℝ) ((k + l : ℕ) : ℝ) = frontier (closedBall (0 : ℂ) 1) := by
    rw [frontier_closedBall (0 : ℂ) one_ne_zero]
    ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [hγdef]
      split <;> simp
    · intro hz
      rcases le_total 0 z.im with h | h
      · obtain ⟨t, ht, rfl⟩ := exists_rim_two_mul_eq hk hz h
        exact ⟨t, ⟨ht.1, by rw [hn]; linarith [ht.2, Nat.cast_nonneg (α := ℝ) l]⟩, hupper t ht⟩
      · obtain ⟨u, hu, hu'⟩ := exists_rim_two_mul_eq hl (z := -z) (by simpa using hz)
          (by simpa using h)
        refine ⟨k + u, ⟨add_nonneg (Nat.cast_nonneg k) hu.1, by rw [hn]; linarith [hu.2]⟩, ?_⟩
        rw [hlower u hu, hu', neg_neg]
  have hinj : InjOn γ (Ico (0 : ℝ) ((k + l : ℕ) : ℝ)) := by
    have main : ∀ {t u : ℝ}, t ∈ Icc (0 : ℝ) k → u ∈ Ioo (0 : ℝ) l →
        rim (2 * k) t ≠ -rim (2 * l) u := fun {t u} ht hu h => by
      have h1 := im_rim_two_mul hk ht
      rw [h, Complex.neg_im] at h1
      linarith [im_rim_two_mul_pos hu]
    have one : ∀ {m : ℕ}, m ≠ 0 → ∀ {t u : ℝ}, t ∈ Icc (0 : ℝ) m → u ∈ Icc (0 : ℝ) m →
        rim (2 * m) t = rim (2 * m) u → t = u := fun {m} hm {t u} ht hu h => by
      obtain ⟨q, hq⟩ := (rim_eq_rim_iff (by omega)).1 h
      push_cast at hq
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      rcases lt_trichotomy q 0 with h0 | h0 | h0
      · have : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
        nlinarith [ht.1, hu.2]
      · simpa [h0] using hq
      · have : (1 : ℝ) ≤ q := by exact_mod_cast h0
        nlinarith [hu.1, ht.2]
    intro t ht u hu h
    rw [hn] at ht hu
    simp only [hγdef] at h
    by_cases htk : t ≤ k <;> by_cases huk : u ≤ k
    · simp only [htk, huk, if_true] at h
      exact one hk ⟨ht.1, htk⟩ ⟨hu.1, huk⟩ h
    · simp only [htk, huk, if_true, if_false] at h
      exact (main ⟨ht.1, htk⟩ ⟨by linarith, by linarith [hu.2]⟩ h).elim
    · simp only [htk, huk, if_true, if_false] at h
      exact (main ⟨hu.1, huk⟩ ⟨by linarith, by linarith [ht.2]⟩ h.symm).elim
    · simp only [htk, huk, if_false, neg_inj] at h
      linarith [one hl ⟨by linarith, by linarith [ht.2]⟩ ⟨by linarith, by linarith [hu.2]⟩ h]
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, by simp [interior_closedBall (0 : ℂ) one_ne_zero]⟩ (n := k + l) (by omega)
    hγc.continuousOn h0 hinj himg
  refine ⟨f, g, hf, hfm, hgm, hgf, hfg, fun z hz => ?_, fun t ht => ?_, fun u hu => ?_⟩
  · rw [← hfr z hz, frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]
  · rw [hft t ⟨ht.1, by rw [hn]; linarith [ht.2, Nat.cast_nonneg (α := ℝ) l]⟩, hupper t ht]
  · rw [hft _ ⟨add_nonneg (Nat.cast_nonneg k) hu.1, by rw [hn]; linarith [hu.2]⟩, hlower u hu]

namespace PolygonPresentation

variable {X : Type*} [TopologicalSpace X] {ι : Type} [Fintype ι] (P : PolygonPresentation X ι)

/-- The number of sides of all polygons. -/
theorem card_side : Fintype.card P.Side = ∑ i, P.sides i := by
  simp [Side]

/-- Two polygons with a common edge are joined into one. -/
theorem exists_merge (a : P.Side) (hab : (P.partner a).1 ≠ a.1) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : PolygonPresentation X κ),
      Fintype.card κ + 1 = Fintype.card ι ∧ Q.eulerNumber = P.eulerNumber ∧
        (P.IsConnected → Q.IsConnected) := by
  classical
  set b := P.partner a with hb
  set n₁ := P.sides a.1 with hn₁
  set n₂ := P.sides b.1 with hn₂
  obtain ⟨k₁, hk₁⟩ : ∃ k, n₁ = k + 1 := ⟨n₁ - 1, by have := P.two_le a.1; omega⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, n₂ = k + 1 := ⟨n₂ - 1, by have := P.two_le b.1; omega⟩
  have hk₁0 : k₁ ≠ 0 := by have := P.two_le a.1; omega
  have hk₂0 : k₂ ≠ 0 := by have := P.two_le b.1; omega
  set fl := P.flipped a with hfl
  obtain ⟨f₁, g₁, -, hf₁m, hg₁, hg₁m, hgf₁, hfg₁, hfr₁, hft₁⟩ :=
    exists_upperHalfDisc_model hk₁0 one_ne_zero (n := n₁) hk₁ ((a.2 : ℕ) + 1 : ℝ)
  obtain ⟨f₂, g₂, -, hf₂m, hg₂, hg₂m, hgf₂, hfg₂, hfr₂, hft₂⟩ :=
    exists_upperHalfDisc_model hk₂0 one_ne_zero (n := n₂) hk₂ ((b.2 : ℕ) + 1 : ℝ)
  obtain ⟨F, G, hF, hFm, hGm, hGF, hFG, hFr, hF₁, hF₂⟩ := exists_twoArc_model hk₁0 hk₂0
  set m : ℂ → X := fun z =>
    if 0 ≤ z.im then P.map a.1 (g₁ z) else P.map b.1 (g₂ (turnHalf fl z)) with hm
  have hin₁ : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → 0 ≤ z.im → z ∈ upperHalfDisc := fun h h' => ⟨h, h'⟩
  have hin₂ : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z.im ≤ 0 → turnHalf fl z ∈ upperHalfDisc :=
    fun {z} h h' => ⟨by simpa [mem_closedBall_zero_iff, norm_turnHalf] using h,
      by simpa [im_turnHalf] using h'⟩
  -- the diameter carries the two sides
  have hdia₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      g₁ ((2 * u - 1 : ℝ) : ℂ) = rim n₁ ((a.2 : ℕ) + u) := fun u hu => by
    have h := hft₁ (k₁ + u) ⟨add_nonneg (Nat.cast_nonneg k₁) hu.1, by rw [hk₁]; push_cast; linarith [hu.2]⟩
    rw [semiLoop_of_le hk₁0 1 (by linarith [hu.1]), Nat.cast_one, div_one, add_sub_cancel_left] at h
    rw [← h, hgf₁ _ (rim_mem_closedBall _ _)]
    exact (rim_eq_rim_iff (by omega)).2 ⟨1, by rw [hk₁]; push_cast; ring⟩
  have hdia₂ : ∀ u ∈ Icc (0 : ℝ) 1,
      g₂ ((2 * u - 1 : ℝ) : ℂ) = rim n₂ ((b.2 : ℕ) + u) := fun u hu => by
    have h := hft₂ (k₂ + u) ⟨add_nonneg (Nat.cast_nonneg k₂) hu.1, by rw [hk₂]; push_cast; linarith [hu.2]⟩
    rw [semiLoop_of_le hk₂0 1 (by linarith [hu.1]), Nat.cast_one, div_one, add_sub_cancel_left] at h
    rw [← h, hgf₂ _ (rim_mem_closedBall _ _)]
    exact (rim_eq_rim_iff (by omega)).2 ⟨1, by rw [hk₂]; push_cast; ring⟩
  have hreal : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z.im = 0 →
      ∃ u ∈ Icc (0 : ℝ) 1, z = ((2 * u - 1 : ℝ) : ℂ) ∧ (‖z‖ < 1 → u ∈ Ioo (0 : ℝ) 1) := by
    intro z hz h0
    have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
    have hn : ‖z‖ = |z.re| := by rw [hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [mem_closedBall_zero_iff, hn, abs_le] at hz
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
    · rw [show 2 * ((z.re + 1) / 2) - 1 = z.re by ring]
      exact hre
    · rw [hn, abs_lt] at h
      exact ⟨by linarith, by linarith⟩
  have hseam : ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 →
      P.map a.1 (g₁ z) = P.map b.1 (g₂ (turnHalf fl z)) := fun z hz h0 => by
    obtain ⟨u, hu, rfl, -⟩ := hreal hz h0
    rw [turnHalf_diameter, hdia₁ u hu, hdia₂ _ (turnParam_mem_Icc.2 hu)]
    exact P.point_partner a hu
  have hmu : ∀ {z : ℂ}, 0 ≤ z.im → m z = P.map a.1 (g₁ z) := fun h => if_pos h
  have hml : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → z.im ≤ 0 →
      m z = P.map b.1 (g₂ (turnHalf fl z)) := fun {z} hz h => by
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [hmu h0.ge, hseam z hz h0]
    · exact if_neg (not_le.2 h0)
  have hmc : ContinuousOn m (closedBall 0 1) := by
    have hU : ContinuousOn m (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im}) :=
      ((P.continuousOn a.1).comp hg₁ hg₁m).congr fun z hz => hmu hz.2
    have hL : ContinuousOn m (closedBall (0 : ℂ) 1 ∩ {z | z.im ≤ 0}) :=
      ((P.continuousOn b.1).comp (hg₂.comp (continuous_turnHalf fl).continuousOn
        fun z hz => hin₂ hz.1 hz.2) fun z hz => hg₂m (hin₂ hz.1 hz.2)).congr
          fun z hz => hml hz.1 hz.2
    refine (hU.union_of_isClosed hL
      (isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
      (isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const))).mono
      fun z hz => ?_
    rcases le_total 0 z.im with h | h
    exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]
  -- the new polygons
  let κ : Type := Option {x : ι // x ≠ a.1 ∧ x ≠ b.1}
  let _ : Fintype {x : ι // x ≠ a.1 ∧ x ≠ b.1} := Fintype.ofFinite _
  let _ : Fintype κ := inferInstanceAs (Fintype (Option {x : ι // x ≠ a.1 ∧ x ≠ b.1}))
  let sides' : κ → ℕ := fun x => x.elim (k₁ + k₂) fun y => P.sides y.1
  let map' : κ → ℂ → X := fun x => x.elim (fun w => m (F w)) fun y => P.map y.1
  have two_le' : ∀ x, 2 ≤ sides' x := by
    rintro (_ | y)
    · change 2 ≤ k₁ + k₂; omega
    · exact P.two_le y.1
  let low : ℕ → ℕ := fun l => if fl then l else k₂ - 1 - l
  have hlow : ∀ l < k₂, low l < k₂ ∧ low (low l) = l := fun l hl => by
    rcases Bool.eq_false_or_eq_true fl with h | h <;> simp [low, h] <;> omega
  let σ₀ : (Σ x, Fin (sides' x)) → P.Side := fun s => match s with
    | ⟨none, l⟩ => if (l : ℕ) < k₁
        then ⟨a.1, ⟨((a.2 : ℕ) + 1 + l) % n₁, Nat.mod_lt _ (by omega)⟩⟩
        else ⟨b.1, ⟨((b.2 : ℕ) + 1 + low (l - k₁)) % n₂, Nat.mod_lt _ (by omega)⟩⟩
    | ⟨some y, l⟩ => ⟨y.1, l⟩
  let ε : (Σ x, Fin (sides' x)) → Bool := fun s => match s with
    | ⟨none, l⟩ => if (l : ℕ) < k₁ then false else !fl
    | ⟨some _, _⟩ => false
  have hinjσ : Function.Injective σ₀ := by
    rintro ⟨_ | y, l⟩ ⟨_ | y', l'⟩ h
    · simp only [σ₀] at h
      have hl : (l : ℕ) < k₁ + k₂ := l.2
      have hl' : (l' : ℕ) < k₁ + k₂ := l'.2
      refine congrArg (Sigma.mk none) (Fin.ext ?_)
      split_ifs at h with h1 h2 h2
      · exact eq_of_add_mod_eq (c := (a.2 : ℕ) + 1) (n := n₁) (by omega) (by omega)
          (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
      · exact (hab (Sigma.mk.inj h).1.symm).elim
      · exact (hab (Sigma.mk.inj h).1).elim
      · have h' := eq_of_add_mod_eq (c := (b.2 : ℕ) + 1) (n := n₂)
          (x := low (l - k₁)) (y := low (l' - k₁))
          (by have := (hlow (l - k₁) (by omega)).1; omega)
          (by have := (hlow (l' - k₁) (by omega)).1; omega)
          (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
        have h3 := (hlow (l - k₁) (by omega)).2
        rw [h', (hlow (l' - k₁) (by omega)).2] at h3
        omega
    · simp only [σ₀] at h
      split_ifs at h
      · exact (y'.2.1 (congrArg Sigma.fst h).symm).elim
      · exact (y'.2.2 (congrArg Sigma.fst h).symm).elim
    · simp only [σ₀] at h
      split_ifs at h
      · exact (y.2.1 (congrArg Sigma.fst h)).elim
      · exact (y.2.2 (congrArg Sigma.fst h)).elim
    · simp only [σ₀] at h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      obtain rfl := Subtype.ext h1
      rw [eq_of_heq h2]
  let σ : (Σ x, Fin (sides' x)) ↪ P.Side := ⟨σ₀, hinjσ⟩
  have hne : ∀ s, σ s ≠ a ∧ σ s ≠ b := by
    have wrap : ∀ {n c x : ℕ}, c < n → x + 1 < n → (c + 1 + x) % n ≠ c := fun {n c x} hc hx h => by
      have := eq_of_add_mod_eq (c := c) (n := n) (x := 1 + x) (y := 0) (by omega) (by omega)
        (by rw [← add_assoc, h, add_zero, Nat.mod_eq_of_lt hc])
      omega
    rintro ⟨_ | y, l⟩
    · simp only [σ, Function.Embedding.coeFn_mk, σ₀]
      have hl : (l : ℕ) < k₁ + k₂ := l.2
      split_ifs with h1
      · refine ⟨fun h => wrap a.2.2 (x := l) (by omega) ?_, fun h => hab (congrArg (fun q : P.Side => q.1) h :).symm⟩
        exact congrArg (fun s : P.Side => (s.2 : ℕ)) h
      · refine ⟨fun h => hab (congrArg (fun q : P.Side => q.1) h :), fun h => wrap b.2.2 (x := low (l - k₁))
          (by have := (hlow (l - k₁) (by omega)).1; omega) ?_⟩
        exact congrArg (fun s : P.Side => (s.2 : ℕ)) h
    · exact ⟨fun h => y.2.1 (congrArg Sigma.fst h), fun h => y.2.2 (congrArg Sigma.fst h)⟩
  have hrange : ∀ s : P.Side, s ≠ a → s ≠ b → ∃ r, σ r = s := by
    rintro ⟨i, k⟩ hsa hsb
    by_cases hi : i = a.1
    · subst hi
      obtain ⟨x, hx, hxk⟩ := exists_add_mod_eq ((a.2 : ℕ) + 1) k.2
      have hx1 : x < k₁ := by
        by_contra hh
        refine hsa (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
        rw [← hxk, show x = k₁ by omega, show (a.2 : ℕ) + 1 + k₁ = a.2 + P.sides a.1 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.2.2]
      refine ⟨⟨none, ⟨x, by change x < k₁ + k₂; omega⟩⟩, ?_⟩
      simp only [σ, Function.Embedding.coeFn_mk, σ₀, hx1, if_true]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hxk))
    · by_cases hj : i = b.1
      · subst hj
        obtain ⟨x, hx, hxk⟩ := exists_add_mod_eq ((b.2 : ℕ) + 1) k.2
        have hx1 : x < k₂ := by
          by_contra hh
          refine hsb (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))
          rw [← hxk, show x = k₂ by omega, show (b.2 : ℕ) + 1 + k₂ = b.2 + P.sides b.1 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt b.2.2]
        have := (hlow x hx1).1
        refine ⟨⟨none, ⟨k₁ + low x, by change k₁ + low x < k₁ + k₂; omega⟩⟩, ?_⟩
        simp only [σ, Function.Embedding.coeFn_mk, σ₀, show ¬(k₁ + low x < k₁) by omega, if_false, Nat.add_sub_cancel_left]
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        rw [← hxk]
        simp only [(hlow x hx1).2]
        rfl
      · exact ⟨⟨some ⟨i, hi, hj⟩, k⟩, rfl⟩
  have hσ : ∀ s, ∃ r, σ r = P.partner (σ s) := fun s =>
    hrange _ (fun h => (hne s).2 (by rw [hb, ← h, P.partner_partner]))
      (fun h => (hne s).1 (by
        have := congrArg P.partner h
        rwa [P.partner_partner, hb, P.partner_partner] at this))
  have hpoint : ∀ s : Σ x, Fin (sides' x), ∀ t ∈ Icc (0 : ℝ) 1,
      map' s.1 (rim (sides' s.1) (s.2 + t)) = P.point (σ s) (turnParam (ε s) t) := by
    rintro ⟨_ | y, l⟩ t ht
    · change m (F (rim (k₁ + k₂) ((l : ℕ) + t))) = _
      have hl : (l : ℕ) < k₁ + k₂ := l.2
      by_cases h1 : (l : ℕ) < k₁
      · rw [show σ ⟨none, l⟩ = ⟨a.1, ⟨((a.2 : ℕ) + 1 + l) % n₁, Nat.mod_lt _ (by omega)⟩⟩ from
            if_pos h1, show ε ⟨none, l⟩ = false from if_pos h1, point]
        have hl1 : ((l : ℕ) : ℝ) + 1 ≤ k₁ := by exact_mod_cast h1
        have hT : (l : ℝ) + t ∈ Icc (0 : ℝ) k₁ :=
          ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩
        rw [hF₁ _ hT, hmu (im_rim_two_mul hk₁0 hT)]
        have h := hft₁ ((l : ℕ) + t) ⟨hT.1, by rw [hk₁]; push_cast; linarith [hT.2]⟩
        rw [semiLoop, if_pos hT.2] at h
        rw [← h, hgf₁ _ (rim_mem_closedBall _ _)]
        change P.map a.1 _ = P.map a.1 (rim n₁ _)
        congr 1
        simp only [turnParam, Bool.false_eq_true, if_false]
        rw [rim_mod_add (by omega)]
        push_cast
        ring_nf
      · rw [show σ ⟨none, l⟩ =
            ⟨b.1, ⟨((b.2 : ℕ) + 1 + low (l - k₁)) % n₂, Nat.mod_lt _ (by omega)⟩⟩ from if_neg h1,
          show ε ⟨none, l⟩ = !fl from if_neg h1, point]
        obtain ⟨q, hq⟩ : ∃ q, (l : ℕ) = k₁ + q := ⟨l - k₁, by omega⟩
        have hq2 : ((q : ℕ) : ℝ) + 1 ≤ k₂ := by exact_mod_cast (show q + 1 ≤ k₂ by omega)
        have hu : (q : ℝ) + t ∈ Icc (0 : ℝ) k₂ :=
          ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by linarith [ht.2]⟩
        simp only [hq]
        rw [Nat.cast_add, add_assoc, hF₂ _ hu]
        have hmem : -rim (2 * k₂) ((q : ℝ) + t) ∈ closedBall (0 : ℂ) 1 := by simp
        rw [hml hmem (by simpa using im_rim_two_mul hk₂0 hu), turnHalf_neg_rim hk₂0]
        set U : ℝ := (low q : ℕ) + turnParam (!fl) t with hUdef
        have hU : (if fl then (q : ℝ) + t else k₂ - ((q : ℝ) + t)) = U := by
          simp only [hUdef, low, turnParam]
          cases fl
          · simp [Nat.cast_sub (show q ≤ k₂ - 1 by omega), Nat.cast_sub (show 1 ≤ k₂ by omega)]
            ring
          · simp
        have hlq : ((low q : ℕ) : ℝ) + 1 ≤ k₂ := by
          exact_mod_cast (hlow q (by omega)).1
        have htp := turnParam_mem_Icc (b := !fl).2 ht
        have hUm : U ∈ Icc (0 : ℝ) k₂ :=
          ⟨add_nonneg (Nat.cast_nonneg _) htp.1, by rw [hUdef]; linarith [htp.2]⟩
        have h := hft₂ U ⟨hUm.1, by rw [hk₂]; push_cast; linarith [hUm.2]⟩
        rw [semiLoop, if_pos hUm.2] at h
        rw [hU, ← h, hgf₂ _ (rim_mem_closedBall _ _)]
        change P.map b.1 _ = P.map b.1 (rim n₂ _)
        congr 1
        rw [Nat.add_sub_cancel_left, rim_mod_add (by omega), hUdef]
        push_cast
        ring_nf
    · change P.map y.1 _ = P.map y.1 _
      congr 2
  -- points of the new disc in the old ones
  have hcase : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ q, ∀ v ∈ closedBall (0 : ℂ) 1, ‖z‖ < 1 →
      P.map q v = m z → (q = a.1 ∧ 0 ≤ z.im ∧ v = g₁ z) ∨
        (q = b.1 ∧ z.im ≤ 0 ∧ v = g₂ (turnHalf fl z)) := by
    intro z hz q v hv hz1 he
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [hml hz h.le] at he
      have hw := hin₂ hz h.le
      have hlt : ‖g₂ (turnHalf fl z)‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hg₂m hw)) fun h1 => ?_
        rw [← hfr₂ _ (hg₂m hw), hfg₂ _ hw, mem_frontier_upperHalfDisc, norm_turnHalf, im_turnHalf] at h1
        rcases h1.2 with h2 | h2 <;> linarith
      obtain ⟨h1, h2⟩ := P.interior_inj b.1 _ (mem_ball_zero_iff.2 hlt) q v hv he
      exact Or.inr ⟨h1, h.le, h2⟩
    · obtain ⟨u, hu, rfl, hu'⟩ := hreal hz h
      rw [hmu h.ge, hdia₁ u hu] at he
      rcases P.side_inj a u (hu' hz1) q v hv he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h.ge, by rw [hdia₁ u hu]; exact h2⟩
      · exact Or.inr ⟨h1, h.le, by
          rw [turnHalf_diameter, hdia₂ _ (turnParam_mem_Icc.2 hu)]; exact h2⟩
    · rw [hmu h.le] at he
      have hw := hin₁ hz h.le
      have hlt : ‖g₁ z‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hg₁m hw)) fun h1 => ?_
        rw [← hfr₁ _ (hg₁m hw), hfg₁ _ hw, mem_frontier_upperHalfDisc] at h1
        rcases h1.2 with h2 | h2 <;> linarith
      obtain ⟨h1, h2⟩ := P.interior_inj a.1 _ (mem_ball_zero_iff.2 hlt) q v hv he
      exact Or.inl ⟨h1, h.le, h2⟩
  have hF1 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ‖F w‖ < 1 := fun {w} hw =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hFm (ball_subset_closedBall hw))) fun h =>
      (mem_ball_zero_iff.1 hw).ne ((hFr w (ball_subset_closedBall hw)).1 h)
  have hold : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ q v, v ∈ closedBall (0 : ℂ) 1 ∧ P.map q v = m z ∧
      ((q = a.1 ∧ 0 ≤ z.im ∧ v = g₁ z) ∨ (q = b.1 ∧ z.im ≤ 0 ∧ v = g₂ (turnHalf fl z))) := by
    intro z hz
    rcases le_total 0 z.im with h | h
    · exact ⟨a.1, g₁ z, hg₁m (hin₁ hz h), (hmu h).symm, Or.inl ⟨rfl, h, rfl⟩⟩
    · exact ⟨b.1, g₂ (turnHalf fl z), hg₂m (hin₂ hz h), (hml hz h).symm, Or.inr ⟨rfl, h, rfl⟩⟩
  have interior' : ∀ x, ∀ z ∈ ball (0 : ℂ) 1, ∀ y, ∀ w ∈ closedBall (0 : ℂ) 1,
      map' y w = map' x z → y = x ∧ w = z := by
    rintro (_ | x) z hz (_ | y) w hw he
    · refine ⟨rfl, ?_⟩
      change m (F w) = m (F z) at he
      obtain ⟨q, v, hv, hq, hqv⟩ := hold _ (hFm hw)
      have hzD := hFm (ball_subset_closedBall hz)
      have h' := hcase _ hzD q v hv (hF1 hz) (hq.trans he)
      have key : F w = F z := by
        rcases hqv with ⟨rfl, hw', rfl⟩ | ⟨rfl, hw', rfl⟩
        · rcases h' with ⟨-, hz', hh⟩ | ⟨hh, -, -⟩
          · rw [← hfg₁ _ (hin₁ (hFm hw) hw'), hh, hfg₁ _ (hin₁ hzD hz')]
          · exact (hab hh.symm).elim
        · rcases h' with ⟨hh, -, -⟩ | ⟨-, hz', hh⟩
          · exact (hab hh).elim
          · have := congrArg f₂ hh
            rw [hfg₂ _ (hin₂ (hFm hw) hw'), hfg₂ _ (hin₂ hzD hz')] at this
            rw [← turnHalf_turnHalf fl (F w), this, turnHalf_turnHalf]
      rw [← hGF w hw, key, hGF z (ball_subset_closedBall hz)]
    · exfalso
      rcases hcase _ (hFm (ball_subset_closedBall hz)) y.1 w hw (hF1 hz) he with h | h
      exacts [y.2.1 h.1, y.2.2 h.1]
    · exfalso
      obtain ⟨q, v, hv, hq, hqv⟩ := hold _ (hFm hw)
      have := P.interior_inj x.1 z hz q v hv (hq.trans he)
      rcases hqv with h | h
      exacts [x.2.1 (this.1.symm.trans h.1), x.2.2 (this.1.symm.trans h.1)]
    · obtain ⟨h1, h2⟩ := P.interior_inj x.1 z hz y.1 w hw he
      exact ⟨by rw [Subtype.ext h1], h2⟩
  have cover' : ∀ p, ∃ x, ∃ z ∈ closedBall (0 : ℂ) 1, map' x z = p := by
    intro p
    obtain ⟨i, w, hw, rfl⟩ := P.cover p
    by_cases hi : i = a.1
    · subst hi
      refine ⟨none, G (f₁ w), hGm (hf₁m hw).1, ?_⟩
      change m (F (G (f₁ w))) = _
      rw [hFG _ (hf₁m hw).1, hmu (hf₁m hw).2, hgf₁ w hw]
    · by_cases hj : i = b.1
      · subst hj
        have hmem : turnHalf fl (f₂ w) ∈ closedBall (0 : ℂ) 1 := by
          simpa [mem_closedBall_zero_iff, norm_turnHalf] using (hf₂m hw).1
        refine ⟨none, G (turnHalf fl (f₂ w)), hGm hmem, ?_⟩
        change m (F (G _)) = _
        rw [hFG _ hmem, hml hmem (by rw [im_turnHalf]; exact neg_nonpos.2 (hf₂m hw).2),
          turnHalf_turnHalf, hgf₂ w hw]
      · exact ⟨some ⟨i, hi, hj⟩, w, hw, rfl⟩
  have cont' : ∀ x, ContinuousOn (map' x) (closedBall 0 1) := by
    rintro (_ | y)
    · exact hmc.comp hF hFm
    · exact P.continuousOn y.1
  refine ⟨κ, inferInstance, P.transfer sides' two_le' map' cont' cover' interior' σ ε hσ hpoint,
    ?_, ?_, ?_⟩
  · have hc : Fintype.card {x : ι // x ≠ a.1 ∧ x ≠ b.1} + 2 = Fintype.card ι := by
      rw [Fintype.card_subtype, ← Finset.card_univ (α := ι),
        ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {a.1, b.1}),
        Finset.card_pair hab.symm]
      congr 2
      ext x
      simp
    change Fintype.card (Option _) + 1 = _
    rw [Fintype.card_option]
    omega
  · have hV : (P.transfer sides' two_le' map' cont' cover' interior' σ ε hσ hpoint).vertexSet =
        P.vertexSet := by
      rw [transfer_vertexSet]
      ext x
      constructor
      · rintro ⟨s, rfl | rfl⟩
        exacts [P.point_zero_mem _, P.point_one_mem _]
      · rintro ⟨s, rfl⟩
        by_cases hs : s = a ∨ s = b
        · obtain ⟨i, k⟩ := s
          have hn : 0 < P.sides i := by have := P.two_le i; omega
          obtain ⟨k', hk', hkk⟩ := exists_add_mod_eq 1 k.2
          set s' : P.Side := ⟨i, ⟨k', hk'⟩⟩
          have hnext : P.next s' = ⟨i, k⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext (by rw [← hkk, add_comm 1 k']; rfl)))
          have h' : s' ≠ a ∧ s' ≠ b := by
            rcases hs with hs | hs
            · exact ⟨fun h => P.next_ne s' (hnext.trans (hs.trans h.symm)),
                fun h => hab ((congrArg (fun q : P.Side => q.1) h).symm.trans
                  (congrArg (fun q : P.Side => q.1) hs :))⟩
            · exact ⟨fun h => hab ((congrArg (fun q : P.Side => q.1) hs).symm.trans
                  (congrArg (fun q : P.Side => q.1) h :)),
                fun h => P.next_ne s' (hnext.trans (hs.trans h.symm))⟩
          obtain ⟨r, hr⟩ := hrange s' h'.1 h'.2
          exact ⟨r, Or.inr (by rw [hr, P.point_one, hnext])⟩
        · obtain ⟨r, hr⟩ := hrange s (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))
          exact ⟨r, Or.inl (by rw [hr])⟩
    have hS : ∑ x, sides' x + 2 = ∑ i, P.sides i := by
      rw [← P.card_side, show ∑ x, sides' x = Fintype.card (Σ x, Fin (sides' x)) by simp,
        ← Finset.card_univ (α := P.Side),
        ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {a, b}),
        Finset.card_pair (fun h => P.partner_ne a h.symm)]
      congr 1
      rw [← Finset.card_univ, ← Finset.card_map σ]
      congr 1
      ext s
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨r, hr⟩ => hr ▸ hne r, fun h => hrange s h.1 h.2⟩
    have hc : Fintype.card κ + 1 = Fintype.card ι := by
      have hc : Fintype.card {x : ι // x ≠ a.1 ∧ x ≠ b.1} + 2 = Fintype.card ι := by
        rw [Fintype.card_subtype, ← Finset.card_univ (α := ι),
          ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ {a.1, b.1}),
          Finset.card_pair hab.symm]
        congr 2
        ext x
        simp
      change Fintype.card (Option _) + 1 = _
      rw [Fintype.card_option]
      omega
    simp only [eulerNumber, hV]
    change (P.vertexSet.ncard : ℤ) - ((∑ x, sides' x : ℕ) : ℤ) / 2 + _ = _
    rw [← hS, ← hc]
    push_cast
    omega
  · rintro ⟨-, hP⟩
    refine ⟨⟨none⟩, ?_⟩
    let pr : ι → κ := fun i => if h : i ≠ a.1 ∧ i ≠ b.1 then some ⟨i, h⟩ else none
    have hσ1 : ∀ r, pr (σ r).1 = r.1 := by
      rintro ⟨_ | y, l⟩
      · simp only [σ, Function.Embedding.coeFn_mk, σ₀, pr]
        split_ifs with h1 h2 h3
        · exact (h2.1 rfl).elim
        · rfl
        · exact (h3.2 rfl).elim
        · rfl
      · exact dif_pos y.2
    have hstep : ∀ i j, P.Adjacent i j → Relation.ReflTransGen
        (P.transfer sides' two_le' map' cont' cover' interior' σ ε hσ hpoint).Adjacent
        (pr i) (pr j) := by
      rintro _ _ ⟨s, rfl, rfl⟩
      by_cases hs : s = a ∨ s = b
      · have e1 : pr a.1 = none := dif_neg (fun h => h.1 rfl)
        have e2 : pr b.1 = none := dif_neg (fun h => h.2 rfl)
        rcases hs with rfl | rfl
        · rw [← hb, e1, e2]
        · rw [hb, P.partner_partner, ← hb, e1, e2]
      · obtain ⟨r, hr⟩ := hrange s (fun h => hs (Or.inl h)) (fun h => hs (Or.inr h))
        refine .single ⟨r, by rw [← hr, hσ1], ?_⟩
        rw [← hr, ← transfer_partner sides' two_le' map' cont' cover' interior' σ ε hσ hpoint r]
        exact (hσ1 _).symm
    intro x y
    have hpr : ∀ x, ∃ i, pr i = x := by
      rintro (_ | y)
      · exact ⟨a.1, dif_neg fun h => h.1 rfl⟩
      · exact ⟨y.1, dif_pos y.2⟩
    obtain ⟨i, rfl⟩ := hpr x
    obtain ⟨j, rfl⟩ := hpr y
    induction hP i j with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (hstep _ _ h)

/-- A connected presentation gives one by a single polygon with the same Euler number. -/
theorem exists_single (hP : P.IsConnected) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : PolygonPresentation X κ),
      Fintype.card κ = 1 ∧ Q.eulerNumber = P.eulerNumber := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ N ih =>
    by_cases h1 : Fintype.card ι = 1
    · exact ⟨ι, inferInstance, P, h1, rfl⟩
    obtain ⟨i⟩ := hP.1
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card ι by omega) i
    obtain ⟨s, hs⟩ : ∃ s : P.Side, (P.partner s).1 ≠ s.1 := by
      by_contra hh
      push Not at hh
      have key : ∀ q, Relation.ReflTransGen P.Adjacent i q → q = i := fun q hq => by
        induction hq with
        | refl => rfl
        | tail _ h ih' =>
          obtain ⟨r, rfl, rfl⟩ := h
          rw [hh r]
          exact ih'
      exact hj (key j (hP.2 i j))
    obtain ⟨κ, _, Q, hc, hχ, hconn⟩ := P.exists_merge s hs
    obtain ⟨κ', inst, R, hR, hRχ⟩ := ih _ (by omega) Q (hconn hP) rfl
    exact ⟨κ', inst, R, hR, hRχ.trans hχ⟩

end PolygonPresentation

end Surface
