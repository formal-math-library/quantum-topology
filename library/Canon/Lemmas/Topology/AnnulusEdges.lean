/-
A homeomorphism of the closed annulus preserves its boundary and has degree one or minus one.
-/
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The boundary circles of an embedded annulus

The closed annulus is `Circle × [-1, 1]`.  A continuous self-map `h` of the annulus with a
continuous inverse `h'` maps the two boundary circles `t = 1`, `t = -1` onto the two boundary
circles, in some order, and along both of them it winds the circle once, in the same direction.
In coordinates: there are a sign `τ`, a degree `d = ±1` and continuous functions `θp`, `θm` on the
line with `θ (s + 1) = θ s + d` such that `h (exp (2πis), ±1) = (exp (2πi θ± s), ±τ)`
(`AnnulusCore.exists_boundary_lifts`).

So the two edges of an embedded annulus, given only as a set, are determined as curves up to
reparametrisation and a common change of direction.

The self-map is lifted to a map `(S, T)` of the strip `ℝ × [-1, 1]`
(`AnnulusCore.exists_strip_lift`).  The lift of a homeomorphism is injective, so by invariance of
domain it maps the open strip into the open strip; hence boundary points go to boundary points.
-/

open Set Topology

noncomputable section

namespace AnnulusCore

/-- The point `t` of the line pushed into the interval `[-1, 1]`. -/
def clamp (t : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1 : ℝ) 1 (by norm_num) t

/-- Pushing into the interval `[-1, 1]` is continuous. -/
theorem continuous_clamp : Continuous clamp :=
  continuous_projIcc (h := show (-1 : ℝ) ≤ 1 by norm_num)

/-- A point of the interval `[-1, 1]` is not moved. -/
theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clamp t = ⟨t, ht⟩ :=
  projIcc_of_mem _ ht

/-- A point of the interval `[-1, 1]` is not moved. -/
@[simp]
theorem clamp_coe (t : Icc (-1 : ℝ) 1) : clamp (t : ℝ) = t := by
  rw [clamp_of_mem t.2]

/-- The point `(exp (2πis), t)` of the annulus, the second coordinate being pushed into
`[-1, 1]`. -/
def point (p : ℝ × ℝ) : Circle × Icc (-1 : ℝ) 1 := (Circle.exp (2 * Real.pi * p.1), clamp p.2)

/-- The map of the plane onto the annulus is continuous. -/
theorem continuous_point : Continuous point :=
  (Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_clamp.comp continuous_snd)

/-- The map of the plane onto the annulus has period `1` in the first variable. -/
theorem point_add_one (s t : ℝ) : point (s + 1, t) = point (s, t) := by
  simp only [point]
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- The point of the annulus over a point of the strip `ℝ × [-1, 1]`. -/
theorem point_of_mem (s : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    point (s, t) = (Circle.exp (2 * Real.pi * s), ⟨t, ht⟩) := by
  simp only [point, clamp_of_mem ht]

/-- Every point of the annulus is `point (s, t)` with `t` in `[-1, 1]`. -/
theorem exists_point (a : Circle × Icc (-1 : ℝ) 1) :
    ∃ s : ℝ, point (s, (a.2 : ℝ)) = a := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective a.1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨θ / (2 * Real.pi), ?_⟩
  simp only [point, clamp_coe]
  rw [mul_div_cancel₀ _ hpi, hθ]

/-- Two points `point (s, t)`, `point (s', t')` with `t`, `t'` in `[-1, 1]` agree exactly if
`t = t'` and `s`, `s'` differ by an integer. -/
theorem point_eq_point {s t s' t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (h : point (s, t) = point (s', t')) : t = t' ∧ ∃ k : ℤ, s = s' + k := by
  simp only [point, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [clamp_of_mem ht, clamp_of_mem ht'] at h2
  refine ⟨congrArg Subtype.val h2, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact ⟨m, mul_left_cancel₀ hpi (by rw [hm]; ring)⟩

/-- **Lifting a self-map of the annulus to the strip.**  For a continuous self-map `h` of the
annulus there are a continuous function `S` on the plane and an integer `d` such that
`h (exp (2πis), t)` has first coordinate `exp (2πi S (s, t))`, and `S (s + 1, t) = S (s, t) + d`.
The second variable is pushed into `[-1, 1]`. -/
theorem exists_strip_lift (h : C(Circle × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1)) :
    ∃ (S : ℝ × ℝ → ℝ) (d : ℤ), Continuous S ∧
      (∀ p, Circle.exp (2 * Real.pi * S p) = (h (point p)).1) ∧
      ∀ s t, S (s + 1, t) = S (s, t) + d := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let f : C(ℝ × ℝ, Circle) := ⟨fun p => (h (point p)).1,
    continuous_fst.comp (h.continuous.comp continuous_point)⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f ((0, 0) : ℝ × ℝ) e₀ he₀
  have hF' : ∀ p, Circle.exp (F p) = (h (point p)).1 := fun p => congrFun hF p
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := ℝ × ℝ)
    (F := fun p => F (p.1 + 1, p.2)) (G := fun p => F p) (by fun_prop) (by fun_prop)
    fun p => by rw [hF', hF', point_add_one]
  refine ⟨fun p => F p / (2 * Real.pi), m, by fun_prop, fun p => ?_, fun s t => ?_⟩
  · rw [mul_div_cancel₀ _ hpi, hF']
  · have := hm (s, t)
    simp only at this
    simp only [this]
    field_simp

variable {h h' : C(Circle × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1)}

/-- The second coordinate, a real number in `[-1, 1]`, of the image of `point p` under a
self-map of the annulus. -/
def height (h : C(Circle × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1)) (p : ℝ × ℝ) : ℝ :=
  ((h (point p)).2 : ℝ)

/-- The height of the image of a point under a continuous self-map of the annulus depends
continuously on the point. -/
theorem continuous_height (h : C(Circle × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1)) :
    Continuous (height h) :=
  continuous_subtype_val.comp (continuous_snd.comp (h.continuous.comp continuous_point))

/-- The height of a point of the annulus lies in `[-1, 1]`. -/
theorem height_mem (h : C(Circle × Icc (-1 : ℝ) 1, Circle × Icc (-1 : ℝ) 1)) (p : ℝ × ℝ) :
    height h p ∈ Icc (-1 : ℝ) 1 :=
  (h (point p)).2.2

/-- A lift `S` of `h` describes `h` in the coordinates of the strip. -/
theorem point_lift {S : ℝ × ℝ → ℝ} (hS : ∀ p, Circle.exp (2 * Real.pi * S p) = (h (point p)).1)
    (p : ℝ × ℝ) : point (S p, height h p) = h (point p) := by
  refine Prod.ext ?_ ?_
  · simp only [point]
    exact hS p
  · simp only [point, height, clamp_coe]

/-- A lift over integer translations. -/
theorem lift_add_int {S : ℝ × ℝ → ℝ} {d : ℤ} (hd : ∀ s t, S (s + 1, t) = S (s, t) + d) (s t : ℝ)
    (k : ℤ) : S (s + k, t) = S (s, t) + k * d := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hd (s + n) t
    push_cast at ih ⊢
    rw [← add_assoc, this, ih]
    ring
  | pred n ih =>
    have := hd (s + (-(n : ℝ) - 1)) t
    have e : s + (-(n : ℝ) - 1) + 1 = s + -(n : ℝ) := by ring
    rw [e] at this
    push_cast at ih ⊢
    linarith

/-- **The lifts of two mutually inverse self-maps of the annulus are mutually inverse up to an
integer translation**, and their degrees are both `1` or both `-1`. -/
theorem exists_int_lift_comp (h₁ : ∀ a, h' (h a) = a) {S S' : ℝ × ℝ → ℝ} {d d' : ℤ}
    (hSc : Continuous S) (hS'c : Continuous S')
    (hS : ∀ p, Circle.exp (2 * Real.pi * S p) = (h (point p)).1)
    (hS' : ∀ p, Circle.exp (2 * Real.pi * S' p) = (h' (point p)).1)
    (hd : ∀ s t, S (s + 1, t) = S (s, t) + d) (hd' : ∀ s t, S' (s + 1, t) = S' (s, t) + d') :
    (∃ c : ℤ, ∀ p : ℝ × ℝ, S' (S p, height h p) = p.1 + c) ∧ d' * d = 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have key : ∀ p : ℝ × ℝ, Circle.exp (2 * Real.pi * S' (S p, height h p)) =
      Circle.exp (2 * Real.pi * p.1) := by
    intro p
    rw [hS', point_lift hS, h₁]
    rfl
  obtain ⟨c, hc⟩ := Circle.exists_int_of_exp_eq (A := ℝ × ℝ)
    (F := fun p => 2 * Real.pi * S' (S p, height h p)) (G := fun p => 2 * Real.pi * p.1)
    (by
      have := continuous_height h
      fun_prop)
    (by fun_prop) key
  have hc' : ∀ p : ℝ × ℝ, S' (S p, height h p) = p.1 + c := by
    intro p
    have := hc p
    have e : 2 * Real.pi * S' (S p, height h p) = 2 * Real.pi * (p.1 + c) := by
      rw [this]
      ring
    exact mul_left_cancel₀ hpi e
  refine ⟨⟨c, hc'⟩, ?_⟩
  have e1 := hc' (1, 0)
  have e0 := hc' (0, 0)
  have hh : height h ((1 : ℝ), (0 : ℝ)) = height h ((0 : ℝ), (0 : ℝ)) := by
    simp only [height]
    have := point_add_one 0 0
    rw [zero_add] at this
    rw [this]
  have e2 : S ((1 : ℝ), (0 : ℝ)) = S ((0 : ℝ), (0 : ℝ)) + d := by
    have := hd 0 0
    rwa [zero_add] at this
  rw [hh, e2, lift_add_int hd', e0] at e1
  have e3 : (d : ℝ) * d' = 1 := by
    simp only at e1
    linarith
  have : ((d' * d : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- The lift of a self-map of the annulus with a left inverse is injective on the strip. -/
theorem lift_injOn (h₁ : ∀ a, h' (h a) = a) {S : ℝ × ℝ → ℝ}
    (hS : ∀ p, Circle.exp (2 * Real.pi * S p) = (h (point p)).1) {d : ℤ}
    (hd : ∀ s t, S (s + 1, t) = S (s, t) + d) (hd0 : d ≠ 0) :
    InjOn (fun p : ℝ × ℝ => (S p, height h p)) {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  intro p hp q hq hpq
  simp only [Prod.mk.injEq] at hpq
  have e : h (point p) = h (point q) := by
    rw [← point_lift hS p, ← point_lift hS q, hpq.1, hpq.2]
  have e' : point p = point q := by
    rw [← h₁ (point p), e, h₁]
  obtain ⟨ht, k, hk⟩ := point_eq_point (s := p.1) (t := p.2) (s' := q.1) (t' := q.2) hp hq e'
  have hk0 : k = 0 := by
    have e1 : S p = S q + k * d := by
      have := lift_add_int hd q.1 q.2 k
      rw [← hk] at this
      have e2 : ((p.1, q.2) : ℝ × ℝ) = p := Prod.ext rfl ht.symm
      rwa [e2] at this
    rw [hpq.1] at e1
    have : (k : ℝ) * d = 0 := by linarith
    have : k * d = 0 := by exact_mod_cast this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 hd0
  rw [hk0] at hk
  exact Prod.ext (by simpa using hk) ht

/-- **Interior points go to interior points.**  The lift of a self-map of the annulus with a left
inverse maps the open strip `ℝ × (-1, 1)` into itself. -/
theorem abs_height_lt_one (h₁ : ∀ a, h' (h a) = a) {S : ℝ × ℝ → ℝ} (hSc : Continuous S)
    (hS : ∀ p, Circle.exp (2 * Real.pi * S p) = (h (point p)).1) {d : ℤ}
    (hd : ∀ s t, S (s + 1, t) = S (s, t) + d) (hd0 : d ≠ 0) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    |height h p| < 1 := by
  set f : ℝ × ℝ → ℝ × ℝ := fun p => (S p, height h p) with hf
  set U : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (-1 : ℝ) 1} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have hfc : Continuous f := hSc.prodMk (continuous_height h)
  have hsub : U ⊆ {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} := fun p hp => Ioo_subset_Icc_self hp
  have hinj : InjOn f U := (lift_injOn h₁ hS hd hd0).mono hsub
  have hopen : IsOpen (f '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hUo hfc.continuousOn hinj
  have hpU : p ∈ U := abs_lt.1 hp
  have hmem := height_mem h p
  by_contra hcon
  have h1 : |height h p| = 1 := le_antisymm (abs_le.2 hmem) (not_lt.1 hcon)
  -- a point of the image beyond the edge
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (f p) (mem_image_of_mem f hpU)
  have hin : (S p, height h p + ε / 2 * height h p) ∈ Metric.ball (f p) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, hf]
    simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul, h1, mul_one]
    rw [max_eq_right (abs_nonneg _), abs_of_pos (by linarith)]
    linarith
  obtain ⟨q, -, hq⟩ := hball hin
  have hq2 : height h q = height h p + ε / 2 * height h p := congrArg Prod.snd hq
  have hqm := abs_le.2 (height_mem h q)
  rw [hq2, show height h p + ε / 2 * height h p = (1 + ε / 2) * height h p by ring, abs_mul, h1,
    mul_one, abs_of_pos (by linarith)] at hqm
  linarith

/-- A continuous real function with values of absolute value `1` is constant. -/
theorem eq_of_abs_eq_one {g : ℝ → ℝ} (hg : Continuous g) (h1 : ∀ s, |g s| = 1) (s : ℝ) :
    g s = g 0 := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ uIcc (g 0) (g s) := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 (h1 s) with hs | hs <;>
      rcases abs_eq (zero_le_one' ℝ) |>.1 (h1 0) with h0 | h0
    · exact absurd (hs.trans h0.symm) hne
    · rw [hs, h0, mem_uIcc]
      left
      constructor <;> norm_num
    · rw [hs, h0, mem_uIcc]
      right
      constructor <;> norm_num
    · exact absurd (hs.trans h0.symm) hne
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := s) hg.continuousOn h0
  have := h1 x
  rw [hx] at this
  norm_num at this

/-- **A homeomorphism of the annulus preserves the boundary.**  Let `h` be a continuous
self-map of the annulus `Circle × [-1, 1]` with a continuous inverse `h'`.  Then there are a sign
`τ = ±1`, a degree `d = ±1` and continuous functions `θp`, `θm` on the line, with
`θ (s + 1) = θ s + d`, such that `h` maps the point `(exp (2πis), 1)` of the upper boundary circle
to `(exp (2πi θp s), τ)` and the point `(exp (2πis), -1)` of the lower boundary circle to
`(exp (2πi θm s), -τ)`. -/
theorem exists_boundary_lifts (h₁ : ∀ a, h' (h a) = a) (h₂ : ∀ a, h (h' a) = a) :
    ∃ (τ : ℝ) (d : ℤ) (θp θm : ℝ → ℝ), (τ = 1 ∨ τ = -1) ∧ (d = 1 ∨ d = -1) ∧
      Continuous θp ∧ Continuous θm ∧ (∀ s, θp (s + 1) = θp s + d) ∧
      (∀ s, θm (s + 1) = θm s + d) ∧
      (∀ s, h (point (s, 1)) = point (θp s, τ)) ∧ ∀ s, h (point (s, -1)) = point (θm s, -τ) := by
  obtain ⟨S, d, hSc, hS, hd⟩ := exists_strip_lift h
  obtain ⟨S', d', hS'c, hS', hd'⟩ := exists_strip_lift h'
  obtain ⟨-, hdd⟩ := exists_int_lift_comp h₁ hSc hS'c hS hS' hd hd'
  have hd1 : d = 1 ∨ d = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdd with hx | hx
    · exact Or.inl hx.2
    · exact Or.inr hx.2
  have hd'1 : d' = 1 ∨ d' = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdd with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have hd0 : d ≠ 0 := by rcases hd1 with hx | hx <;> rw [hx] <;> norm_num
  have hd'0 : d' ≠ 0 := by rcases hd'1 with hx | hx <;> rw [hx] <;> norm_num
  have hint : ∀ p : ℝ × ℝ, |p.2| < 1 → |height h p| < 1 := fun p hp =>
    abs_height_lt_one h₁ hSc hS hd hd0 hp
  have hint' : ∀ p : ℝ × ℝ, |p.2| < 1 → |height h' p| < 1 := fun p hp =>
    abs_height_lt_one h₂ hS'c hS' hd' hd'0 hp
  -- boundary points go to boundary points
  have hbd : ∀ p : ℝ × ℝ, |p.2| = 1 → |height h p| = 1 := by
    intro p hp
    by_contra hcon
    have hlt : |height h p| < 1 := lt_of_le_of_ne (abs_le.2 (height_mem h p)) hcon
    have := hint' (S p, height h p) hlt
    have e : height h' (S p, height h p) = p.2 := by
      show ((h' (point (S p, height h p))).2 : ℝ) = p.2
      rw [point_lift hS, h₁]
      simp only [point]
      rw [clamp_of_mem (abs_le.1 hp.le)]
    rw [e, hp] at this
    exact lt_irrefl _ this
  have hp1 : ∀ s : ℝ, |((s, (1 : ℝ)) : ℝ × ℝ).2| = 1 := fun s => by simp
  have hm1 : ∀ s : ℝ, |((s, (-1 : ℝ)) : ℝ × ℝ).2| = 1 := fun s => by simp
  have hcp : Continuous fun s : ℝ => height h (s, 1) :=
    (continuous_height h).comp (by fun_prop)
  have hcm : Continuous fun s : ℝ => height h (s, -1) :=
    (continuous_height h).comp (by fun_prop)
  have hτp : ∀ s, height h (s, 1) = height h (0, 1) :=
    eq_of_abs_eq_one hcp fun s => hbd _ (hp1 s)
  have hτm : ∀ s, height h (s, -1) = height h (0, -1) :=
    eq_of_abs_eq_one hcm fun s => hbd _ (hm1 s)
  set τ := height h (0, 1) with hτ
  have hτ1 : |τ| = 1 := hbd _ (hp1 0)
  have hτ1' : τ = 1 ∨ τ = -1 := abs_eq (zero_le_one' ℝ) |>.1 hτ1
  have hτ'1 : |height h (0, -1)| = 1 := hbd _ (hm1 0)
  -- the two boundary circles go to different boundary circles
  have hopp : height h (0, -1) = -τ := by
    by_contra hcon
    have hsame : height h (0, -1) = τ := by
      rcases abs_eq (zero_le_one' ℝ) |>.1 hτ'1 with hx | hx <;> rcases hτ1' with hy | hy
      · rw [hx, hy]
      · exact absurd (by rw [hx, hy]; norm_num) hcon
      · exact absurd (by rw [hx, hy]) hcon
      · rw [hx, hy]
    have hmem : -τ ∈ Icc (-1 : ℝ) 1 := by
      rcases hτ1' with hx | hx <;> rw [hx] <;> constructor <;> norm_num
    obtain ⟨s, hs⟩ := exists_point (h' (point (0, -τ)))
    set t : ℝ := ((h' (point (0, -τ))).2 : ℝ) with ht
    have htm : t ∈ Icc (-1 : ℝ) 1 := (h' (point (0, -τ))).2.2
    have e : height h (s, t) = -τ := by
      show ((h (point (s, t))).2 : ℝ) = -τ
      rw [hs, h₂]
      simp only [point]
      rw [clamp_of_mem hmem]
    have ht1 : |t| = 1 := by
      by_contra hcon'
      have hlt : |t| < 1 := lt_of_le_of_ne (abs_le.2 htm) hcon'
      have := hint (s, t) hlt
      rw [e, abs_neg, hτ1] at this
      exact lt_irrefl _ this
    rcases abs_eq (zero_le_one' ℝ) |>.1 ht1 with hx | hx
    · rw [hx, hτp s] at e
      rcases hτ1' with hy | hy <;> rw [hy] at e <;> norm_num at e
    · rw [hx, hτm s, hsame] at e
      rcases hτ1' with hy | hy <;> rw [hy] at e <;> norm_num at e
  refine ⟨τ, d, fun s => S (s, 1), fun s => S (s, -1), hτ1', hd1, hSc.comp (by fun_prop),
    hSc.comp (by fun_prop), fun s => hd s 1, fun s => hd s (-1), fun s => ?_, fun s => ?_⟩
  · rw [← point_lift hS (s, 1), hτp s]
  · rw [← point_lift hS (s, -1), hτm s, hopp]

end AnnulusCore
