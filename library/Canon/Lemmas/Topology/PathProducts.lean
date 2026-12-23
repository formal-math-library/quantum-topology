import Canon.Topology.Stratified.VariFraming

/-!
# Products along paths

Let `a` be a continuous function of two points of a space, with values in a topological monoid, such
that `a (y, y) * a (x, y) = a (x, y)`. A path has a product of the values of `a` at the consecutive
points of a fine subdivision. We choose the subdivisions such that the product depends continuously
on the path and on the time up to which it is taken, and such that a given continuous function `g`
that does not vanish on the diagonal does not vanish at consecutive points.

This gives a parallel transport along paths that are only continuous: there `a (x, y)` is a linear
map from the fibre over `x` to the fibre over `y` that is injective if `g (x, y)` does not vanish.

## Main definitions

* `TopologicalSpace.MoorePath.mesh`: how fine a subdivision has to be
* `TopologicalSpace.MoorePath.product`: the product along a path
-/

open Topology Set
open scoped NNReal unitInterval

noncomputable section

namespace TopologicalSpace.MoorePath

variable {Y A : Type*} [TopologicalSpace Y]

/-- A length with this property: the function `g` does not vanish at the points of the path at two
times whose distance is smaller. -/
def mesh (g : C(Y × Y, ℝ≥0)) (γ : MoorePath Y) : ℝ≥0 :=
  sInf ((fun p : I × I => γ.1.1 * nndist p.1 p.2 + g (γ.1.2 (γ.1.1 * unitInterval.toNNReal p.1),
    γ.1.2 (γ.1.1 * unitInterval.toNNReal p.2))) '' univ)

theorem continuous_mesh_aux (g : C(Y × Y, ℝ≥0)) : Continuous fun q : MoorePath Y × I × I =>
    q.1.1.1 * nndist q.2.1 q.2.2 + g (q.1.1.2 (q.1.1.1 * unitInterval.toNNReal q.2.1),
      q.1.1.2 (q.1.1.1 * unitInterval.toNNReal q.2.2)) := by
  have h1 : Continuous fun q : MoorePath Y × I × I => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h2 {f : MoorePath Y × I × I → I} (hf : Continuous f) :
      Continuous fun q : MoorePath Y × I × I => q.1.1.2 (q.1.1.1 * unitInterval.toNNReal (f q)) :=
    (continuous_snd.comp h1).eval
      ((continuous_fst.comp h1).mul (unitInterval.toNNReal_continuous.comp hf))
  have h3 := continuous_fst.comp (continuous_snd (X := MoorePath Y) (Y := I × I))
  have h4 := continuous_snd.comp (continuous_snd (X := MoorePath Y) (Y := I × I))
  exact ((continuous_fst.comp h1).mul (h3.nndist h4)).add
    (g.continuous.comp ((h2 h3).prodMk (h2 h4)))

theorem continuous_mesh (g : C(Y × Y, ℝ≥0)) : Continuous (mesh g) :=
  isCompact_univ.continuous_sInf (continuous_mesh_aux g)

theorem mesh_pos {g : C(Y × Y, ℝ≥0)} (hg : ∀ y, g (y, y) ≠ 0) (γ : MoorePath Y) :
    0 < mesh g γ := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_sInf_image_eq univ_nonempty
    ((continuous_mesh_aux g).comp (Continuous.prodMk_right γ)).continuousOn
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨h1, h2⟩ := add_eq_zero.1 (hp.symm.trans h)
  dsimp only at h1 h2
  rcases mul_eq_zero.1 h1 with h0 | h0
  · rw [h0, zero_mul, zero_mul] at h2
    exact hg _ h2
  · rw [nndist_eq_zero.1 h0] at h2
    exact hg _ h2

theorem ne_zero_of_lt_mesh {g : C(Y × Y, ℝ≥0)} {γ : MoorePath Y} {s t : ℝ≥0}
    (h : nndist s t < mesh g γ) : g (γ.1.2 s, γ.1.2 t) ≠ 0 := by
  intro h0
  have key (s : ℝ≥0) : ∃ u : I, γ.1.1 * unitInterval.toNNReal u = min s γ.1.1 ∧
      γ.1.2 (min s γ.1.1) = γ.1.2 s := by
    refine ⟨⟨(min s γ.1.1 / γ.1.1 : ℝ≥0), NNReal.coe_nonneg _,
      NNReal.coe_le_one.2 (div_le_one_of_le₀ (min_le_right _ _) zero_le)⟩, ?_, ?_⟩
    · rcases eq_or_ne γ.1.1 0 with h | h
      · rw [h, zero_mul, min_eq_right zero_le]
      · exact mul_div_cancel₀ _ h
    · rcases le_total s γ.1.1 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, γ.2 s h]
  obtain ⟨u, hu, hu'⟩ := key s
  obtain ⟨v, hv, hv'⟩ := key t
  refine h.not_ge ((csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ (mem_univ (u, v)))).trans ?_)
  dsimp only
  rw [hu, hv, hu', hv', h0, add_zero]
  have hu'' : (γ.1.1 : ℝ) * u = min (s : ℝ) γ.1.1 := congrArg NNReal.toReal hu
  have hv'' : (γ.1.1 : ℝ) * v = min (t : ℝ) γ.1.1 := congrArg NNReal.toReal hv
  have h1 : (γ.1.1 : ℝ) * |(u : ℝ) - v| = |min (s : ℝ) γ.1.1 - min (t : ℝ) γ.1.1| := by
    rw [← hu'', ← hv'', ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  refine h1.trans_le ((abs_min_sub_min_le_max _ _ _ _).trans_eq ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  rfl

variable [TopologicalSpace A] [Monoid A] (a : C(Y × Y, A))

/-- The product of the values of `a` at the first `k` steps of the length `r` of a path, up to the
time `t`. -/
def steps (γ : MoorePath Y) (r t : ℝ≥0) : ℕ → A
  | 0 => 1
  | k + 1 => a (γ.1.2 (min t (k * r)), γ.1.2 (min t ((k + 1 : ℕ) * r))) * steps γ r t k

variable {a} in
/-- The further steps do not change the product once the time `t` is reached. -/
theorem steps_eq (h : ∀ x y, a (y, y) * a (x, y) = a (x, y)) {γ : MoorePath Y} {r t : ℝ≥0}
    {k n : ℕ} (hk : k ≠ 0) (ht : t ≤ k * r) (hn : k ≤ n) : steps a γ r t n = steps a γ r t k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1 (i : ℕ) (hi : k ≤ i) : min t (i * r) = t := min_eq_left (ht.trans (by gcongr))
    rw [← ih, steps, steps, h1 _ hn, h1 _ (hn.trans n.succ.le_succ), ← mul_assoc, h]

/-- The product of the values of `a` along a path up to the time `t`, for a subdivision at whose
consecutive points `g` does not vanish. -/
def product (g : C(Y × Y, ℝ≥0)) (γ : MoorePath Y) (t : ℝ≥0) : A :=
  steps a γ (mesh g γ / 2) t (⌈t / (mesh g γ / 2)⌉₊ + 1)

theorem product_zero (g : C(Y × Y, ℝ≥0)) (γ : MoorePath Y) :
    product a g γ 0 = a (γ.1.2 0, γ.1.2 0) := by
  simp [product, steps]

variable {a} {g : C(Y × Y, ℝ≥0)} (hg : ∀ y, g (y, y) ≠ 0)

include hg

theorem le_steps (γ : MoorePath Y) {t : ℝ≥0} {k : ℕ} (hk : t / (mesh g γ / 2) ≤ k) :
    t ≤ k * (mesh g γ / 2) :=
  (div_le_iff₀ (half_pos (mesh_pos hg γ))).1 hk

/-- A property of the product along a path that passes from each point to the next one. -/
theorem product_induction {γ : MoorePath Y} {P : ℝ≥0 → A → Prop} (h0 : P 0 1)
    (h : ∀ s t b, s ≤ t → g (γ.1.2 s, γ.1.2 t) ≠ 0 → P s b → P t (a (γ.1.2 s, γ.1.2 t) * b))
    (t : ℝ≥0) : P t (product a g γ t) := by
  have key (k : ℕ) : P (min t (k * (mesh g γ / 2))) (steps a γ (mesh g γ / 2) t k) := by
    induction k with
    | zero => rwa [Nat.cast_zero, zero_mul, min_eq_right zero_le]
    | succ k ih =>
      have hle : min t (k * (mesh g γ / 2)) ≤ min t ((k + 1 : ℕ) * (mesh g γ / 2)) := by
        gcongr
        omega
      refine h _ _ _ hle (ne_zero_of_lt_mesh ?_) ih
      rw [NNReal.nndist_eq, tsub_eq_zero_of_le hle, max_eq_right zero_le]
      refine (tsub_le_iff_left.2 ?_).trans_lt (half_lt_self (mesh_pos hg γ))
      rw [← min_add_add_right, Nat.cast_succ, add_one_mul]
      exact min_le_min_right _ le_self_add
  have h1 := key (⌈t / (mesh g γ / 2)⌉₊ + 1)
  rwa [min_eq_left (le_steps hg γ ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))))] at h1

variable [ContinuousMul A]

omit hg in
variable (a) in
theorem continuous_steps (k : ℕ) :
    Continuous fun q : MoorePath Y × ℝ≥0 × ℝ≥0 => steps a q.1 q.2.1 q.2.2 k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have h2 : Continuous fun q : MoorePath Y × ℝ≥0 × ℝ≥0 => q.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have h3 (n : ℕ) : Continuous fun q : MoorePath Y × ℝ≥0 × ℝ≥0 => min q.2.2 (n * q.2.1) :=
      (continuous_snd.comp continuous_snd).min
        (continuous_const.mul (continuous_fst.comp continuous_snd))
    exact (a.continuous.comp ((h2.eval (h3 k)).prodMk (h2.eval (h3 (k + 1))))).mul ih

/-- The product along a path depends continuously on the path and on the time. -/
theorem continuous_product (h : ∀ x y, a (y, y) * a (x, y) = a (x, y)) :
    Continuous fun q : MoorePath Y × ℝ≥0 => product a g q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hr : Continuous fun q : MoorePath Y × ℝ≥0 => mesh g q.1 / 2 :=
    ((continuous_mesh g).comp continuous_fst).div_const 2
  have hf : Continuous fun q : MoorePath Y × ℝ≥0 => q.2 / (mesh g q.1 / 2) :=
    continuous_snd.div₀ hr fun q => (half_pos (mesh_pos hg q.1)).ne'
  obtain ⟨n, hn⟩ := exists_nat_gt (q.2 / (mesh g q.1 / 2))
  refine ((continuous_steps a (n + 1)).comp
    (continuous_fst.prodMk (hr.prodMk continuous_snd))).continuousAt.congr ?_
  filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hn] with q' hq'
  refine steps_eq h (Nat.succ_ne_zero _) (le_steps hg q'.1 ?_)
    (Nat.succ_le_succ (Nat.ceil_le.2 hq'.le))
  exact (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))

end TopologicalSpace.MoorePath
