/-
The parameters of a closed curve with heights can be cut into short pieces.
-/
import Canon.Lemmas.Analysis.PeriodicUniform
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Short pieces of a closed curve with heights

A knot over an immersed closed curve `γ` of a surface is given by a height `h` along the curve
which separates the strands over the double points.  This file cuts the parameters of such a
curve into pieces so short that two consecutive pieces have no double point and two pieces that
meet lie at completely different heights.  Nothing is used of the surface: `γ` is a curve of
period `1` in a Hausdorff space, injective near every parameter.

## Main statements

* `Function.Periodic.exists_pos_forall_injOn_Icc`: one scale of injectivity for all parameters.
* `Function.Periodic.exists_pos_forall_add_lt_abs_sub`: heights that differ by more than `c` at
  the double points differ there by more than `c + gap`.
* `Function.Periodic.exists_strictMono_forall_sub_lt`: a fine subdivision of a period at whose
  points the curve takes different values.
* `StrictMono.sub_lt_of_forall_exists_mem_Icc`: cuts which meet every interval of a fine
  subdivision are close to one another.
* `Function.Periodic.exists_subdivision_forall_short`: the subdivision such that every family of
  cuts meeting all its intervals has short pieces.
-/

open Set Function
open scoped Topology

/-- **Points with different images.**  If a map is injective on each of the infinite sets `W i`,
one can choose points `v i ∈ W i` such that the first `n` of them have pairwise different
images. -/
theorem Set.InjOn.exists_forall_mem_injOn_comp {α X : Type*} {γ : α → X} {W : ℕ → Set α}
    (hinj : ∀ i, InjOn γ (W i)) (hW : ∀ i, (W i).Infinite) (n : ℕ) :
    ∃ v : ℕ → α, (∀ i, v i ∈ W i) ∧ InjOn (γ ∘ v) (Iio n) := by
  induction n with
  | zero => exact ⟨fun i => (hW i).nonempty.some, fun i => (hW i).nonempty.some_mem, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hvinj⟩ := ih
    -- the points of `W n` whose image is already taken are finitely many
    have hfin : (W n ∩ γ ⁻¹' ((γ ∘ v) '' Iio n)).Finite :=
      Set.Finite.of_finite_image (((finite_Iio n).image _).subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact hx.2)) ((hinj n).mono inter_subset_left)
    obtain ⟨x, hxW, hx⟩ := ((hW n).sdiff hfin).nonempty
    have hx' : ∀ j < n, γ x ≠ γ (v j) := fun j hj he => hx ⟨hxW, j, hj, he.symm⟩
    refine ⟨update v n x, fun i => ?_, fun i hi j hj hij => ?_⟩
    · rcases eq_or_ne i n with rfl | hin
      · simpa using hxW
      · simpa [hin] using hv i
    · simp only [comp_apply] at hij
      rcases eq_or_ne i n with rfl | hin <;> rcases eq_or_ne j i with rfl | hjn
      · rfl
      · rw [update_self, update_of_ne hjn] at hij
        exact absurd hij (hx' j (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) hjn))
      · rfl
      · rcases eq_or_ne j n with rfl | hjn'
        · rw [update_self, update_of_ne hin] at hij
          exact absurd hij.symm (hx' i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin))
        · rw [update_of_ne hin, update_of_ne hjn'] at hij
          exact hvinj (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin)
            (lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) hjn') hij

/-- A sequence indexed by the integers which increases by `1` when its index increases by `N`
increases by `n` when its index increases by `n * N`. -/
theorem apply_add_intCast_mul_of_forall_add {u : ℤ → ℝ} {N : ℤ}
    (huN : ∀ k, u (k + N) = u k + 1) (k n : ℤ) : u (k + n * N) = u k + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 : k + (i + 1) * N = k + i * N + N := by ring
    rw [h1, huN, ih]
    push_cast
    ring
  | pred i ih =>
    have h1 : k + -i * N = k + (-i - 1) * N + N := by ring
    rw [h1, huN] at ih
    push_cast at ih ⊢
    linarith

/-- **Consecutive cuts are close.**  Let `u` and `t` be strictly increasing sequences of real
numbers indexed by the integers, `u` unbounded in both directions with consecutive terms less
than `η / 2` apart.  If every interval `[u k, u (k + 1)]` contains a term of `t`, then
consecutive terms of `t` are less than `η` apart. -/
theorem StrictMono.sub_lt_of_forall_exists_mem_Icc {u t : ℤ → ℝ} (hu : StrictMono u)
    (hbot : ∀ x, ∃ k, u k ≤ x) (htop : ∀ x, ∃ k, x < u k) {η : ℝ}
    (hη : ∀ k, u (k + 1) - u k < η / 2) (ht : StrictMono t)
    (hcross : ∀ k, ∃ j, t j ∈ Icc (u k) (u (k + 1))) (j : ℤ) : t (j + 1) - t j < η := by
  -- the last `u k` which is not after `t j`
  obtain ⟨k₁, hk₁⟩ := htop (t j)
  obtain ⟨k, hk, hkmax⟩ := Int.exists_greatest_of_bdd (P := fun k => u k ≤ t j)
    ⟨k₁, fun z hz => le_of_lt (hu.lt_iff_lt.1 (lt_of_le_of_lt hz hk₁))⟩ (hbot (t j))
  have hk' : t j < u (k + 1) := by
    by_contra hcon
    have := hkmax (k + 1) (not_lt.1 hcon)
    omega
  -- the cut in the next interval comes after `t j`
  obtain ⟨j', hj'⟩ := hcross (k + 1)
  have hjj' : j + 1 ≤ j' := Int.add_one_le_iff.2 (ht.lt_iff_lt.1 (lt_of_lt_of_le hk' hj'.1))
  have h1 : t (j + 1) ≤ t j' := ht.monotone hjj'
  have h2 := hη k
  have h3 := hη (k + 1)
  have h4 : k + 1 + 1 = k + 2 := by ring
  rw [h4] at h3 hj'
  linarith [hj'.2]

namespace Function.Periodic

variable {X : Type*} {γ : ℝ → X}

/-- A function of period `1` takes the same value at two parameters that differ by an integer. -/
theorem apply_add_intCast (hper : Periodic γ 1) (s : ℝ) (n : ℤ) : γ (s + n) = γ s := by
  simpa using hper.int_mul n s

/-- A function of period `1` takes the same value at a parameter and at its fractional part
`s - ⌊s - a⌋`, counted from any `a`. -/
theorem apply_sub_floor (hper : Periodic γ 1) (s a : ℝ) : γ (s - ⌊s - a⌋) = γ s := by
  have h := hper.apply_add_intCast s (-⌊s - a⌋)
  push_cast at h
  rwa [← sub_eq_add_neg] at h

/-- **One scale of injectivity.**  A curve of period `1` which is injective near every parameter
is injective on every interval of length `2 * η`, for one `η > 0`. -/
theorem exists_pos_forall_injOn_Icc (hper : Periodic γ 1) (hloc : ∀ s, ∃ U ∈ 𝓝 s, InjOn γ U) :
    ∃ η > 0, ∀ s, InjOn γ (Icc s (s + 2 * η)) := by
  choose U hU hinj using hloc
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun s => interior (U s)) isCompact_Icc (fun s => isOpen_interior)
    fun s _ => mem_iUnion.2 ⟨s, mem_interior_iff_mem_nhds.2 (hU s)⟩
  refine ⟨δ / 3, by positivity, fun s a ha b hb hab => ?_⟩
  -- move the interval to the first period
  obtain ⟨p, hp⟩ := hδU (s - ⌊s⌋)
    ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
  have hmem : ∀ c ∈ Icc s (s + 2 * (δ / 3)), c - ⌊s⌋ ∈ U p := fun c hc =>
    interior_subset (hp (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2]))
  have h1 : γ (a - ⌊s⌋) = γ (b - ⌊s⌋) := by
    have ea := hper.apply_sub_floor a (a - s)
    have eb := hper.apply_sub_floor b (b - s)
    rw [sub_sub_cancel] at ea eb
    rw [ea, eb, hab]
  have h2 := hinj p (hmem a ha) (hmem b hb) h1
  linarith

/-- **The gap of the heights.**  Let `γ` be a continuous curve of period `1` in a Hausdorff
space, injective near every parameter, and `h` a continuous function of period `1`.  If the
values of `h` at two parameters of one point of the curve which are not congruent modulo `1`
differ by more than `c`, then they differ by more than `c + gap`, for one `gap > 0`. -/
theorem exists_pos_forall_add_lt_abs_sub [TopologicalSpace X] [T2Space X] (hper : Periodic γ 1)
    (hγ : Continuous γ) (hloc : ∀ s, ∃ U ∈ 𝓝 s, InjOn γ U) {h : ℝ → ℝ} (hh : Continuous h)
    (hhper : Periodic h 1) {c : ℝ}
    (hsep : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ c < |h s - h s'|) :
    ∃ gap > 0, ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ c + gap < |h s - h s'| := by
  obtain ⟨η, hη, hinj⟩ := hper.exists_pos_forall_injOn_Icc hloc
  -- the compact set of the pairs of parameters of one point, the first in the first period, the
  -- second in the period which follows it, away from its two ends
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) ∩
    {q | γ q.1 = γ q.2 ∧ q.1 + 2 * η ≤ q.2 ∧ q.2 + 2 * η ≤ q.1 + 1} with hK
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    have e1 : IsClosed {q : ℝ × ℝ | q.1 + 2 * η ≤ q.2} :=
      isClosed_le (by fun_prop) continuous_snd
    have e2 : IsClosed {q : ℝ × ℝ | q.2 + 2 * η ≤ q.1 + 1} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact (isClosed_eq (hγ.comp continuous_fst) (hγ.comp continuous_snd)).inter (e1.inter e2)
  have hpos : ∀ q ∈ K, 0 < |h q.1 - h q.2| - c := by
    rintro ⟨a, b⟩ ⟨-, h1, h2, h3⟩
    simp only at h1 h2 h3
    rcases hsep a b h1 with ⟨n, hn⟩ | hlt
    · exfalso
      have h4 : (0 : ℝ) < n := by linarith
      have h5 : (n : ℝ) < 1 := by linarith
      have h6 : (0 : ℤ) < n := by exact_mod_cast h4
      have h7 : n < (1 : ℤ) := by exact_mod_cast h5
      omega
    · simpa using hlt
  obtain ⟨m, hm, hmin⟩ := hKc.exists_forall_le' (f := fun q : ℝ × ℝ => |h q.1 - h q.2| - c)
    (by fun_prop) hpos
  refine ⟨m / 2, by positivity, fun s s' hss' => ?_⟩
  by_cases hcong : ∃ n : ℤ, s' = s + n
  · exact Or.inl hcong
  refine Or.inr ?_
  -- move the first parameter to the first period and the second to the period which follows it
  set a : ℝ := s - ⌊s - 0⌋ with ha
  set b : ℝ := s' - ⌊s' - a⌋ with hb
  have ha0 : 0 ≤ a := by linarith [Int.floor_le (s - 0)]
  have ha1 : a < 1 := by linarith [Int.lt_floor_add_one (s - 0)]
  have hb0 : a ≤ b := by linarith [Int.floor_le (s' - a)]
  have hb1 : b < a + 1 := by linarith [Int.lt_floor_add_one (s' - a)]
  have hab : γ a = γ b := by rw [hper.apply_sub_floor, hper.apply_sub_floor, hss']
  have hne : a ≠ b := by
    intro he
    refine hcong ⟨⌊s' - a⌋ - ⌊s - 0⌋, ?_⟩
    push_cast
    linarith
  -- the second parameter is away from the two ends of its period
  have h1 : a + 2 * η < b := by
    by_contra hcon
    exact hne (hinj a ⟨le_rfl, by linarith⟩ ⟨hb0, not_lt.1 hcon⟩ hab)
  have h2 : b + 2 * η < a + 1 := by
    by_contra hcon
    have hab' : γ b = γ (a + 1) := by rw [← hab, hper a]
    have := hinj b ⟨le_rfl, by linarith⟩ ⟨hb1.le, not_lt.1 hcon⟩ hab'
    linarith
  have key := hmin (a, b) ⟨⟨⟨ha0, ha1.le⟩, ⟨by linarith, by linarith⟩⟩, hab, h1.le, h2.le⟩
  simp only [ha, hb, hhper.apply_sub_floor] at key
  linarith

/-- **A fine subdivision with different images.**  Let `γ` be a curve of period `1` which is
injective on every interval of length `2 * η`.  Then a period can be cut by an even number
`N ≥ 4` of parameters `u 0 < u 1 < … < u (N - 1) < u N = u 0 + 1`, consecutive ones less than
`η / 2` apart, at which the curve takes `N` different values.  The parameters are indexed by
the integers, with `u (k + N) = u k + 1`. -/
theorem exists_strictMono_forall_sub_lt (hper : Periodic γ 1) {η : ℝ} (hη : 0 < η)
    (hinj : ∀ s, InjOn γ (Icc s (s + 2 * η))) :
    ∃ (N : ℕ) (u : ℤ → ℝ), Even N ∧ 4 ≤ N ∧ StrictMono u ∧ (∀ k, u (k + N) = u k + 1) ∧
      (∀ k, u (k + 1) - u k < η / 2) ∧ ∀ k l, γ (u k) = γ (u l) → ∃ n : ℤ, l = k + n * N := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 / η)
  set N : ℕ := 2 * N₀ + 4 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hNη : 3 / (N : ℝ) < η := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 3 < (N₀ : ℝ) * η := (div_lt_iff₀ hη).1 hN₀
    have h2 : (N : ℝ) = 2 * N₀ + 4 := by rw [hN]; push_cast; ring
    rw [h2]
    nlinarith
  have hNz : (N : ℤ) ≠ 0 := by positivity
  have hquarter : 1 / (4 * (N : ℝ)) = 3 / N / 12 := by field_simp; norm_num
  have hquarter' : 0 < 1 / (4 * (N : ℝ)) := by positivity
  -- a parameter in the window around each `i / N`, with different images for `i < N`
  have hWinj : ∀ i : ℕ, InjOn γ (Ioo ((i : ℝ) / N - 1 / (4 * N)) ((i : ℝ) / N + 1 / (4 * N))) :=
    fun i => (hinj ((i : ℝ) / N - 1 / (4 * N))).mono fun x hx => by
      exact ⟨hx.1.le, by linarith [hx.2]⟩
  have hWinf : ∀ i : ℕ, (Ioo ((i : ℝ) / N - 1 / (4 * N)) ((i : ℝ) / N + 1 / (4 * N))).Infinite :=
    fun i => Ioo_infinite (by linarith)
  obtain ⟨v, hv, hvinj⟩ := Set.InjOn.exists_forall_mem_injOn_comp hWinj hWinf N
  have hnat : ∀ k : ℤ, (((k % N).toNat : ℕ) : ℤ) = k % N := fun k =>
    Int.toNat_of_nonneg (Int.emod_nonneg k hNz)
  -- every parameter of the periodic sequence lies in its window
  have hwin : ∀ k : ℤ, v (k % N).toNat + ((k / (N : ℤ) : ℤ) : ℝ) ∈
      Ioo ((k : ℝ) / N - 1 / (4 * N)) ((k : ℝ) / N + 1 / (4 * N)) := fun k => by
    have h1 := hv (k % N).toNat
    have hcast : (((k % N).toNat : ℕ) : ℝ) = ((k % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hnat k
    simp only [hcast] at h1
    have h2 : (k : ℝ) / N = ((k % (N : ℤ) : ℤ) : ℝ) / N + ((k / (N : ℤ) : ℤ) : ℝ) := by
      have h3 : (N : ℝ) * ((k / (N : ℤ) : ℤ) : ℝ) + ((k % (N : ℤ) : ℤ) : ℝ) = k := by
        exact_mod_cast Int.mul_ediv_add_emod k N
      field_simp
      linarith
    rw [h2]
    constructor <;> linarith [h1.1, h1.2]
  have hsucc : ∀ k : ℤ, ((k + 1 : ℤ) : ℝ) / N = (k : ℝ) / N + 4 * (1 / (4 * (N : ℝ))) :=
    fun k => by
      push_cast
      field_simp
  refine ⟨N, fun k => v (k % N).toNat + ((k / (N : ℤ) : ℤ) : ℝ), ⟨N₀ + 2, by omega⟩, by omega,
    strictMono_int_of_lt_succ fun k => ?_, fun k => ?_, fun k => ?_, fun k l hkl => ?_⟩
  · have h1 := (hwin k).2
    have h2 := (hwin (k + 1)).1
    rw [hsucc] at h2
    linarith
  · have h1 : (k + N) / (N : ℤ) = k / N + 1 := by
      have := Int.add_mul_ediv_right k 1 hNz
      rwa [one_mul] at this
    simp only [Int.add_emod_right, h1]
    push_cast
    ring
  · have h1 := (hwin k).1
    have h2 := (hwin (k + 1)).2
    rw [hsucc] at h2
    linarith
  · simp only [hper.apply_add_intCast] at hkl
    have h1 : ∀ k : ℤ, (k % N).toNat ∈ Iio N := fun k => by
      have h3 : k % (N : ℤ) < N := Int.emod_lt_of_pos k (by positivity)
      have h4 := hnat k
      rw [mem_Iio]
      omega
    have h2 : (k % N).toNat = (l % N).toNat := hvinj (h1 k) (h1 l) hkl
    have h3 : k % (N : ℤ) = l % N := by rw [← hnat k, ← hnat l, h2]
    refine ⟨l / N - k / N, ?_⟩
    have hk := Int.mul_ediv_add_emod k N
    have hl := Int.mul_ediv_add_emod l N
    linarith

/-- **Short pieces of a knot diagram.**  Let `γ` be a continuous curve of period `1` in a
Hausdorff space, injective near every parameter, and `h` a continuous height of period `1` such
that the heights of two parameters of one point of the curve which are not congruent modulo `1`
differ by more than `c`.  Then a period can be cut by an even number `N ≥ 4` of parameters
`u k`, at which the curve takes `N` different values, so finely that for every strictly
increasing sequence of cuts `t` with a cut in every `[u k, u (k + 1)]`:

* the curve is injective on the union `[t j, t (j + 2)]` of two consecutive pieces;
* if two pieces `[t j, t (j + 1)]`, `[t j', t (j' + 1)]` have a common point of the curve, at
  parameters not congruent modulo `1`, then all the heights of one of the pieces are above all
  the heights of the other by more than `c`. -/
theorem exists_subdivision_forall_short [TopologicalSpace X] [T2Space X] (hper : Periodic γ 1)
    (hγ : Continuous γ) (hloc : ∀ s, ∃ U ∈ 𝓝 s, InjOn γ U) {h : ℝ → ℝ} (hh : Continuous h)
    (hhper : Periodic h 1) {c : ℝ}
    (hsep : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ c < |h s - h s'|) :
    ∃ (N : ℕ) (u : ℤ → ℝ), Even N ∧ 4 ≤ N ∧ StrictMono u ∧ (∀ k, u (k + N) = u k + 1) ∧
      (∀ k l, γ (u k) = γ (u l) → ∃ n : ℤ, l = k + n * N) ∧
      ∀ t : ℤ → ℝ, StrictMono t → (∀ k, ∃ j, t j ∈ Icc (u k) (u (k + 1))) →
        (∀ j, InjOn γ (Icc (t j) (t (j + 2)))) ∧
        ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)), γ s = γ s' →
          (∃ n : ℤ, s' = s + n) ∨
          (∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v + c < h v') ∨
          ∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v' + c < h v := by
  obtain ⟨η₀, hη₀, hinj⟩ := hper.exists_pos_forall_injOn_Icc hloc
  obtain ⟨gap, hgap, hgap'⟩ := hper.exists_pos_forall_add_lt_abs_sub hγ hloc hh hhper hsep
  obtain ⟨η₁, hη₁, hosc⟩ := hhper.exists_pos_forall_abs_sub_le_imp one_pos hh
    (η := gap / 3) (by positivity)
  obtain ⟨N, u, hNe, hN4, hu, huN, hufine, hudiff⟩ :=
    hper.exists_strictMono_forall_sub_lt (lt_min hη₀ hη₁) fun s =>
      (hinj s).mono (Icc_subset_Icc_right (by linarith [min_le_left η₀ η₁]))
  refine ⟨N, u, hNe, hN4, hu, huN, hudiff, fun t ht hcross => ?_⟩
  -- the pieces are shorter than `min η₀ η₁`
  have hshift := fun n : ℤ => apply_add_intCast_mul_of_forall_add huN 0 n
  have hshort : ∀ j, t (j + 1) - t j < min η₀ η₁ :=
    hu.sub_lt_of_forall_exists_mem_Icc
      (fun x => ⟨0 + ⌊x - u 0⌋ * N, by rw [hshift]; linarith [Int.floor_le (x - u 0)]⟩)
      (fun x => ⟨0 + (⌊x - u 0⌋ + 1) * N, by
        rw [hshift]; push_cast; linarith [Int.lt_floor_add_one (x - u 0)]⟩) hufine ht hcross
  have hosc' : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ v ∈ Icc (t j) (t (j + 1)),
      |h v - h s| ≤ gap / 3 := fun j s hs v hv => by
    refine hosc v s (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hshort j, min_le_right η₀ η₁, hs.1, hs.2, hv.1, hv.2]
  refine ⟨fun j => (hinj (t j)).mono (Icc_subset_Icc_right ?_), fun j j' s hs s' hs' hss' => ?_⟩
  · have h1 := hshort j
    have h2 := hshort (j + 1)
    have h3 : j + 1 + 1 = j + 2 := by ring
    rw [h3] at h2
    linarith [min_le_left η₀ η₁]
  · rcases hgap' s s' hss' with hcong | hlt
    · exact Or.inl hcong
    refine Or.inr ?_
    rcases le_total (h s) (h s') with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hlt
      refine Or.inl fun v hv v' hv' => ?_
      have h1 := abs_le.1 (hosc' j s hs v hv)
      have h2 := abs_le.1 (hosc' j' s' hs' v' hv')
      linarith [h1.2, h2.1]
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hlt
      refine Or.inr fun v hv v' hv' => ?_
      have h1 := abs_le.1 (hosc' j s hs v hv)
      have h2 := abs_le.1 (hosc' j' s' hs' v' hv')
      linarith [h1.1, h2.2]

end Function.Periodic
