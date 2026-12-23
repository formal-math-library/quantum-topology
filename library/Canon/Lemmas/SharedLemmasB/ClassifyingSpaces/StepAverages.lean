/-
Averages of the step functions that make up the universal space of a group.
-/
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.JoinMaps
import Canon.Lemmas.Topology.ClassifyingSpaceBar

/-!
# Averages on the universal space of a group

A point `x` of the simplex `[g₀, …, gₙ]` of the universal space of a group `G` is a step function
on the unit interval, with the value `gᵢ` on an interval of length `xᵢ`.  For a map `v` of `G` into
a vector space the average of `v` over a window of the unit interval is a continuous function on
the universal space.  When some orbit in a representation of `G` is a retract of an open invariant
set by an equivariant map, the averages over the windows with rational ends give an equivariant
map of the universal space to Milnor's join.

## Main results

* `SharedLemmasB.StepAverage.exists_joinMap`: the equivariant map.
-/

universe u

open Set Function Topology

noncomputable section

namespace SharedLemmasB.StepAverage

variable {n m : ℕ}

/-- The part of a window, given by its distribution function `F`, that lies in the `i`-th of the
consecutive intervals with the lengths `x₀, …, xₙ`. -/
def share (F : ℝ → ℝ) (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  F (∑ k ∈ Finset.Iic i, x k) - F (∑ k ∈ Finset.Iio i, x k)

/-- The parts of a window in the first intervals add up. -/
theorem sum_share (F : ℝ → ℝ) (x : stdSimplex ℝ (Fin (n + 1))) (L : Finset (Fin (n + 1)))
    (hL : ∀ i ∈ L, ∀ k ≤ i, k ∈ L) : ∑ i ∈ L, share F x i = F (∑ i ∈ L, x i) - F 0 := by
  induction L using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs : s = Finset.Iio a := by
      ext k
      refine ⟨fun hk => Finset.mem_Iio.2 (ha k hk), fun hk => ?_⟩
      exact (Finset.mem_insert.1 (hL a (Finset.mem_insert_self a s) k
        (Finset.mem_Iio.1 hk).le)).resolve_left (Finset.mem_Iio.1 hk).ne
    have has : a ∉ s := fun h => (ha a h).ne rfl
    have hi : insert a s = Finset.Iic a := by
      rw [hs, Finset.Iio_insert]
    rw [Finset.sum_insert has, ih fun i hi k hk => ?_, hi, share, hs]
    · ring
    · rw [hs, Finset.mem_Iio] at hi ⊢
      exact hk.trans_lt hi

/-- The parts of a window in intervals that are joined add up. -/
theorem share_map (F : ℝ → ℝ) (θ : Fin (m + 1) →o Fin (n + 1)) (x : stdSimplex ℝ (Fin (m + 1)))
    (j : Fin (n + 1)) :
    share F (stdSimplex.map θ x) j = ∑ i with θ i = j, share F x i := by
  have hsum : ∀ M : Finset (Fin (n + 1)),
      ∑ j ∈ M, stdSimplex.map θ x j = ∑ i with θ i ∈ M, x i := fun M => by
    simp_rw [stdSimplex.map_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => θ i ∈ M) (t := M)
      fun i hi => (Finset.mem_filter.1 hi).2]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hj, h⟩, fun h => h.2⟩
  have hshare : ∀ M : Finset (Fin (n + 1)), (∀ j ∈ M, ∀ k ≤ j, k ∈ M) →
      ∑ i with θ i ∈ M, share F x i = F (∑ j ∈ M, stdSimplex.map θ x j) - F 0 := fun M hM => by
    rw [hsum, sum_share F x _ fun i hi k hk => ?_]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hM _ hi _ (θ.monotone hk)
  have h1 := hshare (Finset.Iic j) fun i hi k hk =>
    Finset.mem_Iic.2 (hk.trans (Finset.mem_Iic.1 hi))
  have h2 := hshare (Finset.Iio j) fun i hi k hk =>
    Finset.mem_Iio.2 (hk.trans_lt (Finset.mem_Iio.1 hi))
  have h3 : ∑ i with θ i ∈ Finset.Iic j, share F x i =
      ∑ i with θ i ∈ Finset.Iio j, share F x i + ∑ i with θ i = j, share F x i := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp [le_iff_lt_or_eq]
    · exact Finset.disjoint_filter.2 fun i _ h h' => (Finset.mem_Iio.1 h).ne h'
  rw [share]
  linarith

variable {G : Type u} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The average over a window of the map `v` along the step function of a point of the universal
space. -/
def average (F : ℝ → ℝ) (v : G → V) : UniversalSpace G → V :=
  Quot.lift (fun a => ∑ i, share F a.2.2 i • v (a.2.1 i)) (by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    simp only [share_map, Finset.sum_smul]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := θ)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
    rw [comp_apply, (Finset.mem_filter.1 hi).2])

/-- The average is continuous. -/
theorem continuous_average [TopologicalSpace G] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] {F : ℝ → ℝ} (hF : Continuous F) {v : G → V} (hv : Continuous v) :
    Continuous (average F v) := by
  refine UniversalSpace.continuous_of_comp_mk (continuous_sigma fun n => ?_)
  change Continuous fun a : (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)) =>
    ∑ i, share F a.2 i • v (a.1 i)
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ ?_
  · have hx : ∀ L : Finset (Fin (n + 1)), Continuous fun a : (Fin (n + 1) → G) ×
        stdSimplex ℝ (Fin (n + 1)) => ∑ k ∈ L, a.2 k := fun L => continuous_finsetSum _ fun k _ =>
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    exact (hF.comp (hx _)).sub (hF.comp (hx _))
  · exact hv.comp ((continuous_apply i).comp continuous_fst)

/-- The average is equivariant. -/
theorem average_smul [Monoid G] (F : ℝ → ℝ) {v : G → V} {T : G → V →ₗ[ℝ] V}
    (hT : ∀ g h, v (g * h) = T g (v h)) (g : G) (p : UniversalSpace G) :
    average F v (g • p) = T g (average F v p) := by
  induction p using Quot.inductionOn with
  | _ a =>
    show ∑ i, share F a.2.2 i • v (g * a.2.1 i) = T g (∑ i, share F a.2.2 i • v (a.2.1 i))
    simp [hT]

/-- The distribution function of the window from `a` to `b`. -/
def window (a b u : ℝ) : ℝ :=
  max 0 (min 1 ((u - a) / (b - a)))

/-- The distribution function is continuous. -/
theorem continuous_window (a b : ℝ) : Continuous (window a b) := by
  unfold window
  fun_prop

/-- Every point of the universal space has a constant value on a window with rational ends. -/
theorem exists_average_eq (v : G → V) (p : UniversalSpace G) :
    ∃ (a b : ℚ) (g : G), average (window a b) v p = v g := by
  induction p using Quot.inductionOn with
  | _ c =>
    obtain ⟨n, g, x⟩ := c
    obtain ⟨i, hi⟩ := stdSimplex.exists_pos x
    have hlr : ∑ k ∈ Finset.Iio i, x k < ∑ k ∈ Finset.Iic i, x k := by
      rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
      exact lt_add_of_pos_left _ hi
    obtain ⟨a, ha, har⟩ := exists_rat_btwn hlr
    obtain ⟨b, hab, hb⟩ := exists_rat_btwn har
    have h0 : ∀ u : ℝ, u ≤ a → window a b u = 0 := fun u hu => max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    have h1 : ∀ u : ℝ, b ≤ u → window a b u = 1 := fun u hu => by
      rw [window, min_eq_left ((one_le_div (by linarith)).2 (by linarith)),
        max_eq_right zero_le_one]
    have hle : ∀ {L M : Finset (Fin (n + 1))}, L ⊆ M → ∑ k ∈ L, x k ≤ ∑ k ∈ M, x k := fun h =>
      Finset.sum_le_sum_of_subset_of_nonneg h fun k _ _ => stdSimplex.zero_le x k
    refine ⟨a, b, g i, ?_⟩
    show ∑ j, share (window a b) x j • v (g j) = v (g i)
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), share, h1 _ hb.le, h0 _ ha.le,
      sub_zero, one_smul]
    rcases hj.lt_or_gt with h | h
    · rw [share, h0 _ ((hle fun k hk => ?_).trans ha.le), h0 _ ((hle fun k hk => ?_).trans ha.le),
        sub_zero, zero_smul]
      · exact Finset.mem_Iio.2 ((Finset.mem_Iio.1 hk).trans h)
      · exact Finset.mem_Iio.2 ((Finset.mem_Iic.1 hk).trans_lt h)
    · rw [share, h1 _ (hb.le.trans (hle fun k hk => ?_)), h1 _ (hb.le.trans (hle fun k hk => ?_)),
        sub_self, zero_smul]
      · exact Finset.mem_Iio.2 ((Finset.mem_Iic.1 hk).trans_lt h)
      · exact Finset.mem_Iic.2 ((Finset.mem_Iic.1 hk).trans h.le)

/-- **An equivariant map of the universal space to the join.**  Let the group `G` act linearly on
a space `V` through `T`, let `v` be the orbit map of a vector, and let `ρ` be an equivariant map
to `G` of the open set where the continuous invariant function `τ` does not vanish, with the orbit
in this set. -/
theorem exists_joinMap [Group G] [TopologicalSpace G] [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousSMul ℝ V] {v : G → V} (hv : Continuous v) {T : G → V →ₗ[ℝ] V}
    (hT : ∀ g h, v (g * h) = T g (v h)) {τ : V → ℝ} (hτ : Continuous τ) (hτ0 : ∀ w, 0 ≤ τ w)
    (hτT : ∀ g w, τ (T g w) = τ w) (hτv : τ (v 1) ≠ 0) {ρ : V → G}
    (hρ : ContinuousOn ρ {w | τ w ≠ 0}) (hρT : ∀ g w, τ w ≠ 0 → ρ (T g w) = g * ρ w) :
    ∃ f : C(UniversalSpace G, MilnorJoin.Point G), ∀ (g : G) p, f (g • p) = g • f p := by
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let A : ℕ → UniversalSpace G → V := fun n => average (window (q n).1 (q n).2) v
  have hA : ∀ n, Continuous (A n) := fun n => continuous_average (continuous_window _ _) hv
  have hAg : ∀ n (g : G) p, A n (g • p) = T g (A n p) := fun n => average_smul _ hT
  refine SharedLemmasB.exists_joinMap (fun n p => τ (A n p)) (fun n p => ρ (A n p))
    (fun n => hτ.comp (hA n)) (fun n p => hτ0 _) (fun n g p => by rw [hAg, hτT])
    (fun n => hρ.comp (hA n).continuousOn fun p hp => hp) (fun n g p hp => by rw [hAg, hρT g _ hp])
    fun p => ?_
  obtain ⟨a, b, g, h⟩ := exists_average_eq v p
  obtain ⟨n, hn⟩ := hq (a, b)
  refine ⟨n, ?_⟩
  have : A n p = T g (v 1) := by
    simp only [A, hn]
    rw [h, ← hT, mul_one]
  rwa [this, hτT]

end SharedLemmasB.StepAverage
