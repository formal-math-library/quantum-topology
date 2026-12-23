/-
Maps with several values at each point, continuous up to the order of the values.
-/
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Many-valued maps

An `N`-valued map `F` gives `N` vectors `F x k` at each point `x`, in an order that has no meaning:
the values at near points are near each other in a suitable order.

## Main definitions

* `SignedZeros.IsManyContinuousAt F x`: the map `F` is continuous at `x`.

## Main results

* `SignedZeros.IsManyContinuousAt.eventually_split`: near a point an `N`-valued map splits into `N`
  branches.
* `SignedZeros.exists_pos_le_norm_many`: maps without zeros on a compact set.
-/

open Filter Metric Set
open scoped Topology

noncomputable section

namespace SignedZeros

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] {ε : ι → ℝ} (h : ∀ i, 0 < ε i) :
    ∃ δ > 0, ∀ i, δ ≤ ε i := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r ≤ ε i := eventually_all.2 fun i =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (h i))
  obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨r, hr', hr⟩

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] {N : ℕ}

/-- The `N`-valued map `F` is **continuous** at `x`, up to the order of its values. -/
def IsManyContinuousAt (F : X → Fin N → E) (x : X) : Prop :=
  ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∃ π : Equiv.Perm (Fin N), ∀ k, ‖F y (π k) - F x k‖ < ε

variable {F : X → Fin N → E} {x x₀ : X} {K : Set X}

namespace IsManyContinuousAt

/-- Conditions that hold near the values of an `N`-valued map at `x` hold near its values at the
points near `x`, in a suitable order. -/
theorem eventually_exists_perm (hF : IsManyContinuousAt F x) {p : Fin N → E × X → Prop}
    (h : ∀ k, ∀ᶠ q in 𝓝 (F x k, x), p k q) :
    ∀ᶠ y in 𝓝 x, ∃ π : Equiv.Perm (Fin N), ∀ k, ∀ᶠ q in 𝓝 (F y (π k), y), p k q := by
  have h1 (k : Fin N) : ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ w, ‖w - F x k‖ < ε →
      ∀ᶠ q in 𝓝 (w, y), p k q := by
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h k)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ε, hε, (eventually_eventually_nhds.2 hV).mono fun y hy w hw => ?_⟩
    exact mem_of_superset (prod_mem_nhds (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hw)) hy)
      fun q hq => hUV ⟨hεU hq.1, hq.2⟩
  choose ε hε h1 using h1
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
  filter_upwards [hF δ hδ, eventually_all.2 h1] with y ⟨π, hπ⟩ hy
  exact ⟨π, fun k => hy k _ ((hπ k).trans_le (hδε k))⟩

/-- Near a point an `N`-valued map splits into `N` branches. -/
theorem eventually_split {Y : Type*} {G : E → X → Y} (hF : IsManyContinuousAt F x₀)
    (hG : ∀ k, ∀ᶠ q in 𝓝 (F x₀ k, x₀), G q.1 q.2 = G (F x₀ k) q.2) :
    ∀ᶠ x in 𝓝 x₀, ∃ π : Equiv.Perm (Fin N), ∀ k, G (F x (π k)) =ᶠ[𝓝 x] G (F x₀ k) := by
  filter_upwards [hF.eventually_exists_perm hG] with x ⟨π, hπ⟩
  exact ⟨π, fun k => (Continuous.prodMk_right _).continuousAt.eventually (hπ k)⟩

/-- Functions of the value and the point that do not depend on the value near those of an `N`-valued
map give `N`-valued maps. -/
theorem comp_adapted {E' : Type*} [NormedAddCommGroup E'] {G : E → X → E'}
    (hF : IsManyContinuousAt F x) (hG : ∀ k, ∀ᶠ q in 𝓝 (F x k, x), G q.1 q.2 = G (F x k) q.2)
    (hc : ∀ k, ContinuousAt (G (F x k)) x) : IsManyContinuousAt (fun y k => G (F y k) y) x := by
  intro ε hε
  have h (k : Fin N) : ∀ᶠ y in 𝓝 x, ‖G (F x k) y - G (F x k) x‖ < ε :=
    ((hc k).sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hF.eventually_split hG, eventually_all.2 h] with y ⟨π, hπ⟩ hy
  exact ⟨π, fun k => by rw [(hπ k).eq_of_nhds]; exact hy k⟩

/-- The branches of an `N`-valued map that moves are near those at the time `t₀`. -/
theorem eventually_exists_perm_pair {T Y : Type*} [TopologicalSpace T] {F : T → X → Fin N → E}
    {t₀ : T} (hF : IsManyContinuousAt (fun q : T × X => F q.1 q.2) (t₀, x)) {G : E → X → Y}
    (hG : ∀ k, ∀ᶠ q in 𝓝 (F t₀ x k, x), G q.1 q.2 = G (F t₀ x k) q.2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 (t₀, x), ∃ π : Equiv.Perm (Fin N), ∀ k,
      (∀ᶠ p in 𝓝 (F q.1 q.2 (π k), q.2), G p.1 p.2 = G (F t₀ q.2 k) p.2) ∧
        ‖F q.1 q.2 (π k) - F t₀ q.2 k‖ < δ := by
  have h (k : Fin N) : ∀ᶠ q : E × T × X in 𝓝 (F t₀ x k, (t₀, x)),
      (∀ᶠ p in 𝓝 (q.1, q.2.2), G p.1 p.2 = G (F t₀ x k) p.2) ∧ ‖q.1 - F t₀ x k‖ < δ / 2 := by
    have h1 : Continuous fun q : E × T × X => (q.1, q.2.2) := by fun_prop
    have h2 : Continuous fun q : E × T × X => ‖q.1 - F t₀ x k‖ := by fun_prop
    exact (h1.continuousAt.eventually (eventually_eventually_nhds.2 (hG k))).and
      (h2.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hδ)))
  have h1 := hF.eventually_exists_perm h
  have h2 : Continuous fun q : T × X => (t₀, q.2) := by fun_prop
  filter_upwards [h1, (h2.tendsto (t₀, x)).eventually h1] with q ⟨π, hπ⟩ ⟨π', hπ'⟩
  refine ⟨π'.symm.trans π, fun k => ?_⟩
  obtain ⟨h3, h4⟩ := (hπ (π'.symm k)).self_of_nhds
  obtain ⟨h5, h6⟩ := (hπ' (π'.symm k)).self_of_nhds
  rw [π'.apply_symm_apply] at h5 h6
  refine ⟨?_, ?_⟩
  · have h7 : ∀ᶠ y in 𝓝 q.2, G (F t₀ q.2 k) y = G (F t₀ x (π'.symm k)) y :=
      (Continuous.prodMk_right _).continuousAt.eventually h5
    filter_upwards [h3, continuousAt_snd.eventually h7] with p hp hp'
    exact hp.trans hp'.symm
  · have h7 := norm_sub_le (F q.1 q.2 (π (π'.symm k)) - F t₀ x (π'.symm k))
      (F t₀ q.2 k - F t₀ x (π'.symm k))
    rw [sub_sub_sub_cancel_right] at h7
    exact h7.trans_lt (by simpa using add_lt_add h4 h6)

/-- The branches that go through a zero are those with small values nearby. -/
theorem eventually_exists_branches (hF : IsManyContinuousAt F x₀) {g : Fin N → X → E}
    (hg : ∀ k, F x₀ k = 0 → ContinuousAt (g k) x₀ ∧ g k x₀ = 0)
    (hFg : ∀ᶠ x in 𝓝 x₀, ∃ π : Equiv.Perm (Fin N), ∀ k, F x₀ k = 0 → F x (π k) = g k x) :
    ∃ m > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∃ π : Equiv.Perm (Fin N), ∀ k,
      (F x₀ k = 0 → F x (π k) = g k x) ∧ (F x₀ k ≠ 0 → m ≤ ‖F x (π k)‖) := by
  classical
  obtain ⟨m, hm, h⟩ := exists_pos_forall_le
    (ε := fun k : {k // F x₀ k ≠ 0} => ‖F x₀ k‖ / 2) fun k => half_pos (norm_pos_iff.2 k.2)
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ k, F x₀ k = 0 → ‖g k x‖ < m := eventually_all.2 fun k => by
    by_cases h0 : F x₀ k = 0
    · exact ((hg k h0).1.norm.eventually (gt_mem_nhds (by simpa [(hg k h0).2] using hm))).mono
        fun x hx _ => hx
    · simp [h0]
  refine ⟨m, hm, ?_⟩
  filter_upwards [hF m hm, hFg, h1] with x ⟨π, hπ⟩ ⟨π', hπ'⟩ hx
  let A : Finset (Fin N) := {k | F x₀ k = 0}
  let B : Finset (Fin N) := {k | ‖F x k‖ < m}
  have hAB : A.map π.toEmbedding = B := by
    ext l
    rw [Finset.mem_map_equiv, Finset.mem_filter_univ, Finset.mem_filter_univ]
    have h2 := hπ (π.symm l)
    rw [π.apply_symm_apply] at h2
    refine ⟨fun h0 => by rwa [h0, sub_zero] at h2, fun hl => by_contra fun h0 => ?_⟩
    have h3 := norm_sub_norm_le (F x₀ (π.symm l)) (F x l)
    rw [norm_sub_rev] at h3
    linarith [h ⟨_, h0⟩]
  have hAB' : A.map π'.toEmbedding = B := by
    refine Finset.eq_of_subset_of_card_le (fun l hl => ?_) (by simp [← hAB])
    rw [Finset.mem_map_equiv, Finset.mem_filter_univ] at hl
    have h2 := hπ' _ hl
    rw [π'.apply_symm_apply] at h2
    rw [Finset.mem_filter_univ, h2]
    exact hx _ hl
  refine ⟨π', fun k => ⟨hπ' k, fun h0 => le_of_not_gt fun hk => h0 ?_⟩⟩
  have h2 : π' k ∈ A.map π'.toEmbedding := by
    rw [hAB', Finset.mem_filter_univ]
    exact hk
  rwa [Finset.mem_map_equiv, π'.symm_apply_apply, Finset.mem_filter_univ] at h2

end IsManyContinuousAt

/-- The points of a compact set with a value in a closed set form a compact set. -/
theorem isCompact_setOf_exists_mem [T2Space X] {S : Set E} (hS : IsClosed S) (hK : IsCompact K)
    (hF : ∀ x ∈ K, IsManyContinuousAt F x) : IsCompact {x ∈ K | ∃ k, F x k ∈ S} := by
  refine hK.of_isClosed_subset (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
    fun x hx => hx.1
  by_cases hxK : x ∈ K
  · have h (k : Fin N) : ∀ᶠ q in 𝓝 (F x k, x), q.1 ∉ S :=
      continuousAt_fst.eventually (hS.isOpen_compl.mem_nhds fun h => hx ⟨hxK, k, h⟩)
    filter_upwards [(hF x hxK).eventually_exists_perm h] with y ⟨π, hπ⟩ ⟨_, k, hk⟩
    have h1 := (hπ (π.symm k)).self_of_nhds
    rw [π.apply_symm_apply] at h1
    exact h1 hk
  · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy hy' using hy hy'.1

/-- A map without zeros on a compact set is bounded below there. -/
theorem exists_pos_le_norm_many (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (h0 : ∀ x ∈ K, ∀ k, F x k ≠ 0) : ∃ m > (0 : ℝ), ∀ x ∈ K, ∀ k, m ≤ ‖F x k‖ := by
  refine hK.induction_on (p := fun S => ∃ m > (0 : ℝ), ∀ x ∈ S, ∀ k, m ≤ ‖F x k‖) ⟨1, one_pos, by
    simp⟩ (fun S S' hS ⟨m, hm, h⟩ => ⟨m, hm, fun x hx => h x (hS hx)⟩)
    (fun S S' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => ⟨min m m', lt_min hm hm', fun x hx k => hx.elim
      (fun hx => (min_le_left _ _).trans (h x hx k)) fun hx =>
        (min_le_right _ _).trans (h' x hx k)⟩) fun x hx => ?_
  obtain ⟨m, hm, h⟩ := exists_pos_forall_le fun k => half_pos (norm_pos_iff.2 (h0 x hx k))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hF x hx m hm), m, hm, ?_⟩
  rintro y ⟨π, hπ⟩ k
  have h1 := hπ (π.symm k)
  rw [π.apply_symm_apply] at h1
  have h2 := norm_sub_norm_le (F x (π.symm k)) (F y k)
  rw [norm_sub_rev] at h2
  linarith [h (π.symm k)]

end SignedZeros
