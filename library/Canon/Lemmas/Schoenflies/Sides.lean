/-
The two sides of a bicollared sphere.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The two sides of a bicollared sphere

Let `c : S × ℝ → M` be an open embedding of the product of a compact connected space with the
line into a simply connected, locally path connected Hausdorff space.  Then the complement of the
open band `c (S × (-1, 1))` is the union of two disjoint closed sets, one containing the lower end
`c (S × (-∞, -1])` of the collar and the other the upper end `c (S × [1, ∞))`.  The proof lifts
the map to the circle which winds once across the band through the covering of the circle by the
line.

## Main results

* `Schoenflies.isPreconnected_norm_gt`: the exterior of a ball in a real normed space of
  dimension at least two is preconnected.
* `Schoenflies.exists_sides_of_simplyConnected`: the two sides in a simply connected space.
* `Schoenflies.exists_sides`: in a real normed space of dimension at least two with compact
  closed balls, a bicollared unit sphere has two sides and one of them is bounded.
-/

open Set Metric Topology Filter

namespace Schoenflies

/-- The level function of a band: `0` below `-1`, `1` above `1`, and affine in between. -/
noncomputable def level (t : ℝ) : ℝ := max 0 (min 1 ((t + 1) / 2))

/-- The level function is continuous. -/
theorem continuous_level : Continuous level := by
  unfold level
  fun_prop

/-- The level function vanishes below `-1`. -/
theorem level_of_le {t : ℝ} (ht : t ≤ -1) : level t = 0 := by
  unfold level
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- The level function is `1` above `1`. -/
theorem level_of_ge {t : ℝ} (ht : 1 ≤ t) : level t = 1 := by
  unfold level
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The two sides of a collar.  If `c` is an open embedding of `S × ℝ`, with `S` compact and
connected, into a simply connected and locally path connected Hausdorff space, then the
complement of the open band `c (S × (-1, 1))` is the union of two disjoint closed sets, the
first containing `c (S × (-∞, -1])` and the second containing `c (S × [1, ∞))`. -/
theorem exists_sides_of_simplyConnected {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [ConnectedSpace S] [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] {c : S × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ A B : Set M, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A ∧ c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B := by
  classical
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  -- the band and its closure
  have hK₀ : IsClosed (c '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hband : IsOpen (c '' (univ ×ˢ Ioo (-1 : ℝ) 1)) :=
    hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  -- the map to the circle
  let φ : M → AddCircle (1 : ℝ) :=
    Function.extend c (fun q => ((level q.2 : ℝ) : AddCircle (1 : ℝ))) (fun _ => 0)
  have hφc : ∀ q, φ (c q) = ((level q.2 : ℝ) : AddCircle (1 : ℝ)) :=
    fun q => hc.injective.extend_apply _ _ q
  have hφ0 : ∀ x, x ∉ c '' (univ ×ˢ Ioo (-1 : ℝ) 1) → φ x = 0 := by
    intro x hx
    by_cases hxc : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := hxc
      rw [hφc]
      have hq : q.2 ∉ Ioo (-1 : ℝ) 1 := fun hq => hx ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
      rcases le_or_gt q.2 (-1) with h1 | h1
      · rw [level_of_le h1, QuotientAddGroup.mk_zero]
      · have h2 : 1 ≤ q.2 := by
          by_contra h2
          exact hq ⟨h1, not_le.mp h2⟩
        rw [level_of_ge h2]
        exact AddCircle.coe_period 1
    · exact Function.extend_apply' _ _ _ hxc
  have hφ : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxc : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := hxc
      rw [← hc.continuousAt_iff]
      have : φ ∘ c = fun q => ((level q.2 : ℝ) : AddCircle (1 : ℝ)) := funext hφc
      rw [this]
      exact ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_level.comp continuous_snd)).continuousAt
    · have hx : x ∈ (c '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := by
        rintro ⟨q, -, rfl⟩
        exact hxc ⟨q, rfl⟩
      refine (continuousAt_const (y := (0 : AddCircle (1 : ℝ)))).congr ?_
      filter_upwards [hK₀.isOpen_compl.mem_nhds hx] with y hy
      refine (hφ0 y ?_).symm
      rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact hy ⟨q, ⟨mem_univ _, Ioo_subset_Icc_self hq⟩, rfl⟩
  -- the lift to the line
  obtain ⟨F, ⟨hF0, hFφ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨φ, hφ⟩ (c (s₀, 0)) (level 0) (hφc (s₀, 0)).symm
  have hFφ' : ∀ x, ((F x : ℝ) : AddCircle (1 : ℝ)) = φ x := fun x => congrFun hFφ x
  -- on the collar the lift is the level function
  have hFc : ∀ q, F (c q) = level q.2 := by
    have := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (g₁ := fun q : S × ℝ => F (c q)) (g₂ := fun q : S × ℝ => level q.2)
      (F.continuous.comp hc.continuous) (continuous_level.comp continuous_snd)
      (funext fun q => (hFφ' (c q)).trans (hφc q)) (s₀, 0) hF0
    exact fun q => congrFun this q
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  refine ⟨{x | F x ≤ 1 / 2} \ c '' (univ ×ˢ Ioo (-1 : ℝ) 1),
    {x | 1 / 2 ≤ F x} \ c '' (univ ×ˢ Ioo (-1 : ℝ) 1),
    (isClosed_le F.continuous continuous_const).sdiff hband,
    (isClosed_le continuous_const F.continuous).sdiff hband, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨hx1, hx⟩ ⟨hx2, -⟩
    have hFx : F x = 1 / 2 := le_antisymm hx1 hx2
    have := hFφ' x
    rw [hFx, hφ0 x hx] at this
    exact hhalf this
  · ext x
    constructor
    · rintro (⟨-, hx⟩ | ⟨-, hx⟩) <;> exact hx
    · intro hx
      rcases le_total (F x) (1 / 2) with h1 | h1
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨h1, hx⟩
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change F (c q) ≤ 1 / 2
      rw [hFc, level_of_le hq]
      norm_num
    · rintro ⟨q', ⟨-, hq'⟩, hqq'⟩
      rw [hc.injective hqq'] at hq'
      exact absurd hq (not_le.mpr hq'.1)
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change 1 / 2 ≤ F (c q)
      rw [hFc, level_of_ge hq]
      norm_num
    · rintro ⟨q', ⟨-, hq'⟩, hqq'⟩
      rw [hc.injective hqq'] at hq'
      exact absurd hq (not_le.mpr hq'.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior of a ball about the origin in a real normed space of dimension at least two
is preconnected. -/
theorem isPreconnected_norm_gt (h : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : E | R < ‖x‖} := by
  have hp : IsPreconnected (sphere (0 : E) 1 ×ˢ Ioi R) :=
    (isPreconnected_sphere h 0 1).prod isPreconnected_Ioi
  have him : {x : E | R < ‖x‖} = (fun p : E × ℝ => p.2 • p.1) '' (sphere (0 : E) 1 ×ˢ Ioi R) := by
    ext x
    constructor
    · intro h1
      have hx : 0 < ‖x‖ := lt_of_le_of_lt hR h1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, h1⟩, ?_⟩
      · simp [norm_smul, hx.ne']
      · simp [smul_smul, hx.ne']
    · rintro ⟨⟨s, t⟩, ⟨hs, ht1⟩, rfl⟩
      have hs' : ‖s‖ = 1 := by simpa using hs
      have ht : 0 < t := lt_of_le_of_lt hR ht1
      change R < ‖t • s‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hs', mul_one]
      exact ht1
  rw [him]
  exact hp.image _ (by fun_prop)

/-- The two sides of a bicollared sphere in a real normed space of dimension at least two with
compact closed balls.  If `c` is an open embedding of `S × ℝ`, `S` the unit sphere, then the
complement of the open band `c (S × (-1, 1))` is the union of two disjoint closed sets, the
first containing `c (S × (-∞, -1])` and the second containing `c (S × [1, ∞))`, and one of the
two is bounded. -/
theorem exists_sides [ProperSpace E] (h : 1 < Module.rank ℝ E) {c : sphere (0 : E) 1 × ℝ → E}
    (hc : IsOpenEmbedding c) :
    ∃ A B : Set E, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      A ∪ B = (c '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ∧
      c '' (univ ×ˢ Iic (-1 : ℝ)) ⊆ A ∧ c '' (univ ×ˢ Ici (1 : ℝ)) ⊆ B ∧
      (Bornology.IsBounded A ∨ Bornology.IsBounded B) := by
  have : ConnectedSpace (sphere (0 : E) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere h 0 zero_le_one)
  obtain ⟨A, B, hA, hB, hAB, hcover, hcA, hcB⟩ := exists_sides_of_simplyConnected hc
  refine ⟨A, B, hA, hB, hAB, hcover, hcA, hcB, ?_⟩
  have hK₀ : IsCompact (c '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image hc.continuous
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall (0 : E)
  have hext : IsPreconnected {x : E | max R 0 < ‖x‖} := isPreconnected_norm_gt h (le_max_right R 0)
  have hsub : {x : E | max R 0 < ‖x‖} ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    rintro ⟨q, ⟨-, hq⟩, rfl⟩
    have := hR ⟨q, ⟨mem_univ _, Ioo_subset_Icc_self hq⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    exact absurd ((le_max_left R 0).trans_lt hx) (not_lt.mpr this)
  have hbdd : ∀ C D : Set E, Disjoint C D → {x : E | max R 0 < ‖x‖} ⊆ C → Bornology.IsBounded D := by
    intro C D hCD hC
    refine (isBounded_closedBall (x := (0 : E)) (r := max R 0)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact Set.disjoint_left.mp hCD (hC (not_le.mp hlt)) hx
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hext A B hA hB hsub
    (by rw [hAB.inter_eq, inter_empty]) with h1 | h1
  · exact Or.inr (hbdd A B hAB h1)
  · exact Or.inl (hbdd B A hAB.symm h1)

end Schoenflies
