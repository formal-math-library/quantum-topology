/-
Local constancy of the class of a core system in one of its curves.
-/
import Canon.Lemmas.Skein.Homotopy.Hybrid
import Canon.Lemmas.Skein.Homotopy.LoopCurve

/-!
# Local constancy in one core curve

Let `γ` be a loop in the interior of an oriented three-manifold `M`.  We show that `γ` has a
neighbourhood `N` in the space of loops such that any two core systems which differ only in one
curve, traced by a loop of `N` in both systems, are related by every core relation which allows
arc moves.

The neighbourhood is given by a *chain of charts*: the circle is cut into `m` equal arcs, the
`a`-th arc of `γ` lies in the image of a whole-space chart `ψ a`, and the `j`-th cutting point of
`γ` lies in the image of a whole-space chart `φ j` inside the images of the two neighbouring
charts `ψ`.  The loops of `N` are those which *follow* the chain in the same way.

If the two curves `k` and `k'` do not meet, one passes from `k` to `k'` through the hybrids of
`Canon.Lemmas.Skein.Homotopy.Hybrid`: the curve which follows `k'` up to the `j`-th cutting point,
crosses over to `k` by a bridge inside the chart `φ j`, and follows `k` from there on.  Each step
changes an arc inside one chart `ψ a`, so it is an arc move.  In general a third curve following
the chain and missing both systems is found by density of knots, and one passes through it.

## Main results

* `Skein.Homotopy.exists_isWholeChartChain`: every loop in the interior follows a chain of charts.
* `Skein.Homotopy.rel_update_of_forall_ne`: the case of two curves which do not meet.
* `Skein.Homotopy.exists_isOpen_forall_rel_update`: local constancy.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A **chain of charts** with `m` links: whole-space charts `ψ a` for the arcs and `φ j` for the
cutting points of a circle cut into `m ≥ 2` arcs, such that the image of `φ j` lies in the images
of the charts `ψ` of the two arcs which meet at the `j`-th cutting point. -/
structure IsWholeChartChain (o : Manifold.Orientation I M) (m : ℕ)
    (ψ φ : ℕ → EuclideanSpace ℝ (Fin 3) → M) (g h : ℕ → M → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- There are at least two arcs. -/
  two_le : 2 ≤ m
  /-- The charts of the arcs are whole-space charts. -/
  arc : ∀ a, IsWholeChart o (ψ a) (g a)
  /-- The charts of the cutting points are whole-space charts. -/
  junction : ∀ j, IsWholeChart o (φ j) (h j)
  /-- The chart of a cutting point lies in the chart of the arc beginning there. -/
  subset : ∀ a < m, range (φ a) ⊆ range (ψ a)
  /-- The chart of a cutting point lies in the chart of the arc ending there. -/
  subset_succ : ∀ a, a + 1 < m → range (φ (a + 1)) ⊆ range (ψ a)
  /-- The chart of the cutting point `0` lies in the chart of the last arc. -/
  subset_last : range (φ 0) ⊆ range (ψ (m - 1))

/-- The curve `k` **follows** the chain of charts `ψ`, `φ` with `m` links: it maps the parameters
from `a / m` to `(a + 1) / m` into the image of `ψ a`, and the parameter `j / m` into the image of
`φ j`. -/
def Follows (m : ℕ) (ψ φ : ℕ → EuclideanSpace ℝ (Fin 3) → M) (k : ℝ → M) : Prop :=
  (∀ a < m, ∀ s, (a : ℝ) / m ≤ s → s ≤ (a + 1) / m → k s ∈ range (ψ a)) ∧
    ∀ j < m, k (j / m) ∈ range (φ j)

/-- **Chains of charts exist.**  Every loop in the interior of an oriented three-manifold follows
a chain of charts. -/
theorem exists_isWholeChartChain (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (γ : C(Circle, M)) (hγ : ∀ z, I.IsInteriorPoint (γ z)) :
    ∃ (m : ℕ) (ψ φ : ℕ → EuclideanSpace ℝ (Fin 3) → M)
      (g h : ℕ → M → EuclideanSpace ℝ (Fin 3)),
      IsWholeChartChain o m ψ φ g h ∧ Follows m ψ φ (loopCurve γ) := by
  -- a chart around every point of the loop
  have hex : ∀ t : ℝ, ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (g : M → EuclideanSpace ℝ (Fin 3)),
      IsWholeChart o ψ g ∧ ψ 0 = loopCurve γ t := fun t => by
    obtain ⟨ψ, g, h1, h2, -⟩ := exists_isWholeChart o hE (hγ (Circle.exp (2 * Real.pi * t)))
      (univ_mem (f := 𝓝 _))
    exact ⟨ψ, g, h1, h2⟩
  choose Ψ G hΨ hΨ0 using hex
  -- a Lebesgue number of the cover of `[0, 1]` by the preimages of the charts
  have hopen : ∀ t, IsOpen (loopCurve γ ⁻¹' range (Ψ t)) := fun t =>
    (hΨ t).isOpen_range.preimage (continuous_loopCurve γ)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ t, loopCurve γ ⁻¹' range (Ψ t) := fun t _ =>
    mem_iUnion.2 ⟨t, 0, hΨ0 t⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set m : ℕ := N + 2 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hmδ : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hδ] at hN
    have : (m : ℝ) = N + 2 := by rw [hm]; push_cast; ring
    nlinarith
  -- the charts of the arcs
  have hex' : ∀ a : ℕ, ∃ t : ℝ, a < m → Metric.ball ((a : ℝ) / m) δ ⊆ loopCurve γ ⁻¹' range (Ψ t) := by
    intro a
    by_cases ha : a < m
    · have hle : (a : ℝ) ≤ m := by exact_mod_cast ha.le
      obtain ⟨t, ht⟩ := hleb ((a : ℝ) / m) ⟨by positivity, (div_le_one hm0).2 hle⟩
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose t ht using hex'
  have harc : ∀ a < m, ∀ s, (a : ℝ) / m ≤ s → s ≤ (a + 1) / m →
      loopCurve γ s ∈ range (Ψ (t a)) := by
    intro a ha s hs1 hs2
    refine ht a ha ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rw [add_div] at hs2
    constructor <;> linarith
  -- the cutting points
  have hcut : ∀ j < m, loopCurve γ (j / m) ∈
      range (Ψ (t j)) ∩ range (Ψ (t (if j = 0 then m - 1 else j - 1))) := by
    intro j hj
    refine ⟨harc j hj _ le_rfl (by rw [div_le_div_iff_of_pos_right hm0]; linarith), ?_⟩
    by_cases hj0 : j = 0
    · rw [if_pos hj0, hj0, Nat.cast_zero, zero_div, ← loopCurve_add_one, zero_add]
      have h1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      refine harc (m - 1) (by omega) 1 ?_ ?_
      · rw [div_le_one hm0, ← h1]; linarith
      · rw [h1, div_self hm0.ne']
    · rw [if_neg hj0]
      have h1 : ((j - 1 : ℕ) : ℝ) + 1 = j := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      refine harc (j - 1) (by omega) _ ?_ ?_
      · rw [div_le_div_iff_of_pos_right hm0, ← h1]; linarith
      · rw [h1]
  have hex'' : ∀ j : ℕ, ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (h : M → EuclideanSpace ℝ (Fin 3)),
      IsWholeChart o φ h ∧ (j < m → φ 0 = loopCurve γ (j / m) ∧
        range φ ⊆ range (Ψ (t j)) ∩ range (Ψ (t (if j = 0 then m - 1 else j - 1)))) := by
    intro j
    by_cases hj : j < m
    · obtain ⟨φ, h, h1, h2, h3⟩ := exists_isWholeChart o hE
        (hγ (Circle.exp (2 * Real.pi * (j / m))))
        (((hΨ (t j)).isOpen_range.inter
          (hΨ (t (if j = 0 then m - 1 else j - 1))).isOpen_range).mem_nhds (hcut j hj))
      exact ⟨φ, h, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨Ψ 0, G 0, hΨ 0, fun h => absurd h hj⟩
  choose φ h hφ hφ' using hex''
  refine ⟨m, fun a => Ψ (t a), φ, fun a => G (t a), h,
    ⟨by omega, fun a => hΨ (t a), hφ, fun a ha => ((hφ' a ha).2.trans inter_subset_left),
      fun a ha => ?_, ?_⟩, harc, fun j hj => ⟨0, (hφ' j hj).1⟩⟩
  · have := (hφ' (a + 1) ha).2.trans inter_subset_right
    rwa [if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel] at this
  · have := (hφ' 0 (by omega)).2.trans inter_subset_right
    rwa [if_pos rfl] at this

omit [IsManifold I ∞ M] in
/-- The loops whose curves follow a chain of charts form an open set of loops. -/
theorem isOpen_setOf_follows {m : ℕ} {ψ φ : ℕ → EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ∀ a, IsOpen (range (ψ a))) (hφ : ∀ j, IsOpen (range (φ j))) :
    IsOpen {δ : C(Circle, M) | Follows m ψ φ (loopCurve δ)} := by
  have h1 : ∀ a : ℕ, IsOpen {δ : C(Circle, M) | ∀ s, (a : ℝ) / m ≤ s → s ≤ (a + 1) / m →
      loopCurve δ s ∈ range (ψ a)} := by
    intro a
    have hK : IsCompact ((fun s : ℝ => Circle.exp (2 * Real.pi * s)) ''
        Icc ((a : ℝ) / m) ((a + 1) / m)) := isCompact_Icc.image (by fun_prop)
    convert ContinuousMap.isOpen_setOfPred_mapsTo hK (hψ a) using 1
    ext δ
    constructor
    · rintro hδ _ ⟨s, hs, rfl⟩
      exact hδ s hs.1 hs.2
    · intro hδ s hs1 hs2
      exact hδ (mem_image_of_mem _ ⟨hs1, hs2⟩)
  have h2 : ∀ j : ℕ, IsOpen {δ : C(Circle, M) | loopCurve δ (j / m) ∈ range (φ j)} := fun j =>
    (hφ j).preimage (continuous_eval_const (Circle.exp (2 * Real.pi * (j / m))))
  have h3 : {δ : C(Circle, M) | Follows m ψ φ (loopCurve δ)} =
      (⋂ a ∈ Iio m, {δ : C(Circle, M) | ∀ s, (a : ℝ) / m ≤ s → s ≤ (a + 1) / m →
        loopCurve δ s ∈ range (ψ a)}) ∩
      ⋂ j ∈ Iio m, {δ : C(Circle, M) | loopCurve δ (j / m) ∈ range (φ j)} := by
    ext δ
    simp only [Follows, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iio]
  rw [h3]
  exact ((finite_Iio m).isOpen_biInter fun a _ => h1 a).inter
    ((finite_Iio m).isOpen_biInter fun j _ => h2 j)

omit [IsManifold I ∞ M] in
/-- Replacing one curve of a core system by a knot which misses the other curves gives a core
system. -/
theorem isCoreSystem_update {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n)
    {k : ℝ → M} (hk : IsCoreSystem I fun _ : Fin 1 => k)
    (hne : ∀ j, j ≠ i → ∀ s t, k t ≠ c j s) : IsCoreSystem I (update c i k) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j j' s s' hss' => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hk.1 0
    · rw [update_of_ne hj]; exact hc.1 j
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hk.2.1 0
    · rw [update_of_ne hj]; exact hc.2.1 j
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hk.2.2.1 0
    · rw [update_of_ne hj]; exact hc.2.2.1 j
  · rcases eq_or_ne j i with hj | hj <;> rcases eq_or_ne j' i with hj' | hj'
    · rw [hj, hj', update_self] at hss'
      exact ⟨hj.trans hj'.symm, (hk.2.2.2.1 0 0 s s' hss').2⟩
    · rw [hj, update_self, update_of_ne hj'] at hss'
      exact absurd hss' (hne j' hj' s' s)
    · rw [hj', update_self, update_of_ne hj] at hss'
      exact absurd hss'.symm (hne j hj s s')
    · rw [update_of_ne hj, update_of_ne hj'] at hss'
      exact hc.2.2.2.1 j j' s s' hss'
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]; exact hk.2.2.2.2 0
    · rw [update_of_ne hj]; exact hc.2.2.2.2 j

variable {o : Manifold.Orientation I M} {r : CoreRelation o} {m : ℕ}
  {ψ φ : ℕ → EuclideanSpace ℝ (Fin 3) → M} {g h : ℕ → M → EuclideanSpace ℝ (Fin 3)}

/-- **Local constancy for curves which do not meet.**  Let `c` be a core system of an oriented
three-manifold and `k'` a closed curve which does not meet the curve `c i` and which may replace
it in the core system.  If `c i` and `k'` follow the same chain of charts, the core system `c` and
the core system with `k'` in place of `c i` are related. -/
theorem rel_update_of_forall_ne 
    (hArc : ArcMove r) (hch : IsWholeChartChain o m ψ φ g h) {n : ℕ} {c : Fin n → ℝ → M}
    {i : Fin n} {k' : ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I (update c i k'))
    (hne : ∀ s t, c i s ≠ k' t) (hk : Follows m ψ φ (c i)) (hk' : Follows m ψ φ k') :
    r.Rel c (update c i k') := by
  have hm := hch.two_le
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hupd : update c i k' i = k' := update_self i k' c
  have hk'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ k' := hupd ▸ hc'.1 i
  have hk'per : ∀ s, k' (s + 1) = k' s := hupd ▸ hc'.2.1 i
  have hk'imm : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I k' s) := hupd ▸ hc'.2.2.1 i
  have hk'int : ∀ s, I.IsInteriorPoint (k' s) := hupd ▸ hc'.2.2.2.2 i
  -- the width of the bridges
  obtain ⟨τ, hτ, hτm, hτφ⟩ : ∃ τ : ℝ, 0 < τ ∧ 8 * τ * m < 1 ∧ ∀ j < m, ∀ s : ℝ,
      |s - j / m| ≤ 2 * τ → c i s ∈ range (φ j) ∧ k' s ∈ range (φ j) := by
    have h1 : ∀ j ∈ Finset.range m, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ s : ℝ, |s - j / m| ≤ 2 * τ →
        c i s ∈ range (φ j) ∧ k' s ∈ range (φ j) := by
      intro j hj
      have hopen : IsOpen {s | c i s ∈ range (φ j) ∧ k' s ∈ range (φ j)} :=
        ((hch.junction j).isOpen_range.preimage (hc.1 i).continuous).inter
          ((hch.junction j).isOpen_range.preimage hk'sm.continuous)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (j / m)
        ⟨hk.2 j (Finset.mem_range.1 hj), hk'.2 j (Finset.mem_range.1 hj)⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ε / 2 by positivity)] with τ hτ s hs
      exact hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith [hτ.2])
    have h2 : ∀ᶠ τ : ℝ in 𝓝[>] 0, 8 * τ * m < 1 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (8 * m) by positivity)] with τ hτ
      have := hτ.2
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨τ, ⟨h3, h4⟩, h5⟩ :=
      ((((Finset.range m).eventually_all).2 h1).and h2 |>.and self_mem_nhdsWithin).exists
    exact ⟨τ, h5, h4, fun j hj => h3 j (Finset.mem_range.2 hj)⟩
  -- both curves map the widened arcs into the charts of the arcs
  have hG : ∀ a < m, ∀ s, (a : ℝ) / m - 2 * τ ≤ s → s ≤ (a + 1) / m + 2 * τ →
      c i s ∈ range (ψ a) ∧ k' s ∈ range (ψ a) := by
    intro a ha s hs1 hs2
    rcases lt_or_ge s ((a : ℝ) / m) with h1 | h1
    · have := hτφ a ha s (by rw [abs_le]; constructor <;> linarith)
      exact ⟨hch.subset a ha this.1, hch.subset a ha this.2⟩
    · rcases le_or_gt s (((a : ℝ) + 1) / m) with h2 | h2
      · exact ⟨hk.1 a ha s h1 h2, hk'.1 a ha s h1 h2⟩
      · by_cases ha' : a + 1 < m
        · have := hτφ (a + 1) ha' s (by rw [abs_le]; push_cast; constructor <;> linarith)
          exact ⟨hch.subset_succ a ha' this.1, hch.subset_succ a ha' this.2⟩
        · have ham : a = m - 1 := by omega
          have h1m : ((a : ℝ) + 1) / m = 1 := by
            have : (a : ℝ) + 1 = m := by exact_mod_cast (by omega : a + 1 = m)
            rw [this, div_self hm0.ne']
          rw [h1m] at hs2 h2
          have := hτφ 0 (by omega) (s - 1)
            (by rw [Nat.cast_zero, zero_div, sub_zero, abs_le]; constructor <;> linarith)
          have e1 : c i s = c i (s - 1) := by
            have := hc.2.1 i (s - 1)
            rwa [sub_add_cancel] at this
          have e2 : k' s = k' (s - 1) := by
            have := hk'per (s - 1)
            rwa [sub_add_cancel] at this
          rw [e1, e2, ham]
          exact ⟨hch.subset_last this.1, hch.subset_last this.2⟩
  -- the bridge at the parameter `0`
  let y₀ : Option (Fin n) → ℝ → M := fun j => j.elim k' c
  have hy₀ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y₀ j) := by
    rintro (_ | j)
    · exact hk'sm
    · exact hc.1 j
  have hτ0 : ∀ s : ℝ, |s - 0| < 2 * τ → |s - ((0 : ℕ) : ℝ) / m| ≤ 2 * τ := fun s hs => by
    rw [Nat.cast_zero, zero_div]; exact hs.le
  obtain ⟨B₀, hB₀⟩ := exists_isBridge (hch.junction 0) (hc.1 i) hk'sm (hc.2.2.1 i) hk'imm
    (hc.2.2.2.2 i) hk'int hτ (σ := 0) (fun s hs => (hτφ 0 (by omega) s (hτ0 s hs)).1)
    (fun s hs => (hτφ 0 (by omega) s (hτ0 s hs)).2) y₀ hy₀
  have hD : IsHybridBase I c i k' τ (range (φ 0)) (⋃ j, range (y₀ j)) B₀ :=
    ⟨hc, hc', hne, hτ, hB₀, fun j t => mem_iUnion.2 ⟨some j, t, rfl⟩,
      fun t => mem_iUnion.2 ⟨none, t, rfl⟩⟩
  -- the bridges at the other cutting points
  let y : Option (Option (Fin n)) → ℝ → M := fun j => j.elim B₀ y₀
  have hy : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y j) := by
    rintro (_ | j)
    · exact hB₀.contMDiff
    · exact hy₀ j
  have hJex : ∀ j : ℕ, ∃ B : ℝ → M, 1 ≤ j → j < m →
      IsJunction I c i k' τ B₀ (j / m) (range (φ j)) (⋃ l, range (y l)) B := by
    intro j
    by_cases hj : 1 ≤ j ∧ j < m
    · obtain ⟨B, hB⟩ := exists_isBridge (hch.junction j) hk'sm (hc.1 i) hk'imm (hc.2.2.1 i)
        hk'int (hc.2.2.2.2 i) hτ (σ := j / m) (fun s hs => (hτφ j hj.2 s hs.le).2)
        (fun s hs => (hτφ j hj.2 s hs.le).1) y hy
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
      have hj2 : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj.2
      refine ⟨B, fun _ _ => ⟨?_, ?_, hB, fun l t => mem_iUnion.2 ⟨some (some l), t, rfl⟩,
        fun t => mem_iUnion.2 ⟨some none, t, rfl⟩, fun t => mem_iUnion.2 ⟨none, t, rfl⟩⟩⟩
      · rw [lt_div_iff₀ hm0]
        nlinarith
      · have h1 : (j : ℝ) / m ≤ 1 - 1 / m := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hm0]
          exact hj2
        have h2 : 4 * τ < 1 / m := by
          rw [lt_div_iff₀ hm0]
          linarith
        linarith
    · exact ⟨B₀, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose B hJ using hJex
  -- from `c` to the hybrids, one cutting point after the other
  have hstep : ∀ j : ℕ, j + 1 < m →
      r.Rel c (hybrid c i (((j + 1 : ℕ) : ℝ) / m) τ B₀ (B (j + 1))) := by
    intro j
    induction j with
    | zero =>
      intro h1
      refine rel_hybrid_first hArc (hch.arc 0) hD (hJ 1 le_rfl h1)
        (fun s hs1 hs2 => hG 0 (by omega) s ?_ ?_) (hch.subset 0 (by omega))
        (hch.subset_succ 0 h1)
      · rw [Nat.cast_zero, zero_div]; linarith
      · rw [Nat.cast_zero, zero_add]; simpa using hs2
    | succ j ih =>
      intro h1
      have hJj := hJ (j + 1) (by omega) (by omega)
      have hJj' := hJ (j + 1 + 1) (by omega) h1
      refine r.trans (isCoreSystem_hybrid hD hJj) (ih (by omega))
        (rel_hybrid_next hArc (hch.arc (j + 1)) hD hJj hJj' ?_
          (fun s hs1 hs2 => hG (j + 1) (by omega) s hs1 ?_) (hch.subset (j + 1) (by omega))
          (hch.subset_succ (j + 1) h1))
      · rw [div_lt_div_iff_of_pos_right hm0]
        exact_mod_cast Nat.lt_succ_self (j + 1)
      · rw [← Nat.cast_add_one]; exact hs2
  -- from the last hybrid to the system with `k'`
  have hm1 : m - 2 + 1 = m - 1 := by omega
  have hJl := hJ (m - 1) (by omega) (by omega)
  have hfirst := hstep (m - 2) (by omega)
  rw [hm1] at hfirst
  refine r.trans (isCoreSystem_hybrid hD hJl) hfirst
    (rel_hybrid_last hArc (hch.arc (m - 1)) hD hJl
      (fun s hs1 hs2 => hG (m - 1) (by omega) s hs1 ?_) (hch.subset (m - 1) (by omega))
      hch.subset_last)
  have h1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  rw [h1, div_self hm0.ne']
  exact hs2

/-- **Local constancy of the class in one core curve.**  Assume the arc move and the
density of knots: near every loop in the interior of `M` there is a knot missing finitely many
given closed curves.  Then every loop `γ` in the interior of the oriented three-manifold `M` has a
neighbourhood `N` in the space of loops such that two core systems which differ only in their
`i`-th curve, traced in both by loops of `N`, are related. -/
theorem exists_isOpen_forall_rel_update (hE : Module.finrank ℝ E = 3)
    (hArc : ArcMove r)
    (hB : ∀ γ : C(Circle, M), (∀ z, I.IsInteriorPoint (γ z)) → ∀ N : Set C(Circle, M),
      IsOpen N → γ ∈ N → ∀ (l : ℕ) (f : Fin l → ℝ → M), (∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) →
        (∀ j s, f j (s + 1) = f j s) →
          ∃ κ ∈ N, IsCoreSystem I (fun _ : Fin 1 => loopCurve κ) ∧ ∀ j s z, κ z ≠ f j s)
    (γ : C(Circle, M)) (hγ : ∀ z, I.IsInteriorPoint (γ z)) :
    ∃ N : Set C(Circle, M), IsOpen N ∧ γ ∈ N ∧ ∀ (n : ℕ) (c : Fin n → ℝ → M) (i : Fin n)
      (κ κ' : C(Circle, M)), κ ∈ N → κ' ∈ N → IsCoreSystem I (update c i (loopCurve κ)) →
        IsCoreSystem I (update c i (loopCurve κ')) →
          r.Rel (update c i (loopCurve κ)) (update c i (loopCurve κ')) := by
  obtain ⟨m, ψ, φ, g, h, hch, hγf⟩ := exists_isWholeChartChain o hE γ hγ
  have hN : IsOpen {δ : C(Circle, M) | Follows m ψ φ (loopCurve δ)} :=
    isOpen_setOf_follows (fun a => (hch.arc a).isOpen_range)
      fun j => (hch.junction j).isOpen_range
  refine ⟨_, hN, hγf, fun n c i κ κ' hκ hκ' hc hc' => ?_⟩
  -- a third knot following the chain and missing both systems
  have hκ'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopCurve κ') := by simpa using hc'.1 i
  obtain ⟨κ'', hκ'', hknot, hmiss⟩ := hB γ hγ _ hN hγf (n + 1)
    (Fin.cons (α := fun _ => ℝ → M) (loopCurve κ') (update c i (loopCurve κ)))
    (Fin.cases hκ'sm fun j => hc.1 j)
    (Fin.cases (loopCurve_add_one κ') fun j => hc.2.1 j)
  have hmiss₀ : ∀ s t, loopCurve κ'' t ≠ loopCurve κ' s := fun s t => hmiss 0 s _
  have hmiss₁ : ∀ j s t, loopCurve κ'' t ≠ update c i (loopCurve κ) j s := fun j s t =>
    hmiss j.succ s _
  have hcore : IsCoreSystem I (update c i (loopCurve κ'')) := by
    have := isCoreSystem_update hc i hknot fun j _ s t => hmiss₁ j s t
    rwa [update_idem] at this
  have h1 : r.Rel (update c i (loopCurve κ)) (update c i (loopCurve κ'')) := by
    have := rel_update_of_forall_ne hArc hch hc (i := i) (k' := loopCurve κ'')
      (by rwa [update_idem]) (fun s t => (hmiss₁ i s t).symm) (by rwa [update_self]) hκ''
    rwa [update_idem] at this
  have h2 : r.Rel (update c i (loopCurve κ')) (update c i (loopCurve κ'')) := by
    have := rel_update_of_forall_ne hArc hch hc' (i := i) (k' := loopCurve κ'')
      (by rwa [update_idem])
      (fun s t => by rw [update_self]; exact (hmiss₀ s t).symm) (by rwa [update_self]) hκ''
    rwa [update_idem] at this
  exact r.trans hcore h1 (r.symm h2)

end Skein.Homotopy
