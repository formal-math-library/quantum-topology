/-
The edges of a simple diagram: a uniform subdivision of its paths into arcs of line charts.
-/
import Canon.Lemmas.MarkedSurface.Moves.ArmChart
import Canon.Lemmas.MarkedSurface.Moves.DiagramPaths

/-!
# The edges of a simple diagram

A finite system of paths `p i : [0, 1] → S` which meet only in their ends is cut by a uniform
subdivision `k / N` of the unit interval into arcs `τ ↦ p i ((k + τ) / N)`.  If every point of
the paths has a neighbourhood in which the connected parts of the paths have some property, the
subdivision can be taken so fine that every open piece has the property (a Lebesgue number of
the cover of `[0, 1]` by the preimages of the neighbourhoods, one number of pieces for all the
paths); with at least two pieces the arcs are injective.

For a simple diagram the paths are those of `MarkedSurface.IsSimpleDiagram.exists_paths` and the
property is to lie in the domain of one line chart
(`MarkedSurface.IsSimpleDiagram.exists_nhds_forall_isLineChart`): the pieces are the edges of the
diagram.

## Main statements

* `MarkedSurface.exists_edges_of_paths`: the subdivision of a finite system of paths.
* `MarkedSurface.IsSimpleDiagram.exists_edges`: a simple diagram is a finite union of injective
  arcs which meet only in their ends, have no marked point inside, and each lie, without their
  ends, in the domain of one line chart.
-/

open scoped Topology

open Set

noncomputable section

namespace MarkedSurface

/-- The reparametrisation `τ ↦ (k + τ) / N` of the piece `[k / N, (k + 1) / N]` of the unit
interval keeps the unit interval. -/
theorem piece_mem_Icc {N : ℕ} (k : Fin N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((k : ℕ) + τ) / N ∈ Icc (0 : ℝ) 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  constructor
  · exact div_nonneg (by linarith [hτ.1]) hN.le
  · rw [div_le_one hN]
    linarith [hτ.2]

/-- The reparametrisation `τ ↦ (k + τ) / N` sends the open unit interval into itself. -/
theorem piece_mem_Ioo {N : ℕ} (k : Fin N) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ((k : ℕ) + τ) / N ∈ Ioo (0 : ℝ) 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  constructor
  · exact div_pos (by linarith [hτ.1]) hN
  · rw [div_lt_one hN]
    linarith [hτ.2]

/-- A point `(k + τ) / N` of a piece is an end of the unit interval only for `τ` an end. -/
theorem piece_eq_zero_or_one {N : ℕ} (k : Fin N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : ((k : ℕ) + τ) / N = 0 ∨ ((k : ℕ) + τ) / N = 1) : τ = 0 ∨ τ = 1 := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))]
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  rcases h with h | h
  · left
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · linarith [hτ.1]
    · exact absurd h hN.ne'
  · right
    rw [div_eq_one_iff_eq hN.ne'] at h
    linarith [hτ.2]

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **Subdivision of a finite system of paths.**  Let `p i : [0, 1] → S` be finitely many paths,
each injective except that its two ends may agree, which meet one another only in their ends and
have no point of `M` inside.  Suppose that every point of every path has a neighbourhood `U` such
that the property `P` holds for every connected part of the union of the paths in `U` which does
not contain the point if the point is in `M`.  Then the union of the paths is the union of
finitely many injective arcs `h j : [0, 1] → S`, the pieces of a uniform subdivision of the
paths, which meet one another only in their ends, have no point of `M` inside, and each of which
has the property `P` without its ends. -/
theorem exists_edges_of_paths {n : ℕ} {p : Fin n → ℝ → S}
    (hc : ∀ i, ContinuousOn (p i) (Icc 0 1))
    (hinj : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p i s = p i t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hdisj : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, p i s = p j t →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
    (hM : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, p i t ∉ M) {P : Set S → Prop}
    (hP : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (p i t), ∀ C : Set S,
      C ⊆ (⋃ i, p i '' Icc 0 1) ∩ U → (p i t ∈ M → p i t ∉ C) → IsPreconnected C → P C) :
    ∃ (k : ℕ) (h : Fin k → ℝ → S),
      (∀ j, ContinuousOn (h j) (Icc 0 1)) ∧ (∀ j, InjOn (h j) (Icc 0 1)) ∧
      ⋃ j, h j '' Icc 0 1 = ⋃ i, p i '' Icc 0 1 ∧
      (∀ j j', j ≠ j' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h j s = h j' t →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      (∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, h j t ∉ M) ∧ ∀ j, P (h j '' Ioo 0 1) := by
  choose U hU hUP using hP
  -- a Lebesgue number for each path
  have hleb : ∀ i, ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∃ t, ∃ ht : t ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1, dist y x < δ → p i y ∈ U i t ht := by
    intro i
    have hO : ∀ t : Icc (0 : ℝ) 1, ∃ O : Set ℝ, IsOpen O ∧ (t : ℝ) ∈ O ∧
        ∀ y ∈ O ∩ Icc (0 : ℝ) 1, p i y ∈ U i t t.2 := by
      intro t
      have h1 : p i ⁻¹' U i t t.2 ∈ 𝓝[Icc (0 : ℝ) 1] (t : ℝ) := hc i t t.2 (hU i t t.2)
      obtain ⟨O, hO1, hO2, hO3⟩ := mem_nhdsWithin.1 h1
      exact ⟨O, hO1, hO2, fun y hy => hO3 hy⟩
    choose O hOo hOt hOU using hO
    obtain ⟨δ, hδ, hδO⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (c := O) hOo
      (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hOt ⟨x, hx⟩⟩)
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := hδO x hx
    exact ⟨t, t.2, fun y hy hyx => hOU t y ⟨ht (Metric.mem_ball.2 hyx), hy⟩⟩
  choose δ hδ hδU using hleb
  -- one number of pieces for all the paths
  obtain ⟨N, hN2, hNδ⟩ : ∃ N : ℕ, 2 ≤ N ∧ ∀ i, 1 / (N : ℝ) < δ i := by
    choose m hm using fun i => exists_nat_gt (1 / δ i)
    refine ⟨2 + ∑ i, m i, by omega, fun i => ?_⟩
    have h1 : m i ≤ 2 + ∑ i, m i :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ _)
    have h2 : 1 / δ i < ((2 + ∑ i, m i : ℕ) : ℝ) :=
      lt_of_lt_of_le (hm i) (by exact_mod_cast h1)
    have h3 : (0 : ℝ) < ((2 + ∑ i, m i : ℕ) : ℝ) := (one_div_pos.2 (hδ i)).trans h2
    rw [div_lt_iff₀ h3]
    have h4 := (div_lt_iff₀ (hδ i)).1 h2
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  -- the pieces, indexed by the pairs of a path and a piece of the subdivision
  set g : Fin n × Fin N → ℝ → S := fun x τ => p x.1 (((x.2 : ℕ) + τ) / N) with hg
  have hgc : ∀ x, ContinuousOn (g x) (Icc 0 1) := fun x =>
    (hc x.1).comp ((continuous_const.add continuous_id).div_const _).continuousOn
      fun τ hτ => piece_mem_Icc x.2 hτ
  have hginj : ∀ x, InjOn (g x) (Icc 0 1) := by
    intro x τ hτ τ' hτ' e
    have hcancel : ∀ a b : ℝ, a / N = b / N → a = b := fun a b h =>
      (div_left_inj' hNpos.ne').1 h
    rcases hinj x.1 _ (piece_mem_Icc x.2 hτ) _ (piece_mem_Icc x.2 hτ') e with h | ⟨h0, h1⟩ |
      ⟨h1, h0⟩
    · have := hcancel _ _ h
      linarith
    · rw [div_eq_zero_iff] at h0
      rw [div_eq_one_iff_eq hNpos.ne'] at h1
      rcases h0 with h0 | h0
      · linarith [hτ.1, hτ'.2]
      · exact absurd h0 hNpos.ne'
    · rw [div_eq_zero_iff] at h0
      rw [div_eq_one_iff_eq hNpos.ne'] at h1
      rcases h0 with h0 | h0
      · linarith [hτ'.1, hτ.2]
      · exact absurd h0 hNpos.ne'
  have hgU : ⋃ x, g x '' Icc 0 1 = ⋃ i, p i '' Icc 0 1 := by
    ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨x, τ, hτ, rfl⟩
      exact ⟨x.1, _, piece_mem_Icc x.2 hτ, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      rcases hs.2.eq_or_lt with h1 | h1
      · refine ⟨(i, ⟨N - 1, by omega⟩), 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        have e : (((N - 1 : ℕ) : ℝ) + 1) / N = s := by
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self hNpos.ne', h1]
        simp only [hg, e]
      · have hsN : s * N < N := by nlinarith
        have hsN0 : 0 ≤ s * N := mul_nonneg hs.1 hNpos.le
        have hfl : ⌊s * N⌋₊ < N := (Nat.floor_lt hsN0).2 hsN
        refine ⟨(i, ⟨⌊s * N⌋₊, hfl⟩), s * N - ⌊s * N⌋₊,
          ⟨sub_nonneg.2 (Nat.floor_le hsN0), by linarith [Nat.lt_floor_add_one (s * N)]⟩, ?_⟩
        have e : ((⌊s * N⌋₊ : ℝ) + (s * N - ⌊s * N⌋₊)) / N = s := by
          rw [add_sub_cancel, mul_div_assoc, div_self hNpos.ne', mul_one]
        simp only [hg, e]
  have hgdisj : ∀ x x', x ≠ x' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g x s = g x' t →
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
    intro x x' hxx' s hs t ht e
    by_cases hi : x.1 = x'.1
    · have hk : x.2 ≠ x'.2 := fun hk => hxx' (Prod.ext hi hk)
      have e' : p x.1 (((x.2 : ℕ) + s) / N) = p x.1 (((x'.2 : ℕ) + t) / N) := by
        rw [hi]
        simpa only [hg, hi] using e
      rcases hinj x.1 _ (piece_mem_Icc x.2 hs) _ (piece_mem_Icc x'.2 ht) e' with h | ⟨h0, h1⟩ |
        ⟨h1, h0⟩
      · have h' : ((x.2 : ℕ) : ℝ) + s = (x'.2 : ℕ) + t := (div_left_inj' hNpos.ne').1 h
        have hk' : (x.2 : ℕ) ≠ (x'.2 : ℕ) := fun h => hk (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hk' with hlt | hlt
        · have : ((x.2 : ℕ) : ℝ) + 1 ≤ (x'.2 : ℕ) := by exact_mod_cast hlt
          exact ⟨Or.inr (by linarith [hs.2, ht.1]), Or.inl (by linarith [hs.2, ht.1])⟩
        · have : ((x'.2 : ℕ) : ℝ) + 1 ≤ (x.2 : ℕ) := by exact_mod_cast hlt
          exact ⟨Or.inl (by linarith [hs.1, ht.2]), Or.inr (by linarith [hs.1, ht.2])⟩
      · exact ⟨piece_eq_zero_or_one x.2 hs (Or.inl h0), piece_eq_zero_or_one x'.2 ht (Or.inr h1)⟩
      · exact ⟨piece_eq_zero_or_one x.2 hs (Or.inr h1), piece_eq_zero_or_one x'.2 ht (Or.inl h0)⟩
    · obtain ⟨h1, h2⟩ := hdisj x.1 x'.1 hi _ (piece_mem_Icc x.2 hs) _ (piece_mem_Icc x'.2 ht) e
      exact ⟨piece_eq_zero_or_one x.2 hs h1, piece_eq_zero_or_one x'.2 ht h2⟩
  have hgM : ∀ x, ∀ t ∈ Ioo (0 : ℝ) 1, g x t ∉ M := fun x t ht =>
    hM x.1 _ (piece_mem_Ioo x.2 ht)
  have hgP : ∀ x, P (g x '' Ioo 0 1) := by
    intro x
    have hk : ((x.2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast x.2.2
    have hmid : ((x.2 : ℕ) + (1 / 2 : ℝ)) / N ∈ Icc (0 : ℝ) 1 :=
      piece_mem_Icc x.2 ⟨by norm_num, by norm_num⟩
    obtain ⟨t, ht, htU⟩ := hδU x.1 _ hmid
    refine hUP x.1 t ht _ ?_ ?_
      (isPreconnected_Ioo.image _ ((hgc x).mono Ioo_subset_Icc_self))
    · rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨mem_iUnion.2 ⟨x.1, _, piece_mem_Icc x.2 (Ioo_subset_Icc_self hτ), rfl⟩, ?_⟩
      refine htU _ (piece_mem_Icc x.2 (Ioo_subset_Icc_self hτ)) ?_
      have e : ((x.2 : ℕ) + τ) / N - ((x.2 : ℕ) + (1 / 2 : ℝ)) / N = (τ - 1 / 2) / N := by
        field_simp
        ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos hNpos]
      refine lt_of_le_of_lt ?_ (hNδ x.1)
      have h2 : |τ - 1 / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
      exact div_le_div_of_nonneg_right h2 hNpos.le
    · rintro hm ⟨τ, hτ, e⟩
      exact hgM x τ hτ (e ▸ hm)
  -- the pieces, indexed by the numbers up to `n * N`
  refine ⟨n * N, fun j => g (finProdFinEquiv.symm j), fun j => hgc _, fun j => hginj _, ?_,
    fun j j' hjj' => hgdisj _ _ fun h => hjj' (finProdFinEquiv.symm.injective h),
    fun j => hgM _, fun j => hgP _⟩
  rw [← hgU]
  exact finProdFinEquiv.symm.surjective.iUnion_comp fun x => g x '' Icc 0 1

variable {L : Set S}

/-- **The edges of a simple diagram.**  A simple diagram is a finite union of injective arcs
`h j : [0, 1] → S` which meet one another only in their ends, have no marked point inside, and
each of which, without its ends, lies in the domain of one line chart. -/
theorem IsSimpleDiagram.exists_edges [T2Space S] (hM : M.Finite) (hL : IsSimpleDiagram M L) :
    ∃ (k : ℕ) (h : Fin k → ℝ → S),
      (∀ j, ContinuousOn (h j) (Icc 0 1)) ∧ (∀ j, InjOn (h j) (Icc 0 1)) ∧
      ⋃ j, h j '' Icc 0 1 = L ∧
      (∀ j j', j ≠ j' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h j s = h j' t →
        (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      (∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, h j t ∉ M) ∧
      ∀ j, ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧ h j '' Ioo 0 1 ⊆ ψ.source := by
  obtain ⟨n, p, hc, hpL, hinj, hdisj, hpM⟩ := hL.exists_paths
  obtain ⟨k, h, h1, h2, h3, h4, h5, h6⟩ := exists_edges_of_paths hc hinj hdisj hpM
    (P := fun C => ∃ ψ : OpenPartialHomeomorph S ℂ, IsLineChart M L ψ ∧ C ⊆ ψ.source)
    (fun i t ht => by
      rw [hpL]
      exact hL.exists_nhds_forall_isLineChart hM
        (hpL ▸ mem_iUnion.2 ⟨i, t, ht, rfl⟩ : p i t ∈ L))
  exact ⟨k, h, h1, h2, h3.trans hpL, h4, h5, h6⟩

end MarkedSurface
