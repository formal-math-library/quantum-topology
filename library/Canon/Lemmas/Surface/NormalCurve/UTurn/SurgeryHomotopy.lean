/-
Splicing an arc into a closed curve: the spliced curve, its free homotopy class, its cut points.
-/
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Splicing an arc into a closed curve

Let `γ` be a closed curve of period `1` and `ν` a path on `[a, b]`, where `b < a + 1`.  The
*spliced curve* is the closed curve of period `1` which is `ν` on `[a, b]` and `γ` on
`(b, a + 1)`.  This is the curve of the U-turn move: the arc of `γ` around a returning piece is
replaced by an arc `ν` on the other side of the edge.

## Main definitions

* `Surface.spliceCurve a b γ ν`: the spliced curve.

## Main statements

* `Surface.continuous_spliceCurve_family`: splicing a continuous family of arcs gives a
  continuous family of closed curves.
* `Surface.loopHomotopic_spliceCurve`: if the arcs of `γ` and of `ν` on `[a, b]` are homotopic
  with fixed ends, the spliced curve is freely homotopic to `γ`.
* `Surface.iUnion_range_update_spliceCurve_inter_subset`: if `ν` misses a set `Z` on `[a, b]`,
  the family with `γ i` replaced by the spliced curve meets `Z` only in points of the old family
  which are not points of `γ i` between `a` and `b`.
* `Surface.iUnion_range_update_spliceCurve_inter_ssubset`: if `ν` misses a set `Z` on `[a, b]`
  and a curve `γ i` of a family of disjoint simple closed curves is in `Z` at a time strictly
  between `a` and `b`, the family with `γ i` replaced by the spliced curve meets `Z` in a
  strictly smaller set.
-/

open Set

namespace Surface

variable {X : Type*}

/-- The *spliced curve*: the closed curve of period `1` which is `ν` on `[a, b]` and `γ` on
`(b, a + 1)`.  At the parameter `s` it takes the value of `ν`, or of `γ`, at the translate
`s - ⌊s - a⌋` of `s` by an integer which lies in `[a, a + 1)`. -/
noncomputable def spliceCurve (a b : ℝ) (γ ν : ℝ → X) : ℝ → X := fun s =>
  if s - ⌊s - a⌋ ≤ b then ν (s - ⌊s - a⌋) else γ (s - ⌊s - a⌋)

/-- The spliced curve has period `1`. -/
theorem spliceCurve_periodic (a b : ℝ) (γ ν : ℝ → X) :
    Function.Periodic (spliceCurve a b γ ν) 1 := by
  intro s
  have h : s + 1 - ⌊s + 1 - a⌋ = s - ⌊s - a⌋ := by
    rw [show s + 1 - a = s - a + 1 by ring, Int.floor_add_one]
    push_cast
    ring
  simp only [spliceCurve, h]

/-- A value of the spliced curve is a value of `ν` on `[a, b]` or a value of `γ` on
`(b, a + 1)`. -/
theorem spliceCurve_eq_or (a b : ℝ) (γ ν : ℝ → X) (s : ℝ) :
    (∃ r ∈ Icc a b, spliceCurve a b γ ν s = ν r) ∨
      ∃ r ∈ Ioo b (a + 1), spliceCurve a b γ ν s = γ r := by
  have h1 : a ≤ s - ⌊s - a⌋ := by linarith [Int.floor_le (s - a)]
  have h2 : s - ⌊s - a⌋ < a + 1 := by linarith [Int.lt_floor_add_one (s - a)]
  by_cases h : s - ⌊s - a⌋ ≤ b
  · exact Or.inl ⟨_, ⟨h1, h⟩, by simp only [spliceCurve, if_pos h]⟩
  · exact Or.inr ⟨_, ⟨not_le.1 h, h2⟩, by simp only [spliceCurve, if_neg h]⟩

/-- **The homotopy of the spliced curves.**  Let `γ` be a continuous closed curve of period `1`,
`a ≤ b < a + 1`, and `G` a continuous family of paths on `[a, b]`, parametrised by `[0, 1]`, with
the ends of the arc of `γ` on `[a, b]`.  The curves spliced from these paths and `γ` depend
continuously on both arguments, the parameter of the family being clamped to `[0, 1]`. -/
theorem continuous_spliceCurve_family [TopologicalSpace X] {γ : ℝ → X} {a b : ℝ}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) (hab : a ≤ b) (hb : b < a + 1)
    {G : ℝ × ℝ → X} (hG : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hGa : ∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) (hGb : ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b) :
    Continuous fun p : ℝ × ℝ => spliceCurve a b γ (fun s => G (max 0 (min 1 p.1), s)) p.2 := by
  -- the parameter of the homotopy, clamped to `[0, 1]`
  have hcc : Continuous fun u : ℝ => max 0 (min 1 u) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcm : ∀ u : ℝ, max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- the homotopy on the strip of the parameters `a + x`, `x ∈ [0, 1]`
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => a + q.2 := continuous_const.add continuous_snd
  have hK : ContinuousOn (Function.uncurry fun (p : ℝ × ℝ) (x : ℝ) =>
      if a + x ≤ b then G (max 0 (min 1 p.1), a + x) else γ (a + x))
      (univ ×ˢ Icc (0 : ℝ) 1) := by
    show ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
      if a + q.2 ≤ b then G (max 0 (min 1 q.1.1), a + q.2) else γ (a + q.2)) _
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hq2 : a + q.2 = b := frontier_le_subset_eq h1 continuous_const hq.2
      rw [hq2]
      exact hGb _ (hcm _)
    · refine hG.comp
        ((hcc.comp (continuous_fst.comp continuous_fst)).prodMk h1).continuousOn ?_
      rintro q ⟨hq, hq'⟩
      rw [(isClosed_le h1 continuous_const).closure_eq] at hq'
      exact ⟨hcm _, by linarith [hq.2.1], hq'⟩
    · exact (hγ.comp h1).continuousOn
  have hfr : ∀ s : ℝ, a + Int.fract (s - a) = s - ⌊s - a⌋ := fun s => by
    rw [Int.fract]
    ring
  have key : Continuous fun p : ℝ × ℝ => if a + Int.fract (p.2 - a) ≤ b then
      G (max 0 (min 1 p.1), a + Int.fract (p.2 - a)) else γ (a + Int.fract (p.2 - a)) := by
    refine ContinuousOn.comp_fract hK (continuous_snd.sub continuous_const) fun p => ?_
    show (if a + 0 ≤ b then _ else _) = if a + 1 ≤ b then _ else _
    rw [if_pos (by linarith), if_neg (by linarith), add_zero, hGa _ (hcm _), hp a]
  refine key.congr fun p => ?_
  simp only [hfr, spliceCurve]

/-- **The spliced curve is freely homotopic to the old one.**  Let `γ` be a continuous closed
curve of period `1` and `a ≤ b < a + 1`.  If the arc of `γ` on `[a, b]` is homotopic with fixed
ends to a path `ν` on `[a, b]`, then `γ` is freely homotopic to the curve spliced from `ν` on
`[a, b]` and `γ` on `(b, a + 1)`. -/
theorem loopHomotopic_spliceCurve [TopologicalSpace X] {γ ν : ℝ → X} {a b : ℝ}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) (hab : a ≤ b) (hb : b < a + 1)
    (hG : ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = γ s) ∧ (∀ s ∈ Icc a b, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ b) :
    LoopHomotopic γ (spliceCurve a b γ ν) := by
  obtain ⟨G, hG, hG0, hG1, hGa, hGb⟩ := hG
  refine ⟨fun p => spliceCurve a b γ (fun s => G (max 0 (min 1 p.1), s)) p.2,
    continuous_spliceCurve_family hγ hp hab hb hG hGa hGb, fun s => ?_, fun s => ?_,
    fun u s => spliceCurve_periodic a b γ _ s⟩
  · have hper : γ (s - ⌊s - a⌋) = γ s := by simpa using (hp.int_mul ⌊s - a⌋).sub_eq s
    simp only [spliceCurve]
    split_ifs with h
    · rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num,
        hG0 _ ⟨by linarith [Int.floor_le (s - a)], h⟩, hper]
    · exact hper
  · simp only [spliceCurve]
    split_ifs with h
    · rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num,
        hG1 _ ⟨by linarith [Int.floor_le (s - a)], h⟩]
    · rfl

/-- **Splicing removes the points of the replaced arc and adds none.**  Let the closed curves
`γ j` be pairwise disjoint and each injective up to the period `1`.  If the path `ν` misses the
set `Z` on `[a, b]`, then every point of `Z` on the family with `γ i` replaced by the curve
spliced from `ν` on `[a, b]` and `γ i` on `(b, a + 1)` is a point of the old family, and not a
point of `γ i` at a time strictly between `a` and `b`. -/
theorem iUnion_range_update_spliceCurve_inter_subset {n : ℕ} {γ : Fin n → ℝ → X}
    (heq : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k) (i : Fin n) {a b : ℝ}
    {ν : ℝ → X} {Z : Set X} (hZ : ∀ s ∈ Icc a b, ν s ∉ Z) :
    (⋃ j, range (Function.update γ i (spliceCurve a b (γ i) ν) j)) ∩ Z ⊆
      ((⋃ j, range (γ j)) ∩ Z) \ γ i '' Ioo a b := by
  rintro x ⟨hx, hxZ⟩
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self] at hxZ ⊢
    rcases spliceCurve_eq_or a b (γ j) ν s with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · exact absurd (e ▸ hxZ) (hZ r hr)
    · rw [e] at hxZ ⊢
      refine ⟨⟨mem_iUnion.2 ⟨j, r, rfl⟩, hxZ⟩, ?_⟩
      rintro ⟨s₀, hs₀, e'⟩
      obtain ⟨k, hk⟩ := (heq j j s₀ r e').2
      have h1 : (0 : ℝ) < k := by linarith [hs₀.2, hr.1]
      have h2 : (k : ℝ) < 1 := by linarith [hs₀.1, hr.2]
      have h3 : (0 : ℤ) < k := by exact_mod_cast h1
      have h4 : k < 1 := by exact_mod_cast h2
      omega
  · rw [Function.update_of_ne hj] at hxZ ⊢
    refine ⟨⟨mem_iUnion.2 ⟨j, s, rfl⟩, hxZ⟩, ?_⟩
    rintro ⟨s₀, -, e'⟩
    exact hj (heq i j s₀ s e').1.symm

/-- **Splicing removes a point of a set and adds none.**  Let the closed curves `γ j` be
pairwise disjoint and each injective up to the period `1`.  If the path `ν` misses the set `Z`
on `[a, b]` and the curve `γ i` is in `Z` at a time strictly between `a` and
`b`, then the family with `γ i` replaced by the curve spliced from `ν` on `[a, b]` and `γ i` on
`(b, a + 1)` meets `Z` in a strictly smaller set of points. -/
theorem iUnion_range_update_spliceCurve_inter_ssubset {n : ℕ} {γ : Fin n → ℝ → X}
    (heq : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k) (i : Fin n) {a b : ℝ}
    {ν : ℝ → X} {Z : Set X} (hZ : ∀ s ∈ Icc a b, ν s ∉ Z) (hcut : ∃ s ∈ Ioo a b, γ i s ∈ Z) :
    (⋃ j, range (Function.update γ i (spliceCurve a b (γ i) ν) j)) ∩ Z ⊂
      (⋃ j, range (γ j)) ∩ Z := by
  have hsub := iUnion_range_update_spliceCurve_inter_subset heq i hZ
  refine ⟨fun x hx => (hsub hx).1, fun hsub' => ?_⟩
  obtain ⟨s₀, hs₀, hs₀Z⟩ := hcut
  exact (hsub (hsub' ⟨mem_iUnion.2 ⟨i, s₀, rfl⟩, hs₀Z⟩)).2 ⟨s₀, hs₀, rfl⟩

end Surface
