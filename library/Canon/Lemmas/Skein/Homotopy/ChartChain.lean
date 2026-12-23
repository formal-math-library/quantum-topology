/-
A chain of whole-space charts along a loop through interior points.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.BandAnnulus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Chart chains along a loop

Let `γ : C(Circle, M)` be a loop through interior points of a smooth manifold `M`, possibly with
boundary, and `N` a neighbourhood of `γ` in the compact-open topology.  Then the circle can be cut
into `m ≥ 3` equal arcs, the `j`-th arc being the image of `[j/m, (j+1)/m]` under
`t ↦ exp (2πit)`, and each arc given a chart `e j` of `M` onto a whole inner product space, with
domain in the interior of `M`, such that `γ` maps the `j`-th arc, and even the arc widened by a
quarter of its length on both sides, into the domain of `e j` and every loop that maps the
`j`-th arc into the domain of `e j` for all `j` lies in `N`.  The charts are indexed by all
integers `j`, with period `m`, and `m` can be taken as large as wanted.

## Main result

* `Skein.Homotopy.exists_chart_chain`: the chart chain.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The point `exp (2πit)` of the circle does not change when an integer is added to `t`. -/
theorem exp_two_pi_mul_add_intCast (t : ℝ) (k : ℤ) :
    Circle.exp (2 * Real.pi * (t + k)) = Circle.exp (2 * Real.pi * t) := by
  have h : 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) := by ring
  rw [h]
  exact (Circle.periodic_exp.int_mul k) _

/-- **Chart chains.**  Let `γ` be a loop through interior points of a smooth manifold `M` and `N`
a neighbourhood of `γ` in `C(Circle, M)`.  Then there are `m ≥ 3`, as large as wanted, and charts
`e j`, `j : ℤ`, of period `m` in `j`, each onto the whole inner product space `V`, smooth with
smooth inverse and with domain made of interior points, such that `γ` maps the widened arc
`exp (2πi [(j - 1/4)/m, (j + 5/4)/m])` into the domain of `e j`, and every loop which maps the
arc `exp (2πi [j/m, (j+1)/m])` into the domain of `e j` for `0 ≤ j < m` lies in `N`. -/
theorem exists_chart_chain {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V ≃L[ℝ] E) (γ : C(Circle, M)) (hγ : ∀ z, I.IsInteriorPoint (γ z))
    {N : Set C(Circle, M)} (hN : N ∈ 𝓝 γ) (m₀ : ℕ) :
    ∃ (m : ℕ) (e : ℤ → OpenPartialHomeomorph M V), 3 ≤ m ∧ m₀ ≤ m ∧ (∀ j, e (j + m) = e j) ∧
      (∀ j, (e j).target = Set.univ ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ (e j) (e j).source ∧
        ContMDiff 𝓘(ℝ, V) I ∞ (e j).symm ∧ ∀ y ∈ (e j).source, I.IsInteriorPoint y) ∧
      (∀ (j : ℤ), ∀ t ∈ Set.Icc (((j : ℝ) - 1 / 4) / m) (((j : ℝ) + 5 / 4) / m),
        γ (Circle.exp (2 * Real.pi * t)) ∈ (e j).source) ∧
      ∀ d : C(Circle, M), (∀ j : ℤ, 0 ≤ j → j < m → ∀ t ∈ Set.Icc ((j : ℝ) / m) ((j + 1) / m),
        d (Circle.exp (2 * Real.pi * t)) ∈ (e j).source) → d ∈ N := by
  classical
  -- a basic neighbourhood inside `N`
  obtain ⟨S, hSfin, hS, hSN⟩ := ContinuousMap.mem_nhds_iff.1 hN
  -- the open set of `M` attached to a parameter: the intersection of the open sets of the pairs
  -- whose compact set contains the point of the circle
  set W : ℝ → Set M := fun t =>
    ⋂ p ∈ S, if Circle.exp (2 * Real.pi * t) ∈ p.1 then p.2 else univ with hWdef
  have hWopen : ∀ t, IsOpen (W t) := fun t =>
    hSfin.isOpen_biInter fun p hp => by
      split_ifs
      · exact (hS p.1 p.2 hp).2.1
      · exact isOpen_univ
  have hWmem : ∀ t, γ (Circle.exp (2 * Real.pi * t)) ∈ W t := fun t =>
    mem_iInter₂.2 fun p hp => by
      split_ifs with h
      · exact (hS p.1 p.2 hp).2.2 h
      · exact mem_univ _
  have hWsub : ∀ t, ∀ p ∈ S, Circle.exp (2 * Real.pi * t) ∈ p.1 → W t ⊆ p.2 := by
    intro t p hp h y hy
    have h1 := mem_iInter₂.1 hy p hp
    rwa [if_pos h] at h1
  -- a whole-space chart around each point of the loop, inside that open set
  have hchart : ∀ t : ℝ, ∃ e : OpenPartialHomeomorph M V,
      γ (Circle.exp (2 * Real.pi * t)) ∈ e.source ∧ e.source ⊆ W t ∧ e.target = univ ∧
      ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source ∧ ContMDiff 𝓘(ℝ, V) I ∞ e.symm ∧
      ∀ y ∈ e.source, I.IsInteriorPoint y := fun t => by
    obtain ⟨e, h1, -, h3, h4, h5, h6, h7⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L (hγ _)
        ((hWopen t).mem_nhds (hWmem t))
    exact ⟨e, h1, h3, h4, h5, h6, h7⟩
  choose e₀ he₁ he₂ he₃ he₄ he₅ he₆ using hchart
  -- the open set of parameters attached to a parameter
  set O : ℝ → Set ℝ := fun t => {t' | γ (Circle.exp (2 * Real.pi * t')) ∈ (e₀ t).source ∧
    ∀ p ∈ S, Circle.exp (2 * Real.pi * t) ∉ p.1 → Circle.exp (2 * Real.pi * t') ∉ p.1} with hOdef
  have hcont : Continuous fun t : ℝ => Circle.exp (2 * Real.pi * t) := by fun_prop
  have hOopen : ∀ t, IsOpen (O t) := by
    intro t
    have h1 : IsOpen {t' : ℝ | γ (Circle.exp (2 * Real.pi * t')) ∈ (e₀ t).source} :=
      (e₀ t).open_source.preimage (γ.continuous.comp hcont)
    have h2 : IsOpen (⋂ p ∈ S, {t' : ℝ | Circle.exp (2 * Real.pi * t) ∉ p.1 →
        Circle.exp (2 * Real.pi * t') ∉ p.1}) :=
      hSfin.isOpen_biInter fun p hp => by
        by_cases h : Circle.exp (2 * Real.pi * t) ∈ p.1
        · simp only [h, not_true_eq_false, false_imp_iff, ofPred_true, isOpen_univ]
        · simp only [h, not_false_eq_true, true_imp_iff]
          exact ((hS p.1 p.2 hp).1.isClosed.isOpen_compl).preimage hcont
    convert h1.inter h2 using 1
    ext t'
    simp only [hOdef, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  have hOmem : ∀ t, t ∈ O t := fun t => ⟨he₁ t, fun _ _ h => h⟩
  have hOper : ∀ t t' (k : ℤ), t' ∈ O t → t' + k ∈ O t := by
    intro t t' k h
    simp only [hOdef, mem_ofPred_eq] at h ⊢
    rw [exp_two_pi_mul_add_intCast]
    exact h
  -- a Lebesgue number
  obtain ⟨δ, hδ, hδO⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hOopen (fun x _ => mem_iUnion.2 ⟨x, hOmem x⟩)
  choose! τ hτ using hδO
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / δ)
  set m : ℕ := m₁ + 3 + m₀ with hmdef
  have hm3 : 3 ≤ m := by omega
  have hmm₀ : m₀ ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith
  have hmδ : 2 / (m : ℝ) < δ := by
    have h1 : 2 / δ < (m : ℝ) := by
      have : (m : ℝ) = m₁ + 3 + m₀ := by rw [hmdef]; push_cast; ring
      have h2 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hmpos]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  -- the parameter of the chart of the `j`-th arc
  set T : ℤ → ℝ := fun j => τ (Int.fract ((j : ℝ) / m)) with hTdef
  have hTper : ∀ j : ℤ, T (j + m) = T j := by
    intro j
    simp only [hTdef]
    have h : (((j + (m : ℤ) : ℤ)) : ℝ) / m = (j : ℝ) / m + (1 : ℤ) := by
      push_cast
      field_simp
    rw [h, Int.fract_add_intCast]
  have harc : ∀ j : ℤ, ∀ t' ∈ Icc (((j : ℝ) - 1 / 4) / m) (((j : ℝ) + 5 / 4) / m),
      t' ∈ O (T j) := by
    intro j t' ht'
    have hx : Int.fract ((j : ℝ) / m) ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hball := hτ _ hx
    have h1 : t' - ⌊(j : ℝ) / m⌋ ∈ ball (Int.fract ((j : ℝ) / m)) δ := by
      rw [mem_ball, Real.dist_eq]
      have h2 : t' - ⌊(j : ℝ) / m⌋ - Int.fract ((j : ℝ) / m) = t' - (j : ℝ) / m := by
        rw [Int.fract]
        ring
      rw [h2]
      have h3 : -(2 / (m : ℝ)) < t' - (j : ℝ) / m := by
        have := ht'.1
        have h5 : ((j : ℝ) - 1 / 4) / m = (j : ℝ) / m - 1 / 4 / m := by ring
        have h6 : (1 : ℝ) / 4 / m < 2 / m := by
          rw [div_lt_div_iff_of_pos_right hmpos]
          norm_num
        linarith
      have h4 : t' - (j : ℝ) / m < 2 / m := by
        have := ht'.2
        have h5 : ((j : ℝ) + 5 / 4) / m = (j : ℝ) / m + 5 / 4 / m := by ring
        have h6 : (5 : ℝ) / 4 / m < 2 / m := by
          rw [div_lt_div_iff_of_pos_right hmpos]
          norm_num
        linarith
      rw [abs_lt]
      constructor <;> linarith
    have h6 := hOper _ _ ⌊(j : ℝ) / m⌋ (hball h1)
    simpa using h6
  have harc' : ∀ j : ℤ, ∀ t' ∈ Icc ((j : ℝ) / m) ((j + 1) / m), t' ∈ O (T j) := by
    intro j t' ht'
    refine harc j t' ⟨le_trans (div_le_div_of_nonneg_right (by linarith) hmpos.le) ht'.1,
      le_trans ht'.2 (div_le_div_of_nonneg_right (by linarith) hmpos.le)⟩
  refine ⟨m, fun j => e₀ (T j), hm3, hmm₀, fun j => congrArg e₀ (hTper j), fun j =>
    ⟨he₃ _, he₄ _, he₅ _, he₆ _⟩, fun j t ht => (harc j t ht).1, fun d hd => hSN ?_⟩
  -- a loop following the chain lies in the basic neighbourhood
  intro K U hKU z hz
  obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
  -- the parameter in `[0, 1)` and its arc
  set t' : ℝ := Int.fract s with ht'def
  have hzt' : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t') := by
    have h := exp_two_pi_mul_add_intCast t' ⌊s⌋
    rw [ht'def, Int.fract_add_floor] at h
    exact h
  have ht'0 : 0 ≤ t' := Int.fract_nonneg s
  have ht'1 : t' < 1 := Int.fract_lt_one s
  set j : ℤ := ⌊t' * m⌋ with hjdef
  have hj0 : 0 ≤ j := Int.floor_nonneg.2 (mul_nonneg ht'0 hmpos.le)
  have hjm : j < m := by
    rw [hjdef, Int.floor_lt]
    have : t' * m < 1 * m := mul_lt_mul_of_pos_right ht'1 hmpos
    simpa using this
  have hjarc : t' ∈ Icc ((j : ℝ) / m) ((j + 1) / m) := by
    constructor
    · rw [div_le_iff₀ hmpos]
      exact Int.floor_le _
    · rw [le_div_iff₀ hmpos]
      exact (Int.lt_floor_add_one _).le
  have hO := harc' j t' hjarc
  have hzK : Circle.exp (2 * Real.pi * T j) ∈ K := by
    by_contra hnot
    exact hO.2 (K, U) hKU hnot (hzt' ▸ hz)
  rw [hzt']
  exact hWsub (T j) (K, U) hKU hzK (he₂ (T j) (hd j hj0 hjm t' hjarc))

end Skein.Homotopy
