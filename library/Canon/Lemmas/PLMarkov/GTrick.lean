/-
Markov's theorem for polygonal links: an event of a slide next to a negative edge.
-/
import Canon.Lemmas.PLMarkov.Event
import Canon.Lemmas.PLMarkov.Continuation
import Canon.Lemmas.PLMarkov.SawtoothExists

/-!
# An event of a slide next to a negative edge

One vertex of a polygonal link slides between its two neighbours, and at some parameter one of
the two edges at the sliding vertex lies in a plane through the axis while the other edge is
negative.  This file shows that the class of the link with respect to a Markov relation is the
same on the two sides of such a parameter.  The negative edge is replaced by a sawtooth, which
follows the slide; the base points of the sawtooth are then frozen, and the sliding vertex has a
positive edge to the nearest apex, so that the events of `Canon.Lemmas.PLMarkov.Event` apply.

* `IsSawtooth.exists_sawFirst_ne`, `IsSawtooth.exists_last_ne`: the first or the last apex of a
  sawtooth can be moved off a plane.
* `exists_forall_sameClass_of_frozen`: the class across an event of a slide during which the
  other vertices move, one of the two edges at the sliding vertex being positive.
* `sameClass_of_radial_neg_fst`, `sameClass_of_radial_neg_snd`: the class across an event of the
  first or the second edge at the sliding vertex next to a negative edge.
-/

open Set Filter Topology

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-! ### The first and the last apex of a sawtooth -/

/-- The apex of the first tooth of a sawtooth. -/
def sawFirst : List (R3 × ℝ) → R3 → R3
  | [], D => D
  | p :: _, _ => p.1

/-- The vertices of a sawtooth begin with the apex of the first tooth. -/
theorem sawInner_eq_cons (A B : R3) (ts : List (R3 × ℝ)) (D : R3) :
    sawInner A B ts D = sawFirst ts D :: (sawInner A B ts D).tail := by
  cases ts <;> rfl

/-- The vertices of a sawtooth end with the apex of the last tooth. -/
theorem sawInner_eq_append (A B : R3) (ts : List (R3 × ℝ)) (D : R3) :
    sawInner A B ts D = (sawInner A B ts D).dropLast ++ [D] := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    have hne : sawInner A B ts D ≠ [] := by cases ts <;> simp [sawInner]
    have h1 : sawInner A B (p :: ts) D = p.1 :: AffineMap.lineMap A B p.2 :: sawInner A B ts D :=
      rfl
    rw [h1, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hne,
      List.cons_append, List.cons_append, ← ih]

/-- The first tooth of a sawtooth starts at the starting point of the sawtooth and has the first
apex. -/
theorem exists_mem_sawTeeth_sawFirst (A B X : R3) (ts : List (R3 × ℝ)) (D : R3) :
    ∃ Y, (X, sawFirst ts D, Y) ∈ sawTeeth A B X ts D := by
  cases ts with
  | nil => exact ⟨B, by simp [sawTeeth, sawFirst]⟩
  | cons p ts => exact ⟨AffineMap.lineMap A B p.2, by simp [sawTeeth, sawFirst]⟩

/-- The last tooth of a sawtooth ends at the end point of the edge and has the last apex. -/
theorem exists_mem_sawTeeth_last (A B : R3) (ts : List (R3 × ℝ)) (D : R3) :
    ∀ X, ∃ Y, (Y, D, B) ∈ sawTeeth A B X ts D := by
  induction ts with
  | nil => exact fun X => ⟨X, by simp [sawTeeth]⟩
  | cons p ts ih =>
    intro X
    obtain ⟨Y, hY⟩ := ih (AffineMap.lineMap A B p.2)
    exact ⟨Y, by simp [sawTeeth, hY]⟩

/-- The vertices of a sawtooth with fixed apexes depend continuously on the end points of the
edge. -/
theorem contList_sawInner_const {X : Type*} [TopologicalSpace X] {A B : X → R3}
    (hA : Continuous A) (hB : Continuous B) (ts : List (R3 × ℝ)) (D : R3) :
    ContList fun z => sawInner (A z) (B z) ts D := by
  induction ts with
  | nil => exact ContList.const [D]
  | cons p ts ih =>
    exact ContList.cons continuous_const (ContList.cons (hA.lineMap hB continuous_const) ih)

/-- Dropping the last entry of a continuous family of vertex lists. -/
theorem ContList.dropLast {X : Type*} [TopologicalSpace X] {L : X → List R3} (hL : ContList L) :
    ContList fun p => (L p).dropLast := by
  refine ⟨fun p q => by simp [hL.1 p q], fun k => ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p₀⟩⟩
  · exact continuous_of_discreteTopology
  by_cases hk : k < (L p₀).length - 1
  · have h : (fun p => ((L p).dropLast).getD k 0) = fun p => (L p).getD k 0 := by
      funext p
      have hk' : k < (L p).length - 1 := by rw [hL.1 p p₀]; exact hk
      have hk'' : k < (L p).length := by omega
      simp [List.getD_eq_getElem?_getD, hk', List.getElem?_eq_getElem hk'']
    rw [h]
    exact hL.2 k
  · have h : (fun p => ((L p).dropLast).getD k 0) = fun _ => 0 := by
      funext p
      have hk' : ¬ k < (L p).length - 1 := by rw [hL.1 p p₀]; exact hk
      simp [List.getD_eq_getElem?_getD, hk']
    rw [h]
    exact continuous_const

section Apex

variable {Q : PolyLink n} {i : Fin n} {A B : R3} {l : List R3} {ts : List (R3 × ℝ)} {D : R3}

/-- If a property holds for all small parameters, it holds for a parameter at which a given
affine function, not zero at `P`, does not vanish on the segment from `D₁` to `P`. -/
private theorem exists_and_ne_zero {φ : R3 → ℝ}
    (hφ : ∀ (X Y : R3) (t : ℝ), φ (AffineMap.lineMap X Y t) = (1 - t) * φ X + t * φ Y) {P : R3}
    (hP : φ P ≠ 0) (D₁ : R3) {S : ℝ → Prop} (h : ∀ᶠ p in 𝓝 (0 : ℝ), S p) :
    ∃ p, S p ∧ φ (AffineMap.lineMap D₁ P p) ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  by_cases h0 : φ D₁ = 0
  · refine ⟨r / 2, hball ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [hφ, h0, mul_zero, zero_add]
      exact mul_ne_zero (half_pos hr).ne' hP
  · refine ⟨0, hball (by rw [dist_self]; exact hr), ?_⟩
    rw [hφ]
    simpa using h0

/-- The teeth of a sawtooth with fixed apexes, as teeth with constant apex functions. -/
private theorem map_const_teeth' (ts : List (R3 × ℝ)) (p : ℝ) :
    (ts.map fun a => ((fun _ : ℝ => a.1), a.2)).map (fun f => (f.1 p, f.2)) = ts := by
  simp [List.map_map, Function.comp_def]

/-- **Moving the first apex.**  A sawtooth on a negative edge of an embedded link can be chosen
with its first apex off the zero set of a given affine function that is not identically zero. -/
theorem IsSawtooth.exists_sawFirst_ne (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) {φ : R3 → ℝ}
    (hφ : ∀ (X Y : R3) (t : ℝ), φ (AffineMap.lineMap X Y t) = (1 - t) * φ X + t * φ Y) {P : R3}
    (hP : φ P ≠ 0) : ∃ ts' D', IsSawtooth Q A B ts' D' ∧ φ (sawFirst ts' D') ≠ 0 := by
  cases ts with
  | nil =>
    have hev := IsSawtooth.eventually (X := ℝ) (Q := fun _ => Q) (ContFamily.const Q)
      (A := fun _ => A) (B := fun _ => B) (l := fun _ => l) continuous_const continuous_const
      (ContList.const l) (fun _ => hrot) (ts := []) (D := fun p => AffineMap.lineMap D P p)
      (by simp) AffineMap.lineMap_continuous (p₀ := 0) hQ hAB
      (by simpa using hs)
    obtain ⟨p, hp, hne⟩ := exists_and_ne_zero hφ hP D hev
    exact ⟨[], _, by simpa using hp, hne⟩
  | cons q ts =>
    have hcont : ∀ f ∈ ((fun p : ℝ => AffineMap.lineMap q.1 P p), q.2) ::
        ts.map fun a => ((fun _ : ℝ => a.1), a.2), Continuous f.1 := by
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact AffineMap.lineMap_continuous
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
        exact continuous_const
    have hev := IsSawtooth.eventually (X := ℝ) (Q := fun _ => Q) (ContFamily.const Q)
      (A := fun _ => A) (B := fun _ => B) (l := fun _ => l) continuous_const continuous_const
      (ContList.const l) (fun _ => hrot) hcont (D := fun _ => D) continuous_const (p₀ := 0) hQ hAB
      (by
        rw [List.map_cons, map_const_teeth']
        simpa using hs)
    obtain ⟨p, hp, hne⟩ := exists_and_ne_zero hφ hP q.1 hev
    rw [List.map_cons, map_const_teeth'] at hp
    exact ⟨_, D, hp, hne⟩

/-- **Moving the last apex.**  A sawtooth on a negative edge of an embedded link can be chosen
with its last apex off the zero set of a given affine function that is not identically zero. -/
theorem IsSawtooth.exists_last_ne (hs : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) {φ : R3 → ℝ}
    (hφ : ∀ (X Y : R3) (t : ℝ), φ (AffineMap.lineMap X Y t) = (1 - t) * φ X + t * φ Y) {P : R3}
    (hP : φ P ≠ 0) : ∃ D', IsSawtooth Q A B ts D' ∧ φ D' ≠ 0 := by
  have hcont : ∀ f ∈ ts.map fun a => ((fun _ : ℝ => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have hev := IsSawtooth.eventually (X := ℝ) (Q := fun _ => Q) (ContFamily.const Q)
    (A := fun _ => A) (B := fun _ => B) (l := fun _ => l) continuous_const continuous_const
    (ContList.const l) (fun _ => hrot) hcont (D := fun p => AffineMap.lineMap D P p)
    AffineMap.lineMap_continuous (p₀ := 0) hQ hAB
    (by
      rw [map_const_teeth']
      simpa using hs)
  obtain ⟨p, hp, hne⟩ := exists_and_ne_zero hφ hP D hev
  rw [map_const_teeth'] at hp
  exact ⟨_, hp, hne⟩

end Apex

/-! ### A slide during which the other vertices move -/

section Frozen

open AffineMap (lineMap)

variable {Q : PolyLink n} {i : Fin n} {A V V' B : R3}

/-- The resultant of a piece of a slide. -/
theorem eventResultant_lineMap (A V V' B : R3) (a b : ℝ) :
    Config.eventResultant A (lineMap V V' a) (lineMap V V' b) B =
      (b - a) * Config.eventResultant A V V' B := by
  rw [lineMap_eq, lineMap_eq]
  simp only [Config.eventResultant, cross2, lineMap_apply', PiLp.sub_apply]
  ring

/-- The resultant of a slide in terms of the two edges at the sliding vertex at any parameter and
of their rates of change. -/
theorem eventResultant_eq_of_lineMap (A V V' B : R3) (t : ℝ) :
    Config.eventResultant A V V' B =
      cross2 A (lineMap V V' t) * (cross2 V' B - cross2 V B) -
        (cross2 A V' - cross2 A V) * cross2 (lineMap V V' t) B := by
  rw [lineMap_eq]
  simp only [Config.eventResultant, cross2, lineMap_apply', PiLp.sub_apply]
  ring

/-- A continuous function of a real parameter that is positive at a parameter is positive near
it. -/
private theorem exists_pos_forall_pos {g : ℝ → ℝ} (hg : Continuous g) {τ₀ : ℝ} (h : 0 < g τ₀) :
    ∃ ε > 0, ∀ τ, |τ - τ₀| < ε → 0 < g τ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hg.tendsto τ₀ |>.eventually (lt_mem_nhds h))
  exact ⟨ε, hε, fun τ hτ => hball (by rwa [Real.dist_eq])⟩

/-- **The class across an event with frozen other vertices.**  One vertex of a link slides between
its neighbours `A` and `B`, while the other vertices of its component depend continuously on a
second parameter.  At the parameter `τ₀` of both, the link is embedded, one of the two edges at
the sliding vertex is positive, and the other edges are not in planes through the axis.  Then
the links with both parameters equal, near `τ₀`, have the same class, as far as the two edges at
the sliding vertex are not in planes through the axis. -/
theorem exists_forall_sameClass_of_frozen (H : ClassCalculus E) (hE : MarkovRel E)
    {L : ℝ → List R3} (hL : ContList L)
    (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0)
    (hvol : Config.vol A V V' B ≠ 0) (hς : cross2 V V' ≠ 0)
    (hres : Config.eventResultant A V V' B ≠ 0) {τ₀ : ℝ}
    (hemb : Embedded (Function.update Q i (A :: lineMap V V' τ₀ :: B :: L τ₀)))
    (hT : ∀ᶠ σ in 𝓝 τ₀, ∀ e ∈ (B :: L σ).zip (L σ ++ [A]), cross2 e.1 e.2 ≠ 0)
    (hpos : 0 < cross2 A (lineMap V V' τ₀) ∨ 0 < cross2 (lineMap V V' τ₀) B) :
    ∃ ε > 0, ∀ τ τ' : ℝ, |τ - τ₀| < ε → |τ' - τ₀| < ε →
      cross2 A (lineMap V V' τ) ≠ 0 → cross2 (lineMap V V' τ) B ≠ 0 →
      cross2 A (lineMap V V' τ') ≠ 0 → cross2 (lineMap V V' τ') B ≠ 0 →
      SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: L τ))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: L τ')) := by
  -- the two-parameter family is embedded near `(τ₀, τ₀)`
  have hK : ContFamily fun z : ℝ × ℝ =>
      Function.update Q i (A :: lineMap V V' z.1 :: B :: L z.2) :=
    (ContFamily.const Q).update i (ContList.cons continuous_const
      (ContList.cons (AffineMap.lineMap_continuous.comp continuous_fst)
        (ContList.cons continuous_const (hL.comp continuous_snd))))
  obtain ⟨ε₁, hε₁, hbox⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_embedded (p₀ := (τ₀, τ₀)) hemb)
  have hbox' : ∀ τ σ : ℝ, |τ - τ₀| < ε₁ → |σ - τ₀| < ε₁ →
      Embedded (Function.update Q i (A :: lineMap V V' τ :: B :: L σ)) := by
    intro τ σ hτ hσ
    refine hbox (y := (τ, σ)) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hτ hσ
  obtain ⟨ε₂, hε₂, hT'⟩ := Metric.eventually_nhds_iff.1 hT
  have hT'' : ∀ σ : ℝ, |σ - τ₀| < ε₂ →
      ∀ e ∈ (B :: L σ).zip (L σ ++ [A]), cross2 e.1 e.2 ≠ 0 :=
    fun σ hσ => hT' (by rwa [Real.dist_eq])
  have hcf : Continuous fun τ : ℝ => cross2 A (lineMap V V' τ) := by
    simp only [cross2_lineMap_snd]
    fun_prop
  have hcg : Continuous fun τ : ℝ => cross2 (lineMap V V' τ) B := by
    simp only [cross2_lineMap_fst]
    fun_prop
  obtain ⟨ε₃, hε₃, hpos'⟩ : ∃ ε > 0, (∀ τ, |τ - τ₀| < ε → 0 < cross2 A (lineMap V V' τ)) ∨
      ∀ τ, |τ - τ₀| < ε → 0 < cross2 (lineMap V V' τ) B := by
    rcases hpos with h | h
    · obtain ⟨ε, hε, h'⟩ := exists_pos_forall_pos hcf h
      exact ⟨ε, hε, Or.inl h'⟩
    · obtain ⟨ε, hε, h'⟩ := exists_pos_forall_pos hcg h
      exact ⟨ε, hε, Or.inr h'⟩
  -- the slide with the other vertices frozen at `τ₀`, on a short interval about `τ₀`
  set δ : ℝ := min ε₁ (min ε₂ ε₃) / 2 with hδdef
  have hmin : 0 < min ε₁ (min ε₂ ε₃) := lt_min hε₁ (lt_min hε₂ hε₃)
  have hδ : 0 < δ := half_pos hmin
  have hδ₁ : δ < ε₁ := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
  have hδ₂ : δ < ε₂ := lt_of_lt_of_le (half_lt_self hmin)
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₃ : δ < ε₃ := lt_of_lt_of_le (half_lt_self hmin)
    ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₀₂ : |τ₀ - τ₀| < ε₂ := by rw [sub_self, abs_zero]; exact hε₂
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, |lineMap (τ₀ - δ) (τ₀ + δ) s - τ₀| ≤ δ := by
    intro s hs
    rw [AffineMap.lineMap_apply_ring', abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have hba : (τ₀ + δ) - (τ₀ - δ) ≠ 0 := by
    have : (τ₀ + δ) - (τ₀ - δ) = 2 * δ := by ring
    rw [this]
    positivity
  obtain ⟨ε₄, hε₄, hslide⟩ := exists_forall_sameClass_of_slide (Q := Q) (i := i) (A := A)
    (V := lineMap V V' (τ₀ - δ)) (V' := lineMap V V' (τ₀ + δ)) (B := B) (l := L τ₀) H hE
    (fun s hs => by
      rw [lineMap_lineMap_eq]
      exact hbox' _ _ (lt_of_le_of_lt (hpar s hs) hδ₁) (by rw [sub_self, abs_zero]; exact hε₁))
    (by rw [vol_lineMap]; exact mul_ne_zero hba hvol)
    (hT'' τ₀ hτ₀₂) hrest'
    (by rw [cross2_lineMap_lineMap]; exact mul_ne_zero hba hς)
    (by rw [eventResultant_lineMap]; exact mul_ne_zero hba hres)
    (fun s hs h0 hneg => by
      exfalso
      rw [lineMap_lineMap_eq] at h0 hneg
      rcases hpos' with h | h
      · exact (h _ (lt_of_le_of_lt (hpar s hs) hδ₃)).ne' h0
      · exact lt_asymm hneg (h _ (lt_of_le_of_lt (hpar s hs) hδ₃)))
    (fun s hs h0 hneg => by
      exfalso
      rw [lineMap_lineMap_eq] at h0 hneg
      rcases hpos' with h | h
      · exact lt_asymm hneg (h _ (lt_of_le_of_lt (hpar s hs) hδ₃))
      · exact (h _ (lt_of_le_of_lt (hpar s hs) hδ₃)).ne' h0)
    (τ₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
  -- the links with the other vertices frozen, in terms of the original parameter
  have hfrozen : ∀ τ τ' : ℝ, |τ - τ₀| < min δ (2 * δ * ε₄) → |τ' - τ₀| < min δ (2 * δ * ε₄) →
      cross2 A (lineMap V V' τ) ≠ 0 → cross2 (lineMap V V' τ) B ≠ 0 →
      cross2 A (lineMap V V' τ') ≠ 0 → cross2 (lineMap V V' τ') B ≠ 0 →
      SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: L τ₀))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: L τ₀)) := by
    have hpt : ∀ τ : ℝ, |τ - τ₀| < min δ (2 * δ * ε₄) →
        (τ - τ₀ + δ) / (2 * δ) ∈ Icc (0 : ℝ) 1 ∧ |(τ - τ₀ + δ) / (2 * δ) - 1 / 2| < ε₄ ∧
          lineMap (τ₀ - δ) (τ₀ + δ) ((τ - τ₀ + δ) / (2 * δ)) = τ := by
      intro τ hτ
      have h1 := abs_lt.1 (lt_of_lt_of_le hτ (min_le_left _ _))
      have h2 := abs_lt.1 (lt_of_lt_of_le hτ (min_le_right _ _))
      have h2δ : (0 : ℝ) < 2 * δ := by positivity
      refine ⟨⟨div_nonneg (by linarith) h2δ.le, (div_le_one h2δ).2 (by linarith)⟩, ?_, ?_⟩
      · have : (τ - τ₀ + δ) / (2 * δ) - 1 / 2 = (τ - τ₀) / (2 * δ) := by
          field_simp
          ring
        rw [this, abs_lt]
        constructor
        · rw [lt_div_iff₀ h2δ]
          linarith
        · rw [div_lt_iff₀ h2δ]
          linarith
      · rw [AffineMap.lineMap_apply_ring']
        field_simp
        ring
    intro τ τ' hτ hτ' hf hg hf' hg'
    obtain ⟨hs, hsn, hse⟩ := hpt τ hτ
    obtain ⟨hs', hsn', hse'⟩ := hpt τ' hτ'
    have key := hslide _ hs _ hs' hsn hsn'
    rw [lineMap_lineMap_eq, lineMap_lineMap_eq, hse, hse'] at key
    exact key
      ((axisGeneric_update_cons₃ Q i A _ B (L τ₀)).2 ⟨hf, hg, hT'' τ₀ hτ₀₂, hrest'⟩)
      ((axisGeneric_update_cons₃ Q i A _ B (L τ₀)).2 ⟨hf', hg', hT'' τ₀ hτ₀₂, hrest'⟩)
  -- freezing the other vertices
  have hfreeze : ∀ τ : ℝ, |τ - τ₀| < δ → cross2 A (lineMap V V' τ) ≠ 0 →
      cross2 (lineMap V V' τ) B ≠ 0 →
      SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: L τ₀))
        (Function.update Q i (A :: lineMap V V' τ :: B :: L τ)) := by
    intro τ hτ hf hg
    have hc : ContList fun σ : ℝ => A :: lineMap V V' τ :: B :: L σ :=
      ContList.cons continuous_const (ContList.cons continuous_const
        (ContList.cons continuous_const hL))
    have hnear : ∀ σ ∈ uIcc τ₀ τ, |σ - τ₀| < δ := by
      intro σ hσ
      have h1 := abs_lt.1 hτ
      rw [abs_lt]
      rcases mem_uIcc.1 hσ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith
    exact H.sameClass_of_family hE (Q := Q) (i := i)
      (L := fun σ => A :: lineMap V V' τ :: B :: L σ)
      hc.1 hc.2 (isPreconnected_uIcc (a := τ₀) (b := τ))
      (fun σ hσ => hbox' τ σ (hτ.trans hδ₁) ((hnear σ hσ).trans hδ₁))
      (fun σ hσ => (axisGeneric_update_cons₃ Q i A _ B (L σ)).2
        ⟨hf, hg, hT'' σ ((hnear σ hσ).trans hδ₂), hrest'⟩)
      left_mem_uIcc right_mem_uIcc
  refine ⟨min δ (2 * δ * ε₄), lt_min hδ (by positivity), fun τ τ' hτ hτ' hf hg hf' hg' => ?_⟩
  exact ((hfreeze τ (lt_of_lt_of_le hτ (min_le_left _ _)) hf hg).symm.trans
    (hfrozen τ τ' hτ hτ' hf hg hf' hg')).trans
    (hfreeze τ' (lt_of_lt_of_le hτ' (min_le_left _ _)) hf' hg')

end Frozen

/-! ### The events next to a negative edge -/

section Event

open AffineMap (lineMap)

variable {Q : PolyLink n} {i : Fin n} {A V V' B : R3} {l : List R3}

/-- The determinant of four points is an affine function of the last point. -/
theorem vol_lineMap_right (A V V' X Y : R3) (t : ℝ) :
    Config.vol A V V' (lineMap X Y t) =
      (1 - t) * Config.vol A V V' X + t * Config.vol A V V' Y := by
  rw [lineMap_eq]
  simp only [Config.vol, lineMap_apply']
  ring

/-- The determinant of four points is an affine function of the first point. -/
theorem vol_lineMap_left (V V' B X Y : R3) (t : ℝ) :
    Config.vol (lineMap X Y t) V V' B =
      (1 - t) * Config.vol X V V' B + t * Config.vol Y V V' B := by
  rw [lineMap_eq]
  simp only [Config.vol, lineMap_apply']
  ring

/-- A sawtooth on the second of two consecutive edges `A X`, `X B`: the sawtooth step, the result
as a list that starts with `A`, `X` and the first apex, and the edges of the result other than
the two edges at `X`. -/
private theorem saw_snd_aux {X : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hemb : Embedded (Function.update Q i (A :: X :: B :: l))) (hneg : cross2 X B < 0)
    (hs : IsSawtooth (Function.update Q i (A :: X :: B :: l)) X B ts D)
    (hrest : ∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0)
    (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0) :
    SawStep (Function.update Q i (A :: X :: B :: l))
        (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A])))) ∧
      Rot (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A]))))
        (Function.update Q i
          (A :: X :: sawFirst ts D :: ((sawInner X B ts D).tail ++ B :: l))) ∧
      Embedded (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A])))) ∧
      ∀ e ∈ (sawFirst ts D :: ((sawInner X B ts D).tail ++ B :: l)).zip
        (((sawInner X B ts D).tail ++ B :: l) ++ [A]), cross2 e.1 e.2 ≠ 0 := by
  have hrot : ((Function.update Q i (A :: X :: B :: l)) i).IsRotated (X :: B :: (l ++ [A])) := by
    rw [Function.update_self]
    exact List.isRotated_append (l := [A]) (l' := X :: B :: l)
  have hidem : Function.update (Function.update Q i (A :: X :: B :: l)) i
      (X :: (sawInner X B ts D ++ B :: (l ++ [A]))) =
      Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A]))) :=
    Function.update_idem _ _ _
  have hstep : SawStep (Function.update Q i (A :: X :: B :: l))
      (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A])))) :=
    ⟨i, X, B, l ++ [A], ts, D, hrot, hneg, hs, hidem.symm⟩
  have hemb' : Embedded (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A])))) :=
    hstep.embedded hemb
  have hlist : X :: (sawInner X B ts D ++ B :: (l ++ [A])) =
      (X :: sawFirst ts D :: ((sawInner X B ts D).tail ++ B :: l)) ++ [A] := by
    conv_lhs => rw [sawInner_eq_cons X B ts D]
    simp
  have hR : Rot (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A]))))
      (Function.update Q i (A :: X :: sawFirst ts D :: ((sawInner X B ts D).tail ++ B :: l))) := by
    rw [hlist]
    exact rot_update Q i (List.isRotated_append (l' := [A]))
  refine ⟨hstep, hR, hemb', fun e he => ?_⟩
  have hK := hR.embedded hemb'
  have hnd : (A :: X :: sawFirst ts D :: ((sawInner X B ts D).tail ++ B :: l)).Nodup := by
    have := hK.nodup i
    rwa [Function.update_self] at this
  have he1 : e ∈ edges (Function.update Q i (X :: (sawInner X B ts D ++ B :: (l ++ [A])))) := by
    rw [hR.edges_eq]
    exact (mem_edges_update_cons₃ Q i A X _ _).2 (Or.inr (Or.inr (Or.inl he)))
  rw [← hidem, hs.edges_update hemb hrot hneg] at he1
  rcases he1 with he1 | ⟨he1, hne⟩
  · exact (hs.teethFree.pos_of_mem_toothEdges he1).ne'
  · rcases (mem_edges_update_cons₃ Q i A X B l).1 he1 with rfl | rfl | h | ⟨j, hj, h⟩
    · exact absurd (List.mem_cons_of_mem _ (List.of_mem_zip he).1) (List.nodup_cons.1 hnd).1
    · exact absurd rfl hne
    · exact hrest e h
    · exact hrest' j hj e h

/-- A sawtooth on the first of two consecutive edges `A X`, `X B`: the sawtooth step, the result
as a list that starts with the last apex, `X` and `B`, and the edges of the result other than
the two edges at `X`. -/
private theorem saw_fst_aux {X : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hemb : Embedded (Function.update Q i (A :: X :: B :: l))) (hneg : cross2 A X < 0)
    (hs : IsSawtooth (Function.update Q i (A :: X :: B :: l)) A X ts D)
    (hrest : ∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0)
    (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0) :
    SawStep (Function.update Q i (A :: X :: B :: l))
        (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l))) ∧
      Rot (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l)))
        (Function.update Q i (D :: X :: B :: (l ++ A :: (sawInner A X ts D).dropLast))) ∧
      Embedded (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l))) ∧
      ∀ e ∈ (B :: (l ++ A :: (sawInner A X ts D).dropLast)).zip
        ((l ++ A :: (sawInner A X ts D).dropLast) ++ [D]), cross2 e.1 e.2 ≠ 0 := by
  have hrot : ((Function.update Q i (A :: X :: B :: l)) i).IsRotated (A :: X :: B :: l) := by
    rw [Function.update_self]
  have hidem : Function.update (Function.update Q i (A :: X :: B :: l)) i
      (A :: (sawInner A X ts D ++ X :: B :: l)) =
      Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l)) := Function.update_idem _ _ _
  have hstep : SawStep (Function.update Q i (A :: X :: B :: l))
      (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l))) :=
    ⟨i, A, X, B :: l, ts, D, hrot, hneg, hs, hidem.symm⟩
  have hemb' : Embedded (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l))) :=
    hstep.embedded hemb
  have hlist : A :: (sawInner A X ts D ++ X :: B :: l) =
      (A :: (sawInner A X ts D).dropLast) ++ (D :: X :: B :: l) := by
    conv_lhs => rw [sawInner_eq_append A X ts D]
    simp
  have hR : Rot (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l)))
      (Function.update Q i (D :: X :: B :: (l ++ A :: (sawInner A X ts D).dropLast))) := by
    rw [hlist]
    exact rot_update Q i (List.isRotated_append (l' := D :: X :: B :: l))
  refine ⟨hstep, hR, hemb', fun e he => ?_⟩
  have hK := hR.embedded hemb'
  have hnd : (D :: X :: B :: (l ++ A :: (sawInner A X ts D).dropLast)).Nodup := by
    have := hK.nodup i
    rwa [Function.update_self] at this
  have he1 : e ∈ edges (Function.update Q i (A :: (sawInner A X ts D ++ X :: B :: l))) := by
    rw [hR.edges_eq]
    exact (mem_edges_update_cons₃ Q i D X B _).2 (Or.inr (Or.inr (Or.inl he)))
  rw [← hidem, hs.edges_update hemb hrot hneg] at he1
  rcases he1 with he1 | ⟨he1, hne⟩
  · exact (hs.teethFree.pos_of_mem_toothEdges he1).ne'
  · rcases (mem_edges_update_cons₃ Q i A X B l).1 he1 with rfl | rfl | h | ⟨j, hj, h⟩
    · exact absurd rfl hne
    · exact absurd (List.of_mem_zip he).1 (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    · exact hrest e h
    · exact hrest' j hj e h

/-- **An event of the first edge next to a negative second edge.**  One vertex of a link slides
between its neighbours `A` and `B` through embedded links.  At the parameter `τ₀` the first edge
at the sliding vertex is in a plane through the axis and the second edge is negative.  Then the
links shortly before and shortly after `τ₀` have the same class. -/
theorem sameClass_of_radial_neg_fst (H : ClassCalculus E) (hE : MarkovRel E)
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, Embedded (Function.update Q i (A :: lineMap V V' τ :: B :: l)))
    (hvol : Config.vol A V V' B ≠ 0)
    (hrest : ∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0)
    (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0)
    (hς : cross2 V V' ≠ 0) (hres : Config.eventResultant A V V' B ≠ 0) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hf : cross2 A (lineMap V V' τ₀) = 0)
    (hg : cross2 (lineMap V V' τ₀) B < 0) :
    ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε →
      τ' - τ₀ < ε → SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
  have hfτ : ∀ τ : ℝ, cross2 A (lineMap V V' τ) = (τ - τ₀) * (cross2 A V' - cross2 A V) := by
    intro τ
    rw [cross2_lineMap_snd] at hf ⊢
    linear_combination hf
  have hc : cross2 A V' - cross2 A V ≠ 0 := by
    intro hc
    rw [eventResultant_eq_of_lineMap A V V' B τ₀, hf, hc, zero_mul, zero_mul, sub_zero] at hres
    exact hres rfl
  -- a sawtooth on the negative edge at the parameter `τ₀`, its first apex off the plane of the
  -- slide
  have hQ₀ := hemb τ₀ hτ₀
  have hrot : ∀ τ : ℝ, ((Function.update Q i (A :: lineMap V V' τ :: B :: l)) i).IsRotated
      (lineMap V V' τ :: B :: (l ++ [A])) := by
    intro τ
    rw [Function.update_self]
    exact List.isRotated_append (l := [A]) (l' := lineMap V V' τ :: B :: l)
  obtain ⟨ts₀, D₀, hs₀, -⟩ := exists_isSawtooth
    (Q := Function.update Q i (A :: lineMap V V' τ₀ :: B :: l)) hg
    (by
      intro e he h2 h1
      rcases (mem_edges_update_cons₃ Q i A _ B l).1 he with rfl | rfl | h | ⟨j, hj, h⟩
      · exact absurd rfl h2
      · exact hg.ne
      · exact hrest e h
      · exact hrest' j hj e h)
    ∅ ∅ ∅ (by simp) ∅ isClosed_empty (by simp)
  obtain ⟨ts, D, hs, hD₁⟩ := hs₀.exists_sawFirst_ne hQ₀ (hrot τ₀) hg
    (φ := fun X => Config.vol A V V' X) (vol_lineMap_right A V V') hvol
  -- the sawtooth follows the slide
  have hQfam : ContFamily fun τ : ℝ => Function.update Q i (A :: lineMap V V' τ :: B :: l) :=
    (ContFamily.const Q).update i (ContList.cons continuous_const
      (ContList.cons AffineMap.lineMap_continuous (ContList.const (B :: l))))
  have hev_saw := IsSawtooth.eventually_const hQfam (A := fun τ : ℝ => lineMap V V' τ)
    (B := fun _ => B) (l := fun _ => l ++ [A]) AffineMap.lineMap_continuous continuous_const
    (ContList.const _) hrot hQ₀ hg hs
  have hev_emb := hQfam.eventually_embedded hQ₀
  have hcg : Continuous fun τ : ℝ => cross2 (lineMap V V' τ) B := by
    simp only [cross2_lineMap_fst]
    fun_prop
  have hcg' : Continuous fun τ : ℝ => cross2 (lineMap V V' τ) (sawFirst ts D) := by
    simp only [cross2_lineMap_fst]
    fun_prop
  have hev_neg : ∀ᶠ τ in 𝓝 τ₀, cross2 (lineMap V V' τ) B < 0 :=
    hcg.tendsto τ₀ |>.eventually (gt_mem_nhds hg)
  have hpos₀ : 0 < cross2 (lineMap V V' τ₀) (sawFirst ts D) := by
    obtain ⟨Y, hY⟩ := exists_mem_sawTeeth_sawFirst (lineMap V V' τ₀) B (lineMap V V' τ₀) ts D
    exact (hs.pos _ hY).1
  have hev_pos : ∀ᶠ τ in 𝓝 τ₀, 0 < cross2 (lineMap V V' τ) (sawFirst ts D) :=
    hcg'.tendsto τ₀ |>.eventually (lt_mem_nhds hpos₀)
  -- the slide with the base points of the sawtooth frozen
  have hL : ContList fun σ : ℝ => (sawInner (lineMap V V' σ) B ts D).tail ++ B :: l := by
    have h := ((contList_sawInner_const (A := fun σ : ℝ => lineMap V V' σ) (B := fun _ => B)
      AffineMap.lineMap_continuous continuous_const ts D).drop 1).append (ContList.const (B :: l))
    simpa [List.drop_one] using h
  obtain ⟨ε₁, hε₁, hfro⟩ := exists_forall_sameClass_of_frozen (Q := Q) (i := i) (A := A)
    (V := V) (V' := V') (B := sawFirst ts D) H hE hL hrest' hD₁ hς
    (by
      rw [eventResultant_eq_of_lineMap A V V' _ τ₀, hf, zero_mul, zero_sub]
      exact neg_ne_zero.2 (mul_ne_zero hc hpos₀.ne'))
    (τ₀ := τ₀)
    (by
      obtain ⟨-, hR, hemb', -⟩ := saw_snd_aux hQ₀ hg hs hrest hrest'
      exact hR.embedded hemb')
    (by
      filter_upwards [hev_saw, hev_emb, hev_neg] with σ h1 h2 h3
      exact (saw_snd_aux h2 h3 h1 hrest hrest').2.2.2)
    (Or.inr hpos₀)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1
    (hev_saw.and (hev_neg.and hev_pos))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ hτ τ' hτ' hlt hlt' hε hε' => ?_⟩
  -- the link at a parameter near `τ₀` and the link with the sawtooth
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ τ₀ → |s - τ₀| < min ε₁ ε₂ →
      cross2 A (lineMap V V' s) ≠ 0 ∧ cross2 (lineMap V V' s) (sawFirst ts D) ≠ 0 ∧
      SameClass E (Function.update Q i (A :: lineMap V V' s :: B :: l)) (Function.update Q i
        (A :: lineMap V V' s :: sawFirst ts D ::
          ((sawInner (lineMap V V' s) B ts D).tail ++ B :: l))) := by
    intro s hs hne hnear
    obtain ⟨h1, h2, h3⟩ := hball (y := s)
      (by rw [Real.dist_eq]; exact lt_of_lt_of_le hnear (min_le_right _ _))
    have hfs : cross2 A (lineMap V V' s) ≠ 0 := by
      rw [hfτ]
      exact mul_ne_zero (sub_ne_zero.2 hne) hc
    have hgen : AxisGeneric (Function.update Q i (A :: lineMap V V' s :: B :: l)) :=
      (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hfs, h2.ne, hrest, hrest'⟩
    obtain ⟨hstep, hR, hemb', -⟩ := saw_snd_aux (hemb s hs) h2 h1 hrest hrest'
    exact ⟨hfs, h3.ne', (H.sameClass_sawStep hE (hemb s hs) hgen hstep).trans
      (hR.sameClass hE hemb')⟩
  obtain ⟨a1, a2, a3⟩ := hside τ hτ hlt.ne (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨b1, b2, b3⟩ := hside τ' hτ' hlt'.ne' (by rw [abs_lt]; constructor <;> linarith)
  exact (a3.trans (hfro τ τ'
    (lt_of_lt_of_le (by rw [abs_lt]; constructor <;> linarith) (min_le_left ε₁ ε₂))
    (lt_of_lt_of_le (by rw [abs_lt]; constructor <;> linarith) (min_le_left ε₁ ε₂))
    a1 a2 b1 b2)).trans b3.symm

/-- **An event of the second edge next to a negative first edge.**  One vertex of a link slides
between its neighbours `A` and `B` through embedded links.  At the parameter `τ₀` the second edge
at the sliding vertex is in a plane through the axis and the first edge is negative.  Then the
links shortly before and shortly after `τ₀` have the same class. -/
theorem sameClass_of_radial_neg_snd (H : ClassCalculus E) (hE : MarkovRel E)
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, Embedded (Function.update Q i (A :: lineMap V V' τ :: B :: l)))
    (hvol : Config.vol A V V' B ≠ 0)
    (hrest : ∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0)
    (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0)
    (hς : cross2 V V' ≠ 0) (hres : Config.eventResultant A V V' B ≠ 0) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hf : cross2 (lineMap V V' τ₀) B = 0)
    (hg : cross2 A (lineMap V V' τ₀) < 0) :
    ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε →
      τ' - τ₀ < ε → SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
  have hfτ : ∀ τ : ℝ, cross2 (lineMap V V' τ) B = (τ - τ₀) * (cross2 V' B - cross2 V B) := by
    intro τ
    rw [cross2_lineMap_fst] at hf ⊢
    linear_combination hf
  have hc : cross2 V' B - cross2 V B ≠ 0 := by
    intro hc
    rw [eventResultant_eq_of_lineMap A V V' B τ₀, hf, hc, mul_zero, mul_zero, sub_zero] at hres
    exact hres rfl
  -- a sawtooth on the negative edge at the parameter `τ₀`, its last apex off the plane of the
  -- slide
  have hQ₀ := hemb τ₀ hτ₀
  have hrot : ∀ τ : ℝ, ((Function.update Q i (A :: lineMap V V' τ :: B :: l)) i).IsRotated
      (A :: lineMap V V' τ :: B :: l) := by
    intro τ
    rw [Function.update_self]
  obtain ⟨ts, D₀, hs₀, -⟩ := exists_isSawtooth
    (Q := Function.update Q i (A :: lineMap V V' τ₀ :: B :: l)) hg
    (by
      intro e he h2 h1
      rcases (mem_edges_update_cons₃ Q i A _ B l).1 he with rfl | rfl | h | ⟨j, hj, h⟩
      · exact hg.ne
      · exact absurd rfl h1
      · exact hrest e h
      · exact hrest' j hj e h)
    ∅ ∅ ∅ (by simp) ∅ isClosed_empty (by simp)
  obtain ⟨D, hs, hD⟩ := hs₀.exists_last_ne hQ₀ (hrot τ₀) hg
    (φ := fun X => Config.vol X V V' B) (vol_lineMap_left V V' B) hvol
  -- the sawtooth follows the slide
  have hQfam : ContFamily fun τ : ℝ => Function.update Q i (A :: lineMap V V' τ :: B :: l) :=
    (ContFamily.const Q).update i (ContList.cons continuous_const
      (ContList.cons AffineMap.lineMap_continuous (ContList.const (B :: l))))
  have hev_saw := IsSawtooth.eventually_const hQfam (A := fun _ : ℝ => A)
    (B := fun τ => lineMap V V' τ) (l := fun _ => B :: l) continuous_const
    AffineMap.lineMap_continuous (ContList.const _) hrot hQ₀ hg hs
  have hev_emb := hQfam.eventually_embedded hQ₀
  have hcg : Continuous fun τ : ℝ => cross2 A (lineMap V V' τ) := by
    simp only [cross2_lineMap_snd]
    fun_prop
  have hcg' : Continuous fun τ : ℝ => cross2 D (lineMap V V' τ) := by
    simp only [cross2_lineMap_snd]
    fun_prop
  have hev_neg : ∀ᶠ τ in 𝓝 τ₀, cross2 A (lineMap V V' τ) < 0 :=
    hcg.tendsto τ₀ |>.eventually (gt_mem_nhds hg)
  have hpos₀ : 0 < cross2 D (lineMap V V' τ₀) := by
    obtain ⟨Y, hY⟩ := exists_mem_sawTeeth_last A (lineMap V V' τ₀) ts D A
    exact (hs.pos _ hY).2
  have hev_pos : ∀ᶠ τ in 𝓝 τ₀, 0 < cross2 D (lineMap V V' τ) :=
    hcg'.tendsto τ₀ |>.eventually (lt_mem_nhds hpos₀)
  -- the slide with the base points of the sawtooth frozen
  have hL : ContList fun σ : ℝ => l ++ A :: (sawInner A (lineMap V V' σ) ts D).dropLast :=
    (ContList.const l).append (ContList.cons continuous_const
      (contList_sawInner_const (A := fun _ : ℝ => A) (B := fun σ => lineMap V V' σ)
        continuous_const AffineMap.lineMap_continuous ts D).dropLast)
  obtain ⟨ε₁, hε₁, hfro⟩ := exists_forall_sameClass_of_frozen (Q := Q) (i := i) (A := D)
    (V := V) (V' := V') (B := B) H hE hL hrest' hD hς
    (by
      rw [eventResultant_eq_of_lineMap D V V' B τ₀, hf, mul_zero, sub_zero]
      exact mul_ne_zero hpos₀.ne' hc)
    (τ₀ := τ₀)
    (by
      obtain ⟨-, hR, hemb', -⟩ := saw_fst_aux hQ₀ hg hs hrest hrest'
      exact hR.embedded hemb')
    (by
      filter_upwards [hev_saw, hev_emb, hev_neg] with σ h1 h2 h3
      exact (saw_fst_aux h2 h3 h1 hrest hrest').2.2.2)
    (Or.inl hpos₀)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1
    (hev_saw.and (hev_neg.and hev_pos))
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ hτ τ' hτ' hlt hlt' hε hε' => ?_⟩
  -- the link at a parameter near `τ₀` and the link with the sawtooth
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ τ₀ → |s - τ₀| < min ε₁ ε₂ →
      cross2 D (lineMap V V' s) ≠ 0 ∧ cross2 (lineMap V V' s) B ≠ 0 ∧
      SameClass E (Function.update Q i (A :: lineMap V V' s :: B :: l)) (Function.update Q i
        (D :: lineMap V V' s :: B ::
          (l ++ A :: (sawInner A (lineMap V V' s) ts D).dropLast))) := by
    intro s hs hne hnear
    obtain ⟨h1, h2, h3⟩ := hball (y := s)
      (by rw [Real.dist_eq]; exact lt_of_lt_of_le hnear (min_le_right _ _))
    have hfs : cross2 (lineMap V V' s) B ≠ 0 := by
      rw [hfτ]
      exact mul_ne_zero (sub_ne_zero.2 hne) hc
    have hgen : AxisGeneric (Function.update Q i (A :: lineMap V V' s :: B :: l)) :=
      (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨h2.ne, hfs, hrest, hrest'⟩
    obtain ⟨hstep, hR, hemb', -⟩ := saw_fst_aux (hemb s hs) h2 h1 hrest hrest'
    exact ⟨h3.ne', hfs, (H.sameClass_sawStep hE (hemb s hs) hgen hstep).trans
      (hR.sameClass hE hemb')⟩
  obtain ⟨a1, a2, a3⟩ := hside τ hτ hlt.ne (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨b1, b2, b3⟩ := hside τ' hτ' hlt'.ne' (by rw [abs_lt]; constructor <;> linarith)
  exact (a3.trans (hfro τ τ'
    (lt_of_lt_of_le (by rw [abs_lt]; constructor <;> linarith) (min_le_left ε₁ ε₂))
    (lt_of_lt_of_le (by rw [abs_lt]; constructor <;> linarith) (min_le_left ε₁ ε₂))
    a1 a2 b1 b2)).trans b3.symm

end Event

end PolyLink
