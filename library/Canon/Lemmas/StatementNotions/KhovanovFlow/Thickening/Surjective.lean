/-
The tubes of a framed flow category fill a neighbourhood in a quadrant.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Open
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Tubular

/-!
# Tubes around the morphisms of a flow category are open in a quadrant

The tubes of a framing of the flow category of a diagram on the cube are embedded in a space of the
same dimension.  So they fill a neighbourhood in the part of this space where the coordinates `rᵢ`
are not negative.

## Main results

* `StatementNotions.KhovanovFlow.eventually_exists_tube_eq`: the tubes fill a neighbourhood.
-/

universe u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {g : FlowCategory F → ℕ}

/-- The coordinates of the part of the space between the levels `l` and `m`. -/
abbrev BetweenIndex (d : Fin N → ℕ) (l m : ℕ) : Type :=
  {i : Fin N // l < i ∧ i < m} ⊕ FrameIndex d l m

/-- The coordinates of a vector between the levels `l` and `m`. -/
def restrictBetween (l m : ℕ) (v : FlowSpace d) : BetweenIndex d l m → ℝ :=
  fun j => v (Sum.map Subtype.val Subtype.val j)

/-- A vector of the part of the space between two levels is determined by its coordinates there. -/
theorem eq_of_restrictBetween_eq {l m : ℕ} {v w : FlowSpace d} (hv : v.IsBetween l m)
    (hw : w.IsBetween l m) (h : restrictBetween l m v = restrictBetween l m w) : v = w := by
  ext κ
  rcases κ with i | k
  · by_cases hi : l < i ∧ i < m
    · exact congrFun h (.inl ⟨i, hi⟩)
    · rw [hv.1 i hi, hw.1 i hi]
  · by_cases hk : l ≤ k.1 ∧ k.1 < m
    · exact congrFun h (.inr ⟨k, hk⟩)
    · rw [hv.2 k hk, hw.2 k hk]

/-- The number of levels strictly between `l` and `m`. -/
theorem card_levels {l m : ℕ} (hlm : l < m) (hm : m ≤ N) :
    Fintype.card {i : Fin N // l < i ∧ i < m} + l + 1 = m := by
  have h : Fintype.card {i : Fin N // l < i ∧ i < m} = (Finset.Ioo l m).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      fun j hj => ?_
    · exact Finset.mem_Ioo.2 (Finset.mem_filter.1 hi).2
    · have hj' := Finset.mem_Ioo.1 hj
      exact ⟨⟨j, hj'.2.trans_le hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  rw [h, Nat.card_Ioo]
  omega

/-- The vectors with positive coordinates `rᵢ`. -/
def positivePart (d : Fin N → ℕ) (l m : ℕ) : Set (BetweenIndex d l m → ℝ) :=
  {w | ∀ i, 0 < w (.inl i)}

/-- The vectors with positive coordinates `rᵢ` form an open set. -/
theorem isOpen_positivePart (d : Fin N → ℕ) (l m : ℕ) : IsOpen (positivePart d l m) := by
  simp only [positivePart, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply _)

/-- The vectors with positive coordinates `rᵢ` form a convex set. -/
theorem convex_positivePart (d : Fin N → ℕ) (l m : ℕ) : Convex ℝ (positivePart d l m) := by
  intro v hv w hw a b ha hb hab i
  have h1 := hv i
  have h2 := hw i
  change 0 < a * v (.inl i) + b * w (.inl i)
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rw [hab]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)

/-- A vector with nonnegative coordinates `rᵢ` is a limit of vectors with positive ones. -/
theorem mem_closure_positivePart {l m : ℕ} {w : BetweenIndex d l m → ℝ}
    (hw : ∀ i, 0 ≤ w (.inl i)) : w ∈ closure (positivePart d l m) := by
  have h : Tendsto (fun c : ℝ => w + c • (1 : BetweenIndex d l m → ℝ)) (𝓝[>] 0) (𝓝 w) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun c : ℝ => w + c • (1 : BetweenIndex d l m → ℝ) := by fun_prop
    exact hc.tendsto' _ _ (by simp)
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with c hc i
  have hc' : 0 < c := hc
  simpa using add_pos_of_nonneg_of_pos (hw i) hc'

/-- **The tubes of a framed flow category fill a neighbourhood in a quadrant.**  Let the tubes of
the size `ε` be embedded, with nonnegative coordinates `rᵢ` that are zero only where those of the
immersion are zero.  Then all vectors near a point inside a tube that lie between the two levels and
have nonnegative coordinates `rᵢ` belong to the tubes around the same morphisms. -/
theorem eventually_exists_tube_eq (I : FlowFraming (FlowCategory F) g d)
    (hg : ∀ x y : FlowCategory F, (x ⟶ y) → g x = g y + (dropped x.vertex y.vertex).card)
    {x y : FlowCategory F} (hxy : g y < g x) {ε : ℝ} (hε : 0 < ε)
    (hnonneg : ∀ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), (∀ k, |b k| ≤ ε) → ∀ i : Fin N,
      0 ≤ I.tube f b (.inl i) ∧ (I.tube f b (.inl i) = 0 → I.immersion f (.inl i) = 0))
    (hinj : ∀ (f f' : x ⟶ y) (b b' : FrameIndex d (g y) (g x) → ℝ), (∀ k, |b k| ≤ ε) →
      (∀ k, |b' k| ≤ ε) → I.tube f (extendFrame b) = I.tube f' (extendFrame b') → f = f' ∧ b = b')
    (f : x ⟶ y) {b : (Σ i : Fin N, Fin (d i)) → ℝ} (hb : ∀ k, |b k| < ε) :
    ∀ᶠ v in 𝓝 (I.tube f b), v.IsBetween (g y) (g x) → (∀ i : Fin N, 0 ≤ v (.inl i)) →
      ∃ (f' : x ⟶ y) (b' : (Σ i : Fin N, Fin (d i)) → ℝ), (∀ k, |b' k| ≤ ε) ∧ I.tube f' b' = v := by
  set E : permutohedron (dropped x.vertex y.vertex) × (FrameIndex d (g y) (g x) → ℝ) →
      BetweenIndex d (g y) (g x) → ℝ := fun z =>
    restrictBetween (g y) (g x) (I.tube (show x ⟶ y from (f.1, z.1)) (extendFrame z.2)) with hE
  have hres : Continuous fun v : FlowSpace d => restrictBetween (g y) (g x) v :=
    continuous_pi fun j => (EuclideanSpace.proj _ : FlowSpace d →L[ℝ] ℝ).continuous
  have hmor : Continuous fun p : permutohedron (dropped x.vertex y.vertex) =>
      (show x ⟶ y from (f.1, p)) := (continuous_const (y := f.1)).prodMk continuous_id
  have hEc : Continuous E := by
    refine hres.comp ?_
    have h1 : ∀ z : permutohedron (dropped x.vertex y.vertex) × (FrameIndex d (g y) (g x) → ℝ),
        I.tube (show x ⟶ y from (f.1, z.1)) (extendFrame z.2) =
          I.immersion (show x ⟶ y from (f.1, z.1)) +
            ∑ k, z.2 k • I.frame (show x ⟶ y from (f.1, z.1)) k := fun z => by
      rw [FlowFraming.tube, sum_extendFrame]
    simp only [h1]
    exact ((I.continuous_immersion x y).comp (hmor.comp continuous_fst)).add
      (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp continuous_snd).smul
        ((I.continuous_frame x y k).comp (hmor.comp continuous_fst)))
  have hEi : ∀ z z', (∀ k, |z.2 k| ≤ ε) → (∀ k, |z'.2 k| ≤ ε) → E z = E z' → z = z' := by
    intro z z' hz hz' h
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ hz hz'
      (eq_of_restrictBetween_eq (I.isBetween_tube _ _) (I.isBetween_tube _ _) h)
    exact Prod.ext (Prod.mk.inj h1).2 h2
  have hcard := hg x y f
  have hdim : (dropped x.vertex y.vertex).card + Fintype.card (FrameIndex d (g y) (g x)) =
      Module.finrank ℝ (BetweenIndex d (g y) (g x) → ℝ) + 1 := by
    have h1 := card_levels hxy (I.level_le x)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  have hEO : ∀ p c, (∀ k, |c k| ≤ ε) → (E (p, c) ∈ positivePart d (g y) (g x) ↔
      ∀ T ⊆ dropped x.vertex y.vertex, T ≠ ∅ → T ≠ dropped x.vertex y.vertex →
        0 < slack (p : Fin n → ℝ) T) := by
    intro p c hc
    have h1 := hnonneg (show x ⟶ y from (f.1, p)) (extendFrame c)
      (abs_extendFrame_le hε.le hc)
    constructor
    · intro h T hT hT0 hTS
      refine lt_of_le_of_ne (slack_nonneg p.2 hT) fun h0 => ?_
      obtain ⟨z, a, e, hz, hae⟩ :=
        exists_comp_eq_of_slack_eq_zero (show x ⟶ y from (f.1, p)) hT h0.symm
      have h2 := hg z y e
      rw [hz] at h2
      have h3 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT0)
      have h4 := Finset.card_lt_card (hT.ssubset_of_ne hTS)
      have h5 := I.level_le x
      let i : Fin N := ⟨g z, by omega⟩
      have hi : g y < i ∧ i < g x := ⟨by change g y < g z; omega, by change g z < g x; omega⟩
      have h6 : I.immersion (show x ⟶ y from (f.1, p)) (.inl i) = 0 :=
        (I.immersion_eq_zero_iff _ i hi.1 hi.2).2 ⟨z, a, e, rfl, hae⟩
      have h7 : 0 < I.tube (show x ⟶ y from (f.1, p)) (extendFrame c) (.inl i) := h ⟨i, hi⟩
      rw [tube_apply, h6, zero_add] at h7
      exact h7.ne' (Finset.sum_eq_zero fun k _ => by rw [frame_inl_eq_zero I _ h6, mul_zero])
    · intro h i
      refine lt_of_le_of_ne (h1 i).1 fun h0 => ?_
      obtain ⟨z, a, e, hz, hae⟩ := (I.immersion_eq_zero_iff _ _ i.2.1 i.2.2).1 ((h1 i).2 h0.symm)
      have h2 := hg z y e
      have h3 := i.2
      refine (h (dropped z.vertex y.vertex) ?_ (fun h4 => ?_) fun h4 => ?_).ne' ?_
      · rw [← dropped_union_dropped a.1.1 e.1.1]
        exact Finset.subset_union_right
      · rw [h4, Finset.card_empty] at h2
        omega
      · rw [h4] at h2
        omega
      · have h4 := slack_comp a e
        rwa [hae] at h4
  have hS : (dropped x.vertex y.vertex).Nonempty := Finset.card_pos.1 (by omega)
  -- the coordinates of `b` that matter
  set c : FrameIndex d (g y) (g x) → ℝ := fun k => b k with hc
  have hbc : I.tube f (extendFrame c) = I.tube f b := by
    refine I.tube_congr f fun k hk hk' => ?_
    rw [extendFrame, dif_pos ⟨hk, hk'⟩]
  have h1 := eventually_mem_range_tube hS hEc hEi hdim (isOpen_positivePart d _ _)
    (convex_positivePart d _ _) hEO f.2 (b := c) fun k => hb k
  have h2 : E (f.2, c) = restrictBetween (g y) (g x) (I.tube f b) := by
    rw [← hbc]
    rfl
  rw [h2] at h1
  filter_upwards [hres.continuousAt.eventually h1] with v hv hvb hv0
  obtain ⟨p', b', hb', hpb⟩ := hv (mem_closure_positivePart fun i => hv0 i)
  exact ⟨_, _, abs_extendFrame_le hε.le hb',
    eq_of_restrictBetween_eq (I.isBetween_tube _ _) hvb hpb⟩

end StatementNotions.KhovanovFlow
