import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseOrder
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseSaddles
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseShift
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.CancelMinimum

/-!
# Handle orders on connected closed four-manifolds

On a connected closed four-manifold minima are cancelled against saddles of index one until one is
left, and likewise the maxima for the negative of the function; the values are then ordered by
index and the field is chosen with branches to the extrema.

## Main results

* `exists_isHandleOrder`: a connected closed four-manifold has a handle order.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- At a critical point the Morse index is the number of negative rates of a gradient-like
field. -/
theorem IsGradientLike.hasMorseIndex_iff {n i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M} (h : IsGradientLike f X)
    (hp : IsCriticalPoint (𝓡 n) f p) : HasMorseIndex n f p i ↔ IsLinearZero X p i := by
  refine ⟨h.isLinearZero_of_hasMorseIndex hp, fun hi => ?_⟩
  obtain ⟨j, χ, hχ, -⟩ := h.2.2 p hp
  have hj : HasMorseIndex n f p (min j n) := ⟨min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1,
    fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
  rwa [← (h.isLinearZero_of_hasMorseIndex hp hj).unique hi]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Minima are cancelled until one is left, keeping the other indices. -/
theorem exists_morse_one_minimum {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧ InjOn g {p | IsCriticalPoint (𝓡 4) g p} ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p → IsCriticalPoint (𝓡 4) f p ∧
        ∀ i, HasMorseIndex 4 f p i → HasMorseIndex 4 g p i) ∧
      {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 0}.Subsingleton := by
  classical
  induction hn : hf.finite_setOf_isCriticalPoint.toFinset.card using Nat.strong_induction_on
    generalizing f with
  | _ k ih =>
  by_cases hsub : {p | IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p 0}.Subsingleton
  · exact ⟨f, hf, hinj, fun p hp => ⟨hp, fun _ h => h⟩, hsub⟩
  obtain ⟨f₁, hf₁, hinj₁, hc₁, hi₁, a, b, hab, hord⟩ := exists_morse_ordered hf hinj hidx
  have hidx₁ : ∀ p, IsCriticalPoint (𝓡 4) f₁ p → ∃ i, HasMorseIndex 4 f₁ p i := fun p hp =>
    let ⟨i, hi⟩ := hidx p ((hc₁ p).1 hp); ⟨i, hi₁ p i ((hc₁ p).1 hp) hi⟩
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf₁ fun p hp =>
    let ⟨i, hi⟩ := hidx₁ p hp; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hlow, -⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hf₁ (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f₁ p ∧ HasMorseIndex 4 f₁ p i :=
    fun {p i} h => have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
      ⟨hp, (hX.hasMorseIndex_iff hp).2 h⟩
  obtain ⟨p₁, ⟨h₁, h₁'⟩, p₂, ⟨h₂, h₂'⟩, hne⟩ := not_subsingleton_iff.1 hsub
  obtain ⟨p, p', q, x, x', hp, hp', hq, hpp', hxp, hxq, hx'p, hx'q⟩ :=
    hX.exists_saddle_between_minima (by norm_num) hf₁ hφ hinj₁ (c := a)
      (fun z i hz h => ((hord z i (hzero hz).1 (hzero hz).2).1 h))
      (fun z i hz h => by
        obtain rfl | h3 : i = 2 ∨ 3 ≤ i := by omega
        · exact ((hord z 2 (hzero hz).1 (hzero hz).2).2.1 rfl).1
        · exact hab.trans ((hord z i (hzero hz).1 (hzero hz).2).2.2 h3))
      hlow ((hX.hasMorseIndex_iff ((hc₁ p₁).2 h₁)).1 (hi₁ p₁ 0 h₁ h₁'))
      ((hX.hasMorseIndex_iff ((hc₁ p₂).2 h₂)).1 (hi₁ p₂ 0 h₂ h₂')) hne
  -- the minimum with the larger value goes
  obtain ⟨r, g, hr, hg, hgc, hgf⟩ : ∃ (r : M) (g : M → ℝ), IsCriticalPoint (𝓡 4) f₁ r ∧
      IsMorseFunction (𝓡 4) g ∧
      (∀ z, IsCriticalPoint (𝓡 4) g z → IsCriticalPoint (𝓡 4) f₁ z ∧ z ≠ r) ∧
      ∀ z, IsCriticalPoint (𝓡 4) g z → g =ᶠ[𝓝 z] f₁ := by
    rcases lt_or_gt_of_ne fun e => hpp' (hinj₁ (hzero hp).1 (hzero hp').1 e) with h | h
    · obtain ⟨g, h1, h2, h3⟩ := hX.exists_cancel_minimum hf₁ hφ hp' hp hq hx'p hx'q hxp hxq h
      exact ⟨p', g, (hzero hp').1, h1, fun z hz => ⟨((h2 z).1 hz).1, ((h2 z).1 hz).2.1⟩, h3⟩
    · obtain ⟨g, h1, h2, h3⟩ := hX.exists_cancel_minimum hf₁ hφ hp hp' hq hxp hxq hx'p hx'q h
      exact ⟨p, g, (hzero hp).1, h1, fun z hz => ⟨((h2 z).1 hz).1, ((h2 z).1 hz).2.1⟩, h3⟩
  have hkeep : ∀ z, IsCriticalPoint (𝓡 4) g z → ∀ i, HasMorseIndex 4 f z i →
      HasMorseIndex 4 g z i := fun z hz i hi =>
    (hi₁ z i ((hc₁ z).1 (hgc z hz).1) hi).of_eventuallyEq_affine (a := 0) one_pos
      ((hgf z hz).trans (Eventually.of_forall fun w => by simp))
  obtain ⟨g', hg', hinj', hsub', hone⟩ := ih _ (by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact (hc₁ z).1 (hgc z hz).1
      · have := h ((Set.Finite.mem_toFinset _).2 ((hc₁ r).1 hr))
        rw [Set.Finite.mem_toFinset] at this
        exact (hgc r this).2 rfl) hg
    (fun u hu v hv e => hinj₁ (hgc u hu).1 (hgc v hv).1 (by
      rwa [← (hgf u hu).eq_of_nhds, ← (hgf v hv).eq_of_nhds]))
    (fun z hz => let ⟨i, hi⟩ := hidx z ((hc₁ z).1 (hgc z hz).1); ⟨i, hkeep z hz i hi⟩) rfl
  refine ⟨g', hg', hinj', fun z hz => ?_, hone⟩
  obtain ⟨hzg, hzi⟩ := hsub' z hz
  exact ⟨(hc₁ z).1 (hgc z hzg).1, fun i hi => hzi i (hkeep z hzg i hi)⟩

variable (M) in
/-- A connected closed four-manifold has a handle order. -/
theorem exists_isHandleOrder : ∃ f X φ a b, IsHandleOrder (M := M) f X φ a b := by
  obtain ⟨f₀, hf₀, hinj₀, hidx₀⟩ := exists_morse_injOn_hasMorseIndex M
  obtain ⟨f₁, hf₁, hinj₁, hk₁, hmin⟩ := exists_morse_one_minimum hf₀ hinj₀ hidx₀
  have hidx₁ : ∀ p, IsCriticalPoint (𝓡 4) f₁ p → ∃ i, HasMorseIndex 4 f₁ p i := fun p hp =>
    let ⟨i, hi⟩ := hidx₀ p (hk₁ p hp).1; ⟨i, (hk₁ p hp).2 i hi⟩
  obtain ⟨f₂, hf₂, hinj₂, hk₂, hmax⟩ := exists_morse_one_minimum hf₁.neg
    (fun u hu v hv e => hinj₁ (isCriticalPoint_neg_iff.1 hu) (isCriticalPoint_neg_iff.1 hv)
      (neg_injective e))
    (fun p hp => let ⟨i, hi⟩ := hidx₁ p (isCriticalPoint_neg_iff.1 hp); ⟨4 - i, hi.neg⟩)
  have hidx₂ : ∀ p, IsCriticalPoint (𝓡 4) f₂ p →
      ∃ i, HasMorseIndex 4 f₁ p i ∧ HasMorseIndex 4 (fun z => -f₂ z) p i := fun p hp => by
    obtain ⟨i, hi⟩ := hidx₁ p (isCriticalPoint_neg_iff.1 (hk₂ p hp).1)
    refine ⟨i, hi, ?_⟩
    have := ((hk₂ p hp).2 _ hi.neg).neg
    rwa [Nat.sub_sub_self hi.1] at this
  obtain ⟨f, hf, hinj, hc, hi, a, b, hab, hord⟩ := exists_morse_ordered (f := fun z => -f₂ z)
    hf₂.neg (fun u hu v hv e => hinj₂ (isCriticalPoint_neg_iff.1 hu) (isCriticalPoint_neg_iff.1 hv)
      (neg_injective e))
    (fun p hp => let ⟨i, hi⟩ := hidx₂ p (isCriticalPoint_neg_iff.1 hp); ⟨i, hi.2⟩)
  have hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i := fun p hp =>
    let ⟨i, hi'⟩ := hidx₂ p (isCriticalPoint_neg_iff.1 ((hc p).1 hp));
    ⟨i, hi p i ((hc p).1 hp) hi'.2⟩
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun p hp =>
    let ⟨i, hi⟩ := hidx p hp; ⟨i, hi.2⟩
  obtain ⟨X, φ, hX, hφ, -, -, hlow, hhigh⟩ :=
    hX₀.exists_branches_to_ends (n := 3) hf (by norm_num) isClosed_empty fun _ hx => hx.elim
  have hzero : ∀ {p i}, IsLinearZero X p i → IsCriticalPoint (𝓡 4) f p ∧ HasMorseIndex 4 f p i :=
    fun {p i} h => have hp := hX.isCriticalPoint_of_field_eq_zero h.field_eq_zero
      ⟨hp, (hX.hasMorseIndex_iff hp).2 h⟩
  -- a zero with a given index comes from one of `f₁` and one of `-f₂`
  have hback : ∀ {p i}, IsLinearZero X p i →
      IsCriticalPoint (𝓡 4) f₂ p ∧ HasMorseIndex 4 f₁ p i ∧
        HasMorseIndex 4 (fun z => -f₂ z) p i := fun {p i} h => by
    obtain ⟨hp, hpi⟩ := hzero h
    have hp₂ := isCriticalPoint_neg_iff.1 ((hc p).1 hp)
    obtain ⟨j, hj₁, hj₂⟩ := hidx₂ p hp₂
    obtain rfl := hpi.unique (hi p j ((hc p).1 hp) hj₂)
    exact ⟨hp₂, hj₁, hj₂⟩
  refine ⟨f, X, φ, a, b, hf, hX, hφ, hab, hinj,
    fun p i h hi' => (hord p i (hzero h).1 (hzero h).2).1 hi',
    fun p h => (hord p 2 (hzero h).1 (hzero h).2).2.1 rfl,
    fun p i h hi' => (hord p i (hzero h).1 (hzero h).2).2.2 hi', ?_, ?_, hlow, hhigh⟩
  · obtain ⟨x, p, hp, -⟩ := (hX.dense_setOf_tendsto_atBot_zero hf hφ).nonempty
    refine ⟨p, hp, fun p' hp' => ?_⟩
    obtain ⟨h₂, h₁, -⟩ := hback hp
    obtain ⟨h₂', h₁', -⟩ := hback hp'
    exact hmin ⟨isCriticalPoint_neg_iff.1 (hk₂ p' h₂').1, h₁'⟩
      ⟨isCriticalPoint_neg_iff.1 (hk₂ p h₂).1, h₁⟩
  · obtain ⟨x, p, hp, -⟩ :=
      (hX.neg.dense_setOf_tendsto_atBot_zero hf.neg hφ.reverse).nonempty
    have hp4 : IsLinearZero X p 4 := by simpa using hp.neg
    refine ⟨p, hp4, fun p' hp' => ?_⟩
    obtain ⟨h₂, -, h₁⟩ := hback hp4
    obtain ⟨h₂', -, h₁'⟩ := hback hp'
    exact hmax ⟨h₂', by simpa using h₁'.neg⟩ ⟨h₂, by simpa using h₁.neg⟩

end Canon

end
