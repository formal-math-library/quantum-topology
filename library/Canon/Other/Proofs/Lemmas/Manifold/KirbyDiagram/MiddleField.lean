import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseOrder
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.GeneralPosition

/-!
# The middle band of a handle order in general position

The zeros of the field of a handle order are the critical points, none of them on the two levels.
The field can be changed over the middle band so that the descending circles of the saddles of
index two pass the lower level off a given closed set covered by curves, and it still gives a
handle order.

## Main results

* `Canon.IsHandleOrder.isCriticalPoint_iff`, `Canon.IsHandleOrder.of_eqOn`;
* `Canon.IsHandleOrder.exists_descendsOff`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {a b : ℝ}

namespace IsHandleOrder

variable (h : IsHandleOrder f X φ a b)
include h

omit [T2Space M] in
/-- The critical points are the linear zeros. -/
theorem isCriticalPoint_iff {p : M} :
    IsCriticalPoint (𝓡 4) f p ↔ ∃ i, IsLinearZero X p i :=
  ⟨h.isGradientLike.exists_isLinearZero,
    fun ⟨_, hp⟩ => h.isGradientLike.isCriticalPoint_of_field_eq_zero hp.field_eq_zero⟩

omit [T2Space M] in
/-- Where a critical value lies decides the index, and no value is one of the two levels. -/
theorem index_cases {p : M} {i : ℕ} (hp : IsLinearZero X p i) :
    (f p < a ∧ i ≤ 1) ∨ (f p ∈ Ioo a b ∧ i = 2) ∨ (b < f p ∧ 3 ≤ i) := by
  rcases lt_trichotomy i 2 with hi | rfl | hi
  · exact .inl ⟨h.index_low p i hp (by omega), by omega⟩
  · exact .inr (.inl ⟨h.index_middle p hp, rfl⟩)
  · exact .inr (.inr ⟨h.index_high p i hp hi, hi⟩)

omit [T2Space M] in
/-- The lower level is regular. -/
theorem ne_low {p : M} (hp : IsCriticalPoint (𝓡 4) f p) : f p ≠ a := by
  obtain ⟨i, hi⟩ := h.isCriticalPoint_iff.1 hp
  have := h.lt
  rcases h.index_cases hi with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1.ne
  · exact h1.1.ne'
  · exact (this.trans h1).ne'

omit [T2Space M] in
/-- The upper level is regular. -/
theorem ne_high {p : M} (hp : IsCriticalPoint (𝓡 4) f p) : f p ≠ b := by
  obtain ⟨i, hi⟩ := h.isCriticalPoint_iff.1 hp
  have := h.lt
  rcases h.index_cases hi with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (h1.trans this).ne
  · exact h1.2.ne
  · exact h1.ne'

omit [T2Space M] in
/-- A critical value on or between the levels has index two. -/
theorem isLinearZero_two {p : M} (hp : IsCriticalPoint (𝓡 4) f p) (ha : a ≤ f p) (hb : f p ≤ b) :
    IsLinearZero X p 2 := by
  obtain ⟨i, hi⟩ := h.isCriticalPoint_iff.1 hp
  rcases h.index_cases hi with ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩
  · exact absurd h1 ha.not_gt
  · exact hi
  · exact absurd h1 hb.not_gt

/-- A field that agrees off the middle band and is gradient-like for the function again gives a
handle order. -/
theorem of_eqOn {X' : M → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M → M} (h' : IsGradientLike f X')
    (hφ' : IsFlowOf φ' X') (heq : ∀ x, f x ∉ Ioo a b → X' x = X x) :
    IsHandleOrder f X' φ' a b := by
  have hiff : ∀ {p : M} {i : ℕ}, IsLinearZero X' p i ↔ IsLinearZero X p i := fun {p i} => by
    constructor <;> intro hp
    · have hc := h'.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
      exact (h.isGradientLike.hasMorseIndex_iff hc).1 ((h'.hasMorseIndex_iff hc).2 hp)
    · have hc := h.isGradientLike.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
      exact (h'.hasMorseIndex_iff hc).1 ((h.isGradientLike.hasMorseIndex_iff hc).2 hp)
  refine
    { isMorse := h.isMorse
      isGradientLike := h'
      isFlow := hφ'
      lt := h.lt
      injOn_criticalPoints := h.injOn_criticalPoints
      index_low := fun p i hp hi => h.index_low p i (hiff.1 hp) hi
      index_middle := fun p hp => h.index_middle p (hiff.1 hp)
      index_high := fun p i hp hi => h.index_high p i (hiff.1 hp) hi
      existsUnique_source := by simpa only [hiff] using h.existsUnique_source
      existsUnique_sink := by simpa only [hiff] using h.existsUnique_sink
      branch_low := fun x q hq hne hlim => ?_
      branch_high := fun x q hq hne hlim => ?_ }
  · have hle : ∀ t, f (φ' t x) ≤ f q := fun t =>
      (h'.monotone_height hφ' h.isMorse.1 x).ge_of_tendsto
        ((h.isMorse.1.continuous.tendsto q).comp hlim) t
    have he := hφ'.eq_of_forall_eq h.isFlow h.isGradientLike.1 fun t =>
      (heq _ fun hI => (h.index_low q 1 (hiff.1 hq) le_rfl).not_ge (hI.1.le.trans (hle t))).symm
    obtain ⟨p, hp, hp'⟩ := h.branch_low x q (hiff.1 hq) hne (hlim.congr fun t => (he t).symm)
    exact ⟨p, hiff.2 hp, hp'.congr he⟩
  · have hge : ∀ t, f q ≤ f (φ' t x) := fun t =>
      (h'.monotone_height hφ' h.isMorse.1 x).le_of_tendsto
        ((h.isMorse.1.continuous.tendsto q).comp hlim) t
    have he := hφ'.eq_of_forall_eq h.isFlow h.isGradientLike.1 fun t =>
      (heq _ fun hI => (h.index_high q 3 (hiff.1 hq) le_rfl).not_ge ((hge t).trans hI.2.le)).symm
    obtain ⟨p, hp, hp'⟩ := h.branch_high x q (hiff.1 hq) hne (hlim.congr fun t => (he t).symm)
    exact ⟨p, hiff.2 hp, hp'.congr he⟩

/-- The field can be changed over the middle band so that every orbit into a saddle of index two
passes the lower level off a closed set covered by curves. -/
theorem exists_descendsOff [CompactSpace M] {Z : Set M} (hZ : IsClosed Z)
    (hZc : CoveredByCurves (𝓡 4) Z) :
    ∃ X' φ', IsHandleOrder f X' φ' a b ∧ (∀ x, f x ∉ Ioo a b → X' x = X x) ∧
      ∀ p, IsLinearZero X' p 2 → DescendsOff f φ' a Z p := by
  have hfc := h.isMorse.1.continuous
  obtain ⟨C, hC⟩ := (isCompact_range hfc).bddAbove
  obtain ⟨X', φ', h', hφ', hd, s, hs, hkeep⟩ := exists_isGradientLike_descendsOff h.isMorse
    (top := C + 1) (b := b) (a := a) (fun x => (hC (mem_range_self x)).trans_lt (lt_add_one C))
    (fun c _ => (isClosed_le hfc continuous_const).isCompact)
    h.isMorse.finite_setOf_isCriticalPoint h.injOn_criticalPoints (fun p hp => h.ne_low hp)
    (fun p hp hI =>
      (h.isGradientLike.hasMorseIndex_iff hp).2 (h.isLinearZero_two hp hI.1.le hI.2.le))
    hZ hZc h.isGradientLike
  have heq : ∀ x, f x ∉ Ioo a b → X' x = X x := fun x hx => by
    refine hkeep x ?_ hx
    by_contra hlt
    have : Nonempty M := ⟨x⟩
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.continuousOn
    have hcrit : IsCriticalPoint (𝓡 4) f m := by
      by_contra hc
      have h1 : f (φ 0 m) < f (φ 1 m) :=
        h.isGradientLike.strictMono_height h.isFlow h.isMorse.1 hc one_pos
      rw [h.isFlow.map_zero] at h1
      exact h1.not_ge (hm (mem_univ (φ 1 m)))
    exact (hs m hcrit).not_ge ((not_le.1 hlt).le.trans (hm (mem_univ x)))
  have ho := h.of_eqOn h' hφ' heq
  exact ⟨X', φ', ho, heq, fun p hp =>
    hd p (ho.isGradientLike.isCriticalPoint_of_field_eq_zero hp.field_eq_zero)
      (ho.index_middle p hp)⟩

end IsHandleOrder

end Canon

end
