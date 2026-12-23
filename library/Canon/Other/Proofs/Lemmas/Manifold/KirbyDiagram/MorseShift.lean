import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IndexShift

/-!
# Morse functions with values ordered by index in dimension four

Every closed four-manifold has a Morse function with Morse charts and distinct critical values,
and such a function becomes, keeping its critical points and their indices, one whose critical
values are ordered by the index.

## Main results

* `exists_morse_injOn_hasMorseIndex`: the function;
* `exists_morse_ordered`: the ordered function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A function equal to an affine image of another near a point has the same index there. -/
theorem HasMorseIndex.of_eventuallyEq_affine {n i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {p : M}
    {a c : ℝ} (h : HasMorseIndex n f p i) (hc : 0 < c)
    (hg : g =ᶠ[𝓝 p] fun x => a + c * f x) : HasMorseIndex n g p i := by
  obtain ⟨hi, φ, hφ⟩ := h.affine a hc
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hg
  exact ⟨hi, _, hφ.restr hUo hpU hU⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

variable (M) in
/-- A closed four-manifold has a Morse function with distinct critical values and a Morse chart
at each critical point. -/
theorem exists_morse_injOn_hasMorseIndex :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 4) f ∧ InjOn f {p | IsCriticalPoint (𝓡 4) f p} ∧
      ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i := by
  have hb : (𝓡 4).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  obtain ⟨f₀, h₀, -⟩ :=
    exists_isAdaptedMorseFunction_eq_near_boundary (I := 𝓡 4) (A := (∅ : Set M))
    (B := ∅) (g := fun _ : M => (1 / 2 : ℝ)) contMDiff_const
    (by rw [hb, empty_union]) (by simp) (by simp)
    (fun x hx => absurd (hb ▸ hx) (notMem_empty x)) fun _ _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨f, hf, -, -, hiff, hval, hchart⟩ := exists_isMorseFunction_forall_isMorseChart_of_finite
    h₀.isMorse h₀.isMorse.finite_setOf_isCriticalPoint (C := ∅) isClosed_empty
  refine ⟨f, hf, fun p hp q hq e => ?_, fun p hp => ?_⟩
  · rw [hval p ((hiff p).1 hp), hval q ((hiff q).1 hq)] at e
    exact h₀.injOn_criticalPoints ((hiff p).1 hp) ((hiff q).1 hq) e
  · obtain ⟨i, χ, hχ⟩ := hchart p ((hiff p).1 hp) (notMem_empty p)
    exact ⟨min i 4, min_le_right _ _, χ, hχ.1, hχ.2.1, hχ.2.2.1, fun w hw => by
      simpa only [morseSign_min] using hχ.2.2.2 w hw⟩

/-- The critical values are put in the order of the indices without changing the critical points
or their indices. -/
theorem exists_morse_ordered [Nonempty M] {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hidx : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 4) g ∧ InjOn g {p | IsCriticalPoint (𝓡 4) g p} ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) f p) ∧
      (∀ p i, IsCriticalPoint (𝓡 4) f p → HasMorseIndex 4 f p i → HasMorseIndex 4 g p i) ∧
      ∃ a b : ℝ, a < b ∧ ∀ p i, IsCriticalPoint (𝓡 4) g p → HasMorseIndex 4 g p i →
        (i ≤ 1 → g p < a) ∧ (i = 2 → g p ∈ Ioo a b) ∧ (3 ≤ i → b < g p) := by
  obtain ⟨zl, -, hzl⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.1.continuous.continuousOn
  obtain ⟨zh, -, hzh⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.1.continuous.continuousOn
  have hlo : ∀ x, f zl ≤ f x := fun x => hzl (mem_univ x)
  have hhi : ∀ x, f x ≤ f zh := fun x => hzh (mem_univ x)
  obtain ⟨l, hl⟩ : ∃ l, l = (f zh - f zl + 2)⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact inv_pos.2 (by linarith [hlo zh])
  set F := fun x => l * (1 - f zl) + l * f x
  have hFI : ∀ x, F x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have h1 : l * (f zh - f zl + 2) = 1 := by
      rw [hl, inv_mul_cancel₀ (by linarith [hlo zh])]
    constructor <;> simp only [F] <;> nlinarith [hlo x, hhi x]
  have hFs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const.add (contMDiff_const.mul hf.1)
  have hFc : ∀ p, IsCriticalPoint (𝓡 4) F p ↔ IsCriticalPoint (𝓡 4) f p := fun p => by
    have e : F = fun z => l * (1 - f zl) + l * f z := rfl
    exact e ▸ isCriticalPoint_affine_iff (hf.1.mdifferentiableAt (by simp)) _ hl0.ne'
  have hFidx : ∀ p i, HasMorseIndex 4 f p i → HasMorseIndex 4 F p i := fun p i hi => hi.affine _ hl0
  have hFM : IsMorseFunction (𝓡 4) F := ⟨hFs, fun p hp => by
    obtain ⟨i, hi⟩ := hidx p ((hFc p).1 hp)
    obtain ⟨-, χ, hχ⟩ := hFidx p i hi
    exact hχ.isNondegenerateCriticalPoint (hFs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))⟩
  obtain ⟨s, X, hs, -, -, hFX, hsX, hsp⟩ := exists_index_shift hFM (fun p hp =>
    let ⟨i, hi⟩ := hidx p ((hFc p).1 hp); ⟨i, (hFidx p i hi).2⟩) (fun p _ => (hFI p).2.ne)
  set g := fun x => F x + s x
  have hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := hFs.add hs
  have hgidx : ∀ p i, IsCriticalPoint (𝓡 4) f p → HasMorseIndex 4 f p i → HasMorseIndex 4 g p i :=
    fun p i hp hi => by
      refine hi.of_eventuallyEq_affine (a := l * (1 - f zl) + s p) hl0 ?_
      filter_upwards [(hsp p ((hFc p).2 hp)).1] with x hx
      simp only [g, F, hx]
      ring
  have hgc : ∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) f p := fun p => by
    refine ⟨fun hp => (hFc p).1 (by_contra fun hn => ?_), fun hp => ?_⟩
    · have h0 := DFunLike.congr_fun ((((hFs.mdifferentiableAt (by simp)).hasMFDerivAt.add
        (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv).symm.trans hp.2) (X p)
      change differential (𝓡 4) 𝓘(ℝ, ℝ) F p (X p) + differential (𝓡 4) 𝓘(ℝ, ℝ) s p (X p) = (0 : ℝ)
        at h0
      linarith [hFX p hn, hsX p]
    · obtain ⟨i, hi⟩ := hidx p hp
      obtain ⟨-, χ, hχ⟩ := hgidx p i hp hi
      exact (hχ.isNondegenerateCriticalPoint
        (hgs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1
  have hband : ∀ p, IsCriticalPoint (𝓡 4) f p → ∃ i, HasMorseIndex 4 g p i ∧
      ((i ≤ 1 → s p = 0) ∧ (i = 2 → s p = 2) ∧ (3 ≤ i → s p = 4)) := fun p hp => by
    obtain ⟨i, hi⟩ := hidx p hp
    exact ⟨i, hgidx p i hp hi, (hsp p ((hFc p).2 hp)).2 (hFI p).2 i (hFidx p i hi)⟩
  refine ⟨g, ⟨hgs, fun p hp => ?_⟩, fun p hp q hq e => ?_, hgc, hgidx, 3 / 2, 7 / 2, by norm_num,
    fun p i hp hi => ?_⟩
  · obtain ⟨i, ⟨-, χ, hχ⟩, -⟩ := hband p ((hgc p).1 hp)
    exact hχ.isNondegenerateCriticalPoint (hgs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  · obtain ⟨i, -, p0, p2, p4⟩ := hband p ((hgc p).1 hp)
    obtain ⟨j, -, q0, q2, q4⟩ := hband q ((hgc q).1 hq)
    have hS : ∀ {k : ℕ} {x : ℝ}, (k ≤ 1 → x = 0) → (k = 2 → x = 2) → (3 ≤ k → x = 4) →
        x = 0 ∨ x = 2 ∨ x = 4 := fun {k x} h0 h2 h4 => by
      rcases lt_trichotomy k 2 with hk | hk | hk
      exacts [Or.inl (h0 (by omega)), Or.inr (Or.inl (h2 hk)), Or.inr (Or.inr (h4 (by omega)))]
    refine hinj ((hgc p).1 hp) ((hgc q).1 hq) (mul_left_cancel₀ hl0.ne' ?_)
    have := hFI p
    have := hFI q
    simp only [g, mem_Ioo] at *
    rcases hS p0 p2 p4 with x | x | x <;> rcases hS q0 q2 q4 with y | y | y <;>
      simp only [F] at * <;> linarith
  · obtain ⟨j, hj, h0, h2, h4⟩ := hband p ((hgc p).1 hp)
    obtain rfl := hi.unique hj
    have := hFI p
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [g, h0 h]; linarith [this.2]
    · simp only [g, h2 h]; constructor <;> linarith [this.1, this.2]
    · simp only [g, h4 h]; linarith [this.1]

end Canon

end
