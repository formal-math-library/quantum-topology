/-
Truncated tetrahedra squeezed at some of their corners.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Room at the corners of a block

A block is squeezed at some of its corners: where the coordinate of the corner is at least `1/2` it
is lowered, its range `[1/2, 2/3]` becoming `[1/2, 7/12]`, and the others grow in proportion.  This
makes room for a slab along each of the triangles.

## Main definitions

* `FundamentalShadowLink.squeeze`: the squeezed block.
* `FundamentalShadowLink.slab`: the slab `7/12 ≤ p 0`, as a triangle times an interval.
-/

noncomputable section

open Set

open scoped unitInterval

namespace FundamentalShadowLink

instance : CompactSpace Block := by
  have h : IsClosed {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  exact isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_Icc (a := (0 : ℝ)) (b := 2 / 3)).of_isClosed_subset h fun p hp i _ => hp.1 i)

instance : T2Space Block := inferInstanceAs (T2Space (Subtype _))

variable {F : Set (Fin 4)} {i k : Fin 4}

/-- Beside a coordinate of at least one half the others are small. -/
theorem apply_le_of_ne (p : Block) (hk : k ≠ i) : p.1 k ≤ 1 - p.1 i := by
  have := Finset.add_le_sum (fun k _ => (p.2.1 k).1) (Finset.mem_univ k) (Finset.mem_univ i) hk
  linarith [p.2.2]

/-- What the corner `i` gives up, in proportion to the other coordinates. -/
def surplus (F : Set (Fin 4)) (p : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  F.indicator (fun i => max 0 (p i - 1 / 2) / 2 / (1 - p i)) i

/-- Only large coordinates give anything up. -/
theorem surplus_of_le {p : Fin 4 → ℝ} (h : i ∈ F → p i ≤ 1 / 2) : surplus F p i = 0 := by
  by_cases hi : i ∈ F
  · rw [surplus, indicator_of_mem hi, max_eq_left (by linarith [h hi])]
    simp
  · exact indicator_of_notMem hi _

/-- The coordinates of the squeezed block. -/
def squeezeFun (F : Set (Fin 4)) (p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (1 + ∑ i, surplus F p i) * p k - surplus F p k

/-- Where the coordinates of the corners are small nothing moves. -/
theorem squeezeFun_of_le {p : Fin 4 → ℝ} (h : ∀ i ∈ F, p i ≤ 1 / 2) : squeezeFun F p = p := by
  funext k
  simp [squeezeFun, surplus_of_le (h _)]

/-- The large coordinate of a corner is lowered. -/
theorem squeezeFun_same (p : Block) (hi : i ∈ F) (h : 1 / 2 ≤ p.1 i) :
    squeezeFun F p.1 i = p.1 i / 2 + 1 / 4 := by
  have h1 : (1 : ℝ) - p.1 i ≠ 0 := by linarith [(p.2.1 i).2]
  rw [squeezeFun, Finset.sum_eq_single i (fun k _ hk => surplus_of_le fun _ => by
    linarith [apply_le_of_ne p hk]) (by simp), surplus, indicator_of_mem hi,
    max_eq_right (by linarith)]
  field_simp
  ring

/-- The others grow in proportion. -/
theorem squeezeFun_of_ne (p : Block) (hi : i ∈ F) (h : 1 / 2 ≤ p.1 i) (hk : k ≠ i) :
    squeezeFun F p.1 k = (3 / 4 - p.1 i / 2) / (1 - p.1 i) * p.1 k := by
  have h1 : (1 : ℝ) - p.1 i ≠ 0 := by linarith [(p.2.1 i).2]
  rw [squeezeFun, Finset.sum_eq_single i (fun k _ hk => surplus_of_le fun _ => by
    linarith [apply_le_of_ne p hk]) (by simp), surplus_of_le (i := k) fun _ => by
    linarith [apply_le_of_ne p hk], surplus, indicator_of_mem hi, max_eq_right (by linarith)]
  field_simp
  ring

/-- The two cases. -/
theorem forall_le_or_exists (F : Set (Fin 4)) (p : Fin 4 → ℝ) :
    (∀ i ∈ F, p i ≤ 1 / 2) ∨ ∃ i ∈ F, 1 / 2 ≤ p i := by
  by_contra! h
  obtain ⟨⟨i, hi, h1⟩, h2⟩ := h
  exact (h2 i hi).not_gt h1

theorem squeezeFun_mem (F : Set (Fin 4)) (p : Block) :
    (∀ k, 0 ≤ squeezeFun F p.1 k ∧ squeezeFun F p.1 k ≤ 2 / 3) ∧
      ∑ k, squeezeFun F p.1 k = 1 := by
  constructor
  · rcases forall_le_or_exists F p.1 with h | ⟨i, hi, h⟩
    · rw [squeezeFun_of_le h]
      exact p.2.1
    · intro k
      have h2 := (p.2.1 i).2
      by_cases hk : k = i
      · subst hk
        rw [squeezeFun_same p hi h]
        constructor <;> linarith
      · rw [squeezeFun_of_ne p hi h hk]
        have h3 := apply_le_of_ne p hk
        have h4 := (p.2.1 k).1
        have h5 : 0 < 1 - p.1 i := by linarith
        refine ⟨mul_nonneg (div_nonneg (by linarith) h5.le) h4, ?_⟩
        calc _ ≤ (3 / 4 - p.1 i / 2) / (1 - p.1 i) * (1 - p.1 i) :=
              mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) h5.le)
          _ ≤ 2 / 3 := by rw [div_mul_cancel₀ _ h5.ne']; linarith
  · simp only [squeezeFun, Finset.sum_sub_distrib, ← Finset.mul_sum, p.2.2]
    ring

theorem continuous_squeezeFun (F : Set (Fin 4)) : Continuous fun p : Block => squeezeFun F p.1 := by
  have hp : ∀ k, Continuous fun p : Block => p.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hs : ∀ k, Continuous fun p : Block => surplus F p.1 k := fun k => by
    by_cases hk : k ∈ F
    · simp only [surplus, indicator_of_mem hk]
      exact ((continuous_const.max ((hp k).sub continuous_const)).div_const _).div
        (continuous_const.sub (hp k)) fun p => by linarith [(p.2.1 k).2]
    · simp only [surplus, indicator_of_notMem hk]
      exact continuous_const
  exact continuous_pi fun k => ((continuous_const.add (continuous_finsetSum _ fun i _ => hs i)).mul
    (hp k)).sub (hs k)

/-- **The squeezed block**: at the corners in `F` the coordinates in `[1/2, 2/3]` are lowered to
`[1/2, 7/12]`. -/
def squeeze (F : Set (Fin 4)) : C(Block, Block) where
  toFun p := ⟨squeezeFun F p.1, squeezeFun_mem F p⟩
  continuous_toFun := (continuous_squeezeFun F).subtype_mk _

/-- Where the coordinates of the corners are small nothing moves. -/
theorem squeeze_of_le {p : Block} (h : ∀ i ∈ F, p.1 i ≤ 1 / 2) : squeeze F p = p :=
  Subtype.ext (squeezeFun_of_le h)

/-- A coordinate vanishes exactly when it did. -/
theorem squeeze_eq_zero_iff (p : Block) : (squeeze F p).1 k = 0 ↔ p.1 k = 0 := by
  rcases forall_le_or_exists F p.1 with h | ⟨i, hi, h⟩
  · rw [squeeze_of_le h]
  · have h2 := (p.2.1 i).2
    by_cases hk : k = i
    · subst hk
      have : (squeeze F p).1 k = _ := squeezeFun_same p hi h
      rw [this]
      constructor <;> intro <;> linarith
    · have : (squeeze F p).1 k = _ := squeezeFun_of_ne p hi h hk
      rw [this, mul_eq_zero, or_iff_right]
      exact (div_pos (by linarith) (by linarith)).ne'

/-- The image of a coordinate in the two cases: large ones stay large. -/
theorem half_le_squeeze_iff (p : Block) (hi : i ∈ F) : 1 / 2 ≤ (squeeze F p).1 i ↔ 1 / 2 ≤ p.1 i := by
  rcases forall_le_or_exists F p.1 with h | ⟨j, hj, h⟩
  · rw [squeeze_of_le h]
  · have h2 := (p.2.1 j).2
    by_cases hij : i = j
    · subst hij
      have : (squeeze F p).1 i = _ := squeezeFun_same p hi h
      rw [this]
      constructor <;> intro <;> linarith
    · have h3 := apply_le_of_ne p hij
      have h4 : (squeeze F p).1 j = _ := squeezeFun_same p hj h
      have h5 := apply_le_of_ne (squeeze F p) hij
      constructor
      · intro h6
        have h7 : p.1 j = 1 / 2 := by linarith
        have : squeeze F p = p := squeeze_of_le fun l hl => by
          by_cases hlj : l = j
          · exact hlj ▸ h7.le
          · linarith [apply_le_of_ne p hlj]
        rwa [this] at h6
      · intro h6
        have h7 : p.1 j = 1 / 2 := by linarith
        have : squeeze F p = p := squeeze_of_le fun l hl => by
          by_cases hlj : l = j
          · exact hlj ▸ h7.le
          · linarith [apply_le_of_ne p hlj]
        rwa [this]

/-- The squeezing is injective. -/
theorem injective_squeeze (F : Set (Fin 4)) : Function.Injective (squeeze F) := by
  intro p q hpq
  rcases forall_le_or_exists F p.1 with h | ⟨i, hi, h⟩
  · rcases forall_le_or_exists F q.1 with h' | ⟨i, hi, h'⟩
    · rwa [squeeze_of_le h, squeeze_of_le h'] at hpq
    · have h1 := (half_le_squeeze_iff q hi).2 h'
      rw [← hpq, squeeze_of_le h] at h1
      have h2 : q.1 i = 1 / 2 := by
        have h3 : (squeeze F q).1 i = _ := squeezeFun_same q hi h'
        rw [← hpq, squeeze_of_le h] at h3
        linarith [h i hi]
      rw [squeeze_of_le h, squeeze_of_le] at hpq
      · exact hpq
      · intro l hl
        by_cases hli : l = i
        · exact hli ▸ h2.le
        · linarith [apply_le_of_ne q hli]
  · have h' : 1 / 2 ≤ q.1 i := by
      rwa [← half_le_squeeze_iff q hi, ← hpq, half_le_squeeze_iff p hi]
    have h1 : (squeeze F p).1 i = _ := squeezeFun_same p hi h
    have h2 : (squeeze F q).1 i = _ := squeezeFun_same q hi h'
    have h3 : p.1 i = q.1 i := by rw [hpq] at h1; linarith
    refine Subtype.ext (funext fun k => ?_)
    by_cases hk : k = i
    · rw [hk, h3]
    · have h4 : (squeeze F p).1 k = _ := squeezeFun_of_ne p hi h hk
      have h5 : (squeeze F q).1 k = _ := squeezeFun_of_ne q hi h' hk
      rw [hpq, h5, h3] at h4
      have h6 := (q.2.1 i).2
      exact (mul_left_cancel₀ (div_pos (by linarith) (by linarith)).ne' h4).symm

/-- The squeezed block leaves a slab free at each corner in `F`. -/
theorem squeeze_le (p : Block) (hi : i ∈ F) : (squeeze F p).1 i ≤ 7 / 12 := by
  by_cases h : 1 / 2 ≤ p.1 i
  · have h1 : (squeeze F p).1 i = _ := squeezeFun_same p hi h
    linarith [(p.2.1 i).2]
  · linarith [not_le.1 (mt (half_le_squeeze_iff p hi).1 h)]

/-- It fills the rest. -/
theorem exists_squeeze_eq {q : Block} (h : ∀ i ∈ F, q.1 i ≤ 7 / 12) : ∃ p, squeeze F p = q := by
  rcases forall_le_or_exists F q.1 with h' | ⟨i, hi, h'⟩
  · exact ⟨q, squeeze_of_le h'⟩
  have h1 := h i hi
  have h2 : 0 < 1 - q.1 i := by linarith
  have h3 : ∀ k, k ≠ i → 0 ≤ (3 / 2 - 2 * q.1 i) / (1 - q.1 i) * q.1 k ∧
      (3 / 2 - 2 * q.1 i) / (1 - q.1 i) * q.1 k ≤ 1 / 2 := fun k hk => by
    refine ⟨mul_nonneg (div_nonneg (by linarith) h2.le) (q.2.1 k).1, ?_⟩
    calc _ ≤ (3 / 2 - 2 * q.1 i) / (1 - q.1 i) * (1 - q.1 i) :=
          mul_le_mul_of_nonneg_left (apply_le_of_ne q hk) (div_nonneg (by linarith) h2.le)
      _ ≤ 1 / 2 := by rw [div_mul_cancel₀ _ h2.ne']; linarith
  let f : Fin 4 → ℝ := fun k => if k = i then 2 * q.1 i - 1 / 2 else
    (3 / 2 - 2 * q.1 i) / (1 - q.1 i) * q.1 k
  have hfi : f i = 2 * q.1 i - 1 / 2 := if_pos rfl
  have hfk : ∀ k, k ≠ i → f k = (3 / 2 - 2 * q.1 i) / (1 - q.1 i) * q.1 k := fun k hk => if_neg hk
  have hf : (∀ k, 0 ≤ f k ∧ f k ≤ 2 / 3) ∧ ∑ k, f k = 1 := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · rw [hk, hfi]
        constructor <;> linarith
      · rw [hfk k hk]
        exact ⟨(h3 k hk).1, (h3 k hk).2.trans (by norm_num)⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hfi,
        Finset.sum_congr rfl fun k hk => hfk k (Finset.ne_of_mem_erase hk), ← Finset.mul_sum,
        show ∑ k ∈ Finset.univ.erase i, q.1 k = 1 - q.1 i by
          linarith [q.2.2, Finset.add_sum_erase _ q.1 (Finset.mem_univ i)],
        div_mul_cancel₀ _ h2.ne']
      ring
  have h4 : 1 / 2 ≤ f i := by rw [hfi]; linarith
  refine ⟨⟨f, hf⟩, Subtype.ext (funext fun k => ?_)⟩
  by_cases hk : k = i
  · rw [hk]
    refine (squeezeFun_same ⟨f, hf⟩ hi h4).trans ?_
    show f i / 2 + 1 / 4 = _
    rw [hfi]
    ring
  · refine (squeezeFun_of_ne ⟨f, hf⟩ hi h4 hk).trans ?_
    show (3 / 4 - f i / 2) / (1 - f i) * f k = _
    have h5 : (3 : ℝ) / 2 - 2 * q.1 i ≠ 0 := by linarith
    rw [hfi, hfk k hk, show (3 : ℝ) / 4 - (2 * q.1 i - 1 / 2) / 2 = 1 - q.1 i by ring,
      show (1 : ℝ) - (2 * q.1 i - 1 / 2) = 3 / 2 - 2 * q.1 i by ring, ← mul_assoc,
      div_mul_div_cancel₀ h5, div_self h2.ne', one_mul]

/-- The triangles at the other corners stay in place, and no other point comes there. -/
theorem squeeze_eq_two_thirds_iff (p : Block) :
    (squeeze F p).1 k = 2 / 3 ↔ k ∉ F ∧ p.1 k = 2 / 3 := by
  have h1 : k ∉ F → p.1 k = 2 / 3 → squeeze F p = p := fun hk h => squeeze_of_le fun l hl => by
    linarith [apply_le_of_ne p (ne_of_mem_of_not_mem hl hk)]
  constructor
  · intro h
    have hk : k ∉ F := fun hk => by linarith [squeeze_le p hk]
    refine ⟨hk, ?_⟩
    rw [squeeze_of_le] at h
    · exact h
    · intro l hl
      by_contra! h2
      linarith [(half_le_squeeze_iff p hl).2 h2.le,
        apply_le_of_ne (squeeze F p) (ne_of_mem_of_not_mem hl hk)]
  · rintro ⟨hk, h⟩
    rwa [h1 hk h]

/-- The triangles at the other corners stay in place. -/
theorem squeeze_eq_self (p : Block) (hk : k ∉ F) (h : p.1 k = 2 / 3) : squeeze F p = p :=
  squeeze_of_le fun l hl => by linarith [apply_le_of_ne p (ne_of_mem_of_not_mem hl hk)]

/-- The slab `7/12 ≤ p 0` of a block, as a triangle times an interval. -/
def slab (s : I) (w : stdSimplex ℝ (Fin 3)) : Block :=
  ⟨Fin.cons ((7 + s) / 12) fun k => (5 - s) / 12 * w.1 k, by
    have h := s.2
    refine ⟨fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]
        constructor <;> linarith [h.1, h.2]
      · have h1 := w.2.1 k
        have h2 : w.1 k ≤ 1 := stdSimplex.le_one w k
        simp only [Fin.cons_succ]
        exact ⟨mul_nonneg (by linarith [h.2]) h1, by nlinarith [h.1, h.2]⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, w.2.2]
      ring⟩

theorem slab_zero (s : I) (w : stdSimplex ℝ (Fin 3)) : (slab s w).1 0 = (7 + s) / 12 := rfl

theorem slab_succ (s : I) (w : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (slab s w).1 k.succ = (5 - s) / 12 * w.1 k := rfl

theorem continuous_slab : Continuous fun x : I × stdSimplex ℝ (Fin 3) => slab x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun k => ?_)) _
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    exact (by fun_prop : Continuous fun x : I × stdSimplex ℝ (Fin 3) => (5 - (x.1 : ℝ)) / 12).mul
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))

/-- The place in the slab is determined. -/
theorem slab_injective {s s' : I} {w w' : stdSimplex ℝ (Fin 3)} (h : slab s w = slab s' w') :
    s = s' ∧ w = w' := by
  have h0 := congrArg (fun q : Block => q.1 0) h
  simp only [slab_zero] at h0
  have hs : s = s' := Subtype.ext (by linarith)
  refine ⟨hs, Subtype.ext (funext fun k => ?_)⟩
  have hk := congrArg (fun q : Block => q.1 k.succ) h
  simp only [slab_succ, hs] at hk
  exact mul_left_cancel₀ (by linarith [s'.2.2] : (5 - (s' : ℝ)) / 12 ≠ 0) hk

/-- The slab. -/
theorem exists_slab_eq {p : Block} (h : 7 / 12 ≤ p.1 0) : ∃ s w, slab s w = p := by
  have h1 := (p.2.1 0).2
  have h2 : 0 < 1 - p.1 0 := by linarith
  refine ⟨⟨12 * p.1 0 - 7, by linarith, by linarith⟩, ⟨fun k => p.1 k.succ / (1 - p.1 0),
    fun k => div_nonneg (p.2.1 _).1 h2.le, ?_⟩, Subtype.ext (funext (Fin.cases ?_ fun k => ?_))⟩
  · have h3 := p.2.2
    rw [Fin.sum_univ_succ] at h3
    rw [← Finset.sum_div, div_eq_one_iff_eq h2.ne']
    linarith
  · rw [slab_zero]
    simp only
    ring
  · rw [slab_succ]
    simp only
    field_simp
    ring

end FundamentalShadowLink
