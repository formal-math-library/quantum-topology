import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.SegmentChain
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic

/-!
# Points along a chain of segments

The chain `p 0, …, p n` is run through by a continuous map that takes the number `i` to `p i` and
is affine between. It is injective when consecutive points differ and the segments meet only at
the common ends of neighbours.

## Main definitions

* `Canon.PLDisc.chainPoint`: the point at a place along a chain.

## Main results

* `Canon.PLDisc.chainPoint_injOn`: a simple chain is run through once.
* `Canon.PLDisc.segment_chainPoint`: between neighbours the map runs along the segment.
* `Canon.PLDisc.segment_eq_image_of_subset`: a segment that lies on a simple path is a part of it.
* `Canon.PLDisc.IsEmbedded.chainPoint_injOn`: a chain of edges of embedded triangles is simple.
-/

noncomputable section

namespace Canon.PLDisc

open Finset AffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ → E} {n i : ℕ} {t : ℝ}

/-- The point at place `t` along the chain `p 0, …, p n`. -/
def chainPoint (p : ℕ → E) (n : ℕ) (t : ℝ) : E :=
  p 0 + ∑ i ∈ range n, max 0 (min 1 (t - i)) • (p (i + 1) - p i)

/-- The map along a chain is continuous. -/
theorem continuous_chainPoint (p : ℕ → E) (n : ℕ) : Continuous (chainPoint p n) := by
  unfold chainPoint
  fun_prop

/-- Between two neighbours the map is affine. -/
theorem chainPoint_eq_lineMap (hi : i < n) (h₀ : (i : ℝ) ≤ t) (h₁ : t ≤ i + 1) :
    chainPoint p n t = lineMap (p i) (p (i + 1)) (t - i) := by
  have hbefore : ∀ j ∈ range i, max 0 (min 1 (t - j)) = (1 : ℝ) := fun j hj => by
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast mem_range.1 hj
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hafter : ∀ j ∈ range n, j ∉ range (i + 1) → max 0 (min 1 (t - j)) = (0 : ℝ) :=
    fun j _ hj => by
      rw [mem_range, not_lt] at hj
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hj
      rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  rw [chainPoint, ← sum_subset (range_subset_range.2 hi) fun j hj hj' => by
    rw [hafter j hj hj', zero_smul], sum_range_succ, sum_congr rfl fun j hj => by
    rw [hbefore j hj, one_smul], sum_range_sub p, min_eq_right (by linarith),
    max_eq_right (by linarith), lineMap_apply_module']
  abel

/-- The chain begins at its first point. -/
theorem chainPoint_zero : chainPoint p n 0 = p 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [chainPoint]
  · rw [chainPoint_eq_lineMap hn (by simp) (by simp)]
    simp

/-- A natural number goes to its point. -/
theorem chainPoint_natCast (hi : i ≤ n) : chainPoint p n i = p i := by
  rcases i with - | j
  · simpa using chainPoint_zero
  · rw [chainPoint_eq_lineMap (i := j) hi (by simp) (by simp)]
    simp

/-- A place on the chain lies between two neighbours. -/
theorem exists_piece (hn : 0 < n) (ht : t ∈ Set.Icc (0 : ℝ) n) :
    ∃ i < n, (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
  rcases lt_or_ge t n with h | h
  · exact ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 h, Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩ <;>
      · rw [Nat.cast_sub hn, Nat.cast_one]
        linarith [ht.2]

/-- Each place gives a point of one of the segments. -/
theorem chainPoint_mem_segment (hi : i < n) (h₀ : (i : ℝ) ≤ t) (h₁ : t ≤ i + 1) :
    chainPoint p n t ∈ segment ℝ (p i) (p (i + 1)) := by
  rw [chainPoint_eq_lineMap hi h₀ h₁, segment_eq_image_lineMap]
  exact Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩

/-- Every point of the segments is at a place. -/
theorem exists_chainPoint_eq {x : E} (hi : i < n) (hx : x ∈ segment ℝ (p i) (p (i + 1))) :
    ∃ t ∈ Set.Icc (0 : ℝ) n, chainPoint p n t = x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨a, ⟨ha₀, ha₁⟩, rfl⟩ := hx
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine ⟨i + a, ⟨by positivity, by linarith⟩, ?_⟩
  rw [chainPoint_eq_lineMap hi (by linarith) (by linarith), add_sub_cancel_left]

/-- The segment between two places with none of the numbers between is the part of the chain
between them. -/
theorem segment_chainPoint {a b : ℝ} (hi : i < n) (h₀ : (i : ℝ) ≤ a) (hab : a ≤ b)
    (h₁ : b ≤ i + 1) :
    segment ℝ (chainPoint p n a) (chainPoint p n b) = chainPoint p n '' Set.Icc a b := by
  rw [chainPoint_eq_lineMap hi h₀ (hab.trans h₁), chainPoint_eq_lineMap hi (h₀.trans hab) h₁,
    ← image_segment ℝ (lineMap (p i) (p (i + 1))) _ _, segment_eq_Icc (by linarith)]
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c + i, ⟨by linarith, by linarith⟩, ?_⟩
    rw [chainPoint_eq_lineMap hi (by linarith) (by linarith), add_sub_cancel_right]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c - i, ⟨by linarith, by linarith⟩,
      (chainPoint_eq_lineMap hi (by linarith) (by linarith)).symm⟩

/-- **A simple chain is run through once.** -/
theorem chainPoint_injOn (hinj : Set.InjOn p (Set.Iic n))
    (hmeet : ∀ i j, i < j → j < n → ∀ z ∈ segment ℝ (p i) (p (i + 1)),
      z ∈ segment ℝ (p j) (p (j + 1)) → j = i + 1 ∧ z = p j) :
    Set.InjOn (chainPoint p n) (Set.Icc (0 : ℝ) n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · intro a ha b hb _
    simp at ha hb
    rw [ha, hb]
  have hne : ∀ i < n, p i ≠ p (i + 1) := fun i hi h => by
    have := hinj (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) h
    omega
  have key : ∀ {a b : ℝ} {i j : ℕ}, j < n → (i : ℝ) ≤ a → a ≤ i + 1 → (j : ℝ) ≤ b → b ≤ j + 1 →
      i ≤ j → chainPoint p n a = chainPoint p n b → a = b := by
    intro a b i j hj ha₀ ha₁ hb₀ hb₁ hij h
    rw [chainPoint_eq_lineMap (hij.trans_lt hj) ha₀ ha₁, chainPoint_eq_lineMap hj hb₀ hb₁] at h
    rcases hij.eq_or_lt with rfl | hlt
    · exact sub_left_injective (lineMap_injective ℝ (hne i hj) h)
    have hza : lineMap (p i) (p (i + 1)) (a - i) ∈ segment ℝ (p i) (p (i + 1)) := by
      rw [segment_eq_image_lineMap]
      exact Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩
    have hzb : lineMap (p i) (p (i + 1)) (a - i) ∈ segment ℝ (p j) (p (j + 1)) := by
      rw [segment_eq_image_lineMap, h]
      exact Set.mem_image_of_mem _ ⟨by linarith, by linarith⟩
    obtain ⟨rfl, hz⟩ := hmeet i j hlt hj _ hza hzb
    have e₁ := lineMap_injective ℝ (hne i (hlt.trans hj))
      (hz.trans (lineMap_apply_one (p i) (p (i + 1))).symm)
    have e₂ := lineMap_injective ℝ (hne (i + 1) hj)
      ((h.symm.trans hz).trans (lineMap_apply_zero (p (i + 1)) (p (i + 1 + 1))).symm)
    push_cast at e₂ hb₀
    linarith
  intro a ha b hb h
  obtain ⟨i, hi, ha₀, ha₁⟩ := exists_piece hn ha
  obtain ⟨j, hj, hb₀, hb₁⟩ := exists_piece hn hb
  rcases le_total i j with hij | hij
  · exact key hj ha₀ ha₁ hb₀ hb₁ hij h
  · exact (key hi hb₀ hb₁ ha₀ ha₁ hij h.symm).symm

/-- The points of a chain are those of its segments. -/
theorem chainPoint_image (hn : 0 < n) :
    chainPoint p n '' Set.Icc (0 : ℝ) n = ⋃ i ∈ range n, segment ℝ (p i) (p (i + 1)) := by
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, hj, h₀, h₁⟩ := exists_piece hn ha
    exact ⟨j, hj, chainPoint_mem_segment hj h₀ h₁⟩
  · rintro ⟨j, hj, hx⟩
    exact exists_chainPoint_eq hj hx

/-- A segment between two points of a path without repetition that lies on the path is the part
of the path between them. -/
theorem segment_eq_image_of_subset {f : ℝ → E} {c d a b : ℝ} (hf : ContinuousOn f (Set.Icc c d))
    (hinj : Set.InjOn f (Set.Icc c d)) (ha : a ∈ Set.Icc c d) (hb : b ∈ Set.Icc c d) (hab : a < b)
    (h : segment ℝ (f a) (f b) ⊆ f '' Set.Icc c d) :
    segment ℝ (f a) (f b) = f '' Set.Icc a b := by
  have key : ∀ {g : ℝ → E} {c d : ℝ} {U : Set E}, ContinuousOn g (Set.Icc c d) →
      Set.InjOn g (Set.Icc c d) → IsPreconnected U → U ⊆ g '' Set.Icc c d →
      ∀ {a b : ℝ}, a ∈ Set.Icc c d → b ∈ Set.Icc c d → g a ∈ U → g b ∈ U →
        g '' Set.Icc a b ⊆ U := by
    intro g c d U hg hinj hU hsub a b ha hb hga hgb
    have hcon := (hU.preimage_of_isClosedMap (f := (Set.Icc c d).domRestrict g) hinj.injective
      hg.domRestrict.isClosedMap (by rwa [Set.range_domRestrict])).image Subtype.val
      continuous_subtype_val.continuousOn
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', rfl⟩ := hcon.Icc_subset ⟨⟨a, ha⟩, hga, rfl⟩ ⟨⟨b, hb⟩, hgb, rfl⟩ ht
    exact ht'
  have hne : f a ≠ f b := fun e => hab.ne (hinj ha hb e)
  have hpart := key hf hinj (convex_segment _ _).isPreconnected h ha hb
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  refine Set.Subset.antisymm ?_ hpart
  rw [segment_eq_image_lineMap] at hpart ⊢
  exact key lineMap_continuous.continuousOn (lineMap_injective ℝ hne).injOn
    (isPreconnected_Icc.image f (hf.mono (Set.Icc_subset_Icc ha.1 hb.2))) hpart
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ⟨a, ⟨le_rfl, hab.le⟩, (lineMap_apply_zero _ _).symm⟩
    ⟨b, ⟨hab.le, le_rfl⟩, (lineMap_apply_one _ _).symm⟩

/-- A chain of edges of embedded triangles that repeats no vertex is run through once. -/
theorem IsEmbedded.chainPoint_injOn [DecidableEq E] {D : Finset (Finset E)}
    (hD : IsEmbedded D id) (hinj : Set.InjOn p (Set.Iic n))
    (hp : ∀ i < n, ({p i, p (i + 1)} : Finset E) ∈ TriangleSurface.edges D) :
    Set.InjOn (chainPoint p n) (Set.Icc (0 : ℝ) n) := by
  refine Canon.PLDisc.chainPoint_injOn hinj fun i j hij hj z hzi hzj => ?_
  have hne : ({p i, p (i + 1)} : Finset E) ≠ {p j, p (j + 1)} := fun e => by
    have : p i ∈ ({p j, p (j + 1)} : Finset E) := e ▸ mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h <;>
      have := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h <;> omega
  rw [← convexHull_pair] at hzi hzj
  obtain ⟨hi, hj'⟩ := mem_of_mem_convexHull_inter
    (TriangleSurface.mem_edges.1 (hp i (hij.trans hj))).1 (TriangleSurface.mem_edges.1 (hp j hj)).1
    hne (hD.edge_inter (hp i (hij.trans hj)) (hp j hj) (by simpa using hzi) (by simpa using hzj))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj'
  rcases hi with rfl | rfl <;> rcases hj' with h | h <;>
    have := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h
  exacts [by omega, by omega, ⟨by omega, h⟩, by omega]

end Canon.PLDisc
