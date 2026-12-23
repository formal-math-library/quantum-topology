/-
A bubble next to a bistellar flip, in the five weights.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A bubble next to a flip, in weights

A bubble at an outer side of a flip lies over the side opposite the name `n` in the old
tetrahedron that misses `a`, and after the flip opposite the name `a` in the new one that misses
`n`. Pushing a tetrahedron onto the outside of the tent moves weight from the three names of the
side to `n` before the flip and to `a` after it, and in the five weights one formula does this on
all tetrahedra of the patch. So a change of the weights that fixes the boundary of the patch
leads from the flip of the pushed patch to the pushed flipped one and from tent to tent.

## Main definitions

* `SpineCalculus.Flip.pushWeights`, `SpineCalculus.Flip.tentWeights`: the two bubble maps.
* `SpineCalculus.Flip.exchangePush`: from the pushed patch to the pushed flipped patch.

## Main results

* `SpineCalculus.Flip.exists_pillowChange`: the change of weights.
-/

noncomputable section

open Finset

namespace SpineCalculus.Flip

variable {P : Finset (Fin 5)} {a n : Fin 5}

/-- Names other than two exist. -/
theorem thirdNames_nonempty : ∀ a n : Fin 5, ((univ.erase a).erase n).Nonempty := by decide

/-- The least weight at the names other than `a` and `n`. -/
def thirdMin (a n : Fin 5) (w : Fin 5 → ℝ) : ℝ :=
  ((univ.erase a).erase n).inf' (thirdNames_nonempty a n) w

/-- The weight of `n` is raised by `c`, each of the three names other than `a` lowered by a third
of it. -/
def slide (a n : Fin 5) (c : ℝ) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => if i = n then w i + c else if i = a then w i else w i - c / 3

/-- The patch pushed onto the outside of the tent over the side at `n` of the tetrahedron at
`a`. -/
def pushWeights (a n : Fin 5) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  slide a n (3 / 4 * thirdMin a n w) w

/-- The inverse of pushing. -/
def pullWeights (a n : Fin 5) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  slide a n (-thirdMin a n w) w

/-- The new tetrahedron of the bubble, its new vertex named `n`, put into the tent. -/
def tentWeights (a n : Fin 5) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  slide a n (3 / 4 * thirdMin a n w - w n) w

/-- Bounds of the least weight at the other names. -/
theorem le_thirdMin_iff {r : ℝ} {w : Fin 5 → ℝ} :
    r ≤ thirdMin a n w ↔ ∀ i, i ≠ a → i ≠ n → r ≤ w i := by
  simp [thirdMin, le_inf'_iff]
  exact forall_congr' fun i => ⟨fun h ha hn => h hn ha, fun h hn ha => h ha hn⟩

/-- The least weight at the other names is below each of them. -/
theorem thirdMin_le {i : Fin 5} (ha : i ≠ a) (hn : i ≠ n) (w : Fin 5 → ℝ) :
    thirdMin a n w ≤ w i :=
  le_thirdMin_iff.1 le_rfl i ha hn

/-- The two names play no part. -/
theorem thirdMin_comm (a n : Fin 5) (w : Fin 5 → ℝ) : thirdMin n a w = thirdMin a n w :=
  eq_of_forall_le_iff fun r => by
    simp only [le_thirdMin_iff]
    exact forall_congr' fun i => ⟨fun h ha hn => h hn ha, fun h hn ha => h ha hn⟩

/-- Exchanging the two names changes nothing. -/
theorem thirdMin_swap (a n : Fin 5) (w : Fin 5 → ℝ) :
    thirdMin a n (w ∘ Equiv.swap a n) = thirdMin a n w :=
  eq_of_forall_le_iff fun r => by
    simp only [le_thirdMin_iff, Function.comp_apply]
    exact forall_congr' fun i => forall₂_congr fun ha hn => by
      rw [Equiv.swap_apply_of_ne_of_ne ha hn]

/-- Not negative. -/
theorem thirdMin_nonneg {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ thirdMin a n w :=
  le_thirdMin_iff.2 fun i _ _ => hw i

/-- A vanishing other weight is the least. -/
theorem thirdMin_eq_zero {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i) {i : Fin 5} (ha : i ≠ a)
    (hn : i ≠ n) (h : w i = 0) : thirdMin a n w = 0 :=
  le_antisymm (h ▸ thirdMin_le ha hn w) (thirdMin_nonneg hw)

/-- The least other weight is continuous. -/
theorem continuous_thirdMin (a n : Fin 5) : Continuous (thirdMin a n) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

/-- Sliding is continuous. -/
theorem continuous_slide {X : Type*} [TopologicalSpace X] {c : X → ℝ} {w : X → Fin 5 → ℝ}
    (hc : Continuous c) (hw : Continuous w) (a n : Fin 5) :
    Continuous fun x => slide a n (c x) (w x) := by
  refine continuous_pi fun i => ?_
  have := (continuous_apply i).comp hw
  unfold slide
  split_ifs
  exacts [this.add hc, this, this.sub (hc.div_const 3)]

/-- Pushing is continuous. -/
theorem continuous_pushWeights (a n : Fin 5) : Continuous (pushWeights a n) :=
  continuous_slide (continuous_const.mul (continuous_thirdMin a n)) continuous_id a n

/-- Pulling is continuous. -/
theorem continuous_pullWeights (a n : Fin 5) : Continuous (pullWeights a n) :=
  continuous_slide (continuous_thirdMin a n).neg continuous_id a n

/-- Two slides add up. -/
theorem slide_slide (a n : Fin 5) (c d : ℝ) (w : Fin 5 → ℝ) :
    slide a n c (slide a n d w) = slide a n (d + c) w := by
  ext i
  unfold slide
  split_ifs <;> ring

/-- Sliding by zero changes nothing. -/
theorem slide_zero (a n : Fin 5) (w : Fin 5 → ℝ) : slide a n 0 w = w := by
  ext i
  simp [slide]

/-- The raised weight. -/
theorem slide_self (a n : Fin 5) (c : ℝ) (w : Fin 5 → ℝ) : slide a n c w n = w n + c :=
  if_pos rfl

/-- The kept weight. -/
theorem slide_kept (h : a ≠ n) (c : ℝ) (w : Fin 5 → ℝ) : slide a n c w a = w a := by
  simp [slide, h]

/-- A lowered weight. -/
theorem slide_of_ne {i : Fin 5} (ha : i ≠ a) (hn : i ≠ n) (c : ℝ) (w : Fin 5 → ℝ) :
    slide a n c w i = w i - c / 3 := by
  simp [slide, ha, hn]

/-- Sliding lowers the least other weight by a third. -/
theorem thirdMin_slide (a n : Fin 5) (c : ℝ) (w : Fin 5 → ℝ) :
    thirdMin a n (slide a n c w) = thirdMin a n w - c / 3 := by
  refine eq_of_forall_le_iff fun r => ?_
  rw [le_thirdMin_iff, le_sub_iff_add_le, le_thirdMin_iff]
  exact forall_congr' fun i => forall₂_congr fun ha hn => by
    rw [slide_of_ne ha hn, le_sub_iff_add_le]

/-- The sum of the weights is kept. -/
theorem sum_slide (h : a ≠ n) (c : ℝ) (w : Fin 5 → ℝ) : ∑ i, slide a n c w i = ∑ i, w i := by
  have hc : (((univ : Finset (Fin 5)).erase a).erase n).card = 3 := by
    rw [card_erase_of_mem (by simp [h.symm]), card_erase_of_mem (mem_univ _)]
    rfl
  have key : ∀ u : Fin 5 → ℝ, ∑ i, u i = u a + (u n + ∑ i ∈ (univ.erase a).erase n, u i) :=
    fun u => by
      rw [add_sum_erase _ u (by simp [h.symm]), add_sum_erase _ u (mem_univ a)]
  rw [key, key w, slide_kept h, slide_self, sum_congr rfl fun i hi => slide_of_ne
    (mem_erase.1 (mem_erase.1 hi).2).1 (mem_erase.1 hi).1 c w, sum_sub_distrib, sum_const, hc]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- A slide within bounds gives weights again. -/
theorem slide_mem (h : a ≠ n) {w : Fin 5 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 5)) {c : ℝ}
    (hn : 0 ≤ w n + c) (hc : c / 3 ≤ thirdMin a n w) : slide a n c w ∈ stdSimplex ℝ (Fin 5) := by
  refine ⟨fun i => ?_, (sum_slide h c w).trans hw.2⟩
  obtain rfl | hin := eq_or_ne i n
  · rwa [slide_self]
  obtain rfl | hia := eq_or_ne i a
  · rw [slide_kept h]; exact hw.1 _
  · rw [slide_of_ne hia hin]
    linarith [thirdMin_le hia hin w]

/-- Off the tetrahedron at `a` nothing is pushed. -/
theorem thirdMin_eq_zero_of_ne (hn : n ∉ P) {w : Fin 5 → ℝ} (hw : IsFlipPoint P w)
    (h : w a ≠ 0) : thirdMin a n w = 0 := by
  obtain ⟨hs, p, hp, hp0⟩ := hw
  exact thirdMin_eq_zero hs.1 (fun e => h (e ▸ hp0)) (fun e => hn (e ▸ hp)) hp0

/-- A slide of a point before the flip that keeps it before the flip. -/
theorem isFlipPoint_slide (ha : a ∈ P) (hn : n ∉ P) {w : Fin 5 → ℝ} (hw : IsFlipPoint P w) {c : ℝ}
    (h0 : w a ≠ 0 → c = 0) (hnn : 0 ≤ w n + c) (hc : c / 3 ≤ thirdMin a n w) :
    IsFlipPoint P (slide a n c w) := by
  have hne : a ≠ n := fun e => hn (e ▸ ha)
  by_cases h : w a = 0
  · exact ⟨slide_mem hne hw.1 hnn hc, a, ha, (slide_kept hne c w).trans h⟩
  · rwa [h0 h, slide_zero]

/-- Pushed weights are those of a point before the flip. -/
theorem isFlipPoint_pushWeights (ha : a ∈ P) (hn : n ∉ P) {w : Fin 5 → ℝ}
    (hw : IsFlipPoint P w) : IsFlipPoint P (pushWeights a n w) := by
  have := thirdMin_nonneg (a := a) (n := n) hw.1.1
  exact isFlipPoint_slide ha hn hw (fun h => by rw [thirdMin_eq_zero_of_ne hn hw h, mul_zero])
    (by linarith [hw.1.1 n]) (by linarith)

/-- Outside the tent pulled weights are those of a point before the flip. -/
theorem isFlipPoint_pullWeights (ha : a ∈ P) (hn : n ∉ P) {w : Fin 5 → ℝ}
    (hw : IsFlipPoint P w) (h : ¬ (w a = 0 ∧ w n ≤ thirdMin a n w)) :
    IsFlipPoint P (pullWeights a n w) := by
  have hm := thirdMin_nonneg (a := a) (n := n) hw.1.1
  refine isFlipPoint_slide ha hn hw
    (fun h' => by rw [thirdMin_eq_zero_of_ne hn hw h', neg_zero]) ?_ (by linarith)
  by_cases h' : w a = 0
  · linarith [not_le.1 fun hle => h ⟨h', hle⟩]
  · rw [thirdMin_eq_zero_of_ne hn hw h', neg_zero, add_zero]
    exact hw.1.1 n

/-- Pulling undoes pushing. -/
theorem pullWeights_pushWeights (a n : Fin 5) (w : Fin 5 → ℝ) :
    pullWeights a n (pushWeights a n w) = w := by
  rw [pullWeights, pushWeights, thirdMin_slide, slide_slide]
  ring_nf
  exact slide_zero a n w

/-- Pushing undoes pulling. -/
theorem pushWeights_pullWeights (a n : Fin 5) (w : Fin 5 → ℝ) :
    pushWeights a n (pullWeights a n w) = w := by
  rw [pushWeights, pullWeights, thirdMin_slide, slide_slide]
  ring_nf
  exact slide_zero a n w

/-- The tent lies in the tetrahedron at `a`. -/
theorem isFlipPoint_tentWeights (ha : a ∈ P) (hn : n ∉ P) {w : Fin 5 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 5)) (h : w a = 0) : IsFlipPoint P (tentWeights a n w) := by
  have := thirdMin_nonneg (a := a) (n := n) hw.1
  exact isFlipPoint_slide ha hn ⟨hw, a, ha, h⟩ (fun h' => absurd h h')
    (by linarith) (by linarith [hw.1 n])

open scoped Classical in
/-- Inside the tent the two names are exchanged, outside it the pushing is undone, the flip made
and the pushing of the flipped patch done. -/
def exchangePush (hQ : Pᶜ.Nonempty) (a n : Fin 5) (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  if z a = 0 ∧ z n ≤ thirdMin a n z then z ∘ Equiv.swap a n
  else pushWeights n a (shift hQ (pullWeights a n z))

/-- Only the set of names matters. -/
theorem exchangePush_congr {P' : Finset (Fin 5)} (h : P = P') (hP : Pᶜ.Nonempty)
    (hP' : P'ᶜ.Nonempty) (a n : Fin 5) (z : Fin 5 → ℝ) :
    exchangePush hP a n z = exchangePush hP' a n z := by
  subst h
  rfl

variable (hQ : Pᶜ.Nonempty)

/-- The pushed flipped patch is reached. -/
theorem isFlipPoint_exchangePush (ha : a ∈ P) (hn : n ∉ P) {z : Fin 5 → ℝ}
    (hz : IsFlipPoint P z) : IsFlipPoint Pᶜ (exchangePush hQ a n z) := by
  unfold exchangePush
  split_ifs with h
  · refine ⟨⟨fun i => hz.1.1 _, ?_⟩, n, mem_compl.2 hn, ?_⟩
    · exact (Equiv.sum_comp (Equiv.swap a n) z).trans hz.1.2
    · simp [h.1]
  · exact isFlipPoint_pushWeights (mem_compl.2 hn) (by simpa using ha)
      (isFlipPoint_shift hQ (isFlipPoint_pullWeights ha hn hz h))

/-- Outside the tent it is the second formula, also on the boundary of the tent. -/
theorem exchangePush_eq (ha : a ∈ P) (hn : n ∉ P) {z : Fin 5 → ℝ} (hz : IsFlipPoint P z)
    (h : z a = 0 → thirdMin a n z ≤ z n) :
    exchangePush hQ a n z = pushWeights n a (shift hQ (pullWeights a n z)) := by
  unfold exchangePush
  split_ifs with h'
  · have hne : a ≠ n := fun e => hn (e ▸ ha)
    set m := thirdMin a n z with hm
    have he : z n = m := le_antisymm h'.2 (h h'.1)
    have hpull : pullWeights a n z n = 0 := by rw [pullWeights, slide_self, he, ← hm]; ring
    have hpos : ∀ i, 0 ≤ pullWeights a n z i := by
      have hmem : pullWeights a n z ∈ stdSimplex ℝ (Fin 5) :=
        slide_mem hne hz.1 (by linarith)
          (by linarith [thirdMin_nonneg (a := a) (n := n) hz.1.1])
      exact hmem.1
    rw [shift_eq_self hQ hpos hn hpull]
    unfold pushWeights
    rw [thirdMin_comm, pullWeights, thirdMin_slide, ← hm]
    funext i
    obtain rfl | hia := eq_or_ne i a
    · rw [slide_self, slide_kept hne, h'.1, Function.comp_apply, Equiv.swap_apply_left, he]
      ring
    obtain rfl | hin := eq_or_ne i n
    · rw [slide_kept hne.symm, slide_self, Function.comp_apply, Equiv.swap_apply_right, h'.1, he]
      ring
    · rw [slide_of_ne hin hia, slide_of_ne hia hin, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hia hin]
      ring
  · rfl

/-- The exchange in the other direction undoes the exchange. -/
theorem exchangePush_exchangePush (hQ' : Pᶜᶜ.Nonempty) (ha : a ∈ P) (hn : n ∉ P)
    {z : Fin 5 → ℝ} (hz : IsFlipPoint P z) :
    exchangePush hQ' n a (exchangePush hQ a n z) = z := by
  have hne : a ≠ n := fun e => hn (e ▸ ha)
  have ha' : a ∉ Pᶜ := by simpa using ha
  by_cases h : z a = 0 ∧ z n ≤ thirdMin a n z
  · have hd : exchangePush hQ a n z = z ∘ Equiv.swap a n := if_pos h
    rw [hd, exchangePush, if_pos ⟨by simp [h.1], by simpa [thirdMin_comm, thirdMin_swap] using h.2⟩,
      Equiv.swap_comm n a]
    funext i
    simp
  have hd : exchangePush hQ a n z = pushWeights n a (shift hQ (pullWeights a n z)) := if_neg h
  have hy := isFlipPoint_pullWeights ha hn hz h
  set y := pullWeights a n z with hydef
  have hzy : pushWeights a n y = z := pushWeights_pullWeights a n z
  have hx := isFlipPoint_shift hQ hy
  set x := shift hQ y with hxdef
  have hback : shift hQ' x = y := shift_shift hQ hQ' hy
  rw [hd, exchangePush, if_neg, pullWeights_pushWeights, hback, hzy]
  rintro ⟨h1, h2⟩
  rw [pushWeights, slide_kept hne.symm] at h1
  rw [pushWeights, slide_self, thirdMin_slide] at h2
  have hxa : x a = 0 := le_antisymm (by linarith) (hx.1.1 a)
  rw [shift_eq_self hQ' hx.1.1 ha' hxa] at hback
  refine h ⟨?_, ?_⟩
  · rw [← hzy, pushWeights, slide_kept hne, ← hback, hxa]
  · rw [← hzy, pushWeights, slide_self, thirdMin_slide, ← hback, h1]
    linarith

/-- Pushed before the flip goes to pushed after it. -/
theorem exchangePush_pushWeights (hQ' : Pᶜᶜ.Nonempty) (ha : a ∈ P) (hn : n ∉ P)
    {w : Fin 5 → ℝ} (hw : IsFlipPoint Pᶜ w) :
    exchangePush hQ a n (pushWeights a n (shift hQ' w)) = pushWeights n a w := by
  have hne : a ≠ n := fun e => hn (e ▸ ha)
  have hy : IsFlipPoint P (shift hQ' w) := by
    simpa only [compl_compl] using isFlipPoint_shift hQ' hw
  rw [exchangePush_eq hQ ha hn (isFlipPoint_pushWeights ha hn hy), pullWeights_pushWeights]
  · congr 1
    rw [shift_congr (compl_compl P).symm hQ (by rwa [compl_compl, compl_compl] at *)]
    exact shift_shift hQ' _ hw
  · intro _
    rw [pushWeights, slide_self, thirdMin_slide]
    linarith [hy.1.1 n, thirdMin_nonneg (a := a) (n := n) hy.1.1]

/-- The tent goes to the tent. -/
theorem exchangePush_tentWeights (ha : a ∈ P) (hn : n ∉ P) {w : Fin 5 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 5)) (h : w a = 0) :
    exchangePush hQ a n (tentWeights a n w) = tentWeights n a (w ∘ Equiv.swap a n) := by
  have hne : a ≠ n := fun e => hn (e ▸ ha)
  have hcond : tentWeights a n w a = 0 ∧
      tentWeights a n w n ≤ thirdMin a n (tentWeights a n w) := by
    refine ⟨by rw [tentWeights, slide_kept hne, h], ?_⟩
    rw [tentWeights, slide_self, thirdMin_slide]
    linarith [hw.1 n]
  rw [exchangePush, if_pos hcond]
  funext i
  simp only [Function.comp_apply, tentWeights]
  rw [thirdMin_comm a n (_ ∘ _), thirdMin_swap, Equiv.swap_apply_left]
  obtain rfl | hia := eq_or_ne i a
  · rw [Equiv.swap_apply_left, slide_self, slide_self]
    simp
  obtain rfl | hin := eq_or_ne i n
  · rw [Equiv.swap_apply_right, slide_kept hne.symm, slide_kept hne]
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne hia hin, slide_of_ne hia hin, slide_of_ne hin hia]
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hia hin]

/-- The exchange is continuous. -/
theorem continuous_exchangePush (ha : a ∈ P) (hn : n ∉ P) :
    Continuous fun z : FlipPoint P => exchangePush hQ a n z.1 := by
  let A : Set (FlipPoint P) := {z | z.1 a = 0 ∧ z.1 n ≤ thirdMin a n z.1}
  let B : Set (FlipPoint P) :=
    {z | thirdMin a n z.1 ≤ z.1 n} ∪ ⋃ p ∈ P.erase a, {z | z.1 p = 0}
  have hv : ∀ i, Continuous fun z : FlipPoint P => z.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hm : Continuous fun z : FlipPoint P => thirdMin a n z.1 :=
    (continuous_thirdMin a n).comp continuous_subtype_val
  have hA : IsClosed A :=
    (isClosed_eq (hv a) continuous_const).inter (isClosed_le (hv n) hm)
  have hB : IsClosed B := (isClosed_le hm (hv n)).union
    ((P.erase a).finite_toSet.isClosed_biUnion fun p _ => isClosed_eq (hv p) continuous_const)
  have huniv : (Set.univ : Set (FlipPoint P)) = A ∪ B := by
    refine (Set.eq_univ_of_forall fun z => ?_).symm
    obtain ⟨p, hp, hp0⟩ := z.2.2
    by_cases hpa : p = a
    · exact (le_total (z.1 n) (thirdMin a n z.1)).imp (fun h => ⟨hpa ▸ hp0, h⟩) .inl
    · exact .inr (.inr (Set.mem_biUnion (mem_coe.2 (mem_erase.2 ⟨hpa, hp⟩)) hp0))
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · exact ((continuous_pi fun i => (hv _)).continuousOn (s := A)).congr fun z hz =>
      if_pos hz
  · have hc : Continuous fun z : FlipPoint P => pushWeights n a (shift hQ (pullWeights a n z.1)) :=
      (continuous_pushWeights n a).comp ((continuous_shift hQ).comp
        ((continuous_pullWeights a n).comp continuous_subtype_val))
    refine hc.continuousOn.congr fun z hz => exchangePush_eq hQ ha hn z.2 fun _ => ?_
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨p, hp, hp0⟩ := Set.mem_iUnion₂.1 hz
      obtain ⟨hpa, hpP⟩ := mem_erase.1 hp
      rw [thirdMin_eq_zero z.2.1.1 hpa (ne_of_mem_of_not_mem (mem_coe.1 hpP) hn) hp0]
      exact z.2.1.1 n

/-- The change of weights from the flip of the pushed patch to the pushed flipped one: it fixes
the boundary, and it carries the pushed weights and the tent to those after the flip. -/
theorem exists_pillowChange [CompactSpace (FlipPoint P)] (hQ : Pᶜ.Nonempty) (hQ' : Pᶜᶜ.Nonempty)
    (ha : a ∈ P) (hn : n ∉ P) :
    ∃ k : FlipPoint P ≃ₜ FlipPoint P,
      (∀ z : FlipPoint P, (∃ q ∉ P, z.1 q = 0) → k z = z) ∧
        (∀ z : FlipPoint P, ∀ w : Fin 5 → ℝ, IsFlipPoint Pᶜ w →
          z.1 = pushWeights a n (shift hQ' w) → (k z).1 = shift hQ' (pushWeights n a w)) ∧
        ∀ z : FlipPoint P, ∀ w : Fin 5 → ℝ, w ∈ stdSimplex ℝ (Fin 5) → w a = 0 →
          z.1 = tentWeights a n w →
            (k z).1 = shift hQ' (tentWeights n a (w ∘ Equiv.swap a n)) := by
  have hne : a ≠ n := fun e => hn (e ▸ ha)
  have ha' : a ∉ Pᶜ := by simpa using ha
  have hQ'' : Pᶜᶜᶜ.Nonempty := by rwa [compl_compl]
  let f : FlipPoint P → FlipPoint P := fun z => ⟨shift hQ' (exchangePush hQ a n z.1), by
    simpa only [compl_compl] using isFlipPoint_shift hQ' (isFlipPoint_exchangePush hQ ha hn z.2)⟩
  let g : FlipPoint P → FlipPoint P := fun z => ⟨exchangePush hQ' n a (shift hQ z.1), by
    simpa only [compl_compl] using isFlipPoint_exchangePush hQ' (mem_compl.2 hn) ha'
      (isFlipPoint_shift hQ z.2)⟩
  have hgf : Function.LeftInverse g f := fun z => Subtype.ext (by
    show exchangePush hQ' n a (shift hQ (shift hQ' _)) = z.1
    rw [shift_congr (compl_compl P).symm hQ hQ'',
      shift_shift hQ' hQ'' (isFlipPoint_exchangePush hQ ha hn z.2),
      exchangePush_exchangePush hQ hQ' ha hn z.2])
  have hfg : Function.RightInverse g f := fun z => Subtype.ext (by
    show shift hQ' (exchangePush hQ a n (exchangePush hQ' n a _)) = z.1
    rw [exchangePush_congr (compl_compl P).symm hQ hQ'',
      exchangePush_exchangePush hQ' hQ'' (mem_compl.2 hn) ha' (isFlipPoint_shift hQ z.2),
      shift_shift hQ hQ' z.2])
  have hf : Continuous f := Continuous.subtype_mk
    ((continuous_shift hQ').comp (continuous_exchangePush hQ ha hn)) _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := ⟨f, g, hgf, hfg⟩) hf, ?_, ?_, ?_⟩
  · rintro z ⟨q, hq, hq0⟩
    refine Subtype.ext ?_
    show shift hQ' (exchangePush hQ a n z.1) = z.1
    obtain ⟨p, hp, hp0⟩ := z.2.2
    have hqa : q ≠ a := fun e => hq (e ▸ ha)
    suffices h : exchangePush hQ a n z.1 = z.1 by
      rw [h, shift_eq_self hQ' z.2.1.1 (q := p) (by simpa using hp) hp0]
    by_cases h : z.1 a = 0 ∧ z.1 n ≤ thirdMin a n z.1
    · have hzn : z.1 n = 0 := by
        by_cases hqn : q = n
        · exact hqn ▸ hq0
        · exact le_antisymm (thirdMin_eq_zero z.2.1.1 hqa hqn hq0 ▸ h.2) (z.2.1.1 n)
      rw [exchangePush, if_pos h]
      funext i
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [hzn, h1, h.1]
      · rw [h.1, h2, hzn]
      · rfl
    · have hm : thirdMin a n z.1 = 0 := by
        by_cases hza : z.1 a = 0
        · by_cases hqn : q = n
          · exact absurd ⟨hza, (hqn ▸ hq0).le.trans (thirdMin_nonneg z.2.1.1)⟩ h
          · exact thirdMin_eq_zero z.2.1.1 hqa hqn hq0
        · exact thirdMin_eq_zero_of_ne hn z.2 hza
      rw [exchangePush, if_neg h]
      have hpull : pullWeights a n z.1 = z.1 := by rw [pullWeights, hm, neg_zero, slide_zero]
      rw [hpull, shift_eq_self hQ z.2.1.1 hq hq0, pushWeights, thirdMin_comm, hm, mul_zero,
        slide_zero]
  · intro z w hw hz
    show shift hQ' (exchangePush hQ a n z.1) = _
    rw [hz, exchangePush_pushWeights hQ hQ' ha hn hw]
  · intro z w hw hwa hz
    show shift hQ' (exchangePush hQ a n z.1) = _
    rw [hz, exchangePush_tentWeights hQ ha hn hw hwa]

end SpineCalculus.Flip

end
