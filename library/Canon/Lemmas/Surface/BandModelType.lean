/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BandModel

/-!
# The type of the unit disc with `2 g` crossed bands

The model `Surface.BandModel.carrier g` of `Canon/Lemmas/Surface/BandModel.lean`, the unit disc
with two crossed bands for each of `g ≥ 1` handles, is a marked piece of genus `g` with one
boundary circle, and its boundary circle is the chain `Surface.BandModel.chain g`.

The handles are added one at a time.  The unit disc is a marked disc whose chain consists of
the `8 g` arcs of the unit circle.  The two bands of a handle are glued along the arcs `0`, `4`
and `2`, `6` of the eight arcs of the handle, which stand at the beginning of the chain: by
`Surface.IsMarked.union_crossed_bands` the genus grows by one and the eight arcs are replaced,
after a rotation of the chain, by the eight arcs `Surface.BandModel.handleChain` at its end.

## Main statements

* `Surface.BandModel.bandH_comp_squareBottom`, `Surface.BandModel.bandH_comp_squareTop`,
  `Surface.BandModel.bandV_comp_squareBottom`, `Surface.BandModel.bandV_comp_squareTop`: the
  sides of the bands on the unit circle are the arcs `0`, `4`, `2`, `6` of the handle, reversed.
* `Surface.BandModel.isMarked_range_disc`: the disc with the `8 g` arcs of its circle.
* `Surface.BandModel.isMarked_union_handle`: one handle.
* `Surface.BandModel.isMarked_carrier_of`: the type of the model, from the facts that the bands
  are embedded squares which meet the disc in their two sides and do not meet each other.
-/

open Set Function Metric

noncomputable section

namespace Surface.BandModel

/-! ### The disc and its arcs -/

/-- The disc of the model is embedded. -/
theorem injective_disc : Injective disc := fun _ _ h => Subtype.ext (congrArg Prod.fst h)

/-- The angle of an arc is positive. -/
theorem step_pos {g : ℕ} (hg : 0 < g) : 0 < step g :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (by exact_mod_cast hg))

/-- The `8 g` arcs make up the whole circle. -/
theorem step_mul {g : ℕ} (hg : 0 < g) : step g * (8 * g) = 2 * Real.pi := by
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [step]
  field_simp
  ring

/-- The point of an arc of the unit circle at the parameter `s`. -/
theorem arc_apply (g : ℕ) (i : Fin g) (k : ℕ) (s : unitInterval) :
    arc g i k s = ((Circle.exp (step g * (8 * i + k + s)) : ℂ), 0) := by
  show (((Circle.exp ((1 - (s : ℝ)) * (step g * (8 * i + k)) +
    s * (step g * (8 * i + k + 1))) : Circle) : ℂ), (0 : ℝ)) = _
  congr 3
  ring

/-- The point of a reversed arc of the unit circle at the parameter `s`. -/
theorem reverseArc_arc_apply (g : ℕ) (i : Fin g) (k : ℕ) (s : unitInterval) :
    reverseArc (arc g i k) s = ((Circle.exp (step g * (8 * i + k + 1 - s)) : ℂ), 0) := by
  rw [reverseArc_apply, arc_apply, unitInterval.coe_symm_eq]
  congr 3
  ring

/-- The eight arcs of the unit circle of the handle `i`. -/
def rawArcs (g : ℕ) (i : Fin g) : List C(unitInterval, ℂ × ℝ) :=
  [arc g i 0, arc g i 1, arc g i 2, arc g i 3, arc g i 4, arc g i 5, arc g i 6, arc g i 7]

/-- **The disc of the model** is a marked disc whose chain consists of the `8 g` arcs of the
unit circle, in the order of the handles. -/
theorem isMarked_range_disc {g : ℕ} (hg : 0 < g) :
    IsMarked (range disc) ((List.finRange g).flatMap (rawArcs g)) 0 0 := by
  have hstep := step_pos hg
  have h := isMarked_range_closedBall disc injective_disc (r := 8 * g) (by omega)
    (fun a => step g * a) (fun a _ => by push_cast; nlinarith)
    (by push_cast; rw [step_mul hg]; simp)
  have hl : (List.ofFn fun a : Fin (8 * g) =>
      discArc disc (step g * (a : ℕ)) (step g * ((a + 1 : ℕ) : ℝ))) =
      (List.finRange g).flatMap (rawArcs g) := by
    rw [List.ofFn_mul', List.ofFn_eq_map, ← List.flatMap_def]
    congr 1
    funext i
    have key : ∀ k : ℕ, discArc disc (step g * ((8 * (i : ℕ) + k : ℕ) : ℝ))
        (step g * ((8 * (i : ℕ) + k + 1 : ℕ) : ℝ)) = arc g i k := fun k => by
      rw [arc]
      push_cast
      rfl
    exact congrArg₂ List.cons (key 0) (congrArg₂ List.cons (key 1) (congrArg₂ List.cons (key 2)
      (congrArg₂ List.cons (key 3) (congrArg₂ List.cons (key 4) (congrArg₂ List.cons (key 5)
      (congrArg₂ List.cons (key 6) (congrArg₂ List.cons (key 7) rfl)))))))
  rwa [hl] at h

/-! ### The sides of the bands on the unit circle -/

theorem bandHeight_zero (g : ℕ) (s : unitInterval) : bandHeight g (s, 0) = 0 := by
  simp [bandHeight]

theorem bandHeight_one (g : ℕ) (s : unitInterval) : bandHeight g (s, 1) = 0 := by
  simp [bandHeight]

theorem bandAngle_zero (g : ℕ) (m : ℝ) (s : unitInterval) :
    bandAngle g m (s, 0) = m - (3 / 2 + (s : ℝ)) * step g := by
  simp [bandAngle]

theorem bandAngle_one (g : ℕ) (m : ℝ) (s : unitInterval) :
    bandAngle g m (s, 1) = m + (3 / 2 + (s : ℝ)) * step g := by
  simp [bandAngle]

/-- The side `t = 0` of the band `H i` is the arc `0` of the handle `i`, reversed. -/
theorem bandH_comp_squareBottom (g : ℕ) (i : Fin g) :
    (bandH g i).comp squareBottom = reverseArc (arc g i 0) := by
  refine ContinuousMap.ext fun s => ?_
  rw [reverseArc_arc_apply]
  show (((1 + bandHeight g (s, 0) : ℝ) : ℂ) *
    Circle.exp (bandAngle g (step g * (8 * i + 5 / 2)) (s, 0)), (0 : ℝ)) = _
  rw [bandHeight_zero, bandAngle_zero, add_zero, Complex.ofReal_one, one_mul]
  congr 3
  push_cast
  ring

/-- The side `t = 1` of the band `H i`, run through backwards, is the arc `4` of the handle
`i`, reversed. -/
theorem bandH_comp_squareTop (g : ℕ) (i : Fin g) :
    (bandH g i).comp squareTop = reverseArc (arc g i 4) := by
  refine ContinuousMap.ext fun s => ?_
  rw [reverseArc_arc_apply]
  show (((1 + bandHeight g (unitInterval.symm s, 1) : ℝ) : ℂ) *
    Circle.exp (bandAngle g (step g * (8 * i + 5 / 2)) (unitInterval.symm s, 1)), (0 : ℝ)) = _
  rw [bandHeight_one, bandAngle_one, add_zero, Complex.ofReal_one, one_mul,
    unitInterval.coe_symm_eq]
  congr 3
  push_cast
  ring

/-- The side `t = 0` of the band `V i` is the arc `2` of the handle `i`, reversed. -/
theorem bandV_comp_squareBottom (g : ℕ) (i : Fin g) :
    (bandV g i).comp squareBottom = reverseArc (arc g i 2) := by
  refine ContinuousMap.ext fun s => ?_
  rw [reverseArc_arc_apply]
  show ((Circle.exp (bandAngle g (step g * (8 * i + 9 / 2)) (s, 0)) : ℂ),
    bandHeight g (s, 0)) = _
  rw [bandHeight_zero, bandAngle_zero]
  congr 3
  push_cast
  ring

/-- The side `t = 1` of the band `V i`, run through backwards, is the arc `6` of the handle
`i`, reversed. -/
theorem bandV_comp_squareTop (g : ℕ) (i : Fin g) :
    (bandV g i).comp squareTop = reverseArc (arc g i 6) := by
  refine ContinuousMap.ext fun s => ?_
  rw [reverseArc_arc_apply]
  show ((Circle.exp (bandAngle g (step g * (8 * i + 9 / 2)) (unitInterval.symm s, 1)) : ℂ),
    bandHeight g (unitInterval.symm s, 1)) = _
  rw [bandHeight_one, bandAngle_one, unitInterval.coe_symm_eq]
  congr 3
  push_cast
  ring

/-- The two sides `t = 0` and `t = 1` of a square are its bottom and its top side. -/
theorem image_sides_eq {X : Type*} [TopologicalSpace X] (q : C(unitInterval × unitInterval, X)) :
    q '' {p | p.2 = 0 ∨ p.2 = 1} = range (q.comp squareBottom) ∪ range (q.comp squareTop) := by
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ht | ht, rfl⟩
    · exact Or.inl ⟨s, by rw [show t = 0 from ht]; rfl⟩
    · refine Or.inr ⟨unitInterval.symm s, ?_⟩
      rw [show t = 1 from ht]
      show q (unitInterval.symm (unitInterval.symm s), 1) = _
      rw [unitInterval.symm_symm]
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨(s, 0), Or.inl rfl, rfl⟩
    · exact ⟨(unitInterval.symm s, 1), Or.inr rfl, rfl⟩

/-- The sides of the band `H i` on the unit circle are the arcs `0` and `4` of the handle. -/
theorem image_bandH_sides (g : ℕ) (i : Fin g) :
    bandH g i '' {p | p.2 = 0 ∨ p.2 = 1} = range (arc g i 0) ∪ range (arc g i 4) := by
  rw [image_sides_eq, bandH_comp_squareBottom, bandH_comp_squareTop, range_reverseArc,
    range_reverseArc]

/-- The sides of the band `V i` on the unit circle are the arcs `2` and `6` of the handle. -/
theorem image_bandV_sides (g : ℕ) (i : Fin g) :
    bandV g i '' {p | p.2 = 0 ∨ p.2 = 1} = range (arc g i 2) ∪ range (arc g i 6) := by
  rw [image_sides_eq, bandV_comp_squareBottom, bandV_comp_squareTop, range_reverseArc,
    range_reverseArc]

/-! ### One handle -/

/-- **One handle.**  Let `A` be a marked piece whose chain begins with the eight arcs of the
handle `j`, and let the two bands of the handle be embedded squares which do not meet and which
meet `A` in the arcs `0`, `4` and `2`, `6`.  Then `A` with the two bands is a marked piece of
genus one more, and in its chain the eight arcs are replaced by the eight arcs of
`Surface.BandModel.handleChain`, at the end. -/
theorem isMarked_union_handle {g : ℕ} (j : Fin g) {A : Set (ℂ × ℝ)}
    {rest : List C(unitInterval, ℂ × ℝ)} {n : ℕ} (hA : IsMarked A (rawArcs g j ++ rest) n 0)
    (hH : Injective (bandH g j)) (hV : Injective (bandV g j))
    (hHV : Disjoint (range (bandH g j)) (range (bandV g j)))
    (hAH : A ∩ range (bandH g j) = range (arc g j 0) ∪ range (arc g j 4))
    (hAV : A ∩ range (bandV g j) = range (arc g j 2) ∪ range (arc g j 6)) :
    IsMarked (A ∪ range (bandH g j) ∪ range (bandV g j)) (rest ++ handleChain g j) (n + 1) 0 := by
  have hB := isMarked_range_square (bandH g j) hH
  have hB' := isMarked_range_square (bandV g j) hV
  rw [bandH_comp_squareBottom, bandH_comp_squareTop] at hB
  rw [bandV_comp_squareBottom, bandV_comp_squareTop] at hB'
  have hA' : IsMarked A (arc g j 0 :: [arc g j 1] ++ arc g j 2 :: [arc g j 3] ++
      arc g j 4 :: [arc g j 5] ++ arc g j 6 :: (arc g j 7 :: rest)) n 0 := hA
  have h := (hA'.union_crossed_bands hB hB' hAH hAV hHV).rotate 3
  have hl : ([arc g j 1] ++ (bandV g j).comp squareRight :: (arc g j 7 :: rest) ++
      (bandH g j).comp squareRight :: [arc g j 5] ++ (bandV g j).comp squareLeft :: [arc g j 3] ++
      [(bandH g j).comp squareLeft]).rotate 3 = rest ++ handleChain g j := by
    simp [List.rotate_cons_succ, handleChain]
  rwa [hl] at h

/-! ### The type of the model -/

/-- The disc with the bands of the handles of a list. -/
def partialCarrier (g : ℕ) (l : List (Fin g)) : Set (ℂ × ℝ) :=
  range disc ∪ ⋃ i ∈ l, (range (bandH g i) ∪ range (bandV g i))

theorem partialCarrier_nil (g : ℕ) : partialCarrier g [] = range disc := by
  simp [partialCarrier]

theorem partialCarrier_concat (g : ℕ) (l : List (Fin g)) (j : Fin g) :
    partialCarrier g (l ++ [j]) =
      partialCarrier g l ∪ range (bandH g j) ∪ range (bandV g j) := by
  ext x
  simp only [partialCarrier, mem_union, mem_iUnion, List.mem_append, List.mem_singleton,
    exists_prop]
  constructor
  · rintro (h | ⟨i, hi | rfl, h⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, h⟩))
    · exact h.elim (fun h => Or.inl (Or.inr h)) Or.inr
  · rintro (((h | ⟨i, hi, h⟩) | h) | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, Or.inl hi, h⟩
    · exact Or.inr ⟨j, Or.inr rfl, Or.inl h⟩
    · exact Or.inr ⟨j, Or.inr rfl, Or.inr h⟩

/-- The disc with all bands is the model. -/
theorem partialCarrier_finRange (g : ℕ) : partialCarrier g (List.finRange g) = carrier g := by
  ext x
  simp only [partialCarrier, carrier, mem_union, mem_iUnion, List.mem_finRange, exists_true_left]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨Sum.inr i.rev, by simpa [band] using h⟩
    · exact ⟨Sum.inl i.rev, by simpa [band] using h⟩
  · rintro ⟨i | i, h⟩
    · exact ⟨i.rev, Or.inr h⟩
    · exact ⟨i.rev, Or.inl h⟩

section Handles

variable {g : ℕ} (hH : ∀ i, Injective (bandH g i)) (hV : ∀ i, Injective (bandV g i))
  (hHd : ∀ i, range (bandH g i) ∩ range disc = bandH g i '' {p | p.2 = 0 ∨ p.2 = 1})
  (hVd : ∀ i, range (bandV g i) ∩ range disc = bandV g i '' {p | p.2 = 0 ∨ p.2 = 1})
  (hHV : ∀ i j, Disjoint (range (bandH g i)) (range (bandV g j)))
  (hHH : ∀ i j, i ≠ j → Disjoint (range (bandH g i)) (range (bandH g j)))
  (hVV : ∀ i j, i ≠ j → Disjoint (range (bandV g i)) (range (bandV g j)))

include hHd hHV hHH in
/-- The band `H j` meets the disc with the bands of other handles in its two sides. -/
theorem partialCarrier_inter_range_bandH {l : List (Fin g)} {j : Fin g} (hj : j ∉ l) :
    partialCarrier g l ∩ range (bandH g j) = range (arc g j 0) ∪ range (arc g j 4) := by
  rw [← image_bandH_sides, ← hHd, inter_comm (range (bandH g j))]
  ext x
  simp only [partialCarrier, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h | ⟨i, hi, h | h⟩, hx⟩
    · exact ⟨h, hx⟩
    · exact (disjoint_left.1 (hHH i j fun e => hj (e ▸ hi)) h hx).elim
    · exact (disjoint_left.1 (hHV j i) hx h).elim
  · exact fun h => ⟨Or.inl h.1, h.2⟩

include hVd hHV hVV in
/-- The band `V j` meets the disc with the bands of other handles in its two sides. -/
theorem partialCarrier_inter_range_bandV {l : List (Fin g)} {j : Fin g} (hj : j ∉ l) :
    partialCarrier g l ∩ range (bandV g j) = range (arc g j 2) ∪ range (arc g j 6) := by
  rw [← image_bandV_sides, ← hVd, inter_comm (range (bandV g j))]
  ext x
  simp only [partialCarrier, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h | ⟨i, hi, h | h⟩, hx⟩
    · exact ⟨h, hx⟩
    · exact (disjoint_left.1 (hHV i j) h hx).elim
    · exact (disjoint_left.1 (hVV i j fun e => hj (e ▸ hi)) h hx).elim
  · exact fun h => ⟨Or.inl h.1, h.2⟩

include hH hV hHd hVd hHV hHH hVV in
/-- The handles of a list are added one at a time. -/
theorem isMarked_partialCarrier_append (todo done : List (Fin g)) (hnd : (done ++ todo).Nodup)
    (h : IsMarked (partialCarrier g done)
      (todo.flatMap (rawArcs g) ++ done.flatMap (handleChain g)) done.length 0) :
    IsMarked (partialCarrier g (done ++ todo)) ((done ++ todo).flatMap (handleChain g))
      (done ++ todo).length 0 := by
  induction todo generalizing done with
  | nil => simpa using h
  | cons j todo ih =>
    have hj : j ∉ done := fun hj =>
      (List.nodup_append.1 hnd).2.2 j hj j List.mem_cons_self rfl
    have hstep := isMarked_union_handle j (rest := todo.flatMap (rawArcs g) ++
        done.flatMap (handleChain g)) (n := done.length)
      (by simpa [List.flatMap_cons, List.append_assoc] using h) (hH j) (hV j) (hHV j j)
      (partialCarrier_inter_range_bandH hHd hHV hHH hj)
      (partialCarrier_inter_range_bandV hVd hHV hVV hj)
    have key := ih (done ++ [j]) (by simpa using hnd) (by
      rw [partialCarrier_concat]
      simpa [List.flatMap_append, List.append_assoc] using hstep)
    simpa using key

include hH hV hHd hVd hHV hHH hVV in
/-- **The type of the model**, from the geometry of its bands: if the bands are embedded
squares which meet the disc in their sides `t = 0`, `t = 1` and do not meet each other, then
the unit disc with its `2 g` crossed bands, `g ≥ 1`, is a marked piece of type `(g, 1, 0)` whose
boundary circle is the chain `Surface.BandModel.chain g`. -/
theorem isMarked_carrier_of (hg : 0 < g) : IsMarked (carrier g) (chain g) g 0 := by
  have h := isMarked_partialCarrier_append hH hV hHd hVd hHV hHH hVV (List.finRange g) []
    (by simpa using List.nodup_finRange g)
    (by simpa [partialCarrier_nil] using isMarked_range_disc hg)
  simpa [partialCarrier_finRange, chain] using h

end Handles

end Surface.BandModel
