/-
The writhes of the cables of a framed link diagram.
-/
import Canon.FoamCategories.Kirby.Framing
import Canon.Lemmas.Checks.FramedTangleArcs
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Writhe
import Canon.Lemmas.RefinedNotions.Satellite.CableCode
import Canon.Lemmas.FurtherNotions.AlternatingFraming

/-!
# The writhes of cables

The parallels of an alternating cable cancel in pairs, so the writhe of the cable of a diagram is
the value of the quadratic form of its linking numbers at the parities of the numbers of parallels.
The framing number of the cable in space is the same form, with the linking numbers in space.

## Main results

* `RefinedNotions.crossingCount_sub_cabledDiagram`: **the writhe of a cable**.
* `RefinedNotions.crossingCount_sub_eq_neg_framingNumber`: **the framing number of the cable** in space
  along a link with the opposite linking numbers and framings.
-/

open Diagram.Layered FoamCat FoamCat.KirbyColour
open scoped Manifold Matrix

namespace RefinedNotions

variable {r : ℕ}

/-- All strands of a closed diagram have names. -/
theorem strand_ne_none (T : FramedTangle r [] []) {s : ℕ × ℕ} {σ : Segment r}
    (hs : segmentAt T.layers s = some σ) : σ.strand.1 ≠ none := by
  intro hσ
  obtain ⟨path, hp, hmem, hhead, -⟩ := Checks.FramedTangleArcs.exists_arc T hs hσ
  obtain ⟨a, ha⟩ : ∃ a, path.head? = some a := by
    cases path with
    | nil => simp at hmem
    | cons a l => exact ⟨a, rfl⟩
  obtain ⟨α, hα, -⟩ := hp.2.2 a (List.mem_of_mem_head? ha)
  have hw := regionWord_of_end T.isPath hα (X := α.tail) (Or.inl rfl)
  rcases hhead a α ha hα with h | h
  · rw [h] at hw
    simp [regionWord] at hw
  · rw [h, (regionWord_eq T.isPath).2] at hw
    simp at hw

/-- The signs of the crossings of two components, with multiplicities. -/
theorem sum_mul_crossingSum (m : Fin r → ℕ) : ∀ ls : List (TangleLayer r),
    (∀ p x y o q, (p, Piece.cross x y o, q) ∈ ls → x.1 ≠ none ∧ y.1 ≠ none) →
    ∑ i, ∑ j, ((m i % 2 : ℕ) : ℤ) * ((m j % 2 : ℕ) : ℤ) *
        crossingSum (fun a b => a = some i ∧ b = some j) ls = cableWrithe ls m
  | [], _ => by simp [crossingSum, cableWrithe]
  | l :: ls, h => by
    have e := fun (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P] =>
      crossingSum_append P [l] ls
    have hl : ∑ i, ∑ j, ((m i % 2 : ℕ) : ℤ) * ((m j % 2 : ℕ) : ℤ) *
        crossingSum (fun a b => a = some i ∧ b = some j) [l] = cableWrithe [l] m := by
      obtain ⟨p, g, q⟩ := l
      rcases g with f | x | x | ⟨⟨a, x⟩, ⟨b, y⟩, o⟩
      · exact f.elim
      · simp [crossingSum, cableWrithe]
      · simp [crossingSum, cableWrithe]
      · obtain ⟨ha, hb⟩ := h p (a, x) (b, y) o q List.mem_cons_self
        obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 ha
        obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 hb
        have hodd : ∀ n : ℕ, ((n % 2 : ℕ) : ℤ) = if Odd n then 1 else 0 := fun n => by
          split_ifs with hn
          · rw [Nat.odd_iff.1 hn]; rfl
          · rw [Nat.not_odd_iff.1 hn]; rfl
        simp only [crossingSum, cableWrithe, cableBase, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, Option.some.injEq, hodd, mul_ite, mul_zero, ite_and]
        by_cases hi : Odd (m i) <;> by_cases hj : Odd (m j) <;> simp [hi, hj]
    have ih := sum_mul_crossingSum m ls fun p x y o q hm => h p x y o q (List.mem_cons_of_mem _ hm)
    have key : cableWrithe (l :: ls) m = cableWrithe [l] m + cableWrithe ls m := e _
    rw [key, ← hl, ← ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (congrArg _ (e _)).trans (mul_add _ _ _)

/-- Twice a linking number, or a framing, by the signs of the crossings in either order. -/
theorem two_mul_linkingNumber_eq (T : FramedTangle r [] []) (i j : Fin r) :
    2 * T.linkingNumber i j = crossingSum (fun a b => a = some i ∧ b = some j) T.layers +
      crossingSum (fun a b => a = some j ∧ b = some i) T.layers := by
  by_cases h : i = j
  · subst h
    rw [FramedTangle.linkingNumber, if_pos rfl, FramedTangle.framing, two_mul]
  · rw [T.two_mul_linkingNumber h, crossingSum, crossingSum, crossingSum, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
    obtain ⟨p, g, q⟩ := l
    rcases g with f | x | x | ⟨⟨a, x⟩, ⟨b, y⟩, o⟩
    · exact f.elim
    · rfl
    · rfl
    · by_cases h1 : a = some i ∧ b = some j
      · simp [h1, h]
      · simp [h1]

/-- **The writhe of the cable of a diagram** is the quadratic form of its linking numbers and
framings at the parities of the numbers of parallels. -/
theorem crossingCount_sub_cabledDiagram (T : FramedTangle r [] []) (m : Fin r → ℕ) :
    (crossingCount 1 (cabledDiagram T.layers m) : ℤ) -
        crossingCount (-1) (cabledDiagram T.layers m) =
      ∑ i, ∑ j, ((m i % 2 : ℕ) : ℤ) * ((m j % 2 : ℕ) : ℤ) * T.linkingNumber i j := by
  have h₁ : crossingSum (fun _ _ => True) (cabledDiagram T.layers m) = cableWrithe T.layers m :=
    crossingSum_cabledLayers fun s σ hs => by rw [segmentBase, hs]; rfl
  have h₂ := sum_mul_crossingSum m T.layers fun p x y o q hm => by
    obtain ⟨j, hj, hl⟩ := List.getElem_of_mem hm
    obtain ⟨⟨σ, hσ, rfl⟩, τ, hτ, rfl⟩ := segmentAt_cross
      ((List.getElem?_eq_getElem hj).trans (congrArg some hl))
    exact ⟨strand_ne_none T hσ, strand_ne_none T hτ⟩
  rw [← crossingSum_eq_sub, h₁]
  have h₃ : ∑ i, ∑ j, ((m i % 2 : ℕ) : ℤ) * ((m j % 2 : ℕ) : ℤ) *
      crossingSum (fun a b => a = some j ∧ b = some i) T.layers = cableWrithe T.layers m := by
    rw [Finset.sum_comm, ← h₂]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [two_mul, Finset.mul_sum]
  refine (congrArg₂ (· + ·) h₂ h₃).symm.trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, two_mul_linkingNumber_eq, mul_add]

/-- **The framing number of the cable in space** is minus the writhe of the cable of a diagram with
the opposite linking numbers and framings, such as a diagram of the mirror image. -/
theorem crossingCount_sub_eq_neg_framingNumber (T : FramedTangle r [] [])
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (Θ : Knot.Tube K)
    (h₁ : ∀ i, T.framing i = -(Θ.corePair i).linkingNumber 0 1)
    (h₂ : ∀ i j, i ≠ j → T.linkingNumber i j = -K.linkingNumber i j) (m : Fin r → ℕ) :
    (crossingCount 1 (cabledDiagram T.layers m) : ℤ) -
        crossingCount (-1) (cabledDiagram T.layers m) =
      -Lasagna.GlTwo.framingNumber (framedCable Θ m) := by
  rw [crossingCount_sub_cabledDiagram,
    FurtherNotions.KirbyColour.framingNumber_framedCable Θ (fun _ => rfl) m]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    rw [Knot.Link.linkingMatrix_apply_self, FramedTangle.linkingNumber, if_pos rfl, h₁]
    ring
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ h, h₂ i j h, Knot.Link.sphereLinkingNumber_toSphere]
    ring

end RefinedNotions
