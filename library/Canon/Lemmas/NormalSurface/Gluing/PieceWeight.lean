/-
The weight of a surface with piece coordinates is bounded by the number of its pieces.
-/
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Canon.Lemmas.NormalSurface.GluingPieces
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Weight and number of pieces

A piece of one of the ten types meets each edge of its tetrahedron in at most two points: a disc
in at most one, an octagon in at most two.  So a surface with piece coordinates `x` has weight at
most `12 * ∑ x`, each of the six edges of a tetrahedron being met at most twice by each piece.
-/

open Set

namespace NormalSurface

/-- An octagon meets every edge in at most two points. -/
theorem IsOctagonOfType.encard_inter_edgeOf_le {π : Equiv.Perm (Fin 4)}
    {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagonOfType π D) {a b : Fin 4} (hab : a ≠ b) :
    (D ∩ edgeOf a b).encard ≤ 2 := by
  obtain ⟨φ, hφ, rfl⟩ := h
  rw [hφ.image_inter_edgeOf, φ.injective.encard_image]
  obtain ⟨i, rfl⟩ := π.surjective a
  obtain ⟨j, rfl⟩ := π.surjective b
  have hij : π i ≠ π j := hab
  -- on an edge the saddle is a polynomial of degree at most two in the coordinate at one end
  obtain ⟨R, hR, hsub⟩ : ∃ R : Set ℝ, R.encard ≤ 2 ∧
      ∀ x ∈ {x | octagonValue π x = 0} ∩ edgeOf (π i) (π j), (x : Fin 4 → ℝ) (π i) ∈ R := by
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have key : ∀ s : ℝ, 5 * s ^ 2 - 5 * s + 1 = 0 ∨ 2 * s - 1 = 0 →
        s = (5 - √5) / 10 ∨ s = (5 + √5) / 10 ∨ s = 1 / 2 := by
      rintro s (h | h)
      · have hq : (s - (5 - √5) / 10) * (s - (5 + √5) / 10) = 0 := by linarith
        rcases mul_eq_zero.1 hq with e | e
        · exact Or.inl (sub_eq_zero.1 e)
        · exact Or.inr (Or.inl (sub_eq_zero.1 e))
      · exact Or.inr (Or.inr (by linarith))
    by_cases hd : i.val / 2 = j.val / 2
    · refine ⟨{(5 - √5) / 10, (5 + √5) / 10},
        (encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num), fun x ⟨hx, hxe⟩ => ?_⟩
      rw [mem_ofPred_eq, eq_edgePoint_of_mem hij hxe] at hx
      simp only [octagonValue, edgePoint_apply] at hx
      set s := (x : Fin 4 → ℝ) (π i)
      have hq : 5 * s ^ 2 - 5 * s + 1 = 0 := by
        fin_cases i <;> fin_cases j <;> simp [π.injective.eq_iff] at hx hij hd ⊢ <;> linarith
      have hq' : (s - (5 - √5) / 10) * (s - (5 + √5) / 10) = 0 := by linarith
      exact (mul_eq_zero.1 hq').imp sub_eq_zero.1 sub_eq_zero.1
    · refine ⟨{1 / 2}, by simp, fun x ⟨hx, hxe⟩ => ?_⟩
      rw [mem_ofPred_eq, eq_edgePoint_of_mem hij hxe] at hx
      simp only [octagonValue, edgePoint_apply] at hx
      set s := (x : Fin 4 → ℝ) (π i)
      have hq : 2 * s - 1 = 0 := by
        fin_cases i <;> fin_cases j <;> simp [π.injective.eq_iff] at hx hij hd ⊢ <;> linarith
      exact mem_singleton_iff.2 (by linarith)
  have hinj : InjOn (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) (π i))
      ({x | octagonValue π x = 0} ∩ edgeOf (π i) (π j)) := fun x hx y hy hxy => by
    rw [eq_edgePoint_of_mem hij hx.2, eq_edgePoint_of_mem hij hy.2]
    simp only [show (x : Fin 4 → ℝ) (π i) = (y : Fin 4 → ℝ) (π i) from hxy]
  rw [← hinj.encard_image]
  exact (encard_le_encard (image_subset_iff.2 hsub)).trans hR

/-- A piece of one of the ten types meets an edge at most twice. -/
theorem encard_inter_edgeOf_le_two {k : Fin 10} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsPieceOfType k D) {a b : Fin 4} (hab : a ≠ b) : (D ∩ edgeOf a b).encard ≤ 2 := by
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (by norm_num) from rfl, isPieceOfType_disc] at h
    have hD : IsNormalDisc D := h.isNormalDisc
      (by fin_cases k <;> simp [separatedCorners]) (by fin_cases k <;> decide)
    exact (encard_le_one_iff_subsingleton.2 (hD.inter_edgeOf_subsingleton hab)).trans one_le_two
  | right k =>
    rw [isPieceOfType_octagon] at h
    exact h.encard_inter_edgeOf_le hab

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- A surface with piece coordinates `x` has weight at most `12 * ∑ x`. -/
theorem surfaceWeight_le_of_hasPieceCoordinates {S : Set g.space} {x : Fin n × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) : g.surfaceWeight S ≤ ((12 * ∑ i, x i : ℕ) : ℕ∞) := by
  classical
  choose D hD hdisj hpart using h
  set E : Finset (Finset (Fin 4)) := Finset.univ.filter fun F => F.card = 2 with hE
  let pts (t : Fin n) (F : Finset (Fin 4)) (p : Σ k : Fin 10, Fin (x (t, k))) : Set g.space :=
    (fun y => Quot.mk g.Glued ⟨t, y⟩) '' (D t p ∩ {y | ∀ i ∉ F, (y : Fin 4 → ℝ) i = 0})
  have hcover : (S ∩ ⋃ (t : Fin n) (F : Finset (Fin 4)) (_ : F.card = 2), g.simplexSet t F) ⊆
      ⋃ q ∈ (Finset.univ ×ˢ E).sigma fun q =>
          (Finset.univ : Finset (Σ k : Fin 10, Fin (x (q.1, k)))),
        pts q.1.1 q.1.2 q.2 := by
    rintro z ⟨hz, hz'⟩
    simp only [mem_iUnion, simplexSet] at hz'
    obtain ⟨t, F, hF, y, hy, rfl⟩ := hz'
    have hy' : y ∈ g.tetrahedronPart t S := hz
    rw [hpart t, mem_iUnion] at hy'
    obtain ⟨p, hp⟩ := hy'
    simp only [mem_iUnion]
    exact ⟨⟨(t, F), p⟩, by simp [hE, hF], y, ⟨hp, hy⟩, rfl⟩
  refine ((encard_le_encard hcover).trans (Finset.set_encard_biUnion_le _ _)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun q hq => ?_).trans ?_
  · simp only [Finset.mem_sigma, Finset.mem_product, hE, Finset.mem_filter] at hq
    obtain ⟨a, b, hab, hF⟩ := Finset.card_eq_two.1 hq.1.2.2
    refine (encard_image_le _ _).trans ((encard_le_encard (t := D q.1.1 q.2 ∩ edgeOf a b)
      fun y hy => ?_).trans (encard_inter_edgeOf_le_two (hD _ q.2) hab))
    exact ⟨hy.1, fun i hia hib => hy.2 i (by simp [hF, hia, hib])⟩
  · have hcard : E.card = 6 := by rw [hE]; decide
    simp [Fintype.sum_prod_type, hcard, Finset.sum_product, Finset.mul_sum,
      Finset.sum_mul]
    exact (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring).le

end TetrahedralGluing
