/-
The parts with a given number of loops of a series and of its logarithm.
-/
import Canon.Jacobi.LoopPart
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.WheelGraph
import Canon.Lemmas.Kontsevich.Slice.OneTerm
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.RingTheory.GradedCompletionLogIdeal

/-!
# The loop parts of the logarithm

A product of open diagrams of positive degree is not connected, so the loop parts of the
logarithm of a series with constant term `1` are those of the series.

## Main results

* `SkeinStructure.LoopExpansion.loopComponent_mul_eq_zero`: the loop components kill products.
* `SkeinStructure.LoopExpansion.component_loopPart_log`: the loop parts of the logarithm.
* `SkeinStructure.LoopExpansion.loopComponent_component_wheelsElement`: those of the wheels
  element.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

/-- A diagram of positive degree has a vertex. -/
theorem nonempty_of_degree_pos {S : Type} (D : TangleDiagram S) (h : 0 < D.degree) :
    Nonempty (D.V ⊕ D.L) := by
  rw [← Fintype.card_pos_iff, Fintype.card_sum]
  rw [TangleDiagram.degree] at h
  omega

/-- The union of two diagrams of positive degree is not connected. -/
theorem not_connected_unionAt {D E : TangleDiagram Unit} (hD : 0 < D.degree) (hE : 0 < E.degree) :
    ¬(unionAt () D E).graph.Connected := fun h => by
  obtain ⟨a⟩ := nonempty_of_degree_pos D hD
  obtain ⟨b⟩ := nonempty_of_degree_pos E hE
  obtain ⟨c, hc, -⟩ := Kontsevich.linked_sum_inl
    (h.2 (Sum.map Sum.inl Sum.inl a) (Sum.map Sum.inr Sum.inr b))
  rcases b with v | l <;> rcases c with v' | l' <;>
    simp only [Sum.map_inl, Sum.map_inr] at hc <;> cases hc

variable (k : Type*) [CommRing k]

/-- The loop components kill the products of two series of positive degree. -/
theorem loopComponent_mul_eq_zero [Invertible (2 : k)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) {x y : OpenSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) p)
    (hy : y ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) q) :
    loopComponent k n (x * y) = 0 := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
  · rintro _ ⟨D, hD, rfl⟩
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hy
    · rintro _ ⟨E, hE, rfl⟩
      rw [OpenSpace.of_mul_of, loopComponent_of, if_neg]
      exact fun h => not_connected_unionAt (hp.trans_eq hD.symm) (hq.trans_eq hE.symm) h.1
    · rw [mul_zero, map_zero]
    · rw [mul_add, map_add, ha, hb, add_zero]
    · rw [mul_smul_comm, map_smul, ha, smul_zero]
  · rw [zero_mul, map_zero]
  · rw [add_mul, map_add, ha, hb, add_zero]
  · rw [smul_mul_assoc, map_smul, ha, smul_zero]

variable {k} [Invertible (2 : k)]

/-- The loop components kill the higher powers of a series without constant term. -/
theorem loopComponent_component_pow_eq_zero (n : ℕ)
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hx : GradedCompletion.component _ 0 x = 0) (j d : ℕ) :
    loopComponent k n (GradedCompletion.component _ d (x ^ (j + 2))) = 0 := by
  rw [pow_succ, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases Nat.eq_zero_or_pos p.2 with h2 | h2
  · rw [h2, hx, mul_zero, map_zero]
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · have h0 : GradedCompletion.component _ 0 (x ^ (j + 1)) = 0 := by
      rw [pow_succ, GradedCompletion.component_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [show q.2 = 0 by have := Finset.mem_antidiagonal.1 hq; omega, hx, mul_zero]
    rw [h1, h0, zero_mul, map_zero]
  · exact loopComponent_mul_eq_zero k h1 h2 n (GradedCompletion.component_mem _ _)
      (GradedCompletion.component_mem _ _)

variable [Algebra ℚ k] in
/-- **The loop parts of the logarithm** of a series with constant term `1` are, in positive
degree, those of the series. -/
theorem component_loopPart_log (n : ℕ)
    {g : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hg : GradedCompletion.component _ 0 g = 1) {d : ℕ} (hd : 0 < d) :
    GradedCompletion.component _ d (loopPart k n (GradedCompletion.log g)) =
      loopComponent k n (GradedCompletion.component _ d g) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [loopPart, GradedCompletion.component_mapL, GradedCompletion.component_log,
    Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero fun j _ => ?_, zero_add]
  · rw [pow_zero, Nat.cast_zero, zero_add, div_one, map_one, one_smul, zero_add, pow_one,
      GradedCompletion.component_sub_one hg, if_neg (Nat.succ_ne_zero d)]
  · rw [map_smul, loopComponent_component_pow_eq_zero n (by
      rw [GradedCompletion.component_sub_one hg, if_pos rfl]) j, smul_zero]

/-- The loop parts of the wheels element: one loop, the wheels with the modified Bernoulli
numbers. -/
theorem loopComponent_component_wheelsElement (k : Type*) [Field k] [CharZero k] (n : ℕ) {d : ℕ}
    (hd : 0 < d) :
    loopComponent k n (GradedCompletion.component _ d (wheelsElement k)) =
      if n = 1 then algebraMap ℚ k (modifiedBernoulli d) • wheel k d else 0 := by
  set P : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
    ⟨PowerSeries.mk fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m, fun m => by
      rw [PowerSeries.coeff_mk]
      exact Submodule.smul_mem _ _ (wheel_mem_degreePart k m)⟩ with hP
  have hcomp : ∀ m, GradedCompletion.component _ m P =
      algebraMap ℚ k (modifiedBernoulli m) • wheel k m := fun m => by
    exact PowerSeries.coeff_mk m fun m => algebraMap ℚ k (modifiedBernoulli m) • wheel k m
  have h0 : GradedCompletion.component _ 0 P = 0 := by
    rw [hcomp, modifiedBernoulli_zero, map_zero, zero_smul]
  rw [← component_loopPart_log n (g := wheelsElement k) (GradedCompletion.component_zero_exp _) hd,
    show wheelsElement k = GradedCompletion.exp P from rfl, GradedCompletion.log_exp h0, loopPart,
    GradedCompletion.component_mapL, hcomp, map_smul, wheel, loopComponent_of]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hiff : (wheelDiagram (d + 1)).HasLoopDegree n ↔ n = 1 := by
    refine ⟨fun h => ?_, fun h => ⟨wheelGraph_connected d, ?_⟩⟩
    · have h2 := h.2
      change Fintype.card (Fin (d + 1)) + 2 = Fintype.card (Fin (d + 1)) + 2 * n at h2
      omega
    · change Fintype.card (Fin (d + 1)) + 2 = Fintype.card (Fin (d + 1)) + 2 * n
      omega
  simp only [hiff]
  split_ifs
  · rfl
  · rw [smul_zero]

end SkeinStructure.LoopExpansion

end
