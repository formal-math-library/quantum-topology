/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.BandTrace
import Canon.Lemmas.MarkedSurface.BandGraph.BandValue
import Canon.Lemmas.MarkedSurface.SnakeGraph.GoodMatchingsSum
import Canon.Lemmas.Surface.TriangulationOfSides

/-!
# The value of a band graph as a sum over signs at the crossings

With monomial weights of all labels and square roots of the cross ratios, the value of the band
graph of a closed path is the trace of the product of its turn matrices, so the sum over signs at
the crossings of the products of their entries.

## Main results

* `MarkedSurface.CrossingPath.bandValue_eq_sum_turnMatrix`
-/

open Cluster.Farey
open scoped Classical

noncomputable section

namespace Cluster.Farey

variable {D A R : Type*} [CommGroup A] [CommRing R] {φ : A →* R} {rot glue : D → D} {ζ : D → A}

/-- A strip through a sequence of darts: its end, its darts and its turn matrices. -/
theorem strip_ofFn (m : ℕ) (e : ℕ → D) (b : ℕ → Bool)
    (h : ∀ k < m, stripNext rot glue (e k) (b k) = e (k + 1)) :
    stripEnd rot glue (e 0) (List.ofFn fun k : Fin m => b k) = e m ∧
      (stripDarts rot glue (e 0) (List.ofFn fun k : Fin m => b k)).take m =
        List.ofFn (fun k : Fin m => e k) ∧
      turnMatrices φ rot glue ζ (e 0) (List.ofFn fun k : Fin m => b k) =
        List.ofFn fun k : Fin m => turnMatrix φ (ζ (e (k + 1))) (b k) := by
  induction m generalizing e b with
  | zero => simp [stripEnd, turnMatrices]
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun k => e (k + 1)) (fun k => b (k + 1)) fun k hk => h _ (by omega)
    simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, stripEnd, stripDarts, turnMatrices,
      List.take_succ_cons, h 0 (by omega)]
    exact ⟨h₁, by rw [h₂], by rw [h₃]⟩

end Cluster.Farey

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E}

/-- The path with all labels taken as arcs. -/
def allArcs {d : ℕ} (c : CrossingPath side d) :
    CrossingPath (fun f k => (Sum.inl (side f k) : (ι ⊕ E) ⊕ Empty)) d where
  exists_triangulation := by
    obtain ⟨T, hT⟩ := c.exists_triangulation
    have := T.finite_faces
    refine Surface.exists_idealTriangulation_side ?_ fun p q r h h' =>
      T.side_le_two p q r (by simpa only [hT] using Sum.inl_injective h)
        (by simpa only [hT] using Sum.inl_injective h')
    rintro (e | e)
    · obtain ⟨f, k, h⟩ := T.side_surjective e
      exact ⟨f, k, congrArg Sum.inl (by simpa only [hT] using h)⟩
    · exact e.elim
  face := c.face
  exit := c.exit
  entry := c.entry
  label j := Sum.inl (c.label j)
  side_exit j := congrArg Sum.inl (c.side_exit j)
  side_entry j := congrArg Sum.inl (c.side_entry j)
  exit_ne_entry := c.exit_ne_entry
  entry_ne_exit := c.entry_ne_exit

/-- The good matchings with all labels weighted add up to the sum of the band. -/
theorem sum_prod_goodMatchings {R : Type*} [CommSemiring R] {d : ℕ} (c : CrossingPath side d)
    (hc : c.IsClosed) (hd : 0 < d) {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (w : ι ⊕ E → R) :
    ∑ Q ∈ c.goodMatchings, ∏ e ∈ Q, w (c.edgeLabel e) =
      w (c.cutLabel hd) * bandSum (fun a => (a.1, a.2 + 1)) glue (fun a => w (side a.1 a.2))
        (fun _ => 1) (glue (c.exitDart ⟨0, hd⟩)) (c.turnBits ++ [c.closingTurn hd]) := by
  obtain ⟨Pmin, hmin, -⟩ := c.allArcs.existsUnique_isMinimalMatching hd
  choose! J hJ using fun Q (hQ : Q ∈ c.allArcs.goodMatchings) =>
    (c.allArcs.existsUnique_isHeightSet hmin (Finset.mem_filter.1
      (Finset.mem_filter.1 hQ).1).2).exists
  have h := c.allArcs.sum_goodMatchings_eq_bandSum w (fun _ => 1) hc hd hglue hmin J hJ
  have hlabel : ∀ e : c.SnakeEdge, Sum.elim w (fun _ => 1) (c.allArcs.edgeLabel e) =
      w (c.edgeLabel e) := fun e => by
    obtain ⟨⟨j, k⟩, he⟩ := e
    fin_cases k <;> rfl
  simp only [Finset.prod_const_one, one_mul, matchingWeight, Sum.elim_inl] at h
  refine (Finset.sum_congr rfl fun Q _ => Finset.prod_congr rfl fun e _ => (hlabel e).symm).trans ?_
  exact h.trans rfl

open Fin.NatCast in
/-- **The value of a band graph is a sum over signs at the crossings.** -/
theorem bandValue_eq_sum_turnMatrix {A K : Type*} [CommGroup A] [Field K] {n : ℕ}
    (c : CrossingPath side (n + 1)) (hc : c.IsClosed) {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (φ : A →* K) (u : ι ⊕ E → A)
    (hA : Function.Injective fun a : A => a ^ 2)
    (hu : ∀ a, u (side (glue a).1 (glue a).2) = u (side a.1 a.2)) (ζ : F × Fin 3 → A)
    (hζ : ∀ a, ζ (glue a) ^ 2 * (u (side a.1 (a.2 + 2)) * u (side (glue a).1 ((glue a).2 + 2))) =
      u (side a.1 (a.2 + 1)) * u (side (glue a).1 ((glue a).2 + 1))) :
    c.bandValue (fun l => φ (u l)) = ∑ σ : Fin (n + 1) → Fin 2, ∏ j,
      turnMatrix φ (ζ (c.entryDart j)) (decide (c.exit j ≠ c.entry (j - 1) + 1))
        (σ j) (σ (j - 1)) := by
  set rot : F × Fin 3 → F × Fin 3 := fun a => (a.1, a.2 + 1) with hrot
  let t : Fin (n + 1) → Bool := fun j => decide (c.exit j ≠ c.entry (j - 1) + 1)
  -- the darts and turns round the band
  let e : ℕ → F × Fin 3 := fun k => c.entryDart (k : Fin (n + 1))
  let b : ℕ → Bool := fun k => t ((k + 1 : ℕ) : Fin (n + 1))
  have hturn : ∀ j : Fin (n + 1), stripNext rot glue (c.entryDart (j - 1)) (t j) =
      c.entryDart j := fun j => by
    have hface : c.face (j - 1).succ = c.face j.castSucc := by
      induction j using Fin.cases with
      | zero =>
        rw [show ((0 : Fin (n + 1)) - 1).succ = Fin.last (n + 1) from Fin.ext (by simp)]
        exact hc.2.1.symm
      | succ j => exact congrArg c.face (Fin.ext (by simp [Fin.coe_sub_one]))
    have hne : c.entry (j - 1) ≠ c.exit j := by
      induction j using Fin.cases with
      | zero =>
        exact hc.2.2 _ _ (by simp) rfl
      | succ j => exact c.entry_ne_exit _ _ (by simp [Fin.coe_sub_one])
    rw [← hglue j, stripNext]
    congr 1
    simp only [entryDart, exitDart, hrot, hface, t]
    have key : ∀ a a' : Fin 3, a' ≠ a →
        (bif decide (a ≠ a' + 1) then a' + 1 + 1 else a' + 1) = a := by decide
    have hk := key _ _ hne
    cases hb : decide (c.exit j ≠ c.entry (j - 1) + 1) <;>
      simp only [hb, cond_true, cond_false] at hk ⊢ <;> rw [hk]
  obtain ⟨hend, hdarts, hmat⟩ := strip_ofFn (φ := φ) (ζ := ζ) (rot := rot) (glue := glue) (n + 1)
    e b fun k _ => by
      show stripNext rot glue (c.entryDart ((k : ℕ) : Fin (n + 1)))
        (t ((k + 1 : ℕ) : Fin (n + 1))) = c.entryDart ((k + 1 : ℕ) : Fin (n + 1))
      have := hturn ((k + 1 : ℕ) : Fin (n + 1))
      rwa [Nat.cast_succ, add_sub_cancel_right, ← Nat.cast_succ] at this
  have hlist : c.turnBits ++ [c.closingTurn n.succ_pos] =
      List.ofFn fun k : Fin (n + 1) => b k := by
    rw [List.ofFn_succ', List.concat_eq_append]
    refine congrArg₂ (· ++ [·]) (congrArg List.ofFn (funext fun k => ?_)) ?_
    · have hk : ((k.castSucc : ℕ) + 1) < n + 1 := by simp
      show decide _ = t _
      simp only [t]
      rw [show (((k.castSucc : ℕ) + 1 : ℕ) : Fin (n + 1)) = k.succ from Fin.ext (by simp),
        show k.succ - 1 = k.castSucc from Fin.ext (by simp [Fin.coe_sub_one])]
      rfl
    · show decide _ = t _
      simp only [t, Fin.val_last, Nat.cast_succ]
      rw [show ((n : Fin (n + 1)) + 1 : Fin (n + 1)) = 0 from
          Fin.ext (by simp),
        show (0 : Fin (n + 1)) - 1 = Fin.last n from Fin.ext (by simp)]
      rfl
  have he₀ : glue (c.exitDart ⟨0, n.succ_pos⟩) = e 0 := by
    rw [hglue]
    exact congrArg c.entryDart (Fin.ext (by simp))
  have hperiod : e (n + 1) = e 0 := by simp [e]
  have hsum := c.sum_prod_goodMatchings hc n.succ_pos hglue fun l => φ (u l)
  beta_reduce at hsum
  rw [bandValue, dif_pos n.succ_pos, hsum, hlist, he₀,
    bandSum_eq_mul_trace (φ := φ) hA (fun a => by simp [hrot, add_assoc]) (ξ := fun a =>
      u (side a.1 a.2)) (ζ := ζ) hu (fun a => by simpa [hrot, add_assoc] using hζ a) _ _
      (hend.trans hperiod), List.length_ofFn, hdarts, hmat, trace_prod_reverse_ofFn,
    List.map_ofFn, List.prod_ofFn]
  have hprod : φ (∏ k : Fin (n + 1), u (side (e k).1 (e k).2)) =
      ∏ j, φ (u (Sum.inl (c.label j))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [e, entryDart, c.side_entry j]
  have hne : ∀ a, φ a ≠ 0 := fun a => (Group.isUnit a).map φ |>.ne_zero
  simp only [Function.comp_def] at *
  rw [hprod, ← mul_assoc, mul_div_assoc, mul_comm (φ (u (c.cutLabel n.succ_pos)) * _), div_mul_eq_mul_div,
    mul_div_assoc, div_self, mul_one]
  · rw [← (Equiv.arrowCongr (Equiv.addRight (-1 : Fin (n + 1))) (Equiv.refl (Fin 2))).sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp (Equiv.addRight (-1 : Fin (n + 1)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [e, b, t, sub_eq_add_neg, add_assoc]
  · exact mul_ne_zero (hne _) (Finset.prod_ne_zero_iff.2 fun j _ => hne _)

end MarkedSurface.CrossingPath

end
