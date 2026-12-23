import Canon.Lemmas.ToricCode.Peierls
import Canon.Lemmas.ToricCode.Torus

/-!
# Decoding a history of noisy syndromes

A history of `T` rounds is a graph with `T + 1` layers of the spatial graph: a qubit error of
round `k` is an edge in layer `k` and a wrong measurement of round `k` is an edge from layer `k`
to layer `k + 1`.  A chain without boundary projects to one of the spatial graph.  On the torus
this gives the threshold bound for minimum-weight decoding of the history.
-/

open Finset

namespace EdgeTrail

variable {V ι : Type*} {T : ℕ} (s t : ι → V)

/-- The first endpoint of an edge of the history graph. -/
def histSrc : ι × Fin T ⊕ V × Fin T → V × Fin (T + 1)
  | .inl (e, k) => (s e, k.castSucc)
  | .inr (v, k) => (v, k.castSucc)

/-- The second endpoint of an edge of the history graph. -/
def histTgt : ι × Fin T ⊕ V × Fin T → V × Fin (T + 1)
  | .inl (e, k) => (t e, k.castSucc)
  | .inr (v, k) => (v, k.succ)

variable [DecidableEq V] [Fintype V] [Fintype ι] {s t}

/-- The projection of a history chain to space: the accumulated qubit errors. -/
def proj (z : ι × Fin T ⊕ V × Fin T → ZMod 2) (e : ι) : ZMod 2 := ∑ k, z (.inl (e, k))

/-- The boundary of the projection is the sum of the boundaries over the layers. -/
theorem boundary_proj (z : ι × Fin T ⊕ V × Fin T → ZMod 2) (v : V) :
    boundary s t (proj z) v = ∑ u, boundary (histSrc s) (histTgt t) z (v, u) := by
  simp only [boundary, Fintype.sum_sum_type, Fintype.sum_prod_type, histSrc, histTgt,
    Prod.mk.injEq, ite_and, sum_add_distrib, proj, sum_mul]
  have h2 : ∀ (w : V) (k : Fin T), ∑ u : Fin (T + 1), z (.inr (w, k)) *
      ((if w = v then if k.castSucc = u then 1 else 0 else 0) +
        if w = v then if k.succ = u then 1 else 0 else 0) = 0 := by
    intro w k
    split_ifs <;> simp [← mul_sum, sum_add_distrib, CharTwo.add_self_eq_zero]
  rw [sum_comm (γ := Fin (T + 1)) (s := univ) (t := (univ : Finset ι))]
  conv_rhs =>
    arg 2
    rw [sum_comm]
    arg 2
    intro w
    rw [sum_comm]
  simp only [h2, sum_const_zero, add_zero]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [mul_add, sum_add_distrib]

/-- A history chain without boundary projects to a chain without boundary. -/
theorem boundary_proj_eq_zero {z : ι × Fin T ⊕ V × Fin T → ZMod 2}
    (hz : ∀ x, boundary (histSrc s) (histTgt t) z x = 0) (v : V) :
    boundary s t (proj z) v = 0 := by
  rw [boundary_proj, sum_eq_zero fun u _ => hz _]

/-- With at most `D` edges at a vertex in space there are at most `D + 2` in the history. -/
theorem card_incident_hist_le [DecidableEq ι] {D : ℕ}
    (hD : ∀ v, #{e : ι | s e = v ∨ t e = v} ≤ D) (x : V × Fin (T + 1)) :
    #{y : ι × Fin T ⊕ V × Fin T | histSrc s y = x ∨ histTgt t y = x} ≤ D + 2 := by
  rw [← card_toLeft_add_card_toRight]
  refine add_le_add ((card_le_card_of_injOn Prod.fst ?_ ?_).trans (hD x.1)) ?_
  · intro y hy
    simp only [coe_filter, mem_toLeft, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_univ, true_and,
      histSrc, histTgt, Prod.ext_iff] at hy ⊢
    tauto
  · intro y hy y' hy' h
    simp only [mem_toLeft, mem_coe, mem_filter, mem_univ, true_and, histSrc, histTgt,
      Prod.ext_iff] at hy hy'
    have h1 : y.2.castSucc = x.2 := by tauto
    have h2 : y'.2.castSucc = x.2 := by tauto
    exact Prod.ext h (Fin.castSucc_injective T (h1.trans h2.symm))
  · have hsub : toRight {y : ι × Fin T ⊕ V × Fin T | histSrc s y = x ∨ histTgt t y = x} ⊆
        (univ.filter fun y : V × Fin T => (y.1, y.2.castSucc) = x) ∪
          univ.filter fun y : V × Fin T => (y.1, y.2.succ) = x := by
      intro y hy
      rw [mem_toRight, mem_filter] at hy
      simpa [histSrc, histTgt] using hy.2
    refine ((card_le_card hsub).trans (card_union_le _ _)).trans
      ((add_le_add ?_ ?_).trans_eq (one_add_one_eq_two (R := ℕ))) <;>
      refine card_le_one.mpr fun a ha b hb => ?_
    · simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [← hb, Prod.mk.injEq] at ha
      exact Prod.ext ha.1 (Fin.castSucc_injective T ha.2)
    · simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [← hb, Prod.mk.injEq] at ha
      exact Prod.ext ha.1 (Fin.succ_injective T ha.2)

end EdgeTrail

namespace TorusChain

open EdgeTrail

/-- The edges of the history graph of `T` rounds on the torus. -/
abbrev History (L T : ℕ) := Edge L × Fin T ⊕ Site L × Fin T

variable {L T : ℕ} [NeZero L]

/-- The minimum-weight decoder fails with small probability: if for every edge set in `P` some
chain of least weight with the same boundary differs from it by a history cycle that does not
project to a boundary of faces, then the probability of `P` is at most
`L ^ 2 * (T + 1) * r ^ L / (1 - r)` with `r = 12 * √p`. -/
theorem sum_chainWeight_le_of_minWeight {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hr : 12 * Real.sqrt p < 1) (P : Finset (Finset (History L T)))
    (hP : ∀ E ∈ P, ∃ C : Finset (History L T),
      IsCycle (histSrc src) (histTgt tgt) (symmDiff E C) ∧
      (∀ Z, IsCycle (histSrc src) (histTgt tgt) Z → C.card ≤ #(symmDiff C Z)) ∧
      ¬ ∃ x, faceBoundary x = proj (chain (symmDiff E C))) :
    ∑ E ∈ P, chainWeight p E ≤
      (L : ℝ) ^ 2 * (T + 1) * ((12 * Real.sqrt p) ^ L / (1 - 12 * Real.sqrt p)) := by
  have key : ∀ E ∈ P, ∃ v, ∃ l : List (History L T),
      IsWalk (histSrc src) (histTgt tgt) v l v ∧ l.Nodup ∧ L ≤ l.length ∧
      l.toFinset.card ≤ 2 * #(l.toFinset ∩ E) := by
    intro E hE
    obtain ⟨C, hR, hmin, hnot⟩ := hP E hE
    have hwind : ∃ b, ∑ e, proj (chain (symmDiff E C)) e * seam b 0 e ≠ 0 := by
      by_contra h
      push Not at h
      exact hnot (exists_faceBoundary_eq
        (boundary_proj_eq_zero (isCycle_iff_boundary_eq_zero.mp hR)) h)
    obtain ⟨b, hb⟩ := hwind
    let φ : ZMod L → History L T → ZMod 2 := fun c => Sum.elim (fun y => seam b c y.1) fun _ => 0
    have hφ : ∀ (c : ZMod L) (S : Finset (History L T)),
        ∑ y ∈ S, φ c y = ∑ e, proj (chain S) e * seam b c e := fun c S => by
      rw [sum_eq_sum_chain_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [φ, proj, sum_mul]
    have hR1 : ∑ y ∈ symmDiff E C, φ 0 y = 1 := by
      rw [hφ]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1)
        (∑ e, proj (chain (symmDiff E C)) e * seam b 0 e) with h | h
      · exact absurd h hb
      · exact h
    obtain ⟨v, l, hw, hl, hsub, hodd⟩ := hR.exists_odd_closed_trail (φ 0) hR1
    have hcyc := hw.isCycle hl
    refine ⟨v, l, hw, hl, ?_, card_le_two_mul_card_inter hmin hcyc hsub⟩
    have hall : ∀ c, ∑ y ∈ l.toFinset, φ c y = 1 := fun c => by
      rw [hφ, winding_eq (boundary_proj_eq_zero (isCycle_iff_boundary_eq_zero.mp hcyc)), ← hφ,
        hodd]
    have hcov : (univ : Finset (ZMod L)) ⊆
        l.toFinset.image (Sum.elim (fun y => coord b y.1.1) fun y => coord b y.1) := by
      intro c _
      obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hall c]; decide)
      refine mem_image.mpr ⟨y, hy, ?_⟩
      cases y with
      | inl y =>
        simp only [φ, Sum.elim_inl, seam] at hne ⊢
        by_contra hc
        exact hne (if_neg fun hh => hc hh.2)
      | inr y => exact absurd rfl hne
    simpa [List.toFinset_card_of_nodup hl] using (card_le_card hcov).trans card_image_le
  refine (sum_chainWeight_le_of_trail (D := 4 + 2) h0 h1
    (card_incident_hist_le card_incident_le) ?_ P key).trans_eq ?_
  · norm_num
    linarith
  · simp [Fintype.card_prod, ZMod.card]
    ring

end TorusChain
