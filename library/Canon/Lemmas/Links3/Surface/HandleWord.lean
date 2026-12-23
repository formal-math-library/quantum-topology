import Canon.Published3.Surface.HandleWord
import Canon.Lemmas.Links3.Surface.BoundaryAut

/-!
# Loops around consecutive handles

The loop around some consecutive handles is the product of the loops around the single handles, and
the loop around all handles is the boundary. A homomorphism is evaluated at such a loop through its
values at the generators of these handles.
-/

namespace Published3

open commutatorElement

variable {g : ℕ}

/-- A sorted list is cut at `q`. -/
private theorem filter_append {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) (l : List (Fin g))
    (hl : l.Pairwise (· < ·)) :
    (l.filter fun i => p ≤ i.val ∧ i.val < q) ++ (l.filter fun i => q ≤ i.val ∧ i.val < r) =
      l.filter fun i => p ≤ i.val ∧ i.val < r := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    have ih := ih h2
    rcases lt_or_ge i.val q with hi | hi
    · rw [List.filter_cons, List.filter_cons_of_neg (a := i) (by simp; omega),
        List.filter_cons, ← ih]
      by_cases hp : p ≤ i.val
      · rw [if_pos (by simp; omega), if_pos (by simp; omega), List.cons_append]
      · rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    · have h3 (s : List (Fin g)) (hs : ∀ j ∈ s, q ≤ j.val) :
          (s.filter fun j => p ≤ j.val ∧ j.val < q) = [] ∧
          (s.filter fun i => q ≤ i.val ∧ i.val < r) = s.filter fun i => p ≤ i.val ∧ i.val < r :=
        ⟨List.filter_eq_nil_iff.2 fun j hj => by simpa using fun _ => hs j hj,
          List.filter_congr fun j hj => by simp [hs j hj, h.trans (hs j hj)]⟩
      obtain ⟨h4, h5⟩ :=
        h3 (i :: l) (List.forall_mem_cons.2 ⟨hi, fun j hj => hi.trans (h1 j hj).le⟩)
      rw [h4, List.nil_append, h5]

/-- Loops around neighbouring blocks of handles are multiplied. -/
theorem handleWord_mul {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) :
    handleWord g p q * handleWord g q r = handleWord g p r := by
  rw [handleWord, handleWord, handleWord,
    ← filter_append h h' _ (List.pairwise_lt_finRange g), List.map_append, List.prod_append]

/-- The loop around all handles is the boundary. -/
theorem handleWord_zero_self : handleWord g 0 g = FreeGroup.mk (FlatConnection.surfaceWord g) := by
  rw [mk_surfaceWord, List.ofFn_eq_map, handleWord, List.filter_eq_self.2 fun i _ => by simp]

/-- The loop around a single handle. -/
theorem handleWord_succ (i : Fin g) :
    handleWord g i (i.val + 1) = ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆ := by
  have h : ((List.finRange g).filter fun j => i.val ≤ j.val ∧ j.val < i.val + 1) = [i] := by
    have h1 : (fun j : Fin g => decide (i.val ≤ j.val ∧ j.val < i.val + 1)) =
        fun j => decide (j = i) := by
      funext j
      simp only [decide_eq_decide, Fin.ext_iff]
      omega
    rw [h1, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange i),
      List.replicate_one]
  rw [handleWord, h, List.map_singleton, List.prod_singleton]

/-- Without handles there is no loop. -/
theorem handleWord_of_le {p q : ℕ} (h : q ≤ p) : handleWord g p q = 1 := by
  rw [handleWord, List.filter_eq_nil_iff.2 fun i _ => by simp; omega, List.map_nil, List.prod_nil]

/-- The value of a homomorphism at the loop around some handles. -/
theorem map_handleWord {G : Type*} [Group G] (φ ψ : FreeGroup (Fin g × Fin 2) →* G) {p q : ℕ}
    (h : ∀ i : Fin g, p ≤ i → i < q → ∀ s, φ (FreeGroup.of (i, s)) = ψ (FreeGroup.of (i, s))) :
    φ (handleWord g p q) = ψ (handleWord g p q) := by
  rw [handleWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have h1 := (List.mem_filter.1 hi).2
  simp only [decide_eq_true_eq] at h1
  simp only [Function.comp_apply, map_commutatorElement, h i h1.1 h1.2]

/-- The loop around some handles is homologous to zero. -/
theorem abelianization_handleWord (g p q : ℕ) : Abelianization.of (handleWord g p q) = 1 := by
  rw [handleWord, map_list_prod, List.map_map]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact mul_comm _ _

end Published3
