/-
Path coordinates from the layout of two systems of paths on a set of vertices.
-/
import Canon.Lemmas.QuantumGroup.TypeAStraightening.PathEmbedding
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Layouts of two path systems

The path `l` of a system on a set of vertices has vertices number `0, …, 2 l + 2`; its partial
exponent of index `r` is the sum of the indicators of the vertices number `0, …, r + l + 1`.  When
the second half of each path, starting at the middle vertex, meets no other path of its system
and meets the other system only in first halves, away from the middle, the partial exponents
have path coordinates.  Combinations of the end points are separated from each other, also after
the sums `P l (top) + Q (ρ l) (top)` have been set to zero.
-/

namespace QuantumGroup.ClusterRealisation

open QuantumGroup.TypeAStraightening

variable {V : Type*}

/-- The partial exponent of index `r` of the path `l`, whose vertices are `v l p`. -/
noncomputable def layoutExponent [DecidableEq V] (v : ℕ → ℕ → V) (l : ℕ) (r : ℤ) : V → ℤ :=
  ∑ p ∈ Finset.range (r + l + 2).toNat, Pi.single (v l p) 1

/-- The layout of the second halves of the paths of `vP` among both systems. -/
structure IsHalfLayout (vP vQ : ℕ → ℕ → V) (n : ℕ) : Prop where
  /-- A vertex in the second half of a path is on no other place of the paths of its system. -/
  own : ∀ l p l' p', l < n → l + 1 ≤ p → p ≤ 2 * l + 2 → l' < n → p' ≤ 2 * l' + 2 →
    vP l' p' = vP l p → l' = l ∧ p' = p
  /-- A vertex in the second half of a path lies on the other system only in first halves, and
  the middle vertex not at all. -/
  cross : ∀ l p j p', l < n → l + 1 ≤ p → p ≤ 2 * l + 2 → j < n → p' ≤ 2 * j + 2 →
    vQ j p' = vP l p → p' ≤ j ∧ l + 1 < p

/-- A layout gives path coordinates. -/
noncomputable def IsHalfLayout.pathCoordinates [DecidableEq V] {vP vQ : ℕ → ℕ → V} {n : ℕ}
    (h : IsHalfLayout vP vQ n) :
    HasPathCoordinates (layoutExponent vP) (layoutExponent vQ) n where
  coord l s := Pi.evalAddMonoidHom (fun _ : V => ℤ) (vP l (l + 1 + s))
  value l s j := ∑ p ∈ Finset.range (j + 1), if vQ j p = vP l (l + 1 + s) then 1 else 0
  apply_left l s hl hs l' r hl' hr := by
    simp only [layoutExponent, Pi.evalAddMonoidHom_apply, Finset.sum_apply, Pi.single_apply,
      eq_comm (a := vP l (l + 1 + s))]
    by_cases hc : l' = l ∧ s ≤ r
    · obtain ⟨rfl, hsr⟩ := hc
      rw [if_pos ⟨rfl, hsr⟩, Finset.sum_eq_single_of_mem (l' + 1 + s)
        (Finset.mem_range.2 (by omega))]
      · simp
      · intro p hp hne
        rw [if_neg]
        intro he
        rw [Finset.mem_range] at hp
        exact hne (h.own l' _ l' p hl (by omega) (by omega) hl' (by omega) he).2
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun p hp => if_neg fun he => hc ?_
      rw [Finset.mem_range] at hp
      obtain ⟨rfl, rfl⟩ := h.own l _ l' p hl (by omega) (by omega) hl' (by omega) he
      exact ⟨rfl, by omega⟩
  apply_right l s hl hs j r hj hr := by
    simp only [layoutExponent, Pi.evalAddMonoidHom_apply, Finset.sum_apply, Pi.single_apply,
      eq_comm (a := vP l (l + 1 + s))]
    refine (Finset.sum_subset (fun p hp => ?_) fun p hp hp' => if_neg fun he => hp' ?_).symm
    · rw [Finset.mem_range] at hp ⊢
      omega
    · rw [Finset.mem_range] at hp ⊢
      have := (h.cross l _ j p hl (by omega) (by omega) hj (by omega) he).1
      omega
  value_zero l j hl hj := Finset.sum_eq_zero fun p hp => if_neg fun he => by
    rw [Finset.mem_range] at hp
    have := (h.cross l _ j p hl (by omega) (by omega) hj (by omega) he).2
    omega

/-- A weight that is positive on the interior vertices of the paths grows along each path. -/
theorem weight_layoutExponent_lt [DecidableEq V] {v : ℕ → ℕ → V} (φ : (V → ℤ) →+ ℤ) {n : ℕ}
    (hφ : ∀ l < n, ∀ p, 1 ≤ p → p ≤ 2 * l + 1 → 0 < φ (Pi.single (v l p) 1))
    {l : ℕ} (hl : l < n) {r r' : ℤ} (hr : r ∈ pathRange l) (hr' : r' ∈ pathRange l)
    (h : r < r') : φ (layoutExponent v l r) < φ (layoutExponent v l r') := by
  simp only [pathRange, Finset.mem_Ico] at hr hr'
  simp only [layoutExponent, map_sum]
  rw [← Finset.sum_range_add_sum_Ico _ (show (r + l + 2).toNat ≤ (r' + l + 2).toNat by omega)]
  refine lt_add_of_pos_right _ (Finset.sum_pos (fun p hp => ?_) ⟨(r + l + 2).toNat, ?_⟩)
  · rw [Finset.mem_Ico] at hp
    exact hφ l hl p (by omega) (by omega)
  · rw [Finset.mem_Ico]
    omega

section Ends

variable {Λ : Type*} [AddCommGroup Λ] {P Q : ℕ → ℤ → Λ} {n : ℕ}

/-- Combinations of end points only depend linearly on their coefficients. -/
theorem pathCombination_zero_left (P : ℕ → ℤ → Λ) (n : ℕ) (u : ℕ → ℤ) :
    pathCombination P n 0 u = ∑ l : Fin n, u l • P l (((l : ℕ) + 1 : ℕ) : ℤ) := by
  simp [pathCombination, Finset.sum_range]

/-- A family of coefficients on a finite chain, as a function on all natural numbers. -/
def chainCoeff (u : Fin n → ℤ) (l : ℕ) : ℤ :=
  if h : l < n then u ⟨l, h⟩ else 0

/-- A combination of end points indexed by the chain is a combination with the coefficients
extended by zero. -/
theorem sum_ends_eq (P : ℕ → ℤ → Λ) (u : Fin n → ℤ) :
    ∑ l : Fin n, u l • P l (((l : ℕ) + 1 : ℕ) : ℤ) = pathCombination P n 0 (chainCoeff u) := by
  rw [pathCombination_zero_left]
  exact Finset.sum_congr rfl fun l _ => by rw [chainCoeff, dif_pos l.isLt]

/-- The subgroup generated by the sums of an end point of `P` and the end point of `Q` paired
with it by `ρ`. -/
def endRelations (P Q : ℕ → ℤ → Λ) (ρ : Equiv.Perm (Fin n)) : AddSubgroup Λ :=
  AddSubgroup.closure (Set.range fun l : Fin n =>
    P l (((l : ℕ) + 1 : ℕ) : ℤ) + Q (ρ l) (((ρ l : ℕ) + 1 : ℕ) : ℤ))

/-- The elements of this subgroup are combinations of end points with paired coefficients. -/
theorem exists_of_mem_endRelations {ρ : Equiv.Perm (Fin n)} {x : Λ}
    (hx : x ∈ endRelations P Q ρ) : ∃ c : Fin n → ℤ, x =
      ∑ l : Fin n, c l • P l (((l : ℕ) + 1 : ℕ) : ℤ) +
        ∑ j : Fin n, c (ρ.symm j) • Q j (((j : ℕ) + 1 : ℕ) : ℤ) := by
  refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
  · rintro - ⟨l, rfl⟩
    refine ⟨Pi.single l 1, ?_⟩
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem (ρ l) (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne (fun h => hj (by rw [← h, Equiv.apply_symm_apply])), zero_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
  · rintro x y - - ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]; abel⟩
  · rintro x - ⟨c, rfl⟩
    exact ⟨-c, by simp [add_comm]⟩

/-- Modulo the paired sums, only combinations of end points vanish. -/
theorem exists_pathCombination_of_mk_eq_zero {ρ : Equiv.Perm (Fin n)} {x : Λ}
    (hx : (x : Λ ⧸ endRelations P Q ρ) = 0) : ∃ u v : ℕ → ℤ,
      x = pathCombination P n 0 u + pathCombination Q n 0 v := by
  obtain ⟨c, rfl⟩ := exists_of_mem_endRelations ((QuotientAddGroup.eq_zero_iff x).1 hx)
  exact ⟨_, _, by rw [sum_ends_eq, sum_ends_eq Q fun j => c (ρ.symm j)]⟩

/-- Combinations of end points with coefficients on both systems are determined by their value. -/
theorem ends_injective (hP : HasPathCoordinates P Q n) (hQ : HasPathCoordinates Q P n)
    {u v : Fin n → ℤ}
    (h : ∑ l : Fin n, u l • P l (((l : ℕ) + 1 : ℕ) : ℤ) +
      ∑ j : Fin n, v j • Q j (((j : ℕ) + 1 : ℕ) : ℤ) = 0) : u = 0 ∧ v = 0 := by
  rw [sum_ends_eq, sum_ends_eq] at h
  obtain ⟨-, hz⟩ := hP.eq_zero hQ h
  constructor <;> funext l
  · simpa [chainCoeff] using (hz l l.isLt).1
  · simpa [chainCoeff] using (hz l l.isLt).2

/-- Modulo the paired sums the end points of `P` are still independent. -/
theorem mk_ends_injective (hP : HasPathCoordinates P Q n) (hQ : HasPathCoordinates Q P n)
    (ρ : Equiv.Perm (Fin n)) {u u' : Fin n → ℤ}
    (h : ((∑ l : Fin n, u l • P l (((l : ℕ) + 1 : ℕ) : ℤ) : Λ) : Λ ⧸ endRelations P Q ρ) =
      (∑ l : Fin n, u' l • P l (((l : ℕ) + 1 : ℕ) : ℤ) : Λ)) : u = u' := by
  obtain ⟨c, hc⟩ := exists_of_mem_endRelations (QuotientAddGroup.eq.1 h)
  have h0 : ∑ l : Fin n, (-u + u' - c) l • P l (((l : ℕ) + 1 : ℕ) : ℤ) +
      ∑ j : Fin n, (fun j => -c (ρ.symm j)) j • Q j (((j : ℕ) + 1 : ℕ) : ℤ) = 0 := by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, sub_smul, add_smul, neg_smul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hc]
    abel
  obtain ⟨h1, h2⟩ := ends_injective hP hQ h0
  funext l
  have := congrFun h2 (ρ l)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, neg_eq_zero] at this
  have := congrFun h1 l
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
  omega

end Ends

end QuantumGroup.ClusterRealisation
