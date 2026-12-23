/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.SubdividedCells
import Canon.Published3.StateSum.PachnerIdentities

/-!
# The identity of a new vertex in a tetrahedron

The proof of the Turaev–Viro theorem of Roberts uses the identity of the 1–4 Pachner move for the
even colours of the level `r`.  A new vertex there is a function on the corners of the tetrahedron,
and the four new tetrahedra are read from a table of colours.  Here the identity is compared with
the official one, for the weights of Kauffman and Lins.

## Main results

* `Published3.Links.ConeIdentity.coneSum_eq`: the sum over the colours of the edges at the new
  vertex, in the form of the official identity.
* `Published3.Links.ConeIdentity.coneIdentity_iff`: the two identities are equivalent.
-/

open Canon.RobertsDouble

namespace Published3.Links.ConeIdentity

variable {r : ℕ} (A : ℂˣ)

/-- The coefficient of a coloured tetrahedron with the vertices in any order. -/
theorem tetrahedronValue_eq {e : Fin 4 → Fin 4 → ℕ} (he : ∀ a b, e a b = e b a)
    (π : Equiv.Perm (Fin 4)) :
    tetrahedronValue (A ^ 2) e = TuraevViro.tet A (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2))
      (e (π 2) (π 3)) (e (π 1) (π 3)) (e (π 0) (π 3)) := by
  rw [TuraevViro.tet_eq_other, Canon.tetrahedralCoefficient_perm _ he]
  rfl

/-- The colours of a tetrahedron with the new vertex do not depend on the direction of the edges. -/
theorem coneTable_comm {e : Fin 4 → Fin 4 → ℕ} (he : ∀ a b, e a b = e b a) (x : Fin 4 → ℕ)
    (i a b : Fin 4) : coneTable e x i a b = coneTable e x i b a := by
  unfold coneTable
  split_ifs with h1 h2 h2
  · rw [h1, h2]
  · rfl
  · rfl
  · exact he a b

/-- The weight of an edge is the weight of its colour. -/
theorem edge_eq (i : Colour r) :
    (StateSumWeights.kauffmanLins A r fun i : Colour r => i.1).edge i =
      Canon.colorWeight (A ^ 2) i.1 := by
  rw [StateSumWeights.kauffmanLins, Canon.colorWeight, ← TuraevViro.qInt_natCast_eq_other,
    Nat.cast_add_one]

/-- The weight of a triangle is the reciprocal trihedral coefficient. -/
theorem triangle_eq (hr : 2 ≤ r) (i j k : Colour r) :
    (StateSumWeights.kauffmanLins A r fun i : Colour r => i.1).triangle i j k =
      triangleInv r (A ^ 2) i.1 j.1 k.1 := by
  classical
  rw [triangleInv_rotate, triangleInv_swap]
  simp only [StateSumWeights.kauffmanLins, triangleInv, TuraevViro.theta_eq_other,
    TuraevViro.admissible_iff_other hr]
  refine if_congr ?_ rfl rfl
  simp only [Canon.IsAdmissibleTriple, Nat.even_iff]
  omega

/-- A sum over the functions on four points. -/
theorem sum_fin_four {α : Type*} [Fintype α] (F : (Fin 4 → α) → ℂ) :
    ∑ x, F x = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  have h : ∀ {n : ℕ} (F : (Fin (n + 1) → α) → ℂ),
      ∑ x, F x = ∑ a, ∑ y, F (Matrix.vecCons a y) := fun F => by
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [h, Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → α) ![]]

/-- **The sum over the colours of the edges at the new vertex.** -/
theorem coneSum_eq (hr : 2 ≤ r) {e : Fin 4 → Fin 4 → Colour r} (he : ∀ a b, e a b = e b a) :
    let W := StateSumWeights.kauffmanLins A r fun i : Colour r => i.1
    coneSum r (A ^ 2) (fun a b => (e a b).1) =
      ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.triangle (e 0 1) a b * W.triangle (e 0 2) a c * W.triangle (e 1 2) b c *
          W.triangle (e 2 3) c d * W.triangle (e 1 3) b d * W.triangle (e 0 3) a d) *
        (W.tetrahedron (e 0 1) (e 0 2) (e 1 2) c b a *
          W.tetrahedron (e 0 1) (e 0 3) (e 1 3) d b a *
          W.tetrahedron (e 0 2) (e 0 3) (e 2 3) d c a *
          W.tetrahedron (e 1 2) (e 1 3) (e 2 3) d c b) := by
  intro W
  rw [coneSum, sum_fin_four]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have he' : ∀ a b, (e a b).1 = (e b a).1 := fun a b => congrArg Subtype.val (he a b)
  have h (i) (π : Equiv.Perm (Fin 4)) := tetrahedronValue_eq A
    (coneTable_comm he' (fun v => (![a, b, c, d] v).1) i) π
  simp only [W, edge_eq, triangle_eq A hr, Finset.prod_filter, Fin.prod_univ_four,
    h 0 (finRotate 4), h 1 (Equiv.swap 1 2 * Equiv.swap 2 3), h 2 (Equiv.swap 2 3), h 3 1]
  simp [coneTable, StateSumWeights.kauffmanLins, Equiv.swap_apply_def]
  ring

/-- The weight of a triangle is not zero exactly for admissible colours. -/
theorem triangleInv_ne_zero_iff (hr : 2 ≤ r)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) n ≠ 0) {i j k : ℕ} :
    triangleInv r (A ^ 2) i j k ≠ 0 ↔ Canon.IsAdmissibleTriple r i j k := by
  refine ⟨isAdmissibleTriple_of_triangleInv_ne_zero, fun h => ?_⟩
  have hf : ∀ n < r, Canon.qFactorial (A ^ 2) n ≠ 0 := fun n hn => by
    rw [← TuraevViro.qFactorial_eq_other]
    exact Finset.prod_ne_zero_iff.2 fun k hk => by
      exact_mod_cast hA (k + 1) k.succ_pos (by have := Finset.mem_range.1 hk; omega)
  rw [triangleInv, if_pos h, Canon.thetaCoefficient]
  simp only [Canon.IsAdmissibleTriple, Nat.even_iff] at h
  have h₀ : ((-1 : ℂ)) ^ ((i + j + k) / 2) ≠ 0 := pow_ne_zero _ (by simp)
  simp only [ne_eq, inv_eq_zero, div_eq_zero_iff, mul_eq_zero, h₀, false_or, not_or]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact hf _ (by omega)

/-- **The identity of a new vertex in a tetrahedron.** -/
theorem coneIdentity_iff (hr : 2 ≤ r)
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) n ≠ 0) :
    ConeIdentity r (A ^ 2) ↔
      (StateSumWeights.kauffmanLins A r fun i : Colour r => i.1).IsOneFour
        (Canon.so3TuraevViroEta r (A ^ 2) ^ 2) := by
  constructor
  · intro h i j k l m n h₁ h₂ h₃ h₄
    rw [triangle_eq A hr, triangleInv_ne_zero_iff A hr hA] at h₁ h₂ h₃ h₄
    have he : ∀ a b, ![![i, i, j, n], ![i, i, k, m], ![j, k, i, l], ![n, m, l, i]] a b =
        ![![i, i, j, n], ![i, i, k, m], ![j, k, i, l], ![n, m, l, i]] b a := by
      intro a b
      fin_cases a <;> fin_cases b <;> rfl
    have := h _ he fun a b d hab had hbd => by
      simp only [Canon.IsAdmissibleTriple, Nat.even_iff] at h₁ h₂ h₃ h₄ ⊢
      fin_cases a <;> fin_cases b <;> fin_cases d <;> simp at hab had hbd ⊢ <;> omega
    rw [coneSum_eq A hr he] at this
    exact (TuraevViro.tet_eq_other ..).trans this.symm
  · intro h e he hadm
    rw [coneSum_eq A hr he]
    refine (h (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) ?_ ?_ ?_ ?_).symm.trans
      (TuraevViro.tet_eq_other ..) <;>
      rw [triangle_eq A hr, triangleInv_ne_zero_iff A hr hA]
    · exact hadm 0 1 2 (by decide) (by decide) (by decide)
    · exact he 0 1 ▸ hadm 1 0 3 (by decide) (by decide) (by decide)
    · exact he 0 2 ▸ hadm 2 0 3 (by decide) (by decide) (by decide)
    · exact he 1 2 ▸ hadm 2 1 3 (by decide) (by decide) (by decide)

end Published3.Links.ConeIdentity
