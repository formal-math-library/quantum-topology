import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanShift

/-!
# The height of the weight of an exponent

Among the vertices of the punctured disc only the first and the last of each `V`-path have a weight,
a simple root and minus a simple root.  So the height of the weight of an exponent is the sum of its
values at the first vertices minus that at the last ones.

## Main results

* `QuantumGroup.ClusterRealisation.sum_pathWeight_single`: the height of the weight of a vertex.
* `QuantumGroup.ClusterRealisation.sum_pathWeight`: that of an exponent.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

variable {n : ℕ}

/-- The height of the weight of a vertex: it is `1` at the left end of a row, `-1` at the right end
and `0` between them. -/
theorem sum_pathWeight_single (u : DiscVertex n) :
    ∑ i, pathWeight n (Pi.single u 1) i =
      if u.point.x = 0 then if u.side then -1 else 1 else 0 := by
  have hs := u.point.sum_eq
  have hx := u.point.y_lt
  have hp := u.pos
  have hu : u = pathVertex u.side ⟨n - u.point.y, by omega⟩
      ⟨u.point.x, by dsimp only; omega⟩ := by
    unfold pathVertex
    rw [dif_pos (by dsimp only; omega)]
    ext <;> dsimp only <;> omega
  conv_lhs => rw [hu, pathWeight_pathVertex]
  rcases Nat.eq_zero_or_pos u.point.x with h | h
  · simp only [pieceWeight, h]
    cases u.side <;> simp
  · have h' : ∀ J, 0 < J → J ≤ u.point.x + 1 → pieceWeight u.side
        (⟨n - u.point.y, by omega⟩ : Fin n) J =
          if u.side then -Pi.single (⟨n - u.point.y, by omega⟩ : Fin n).rev 1
          else Pi.single ⟨n - u.point.y, by omega⟩ 1 := fun J h₀ hJ =>
      if_pos ⟨h₀, by dsimp only; omega⟩
    rw [if_neg h.ne', h' _ (by omega) le_rfl, h' _ h (by omega), sub_self]
    simp

/-- The value of a vertex at the first vertex of a `V`-path. -/
private theorem single_pathVertex_zero (u : DiscVertex n) (i : Fin n) :
    (Pi.single u 1 : DiscVertex n → ℤ) (pathVertex false i 0) =
      if (i : ℕ) = n - u.point.y then if u.side = false ∧ u.point.x = 0 then 1 else 0 else 0 := by
  have hs := u.point.sum_eq
  have hy := u.point.y_lt
  have hi := i.isLt
  rw [Pi.single_apply, ← ite_and]
  congr 1
  simp only [pathVertex, eq_iff_iff]
  rw [dif_pos (by simp)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]
    exact ⟨by dsimp only; omega, rfl, rfl⟩
  · ext <;> simp <;> first | exact h.2.1 | omega

/-- The value of a vertex at the last vertex of a `V`-path. -/
private theorem single_pathVertex_last (u : DiscVertex n) (i : Fin n) :
    (Pi.single u 1 : DiscVertex n → ℤ) (pathVertex false i (Fin.last _)) =
      if (i : ℕ) = u.point.y - 1 then if u.side = true ∧ u.point.x = 0 then 1 else 0 else 0 := by
  have hs := u.point.sum_eq
  have hp := u.pos
  have hi := i.isLt
  rw [Pi.single_apply, ← ite_and]
  congr 1
  simp only [pathVertex, eq_iff_iff]
  rw [dif_neg (by simp; omega)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]
    exact ⟨by dsimp only; simp; omega, rfl, by simp⟩
  · ext <;> simp <;> first | exact h.2.1 | omega

/-- **The height of the weight of an exponent** is read off at the two ends of the `V`-paths. -/
theorem sum_pathWeight (x : DiscVertex n → ℤ) :
    ∑ i, pathWeight n x i =
      ∑ i : Fin n, (x (pathVertex false i 0) - x (pathVertex false i (Fin.last _))) := by
  let φ : (DiscVertex n → ℤ) →+ ℤ := AddMonoidHom.mk' (fun x => ∑ i, pathWeight n x i)
    fun x y => by simp [Finset.sum_add_distrib]
  let ψ : (DiscVertex n → ℤ) →+ ℤ := AddMonoidHom.mk' (fun x => ∑ i : Fin n,
    (x (pathVertex false i 0) - x (pathVertex false i (Fin.last _))))
    fun x y => by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr! 1; ring
  suffices h : φ = ψ from DFunLike.congr_fun h x
  refine AddMonoidHom.functions_ext' _ _ _ fun u => AddMonoidHom.ext_int ?_
  have hs := u.point.sum_eq
  have hy := u.point.y_lt
  have hp := u.pos
  have hsum : ∀ (c : ℤ) (a : ℕ), a < n → ∑ i : Fin n, (if (i : ℕ) = a then c else 0) = c :=
    fun c a ha => (Fintype.sum_eq_single (⟨a, ha⟩ : Fin n)
      fun b hb => if_neg fun h => hb (Fin.ext h)).trans (if_pos rfl)
  refine (sum_pathWeight_single u).trans (Eq.symm ?_)
  change ∑ i : Fin n, ((Pi.single u 1 : DiscVertex n → ℤ) (pathVertex false i 0) -
    (Pi.single u 1 : DiscVertex n → ℤ) (pathVertex false i (Fin.last _))) = _
  simp only [single_pathVertex_zero, single_pathVertex_last, Finset.sum_sub_distrib]
  rw [hsum _ _ (by omega), hsum _ _ (by omega)]
  by_cases hx : u.point.x = 0 <;> cases u.side <;> simp [hx]

end QuantumGroup.ClusterRealisation
