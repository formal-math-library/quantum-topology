import Canon.Lemmas.Soergel.ExtendHomology
import Canon.Lemmas.Soergel.Rasmussen.LastRow
import Canon.Lemmas.Soergel.Rasmussen.TowerBalanced
import Canon.Lemmas.Soergel.Rasmussen.WideEdgeRows

/-!
# Concentration after adding a variable

For a complex `M` of graded bimodules over `n` variables that is balanced for the exponent
`N + 1`, with `N + 1` invertible in the ground ring, the complex `M[y]` with one more variable
is concentrated when `M` is (`Soergel.BimoduleComplex.IsConcentrated.extend`). The new variable
acts alike on both sides of `M[y]`, so the last operator `θ` vanishes: its kernel and its
cokernel are `M[y]` itself, on which the first `n` rows act on the coefficients, and the last
operator `π` is `(N + 1) y ^ N`, where the multiplication by `y` has the left inverse that
removes the constant coefficient and divides by `y`. The statement is then the lemma on the last
row, `Soergel.KoszulConcentrated.of_last`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The last operator `θ` of `M[y]` vanishes: the new variable acts alike on both sides. -/
theorem extend_theta_last (M : BimoduleComplex k n) : M.extend.theta (Fin.last n) = 0 := by
  rw [theta, M.extend_xl_last_eq_xr_last, sub_self]

/-- The last operator `π` of `M[y]` is `(N + 1) y ^ N`. -/
theorem extend_arcOp_last (M : BimoduleComplex k n) (N : ℕ) :
    M.extend.arcOp N (Fin.last n) = ((N + 1 : ℕ) : k) • M.extend.xl (Fin.last n) ^ N := by
  rw [arcOp, ← M.extend_xl_last_eq_xr_last]
  have h : ∀ j ∈ Finset.range (N + 1),
      M.extend.xl (Fin.last n) ^ j * M.extend.xl (Fin.last n) ^ (N - j) =
        M.extend.xl (Fin.last n) ^ N := fun j hj => by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

/-- Removing the constant coefficient and dividing by `y` commutes with the left
multiplications by the old variables. -/
theorem divDiff_zero_extend_xl (M : BimoduleComplex k n) (p : Fin n) (z : ℕ →₀ M.carrier) :
    divDiff (0 : M.carrier →ₗ[k] M.carrier) (M.extend.xl p.castSucc z) =
      M.extend.xl p.castSucc (divDiff (0 : M.carrier →ₗ[k] M.carrier) z) := by
  rw [extend_xl_castSucc]
  exact divDiff_mapRange (fun v => by simp) z

/-- Removing the constant coefficient and dividing by `y` commutes with the right
multiplications by the old variables. -/
theorem divDiff_zero_extend_xr (M : BimoduleComplex k n) (p : Fin n) (z : ℕ →₀ M.carrier) :
    divDiff (0 : M.carrier →ₗ[k] M.carrier) (M.extend.xr p.castSucc z) =
      M.extend.xr p.castSucc (divDiff (0 : M.carrier →ₗ[k] M.carrier) z) := by
  rw [extend_xr_castSucc]
  exact divDiff_mapRange (fun v => by simp) z

/-- **A strand without wide edge.** Let `M` be balanced for the exponent `N + 1`, with `N + 1`
invertible in the ground ring. If the homology of the Hochschild homology of `M` is concentrated
in the top degree, so is that of `M[y]`. -/
theorem IsConcentrated.extend {M : BimoduleComplex k n} {N : ℕ} (hN : IsUnit ((N + 1 : ℕ) : k))
    (hM : M.IsBalanced N) (h : M.IsConcentrated N) : M.extend.IsConcentrated N := by
  have hrows := h.extend_castSucc
  let S : M.extend.carrier →ₗ[k] M.extend.carrier := divDiff (0 : M.carrier →ₗ[k] M.carrier)
  have hSl : ∀ p : Fin n, Commute S (M.extend.xl p.castSucc) := fun p =>
    LinearMap.ext fun z => divDiff_zero_extend_xl M p z
  have hSr : ∀ p : Fin n, Commute S (M.extend.xr p.castSucc) := fun p =>
    LinearMap.ext fun z => divDiff_zero_extend_xr M p z
  refine KoszulConcentrated.of_last M.extend.theta (M.extend.arcOp N)
    (fun i : Fin n => M.extend.theta i.castSucc) (fun i : Fin n => M.extend.arcOp N i.castSucc)
    (fun i : Fin n => M.extend.theta i.castSucc) (fun i : Fin n => M.extend.arcOp N i.castSucc)
    (fun i j => ?_) (M.extend.arcOp_comm N) (M.extend.theta_comp_arcOp_comm N) ?_
    LinearMap.id LinearMap.id Function.injective_id ?_ Function.surjective_id ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (M.extend.xl (Fin.last n)) S ((N + 1 : ℕ) : k) hN N
    (LinearMap.ext fun u => ?_) (fun i => ?_) (fun i => ?_) (fun v => ?_)
    (fun ψ hψ => ?_) hrows hrows
  · exact LinearMap.ext fun m => M.extend.theta_comm_apply i j m
  · have hb := hM.extend
    unfold IsBalanced at hb
    rw [← hb]
    exact Finset.sum_congr rfl fun i _ => M.extend.theta_comp_arcOp N i
  · rw [extend_theta_last, LinearMap.ker_zero, LinearMap.range_id]
  · rw [extend_theta_last, LinearMap.range_zero, LinearMap.ker_id]
  · exact (congrArg S (LinearMap.congr_fun M.extend_xl_last u)).trans (divDiff_zero_mulVar u)
  · exact ((hSl i).sub_right (hSr i) : Commute S (M.extend.theta i.castSucc))
  · exact M.extend.commute_arcOp N (hSl i) (hSr i)
  · rw [extend_arcOp_last]
    rfl
  · refine ⟨join ψ 0, funext_split (fun J => ?_) (fun J => ?_), funext fun J => join_up ψ 0 J⟩
    · rw [koszulDiff_up, join_upLast, Pi.zero_apply, map_zero, smul_zero, add_zero]
      have h1 : (fun J' => join ψ (0 : Finset (Fin n) → M.extend.carrier) (up J')) = ψ :=
        funext fun J' => join_up ψ 0 J'
      rw [h1, hψ]
      rfl
    · rw [koszulDiff_upLast]
      have h1 : (fun J' => join ψ (0 : Finset (Fin n) → M.extend.carrier) (upLast J')) = 0 :=
        funext fun J' => join_upLast ψ 0 J'
      rw [h1, map_zero]
      rfl

end BimoduleComplex

end Soergel
