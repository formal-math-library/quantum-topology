/-
The highest weight of an irreducible representation with a nonzero average.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.HighestComparison
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.RankOne
import Canon.Lemmas.StatementNotions.SmallHopf.TensorHighest

/-!
# The highest weight of an irreducible representation with a nonzero average

Let `M` be an irreducible representation of the finite-dimensional small quantum group on which some
endomorphism has a nonzero average, and let `y` be the weight of its highest weight vector `m`.  If
`⟨y, i⟩ + 1` were not a multiple of the order `ℓ` of `q`, then a power `F_i ^ c` with `0 < c < ℓ`
would kill `m`, so it would kill all highest weight vectors of the weight `y`; but it does not kill
the product of a highest weight vector of weight `-1` with another one.

* `StatementNotions.SmallHopf.dvd_coroot_add_one`
-/

open QuantumGroup ChainFactorization TensorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M}
  (hρ : Hopf.IsIrreducibleRep ρ) {t : SmallHopf G q} (hr : Hopf.IsRightIntegral ℂ t)
  {f : Module.End ℂ M} (hf : conjMap ρ t f = 1) {m : M} (hm0 : m ≠ 0)
  (hmE : ∀ i, ρ (E G q i) m = 0) {y : Λ} (hmK : ∀ μ, ρ (K G q μ) m = ((q ^ μ y : ℂˣ) : ℂ) • m)

include hρ in
/-- In an irreducible representation no vector `F_i w ≠ 0` is a highest weight vector. -/
theorem F_apply_eq_zero {i : I} {w : M} (hE : ∀ j, ρ (E G q j) (ρ (F G q i) w) = 0)
    (hK : ∀ μ, ∃ c : ℂ, ρ (K G q μ) (ρ (F G q i) w) = c • ρ (F G q i) w) : ρ (F G q i) w = 0 := by
  by_contra h0
  refine h0 ((Submodule.mem_bot ℂ).1
    (le_of_le_sup_map_F ρ (N := ⊤) (N' := ⊥) (by simp) (fun u _ => ?_) Submodule.mem_top))
  let P : Submodule ℂ M := LinearMap.range (LinearMap.applyₗ (ρ (F G q i) w) ∘ₗ ρ.toLinearMap)
  have hP : P = ⊤ := (hρ.2 P fun a => by rintro _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩).resolve_left
    fun h => h0 ((Submodule.mem_bot ℂ).1 (h ▸ ⟨1, by simp⟩))
  obtain ⟨h, rfl⟩ : u ∈ P := hP ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := exists_apply_sub_smul_mem ρ (N := ⊤) (fun _ _ _ => trivial)
    Submodule.mem_top hE hK h
  rw [bot_sup_eq]
  have h1 := add_mem hc (Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem i
    (Submodule.mem_map_of_mem (f := ρ (F G q i)) (Submodule.mem_top (x := w)))))
  rwa [sub_add_cancel] at h1

include hρ hr hf hm0 hmE hmK

/-- **The highest weight of an irreducible representation with a nonzero average** is that of the
Steinberg representation on the coroots. -/
theorem dvd_coroot_add_one (i : I) : (orderOf q : ℤ) ∣ G.coroot i y + 1 := by
  by_contra hy
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℕ, r + 1 < orderOf q ∧ (orderOf q : ℤ) ∣ G.coroot i y - r := by
    have h0 : (orderOf q : ℤ) ≠ 0 := by have := hq.1.one_lt; omega
    have h1 := Int.emod_nonneg (G.coroot i y) h0
    have h2 := Int.emod_lt_of_pos (G.coroot i y) (by omega : (0 : ℤ) < orderOf q)
    have h3 : (orderOf q : ℤ) ∣ G.coroot i y - G.coroot i y % orderOf q := Int.dvd_self_sub_emod
    refine ⟨(G.coroot i y % orderOf q).toNat, ?_, by rwa [Int.toNat_of_nonneg h1]⟩
    by_contra h4
    refine hy ?_
    have h5 : G.coroot i y % orderOf q = orderOf q - 1 := by omega
    rw [h5] at h3
    have := dvd_add h3 (dvd_refl (orderOf q : ℤ))
    rwa [show G.coroot i y - (orderOf q - 1) + orderOf q = G.coroot i y + 1 by ring] at this
  have h1 : ρ (F G q i ^ (r + 1)) m = 0 := by
    have h1 : ρ (F G q i ^ (r + 1)) m = ρ (F G q i) (ρ (F G q i ^ r) m) := by
      rw [pow_succ', map_mul, Module.End.mul_apply]
    rw [h1]
    refine F_apply_eq_zero hρ (fun j => ?_) fun μ => ⟨_, h1 ▸ K_F_pow_apply (hmK μ) i (r + 1)⟩
    rw [← h1]
    rcases eq_or_ne j i with rfl | hj
    · exact E_F_pow_apply_eq_zero (hmE j) hmK hr2
    · have h2 := (commute_E_F (G := G) (q := q) hj).pow_right (r + 1)
      rw [← Module.End.mul_apply, ← map_mul, h2.eq, map_mul, Module.End.mul_apply, hmE, map_zero]
  obtain ⟨x, hx⟩ : ∃ x : Λ, ∀ i, G.coroot i x = orderOf q - 1 := by
    obtain ⟨k, hk⟩ := hq.1.odd
    refine ⟨k • G.twoRho, fun i => ?_⟩
    rw [map_nsmul, ReductiveDatum.twoRho, G.coroot_sum_twoRho_smul_root, hk, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, 0 ≤ G.coroot i (y - x + (orderOf q * N) • G.twoRho) := by
    refine ⟨∑ i, (G.coroot i (y - x)).natAbs, fun i => ?_⟩
    have h1 : (G.coroot i (y - x)).natAbs ≤ ∑ i, (G.coroot i (y - x)).natAbs :=
      Finset.single_le_sum (f := fun i => (G.coroot i (y - x)).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 := Nat.le_mul_of_pos_left (∑ i, (G.coroot i (y - x)).natAbs)
      (Nat.zero_lt_one.trans hq.1.one_lt)
    rw [map_add, map_nsmul, ReductiveDatum.twoRho, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul]
    omega
  obtain ⟨L, v, hv0, hv, hvE, -⟩ := exists_irreducible q (x := x) fun i => by
    have := hq.1.one_lt
    rw [hx]
    omega
  obtain ⟨W, w, hw0, hw, hwE, -⟩ := exists_irreducible q hN
  have h2 := apply_eq_zero_of_highest hρ hr hf hm0 hmE hmK (rep (ModuliGenerators.tensorObj L W))
    (n := v ⊗ₜ w) (fun j => rep_E_tmul_eq_zero (hvE j 1 one_ne_zero) (hwE j 1 one_ne_zero))
    (fun μ => (rep_K_apply _ μ (Submodule.tmul_mem_tensorGrading hv hw)).trans (by
      rw [show x + (y - x + (orderOf q * N) • G.twoRho) = y + orderOf q • N • G.twoRho by
        rw [← mul_smul]; abel, map_add, zpow_add, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow, mul_one])) h1
  have h3 := rep_F_pow_apply_eq_zero hv hw0 h2
  exact hv0 (eq_zero_of_F_pow_apply (ρ := rep L) (hvE i 1 one_ne_zero)
    (fun μ => rep_K_apply L μ hv) ⟨1, by rw [hx]; ring⟩ hr1 h3)

end StatementNotions.SmallHopf

end
