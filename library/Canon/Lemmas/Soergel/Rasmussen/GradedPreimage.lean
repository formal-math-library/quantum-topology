import Canon.Lemmas.Soergel.Rasmussen.Components

/-!
# The concentration of the Koszul homology may be checked without degrees

Let `M` be a complex of graded bimodules over the polynomial ring in `n` variables, `∂` the
Koszul differential of Hochschild homology on its Koszul chains and `dMinus N` the exterior
multiplication by the operators `π_i`.  Both are homogeneous for the three degrees of a chain
(the number of variables, the internal degree and the homological degree of the coefficients),
so an equation `z = dMinus N y + ∂ u` for a homogeneous `z` can be projected to the degree of
`z`.

* `Soergel.BimoduleComplex.dMinus_chainComp`: `dMinus N` carries the component of degree
  `(c, p, b)` of a chain to the component of degree `(c + 1, p + 2 N, b)` of its image.
* `Soergel.BimoduleComplex.exists_mem_koszulChains_of_forall`: if every cycle `z` of `∂`
  supported on the sets of `c` variables whose image `dMinus N z` is a boundary of `∂` is
  `dMinus N y + ∂ u` with `∂ y = 0`, then for a homogeneous such `z` the chains `y` and `u` may
  be taken homogeneous, of the degrees that the operators dictate.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

/-- The exterior multiplication by the operators `π_i` carries the component of degree
`(c, p, b)` of a chain to the component of degree `(c + 1, p + 2 N, b)` of its image. -/
theorem dMinus_chainComp (c p b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.dMinus N (M.chainComp c p b f) = M.chainComp (c + 1) (p + 2 * (N : ℤ)) b (M.dMinus N f) := by
  funext I
  rw [chainComp_apply, dMinus_apply, dMinus_apply]
  have hπ : ∀ (i : Fin n) (m : M.carrier),
      M.pieceProj (p + 2 * (N : ℤ)) b (M.arcOp N i m) = M.arcOp N i (M.pieceProj p b m) := by
    intro i m
    have := M.pieceProj_map (M.arcOp N i) (2 * (N : ℤ)) 0 (fun p b m hm => by
      simpa using M.arcOp_mem N i hm) p b m
    simpa using this
  have hcard : ∀ i ∈ I, ((I.erase i).card : ℤ) = (I.card : ℤ) - 1 := by
    intro i hi
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  by_cases hI : (I.card : ℤ) = c + 1
  · rw [if_pos hI, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [chainComp_apply, if_pos (by rw [hcard i hi, hI, add_sub_cancel_right]), map_zsmul, hπ]
  · rw [if_neg hI]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [chainComp_apply, if_neg (by rw [hcard i hi]; intro h; exact hI (by omega)), map_zero,
      smul_zero]

/-- **The concentration may be checked without degrees.**  Suppose that every cycle `z` of the
Koszul differential `∂` that is supported on the sets of `c` variables and whose image
`dMinus N z` is a boundary of `∂` is of the form `dMinus N y + ∂ u` with `∂ y = 0`.  Then for
such a `z` that is homogeneous, with values in the part of `M` of internal degree `g` and
homological degree `b`, the chains `y` and `u` can be taken homogeneous: `y` supported on the
sets of `c - 1` variables with values of internal degree `g - 2 N`, and `u` supported on the
sets of `c + 1` variables with values of internal degree `g - 2`. -/
theorem exists_mem_koszulChains_of_forall {c : ℕ}
    (h : ∀ z : Finset (Fin n) → M.carrier, (∀ I, I.card ≠ c → z I = 0) →
      M.hochschildDiff z = 0 → M.dMinus N z ∈ LinearMap.range M.hochschildDiff →
      ∃ y u : Finset (Fin n) → M.carrier, M.hochschildDiff y = 0 ∧
        z = M.dMinus N y + M.hochschildDiff u)
    {g b : ℤ} {z : Finset (Fin n) → M.carrier} (hz : z ∈ M.koszulChains c g b)
    (hz₁ : M.hochschildDiff z = 0) (hz₂ : M.dMinus N z ∈ LinearMap.range M.hochschildDiff) :
    ∃ y ∈ M.koszulChains ((c : ℤ) - 1) (g - 2 * (N : ℤ)) b,
      ∃ u ∈ M.koszulChains ((c : ℤ) + 1) (g - 2) b,
        M.hochschildDiff y = 0 ∧ z = M.dMinus N y + M.hochschildDiff u := by
  obtain ⟨y, u, hy, hzyu⟩ := h z
    (fun I hI => ((M.mem_koszulChains.mp hz) I).2 fun h' => hI (by exact_mod_cast h')) hz₁ hz₂
  refine ⟨M.chainComp ((c : ℤ) - 1) (g - 2 * (N : ℤ)) b y, M.chainComp_mem_koszulChains _ _ _ y,
    M.chainComp ((c : ℤ) + 1) (g - 2) b u, M.chainComp_mem_koszulChains _ _ _ u,
    M.hochschildDiff_chainComp_eq_zero _ _ _ hy, ?_⟩
  rw [dMinus_chainComp, hochschildDiff_chainComp, sub_add_cancel, sub_add_cancel, sub_add_cancel,
    ← map_add, ← hzyu, M.chainComp_of_mem hz]

end BimoduleComplex

end Soergel
