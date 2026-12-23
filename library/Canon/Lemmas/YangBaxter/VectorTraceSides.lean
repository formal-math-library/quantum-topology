import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.YangBaxter.VectorRep

/-!
# The two quantum traces of the vector representations

The half turn of a tensor power of `V` reverses the order of the factors and sends each basis vector
to the opposite one.  It carries the braiding of two neighbouring factors to that of the opposite
neighbours and `K_{-2ρ}` to its inverse, while conjugation by the half twist carries each generator of
the braid group to the opposite one.  So the trace against `K_{2ρ}`, which closes the braid on the
other side, is the trace against `K_{-2ρ}`.

## Main results

* `YangBaxter.sum_wordMatrix_mul_zpow_vectorRho`: the two traces of a braid word agree.
-/

namespace YangBaxter

open Matrix

/-- The half turn of the basis vectors of a tensor power: it reverses the order of the factors and
sends each basis vector to the opposite one. -/
def halfTurn (m N : ℕ) : (Fin m → Fin N) ≃ (Fin m → Fin N) :=
  Equiv.arrowCongr Fin.revPerm Fin.revPerm

/-- The half turn of the basis vectors of the tensor square. -/
def halfTurnPair (N : ℕ) : Fin N × Fin N ≃ Fin N × Fin N :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)

/-- A braid word with each letter replaced by the opposite one. -/
def oppositeWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) : List (Fin (m - 1) × Bool) :=
  w.map fun x => (x.1.rev, x.2)

/-- The braiding commutes with the half turn. -/
theorem vectorBraiding_submatrix_halfTurnPair {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K) :
    (vectorBraiding ε N q).submatrix (halfTurnPair N) (halfTurnPair N) = vectorBraiding ε N q := by
  ext ⟨c, d⟩ ⟨a, b⟩
  have h1 : (d.rev = a.rev ∧ c.rev = b.rev) ↔ (c = b ∧ d = a) := by
    rw [Fin.rev_inj, Fin.rev_inj, and_comm]
  have h2 : ((d.rev, c.rev) = (b.rev, a.rev) ∧ b.rev < a.rev) ↔ ((c, d) = (a, b) ∧ a < b) := by
    rw [Prod.mk.injEq, Prod.mk.injEq, Fin.rev_inj, Fin.rev_inj, Fin.rev_lt_rev,
      and_comm (a := d = b)]
  have h3 : (a.rev = b.rev.rev ∧ d.rev = c.rev.rev ∧ b.rev < c.rev) ↔
      (b = a.rev ∧ c = d.rev ∧ a < d) := by
    rw [Fin.rev_rev, Fin.rev_rev, eq_comm, eq_comm (a := d.rev)]
    refine and_congr_right fun hb => and_congr_right fun hc => ?_
    rw [hb, hc, Fin.rev_rev, Fin.rev_rev]
  have e : ∀ x y : Fin N, halfTurnPair N (x, y) = (y.rev, x.rev) := fun _ _ => rfl
  rw [submatrix_apply, e, e]
  unfold vectorBraiding
  dsimp only
  refine congrArg₂ _ (congrArg₂ _ (if_congr h1 (if_ctx_congr (by rw [Fin.rev_inj, eq_comm])
    (fun h => if_congr (by rw [h, Fin.rev_rev, eq_comm]) rfl rfl)
    fun _ => if_congr (by rw [Fin.rev_rev, eq_comm]) rfl rfl) rfl)
    (if_congr h2 rfl rfl)) (if_ctx_congr h3 (fun h => ?_) fun _ => rfl)
  rw [h.1, h.2.1, Fin.rev_rev, Fin.rev_rev]

/-- The matrix of a letter, after the half turn of the tensor power, is that of the opposite
letter. -/
theorem letterMatrix_rev {k : Type*} [Semiring k] {N : ℕ}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k}
    (hR : R.submatrix (halfTurnPair N) (halfTurnPair N) = R)
    (hR' : R'.submatrix (halfTurnPair N) (halfTurnPair N) = R') (m : ℕ) (x : Fin (m - 1) × Bool) :
    letterMatrix R R' m (x.1.rev, x.2) =
      (letterMatrix R R' m x).submatrix (halfTurn m N) (halfTurn m N) := by
  obtain ⟨i, s⟩ := x
  ext b a
  have hm := i.isLt
  have hv : i.rev.val = m - 1 - (i.val + 1) := Fin.val_rev _
  have t : ∀ (f : Fin m → Fin N) (j : Fin m), halfTurn m N f j = (f j.rev).rev := fun _ _ => rfl
  have t1 : (⟨i.val, by omega⟩ : Fin m).rev = ⟨i.rev.val + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have t2 : (⟨i.val + 1, by omega⟩ : Fin m).rev = ⟨i.rev.val, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hS : ∀ c d : Fin N × Fin N, (bif s then R else R') (halfTurnPair N c) (halfTurnPair N d) =
      (bif s then R else R') c d := fun c d => by
    cases s
    exacts [congrFun₂ hR' c d, congrFun₂ hR c d]
  rw [submatrix_apply]
  unfold letterMatrix
  dsimp only
  refine if_ctx_congr ⟨fun h j h1 h2 => ?_, fun h j h1 h2 => ?_⟩ (fun _ => ?_) fun _ => rfl
  · have hj := j.isLt
    rw [t, t, h j.rev (by rw [Fin.val_rev, hv]; omega) (by rw [Fin.val_rev, hv]; omega)]
  · have hj := j.isLt
    rw [hv] at h1 h2
    have h' := h j.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
    rwa [t, t, Fin.rev_rev, Fin.rev_inj] at h'
  · rw [← hS, t, t, t, t, t1, t2]
    rfl

/-- The matrix of the opposite word is the matrix of the word after the half turn. -/
theorem wordMatrix_oppositeWord {k : Type*} [Semiring k] {N : ℕ}
    {R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k}
    (hR : R.submatrix (halfTurnPair N) (halfTurnPair N) = R)
    (hR' : R'.submatrix (halfTurnPair N) (halfTurnPair N) = R') (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m (oppositeWord w) =
      (wordMatrix R R' m w).submatrix (halfTurn m N) (halfTurn m N) := by
  induction w with
  | nil => exact (submatrix_one_equiv _).symm
  | cons x w ih =>
    rw [wordMatrix, oppositeWord, List.map_cons, List.map_cons, List.prod_cons,
      letterMatrix_rev hR hR', wordMatrix, List.map_cons, List.prod_cons, ← submatrix_mul_equiv _ _ _
        (halfTurn m N) _]
    exact congrArg _ ih

/-- The braid of the opposite word is the conjugate of the braid of the word by the half twist. -/
theorem mk_oppositeWord {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    Braid.BraidGroup.mk m (FreeGroup.mk (oppositeWord w)) =
      (Braid.garside m)⁻¹ * Braid.BraidGroup.mk m (FreeGroup.mk w) * Braid.garside m := by
  have h : (Braid.BraidGroup.mk m).comp (FreeGroup.map Fin.rev) =
      (MulAut.conj (Braid.garside m)⁻¹).toMonoidHom.comp (Braid.BraidGroup.mk m) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    show Braid.BraidGroup.mk m (FreeGroup.map Fin.rev (FreeGroup.of i)) =
      (Braid.garside m)⁻¹ * Braid.BraidGroup.mk m (FreeGroup.of i) * (Braid.garside m)⁻¹⁻¹
    rw [FreeGroup.map.of, Braid.BraidGroup.mk_of, Braid.BraidGroup.mk_of, inv_inv,
      Braid.garside_inv_mul_σ_mul_garside]
  refine (DFunLike.congr_fun h (FreeGroup.mk w)).trans ?_
  show (Braid.garside m)⁻¹ * _ * (Braid.garside m)⁻¹⁻¹ = _
  rw [inv_inv]

variable (ε : ℤˣ) (N : ℕ) {q : ℂ} (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)

include hq hz h in
/-- **The two quantum traces agree**: the state sum of a closed braid for the vector representation
is the same with `K_{2ρ}` in place of `K_{-2ρ}`. -/
theorem sum_wordMatrix_mul_zpow_vectorRho (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    ∑ f : Fin m → Fin N, wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w f f *
      ∏ j, q ^ vectorRho ε N (f j) = vectorFramedInvariant ε N q m w := by
  have hR := vectorBraiding_submatrix_halfTurnPair ε N q
  have hR' : (vectorBraiding ε N q)⁻¹.submatrix (halfTurnPair N) (halfTurnPair N) =
      (vectorBraiding ε N q)⁻¹ := by
    rw [← inv_submatrix_equiv, hR]
  have he : wordExponent (oppositeWord w) = wordExponent w := by
    rw [wordExponent, oppositeWord, List.map_map]
    rfl
  have hm := vectorFramedInvariant_markov ε N q hq hz h w (oppositeWord w) (by
    rw [mk_oppositeWord]
    exact .rel _ _ (.inl ⟨_, rfl⟩))
  rw [he] at hm
  rw [mul_left_cancel₀ (zpow_ne_zero _ hq) hm, vectorFramedInvariant,
    wordMatrix_oppositeWord hR hR']
  have hrho : ∀ i : Fin N, vectorRho ε N i.rev = -vectorRho ε N i := fun i => by
    have hi : (N : ℤ) - 1 - 2 * (i.rev : ℕ) = -((N : ℤ) - 1 - 2 * (i : ℕ)) := by
      rw [Fin.val_rev]
      omega
    rw [vectorRho, vectorRho, hi, Left.sign_neg, SignType.coe_neg]
    ring
  refine ((halfTurn m N).sum_comp _).symm.trans (Finset.sum_congr rfl fun f _ => congrArg _ ?_)
  rw [← Equiv.prod_comp Fin.revPerm fun j => q ^ (-vectorRho ε N (f j))]
  exact Finset.prod_congr rfl fun j _ => congrArg _ (hrho _)

end YangBaxter
