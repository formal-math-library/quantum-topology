import Canon.Lemmas.MainEquivalence.OpenCell.Factorisation

/-!
# Minors in the columns of low weight

Let `V` be a representation with a basis of weight vectors of a torus, `l` a cocharacter and `J` the
set of the weights with `l < e`.  The minors of the matrix of a point with columns `J` are the
coordinates of a vector in an exterior power which the opposite attractor multiplies by a
character.  For a cocharacter `m` that is positive on the roots on which `l` is positive the lowest
value of `m` on the weights of this vector is taken by the minor with rows `J` only.

## Main results

* `HopfAlgebra.WeightRep.columnMinor`: the minors.
* `HopfAlgebra.WeightRep.exists_columnMinor_torusPoint_mul`: the lowest coordinate under a Borel
  subgroup.
* `HopfAlgebra.WeightRep.perm_or_sum_lt_of_columnMinor_ne_zero`: the lowest weight.
-/

noncomputable section

open HopfAlgebra WithConv PositiveGradedBialgebra SatakeTheory.Parabolic
open Multiplicative (ofAdd)

universe u

/-- Fixed points lie in the opposite attractor. -/
theorem SatakeTheory.Parabolic.attractorIdeal_neg_le_fixedIdeal {k H X : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup X] (T : CharacterAction k H X) (l : X →+ ℤ) :
    attractorIdeal T (-l) ≤ fixedIdeal T l :=
  Ideal.span_mono fun _ ⟨x, hx, ha⟩ => ⟨x, fun h => by simp [h] at hx, ha⟩

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n)

/-- The weights on which `l` is less than `e`. -/
abbrev LowIndex (l : X →+ ℤ) (e : ℤ) : Type := {i : Fin n // l (V.χ i) < e}

variable {l : X →+ ℤ} {e : ℤ} {R : Type u} [CommRing R] [Algebra k R]

/-- The minor of the matrix of a point with the columns of the weights with `l < e`. -/
def columnMinor (f : V.LowIndex l e → Fin n) (g : Points k H R) : R :=
  ((V.mat g).submatrix f Subtype.val).det

/-- The minor whose rows are the columns. -/
theorem columnMinor_val (g : Points k H R) :
    V.columnMinor (l := l) (e := e) Subtype.val g = V.lowMinor l e g := rfl

/-- The minors are natural. -/
theorem columnMinor_pointsMap {S : Type u} [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S)
    (f : V.LowIndex l e → Fin n) (g : Points k H R) :
    V.columnMinor f (pointsMap k H ψ g) = ψ (V.columnMinor f g) := by
  rw [columnMinor, columnMinor, AlgHom.map_det]
  rfl

/-- A minor of a product, expanded by the rows of the second factor. -/
theorem columnMinor_mul (f : V.LowIndex l e → Fin n) (b g : Points k H R) :
    V.columnMinor f (b * g) =
      ∑ f' : V.LowIndex l e → Fin n, (∏ i, V.mat b (f i) (f' i)) * V.columnMinor f' g := by
  have h : (V.mat (b * g)).submatrix f Subtype.val = fun i : V.LowIndex l e =>
      ∑ r, V.mat b (f i) r • fun j : V.LowIndex l e => V.mat g r j := by
    ext i j
    rw [Matrix.submatrix_apply, V.mat_mul, Matrix.mul_apply, Finset.sum_apply]
    rfl
  rw [columnMinor, h]
  refine (Matrix.detRowAlternating.toMultilinearMap.map_sum fun i r =>
    V.mat b (f i) r • fun j : V.LowIndex l e => V.mat g r j).trans
      (Finset.sum_congr rfl fun f' _ => ?_)
  exact Matrix.detRowAlternating.toMultilinearMap.map_smul_univ _ _

/-- The opposite attractor multiplies the minors by a character. -/
theorem columnMinor_mul_right {q : Points k H R}
    (hq : ∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom q a = 0)
    (f : V.LowIndex l e → Fin n) (g : Points k H R) :
    V.columnMinor f (g * q) = V.columnMinor f g * V.lowMinor l e q := by
  rw [columnMinor, columnMinor, lowMinor, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply, V.mat_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun r => l (V.χ r) < e) fun r =>
      V.mat g (f i) r * V.mat q r j,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {r // ¬ l (V.χ r) < e})) fun r _ => ?_, add_zero]
  · rfl
  · rw [V.mat_eq_zero_of_attractor hq (by
      have := r.2
      have := j.2
      simp only [AddMonoidHom.neg_apply]; omega), mul_zero]

/-- Some minor of a point does not vanish. -/
theorem exists_columnMinor_ne_zero [Nontrivial R] (g : Points k H R) :
    ∃ f : V.LowIndex l e → Fin n, V.columnMinor f g ≠ 0 := by
  by_contra! h
  have h1 : V.columnMinor (l := l) (e := e) Subtype.val (g⁻¹ * g) = 0 := by
    rw [V.columnMinor_mul]
    exact Finset.sum_eq_zero fun f _ => by rw [h f, mul_zero]
  rw [inv_mul_cancel, V.columnMinor_val, V.lowMinor_one] at h1
  exact one_ne_zero h1

/-- **The lowest coordinate under a Borel subgroup**: a product of a point of the torus and a point
with limit `1` for a cocharacter `h` multiplies a minor by the character of its rows if the minors
of lower weight vanish. -/
theorem columnMinor_torusPoint_mul {h : X →+ ℤ} {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) h, pointHom u a = 0) (t : Multiplicative X →* R)
    {g : Points k H R} {f : V.LowIndex l e → Fin n}
    (hf : ∀ f' : V.LowIndex l e → Fin n,
      ∑ i, h (V.χ (f' i)) < ∑ i, h (V.χ (f i)) → V.columnMinor f' g = 0) :
    V.columnMinor f (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * u * g) =
      t (ofAdd (∑ i, V.χ (f i))) * V.columnMinor f g := by
  have hmat : ∀ i j, V.mat (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * u) i j =
      t (ofAdd (V.χ i)) * V.mat u i j := fun i j => by
    rw [V.mat_mul, V.mat_torusPoint, Matrix.diagonal_mul]
  have hu' : ∀ i j, h (V.χ i) ≤ h (V.χ j) → V.mat u i j = if i = j then 1 else 0 := fun i j hij =>
    V.mat_of_unipotent (l := -h) (by rwa [neg_neg]) (by simpa using hij)
  rw [V.columnMinor_mul, Finset.sum_eq_single f]
  · congr 1
    rw [ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [hmat, hu' _ _ le_rfl, if_pos rfl, mul_one]
  · intro f' _ hne
    by_cases h0 : ∀ i, V.mat u (f i) (f' i) ≠ 0
    · have hle : ∀ i, f i = f' i ∨ h (V.χ (f' i)) < h (V.χ (f i)) := fun i => by
        by_contra! hi
        exact h0 i (by rw [hu' _ _ hi.2, if_neg hi.1])
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      rw [hf f' (Finset.sum_lt_sum (fun i _ => (hle i).elim (fun hi => by rw [hi]) le_of_lt)
        ⟨j, Finset.mem_univ j, (hle j).resolve_left fun h => hj h.symm⟩), mul_zero]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hmat, hi, mul_zero]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ f) h

/-- Some minor that does not vanish is multiplied by the character of its rows. -/
theorem exists_columnMinor_torusPoint_mul [Nontrivial R] {h : X →+ ℤ} {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) h, pointHom u a = 0) (t : Multiplicative X →* R)
    (g : Points k H R) : ∃ f : V.LowIndex l e → Fin n, V.columnMinor f g ≠ 0 ∧
      V.columnMinor f (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * u * g) =
        t (ofAdd (∑ i, V.χ (f i))) * V.columnMinor f g := by
  classical
  obtain ⟨f₀, h₀⟩ := V.exists_columnMinor_ne_zero (l := l) (e := e) g
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun f : V.LowIndex l e → Fin n => V.columnMinor f g ≠ 0)
    (fun f => ∑ i, h (V.χ (f i))) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  refine ⟨f, (Finset.mem_filter.1 hf).2, V.columnMinor_torusPoint_mul hu t fun f' hlt => ?_⟩
  by_contra h'
  exact (hmin f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)).not_gt hlt

/-- A minor whose rows are a permutation of the columns. -/
theorem columnMinor_perm (σ : Equiv.Perm (V.LowIndex l e)) (g : Points k H R) :
    V.columnMinor (fun i => (σ i : Fin n)) g =
      ((Equiv.Perm.sign σ : ℤ) : R) * V.lowMinor l e g := by
  rw [lowMinor, ← Matrix.det_permute]
  rfl

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A minor that does not vanish at some point does not vanish at some rational point with limit
`1`. -/
theorem exists_unipotent_columnMinor_ne_zero {f : V.LowIndex l e → Fin n} {g : Points k H R}
    (hg : V.columnMinor f g ≠ 0) : ∃ w : Points k H k,
      (∀ a ∈ unipotentIdeal (innerAction φ) l, pointHom w a = 0) ∧ V.columnMinor f w ≠ 0 := by
  by_contra! h
  have ha : V.columnMinor f (universalPoint k H) = 0 :=
    eq_zero_of_forall_mul (attractorIdeal (innerAction φ) l) (unipotentIdeal (innerAction φ) (-l))
      (exists_add_eq_of_attractor _ l) fun p u => by
    rw [← V.columnMinor_pointsMap]
    set p' := subgroupPoints (attractorIdeal (innerAction φ) l) p
    set u' := subgroupPoints (unipotentIdeal (innerAction φ) (-l)) u
    have hp' : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p' a = 0 := fun a ha =>
      subgroupPoints_vanish _ _ ha
    have hu' : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u' a = 0 := fun a ha =>
      subgroupPoints_vanish _ _ ha
    obtain ⟨c, v, hc, hv, hcv⟩ := exists_levi_mul_unipotent _ l (forall_pointHom_inv hp')
    have hc' := forall_pointHom_inv hc
    rw [show pointsMap k H (pointHom (p' * u')) (universalPoint k H) = p' * u' from
        Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl)),
      V.columnMinor_mul_right fun a ha => hu' a (attractorIdeal_le_unipotentIdeal _ _ ha),
      V.lowMinor_of_unipotent hu', mul_one, ← inv_inv p', ← hcv, mul_inv_rev,
      V.columnMinor_mul_right fun a ha => hc' a (attractorIdeal_neg_le_fixedIdeal _ _ ha),
      h _ (forall_pointHom_inv hv), zero_mul]
  refine hg ?_
  rw [show g = pointsMap k H (pointHom g) (universalPoint k H) from
    Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl)), V.columnMinor_pointsMap, ha, map_zero]

/-- **The lowest weight.**  Let `m` be a cocharacter such that the points with limit `1` for `l`
have the limit `1` for `m`.  Among the minors that do not vanish the least value of `m` on the rows
is taken only if the rows are a permutation of the columns. -/
theorem perm_or_sum_lt_of_columnMinor_ne_zero {m : X →+ ℤ}
    (hm : unipotentIdeal (innerAction φ) m ≤ unipotentIdeal (innerAction φ) l)
    {f : V.LowIndex l e → Fin n} {g : Points k H R} (hg : V.columnMinor f g ≠ 0) :
    (∃ σ : Equiv.Perm (V.LowIndex l e), f = fun i => (σ i : Fin n)) ∨
      ∑ i : V.LowIndex l e, m (V.χ i) < ∑ i, m (V.χ (f i)) := by
  obtain ⟨w, hw, hfw⟩ := V.exists_unipotent_columnMinor_ne_zero hg
  have hmat : ∀ i j, m (V.χ i) ≤ m (V.χ j) → V.mat w i j = if i = j then 1 else 0 :=
    fun i j hij => V.mat_of_unipotent (l := -m) (by rw [neg_neg]; exact fun a ha => hw a (hm ha))
      (by simpa using hij)
  rw [columnMinor, Matrix.det_apply] at hfw
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfw
  have hσ' : ∀ i, V.mat w (f (σ i)) i ≠ 0 := fun i h0 => hσ (by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.submatrix_apply, h0]), smul_zero])
  have hle : ∀ i, f (σ i) = i ∨ m (V.χ i) < m (V.χ (f (σ i))) := fun i => by
    by_contra! hi
    exact hσ' i (by rw [hmat _ _ hi.2, if_neg hi.1])
  by_cases hall : ∀ i, f (σ i) = i
  · exact .inl ⟨σ.symm, funext fun i => by rw [← hall, Equiv.apply_symm_apply]⟩
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    refine .inr ?_
    rw [← Equiv.sum_comp σ fun i => m (V.χ (f i))]
    exact Finset.sum_lt_sum (fun i _ => (hle i).elim (fun hi => by rw [hi]) le_of_lt)
      ⟨j, Finset.mem_univ j, (hle j).resolve_left hj⟩

end HopfAlgebra.WeightRep

end
