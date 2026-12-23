/-
The vector representations of types B, C and D: irreducibility and a rescaled basis.
-/
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.VectorEntries
import Canon.Lemmas.Hopf.FRT.ClassicalBridge
import Canon.Lemmas.Hopf.FRT.ClassicalSemisimple
import Canon.Lemmas.Hopf.FRT.ClassicalVectorRepBCD
import Canon.Lemmas.Hopf.FRT.GaugeRep

/-!
# The vector representations of types `B`, `C` and `D`

At a parameter that is no root of unity the matrices of the vector representation of a classical
series are all the matrices: the torus has different eigenvalues on the basis vectors, and the
generators `E i` and `F i` connect every basis vector with the last one.

The closed formula `YangBaxter.vectorBraiding` for the braiding is written in another basis, in
which the first vector has the highest weight.

## Main definitions and results

* `MixedLemmas.VectorRep.surjective`: the vector representation is irreducible.
* `MixedLemmas.VectorRep.frontRep`: the vector representation in the basis of the closed formula.
* `MixedLemmas.VectorRep.frontRep_K_neg_twoRho`: the twist of the quantum trace in this basis.
-/

open Matrix QuantumGroup Bialgebra.FRT FurtherTheory.ClassicalRMatrix

open ClassicalSeries (A)

universe u

namespace MixedLemmas.VectorRep

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}
  {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
  (hπ : S.IsVectorRepresentation n t π) (hn : S.minParam ≤ n)
  (ht : ∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1)
include hn ht

omit hn in
/-- The powers of a parameter that is no root of unity are different. -/
theorem zpow_injective : Function.Injective fun m : ℤ => t ^ m :=
  injective_zpow_iff_not_isOfFinOrder.2 fun h => by
    obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact ht m hm.ne' h

/-- Two basis vectors have different eigenvalues for some `K i`. -/
theorem exists_zpow_ne {a b : Fin (S.dim n)} (hab : a ≠ b) :
    ∃ i, ((t ^ S.rootWeightPairing n i a : kˣ) : k) ≠
      ((t ^ S.rootWeightPairing n i b : kˣ) : k) := by
  by_contra! h
  refine hab (coordinate_injective hn (funext fun i => ?_))
  have hd : ((S.cartanDatum n).d i : ℤ) ≠ 0 := by exact_mod_cast ((S.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  rw [d_mul_coordinate hn, d_mul_coordinate hn]
  exact zpow_injective ht (Units.ext (h i))

include hπ

/-- The projection onto a basis vector is the matrix of an element of the quantum group. -/
theorem single_mem_range (a : Fin (S.dim n)) : single a a 1 ∈ π.range := by
  have hK : ∀ i, (fun a => ((t ^ S.rootWeightPairing n i a : kˣ) : k)) ∈
      π.range.comap (diagonalAlgHom k) := fun i => ⟨_, (hπ i).1⟩
  rw [← diagonal_single]
  change Pi.single a 1 ∈ π.range.comap (diagonalAlgHom k)
  have key : ∀ b, b ≠ a → ∃ f ∈ π.range.comap (diagonalAlgHom k), f a = 1 ∧ f b = 0 := by
    intro b hb
    obtain ⟨i, hi⟩ := exists_zpow_ne hn ht hb.symm
    refine ⟨_, Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (hK i) (Subalgebra.algebraMap_mem _
      ((t ^ S.rootWeightPairing n i b : kˣ) : k)))
      (((t ^ S.rootWeightPairing n i a : kˣ) : k) - ((t ^ S.rootWeightPairing n i b : kˣ) : k))⁻¹,
      ?_, ?_⟩
    · exact inv_mul_cancel₀ (sub_ne_zero.2 hi)
    · simp
  choose! f hf hfa hfb using key
  have e : Pi.single a 1 = ∏ b ∈ Finset.univ.erase a, f b := by
    funext c
    rw [Finset.prod_apply]
    rcases eq_or_ne c a with rfl | hc
    · rw [Pi.single_eq_same, Finset.prod_eq_one fun b hb => hfa b (Finset.ne_of_mem_erase hb)]
    · rw [Pi.single_eq_of_ne hc]
      exact (Finset.prod_eq_zero (f := fun b => f b c)
        (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩) (hfb c hc)).symm
  rw [e]
  exact Subalgebra.prod_mem _ fun b hb => hf b (Finset.ne_of_mem_erase hb)

/-- **The vector representation is irreducible**: the quantum group acts by all the matrices. -/
theorem surjective : Function.Surjective π := by
  have ht4 := ht 4 four_ne_zero
  have hedge : ∀ {x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))} {r a : Fin (S.dim n)},
      π x r a ≠ 0 → single r a 1 ∈ π.range := by
    intro x r a h
    have h1 := π.range.mul_mem (π.range.mul_mem (single_mem_range hπ hn ht r) ⟨x, rfl⟩)
      (single_mem_range hπ hn ht a)
    rw [single_mul_mul_single, one_mul, mul_one] at h1
    simpa [smul_single, inv_mul_cancel₀ h] using π.range.smul_mem h1 (π x r a)⁻¹
  have htop : ∀ (m : ℕ) (a b : Fin (S.dim n)), (a : ℕ) + m + 1 = S.dim n →
      (b : ℕ) + 1 = S.dim n → single a b 1 ∈ π.range ∧ single b a 1 ∈ π.range := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b ha hb
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain rfl : a = b := Fin.ext (by omega)
        exact ⟨single_mem_range hπ hn ht a, single_mem_range hπ hn ht a⟩
      obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn t (a := a) (by omega)
      have hlt := Fin.lt_def.1 (vectorE_shift hn hr).1
      have := r.isLt
      obtain ⟨h1, h2⟩ := ih (m + a - r) (by omega) r b (by omega) hb
      have h3 := hedge (r := r) (a := a) (by rwa [(hπ i).2.1])
      have h4 := hedge (r := a) (a := r) (by
        rw [(hπ i).2.2]
        exact (vectorF_ne_zero_iff ht4 i a r).2 hr)
      have h5 := π.range.mul_mem h4 h1
      have h6 := π.range.mul_mem h2 h3
      rw [single_mul_single_same, one_mul] at h5 h6
      exact ⟨h5, h6⟩
  intro M
  suffices h : M ∈ π.range from h
  rw [matrix_eq_sum_single M]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  have := a.isLt
  have := b.isLt
  have h1 := (htop (S.dim n - 1 - a) a ⟨S.dim n - 1, by omega⟩ (by omega) (by simp; omega)).1
  have h2 := (htop (S.dim n - 1 - b) b ⟨S.dim n - 1, by omega⟩ (by omega) (by simp; omega)).2
  have h3 := π.range.smul_mem (π.range.mul_mem h1 h2) (M a b)
  rwa [single_mul_single_same, smul_single, smul_eq_mul, mul_one, mul_one] at h3

omit hπ hn ht in
/-- Along a simple root the exponents of `ρ` go down by the symmetrizer. -/
theorem rhoExponent_sub (hS : S ≠ A) (hn : S.minParam ≤ n) {i : Fin (S.rank n)}
    {r a : Fin (S.dim n)} (h : S.vectorE n t i r a ≠ 0) :
    S.rhoExponent n a - S.rhoExponent n r = (S.cartanDatum n).d i := by
  have hN := ClassicalSeries.dim_eq hS n
  have := r.isLt
  have hp := vectorE_position hn h
  change _ = ((S.symmetrizer n i : ℕ) : ℤ)
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [ClassicalSeries.rhoExponent, ClassicalSeries.symmetrizer,
      ClassicalSeries.minParam, reduceCtorEq, ClassicalSeries.orthogonal.injEq,
      Bool.false_eq_true, if_false, if_true, false_and, true_and, false_or, or_false, ne_eq,
      not_false_eq_true] at hN hp hn ⊢ <;>
    split_ifs <;> push_cast <;> omega

omit hπ hn ht in
/-- The pairing of `2 ρ` with a weight of the vector representation. -/
theorem sum_twoRho_mul (hS : S ≠ A) (hn : S.minParam ≤ n) (a : Fin (S.dim n)) :
    ∑ i, (S.cartanDatum n).twoRho i * S.rootWeightPairing n i a = -(2 * S.rhoExponent n a) := by
  have hC := ClassicalSeries.isFiniteType_cartanDatum hS hn
  set f : Fin (S.dim n) → ℤ := fun a =>
    ∑ i, (S.cartanDatum n).twoRho i * S.rootWeightPairing n i a + 2 * S.rhoExponent n a with hf
  have hstep : ∀ {i : Fin (S.rank n)} {r a : Fin (S.dim n)},
      S.vectorE n (1 : ℚˣ) i r a ≠ 0 → f r = f a := by
    intro i r a h
    have h1 := rhoExponent_sub hS hn h
    have h2 := hC.form_twoRho_simpleRoot i
    have h3 : ∑ j, (S.cartanDatum n).twoRho j * S.rootWeightPairing n j r =
        ∑ j, (S.cartanDatum n).twoRho j * S.rootWeightPairing n j a +
          (S.cartanDatum n).form (S.cartanDatum n).twoRho ((S.cartanDatum n).simpleRoot i) := by
      rw [CartanDatum.form, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [CartanDatum.simpleRoot, form_eq hn, ← mul_add]
      congr 1
      simp only [ClassicalSeries.rootWeightPairing, dotProduct, (vectorE_shift hn h).2, mul_add,
        Finset.sum_add_distrib]
    simp only [hf, h3, h2]
    linarith
  have hconst : ∀ (m : ℕ) (a b : Fin (S.dim n)), (a : ℕ) + m + 1 = S.dim n →
      (b : ℕ) + 1 = S.dim n → f a = f b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b ha hb
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show a = b from Fin.ext (by omega)]
      obtain ⟨i, r, hr⟩ := exists_vectorE_ne_zero hn (1 : ℚˣ) (a := a) (by omega)
      have hlt := Fin.lt_def.1 (vectorE_shift hn hr).1
      have := r.isLt
      rw [← hstep hr]
      exact ih (m + a - r) (by omega) r b (by omega) hb
  have hrev : f a.rev = -f a := by
    have h1 := ClassicalSeries.rhoExponent_rev hS n a
    have h2 : ∀ i, S.rootWeightPairing n i a.rev = -S.rootWeightPairing n i a := fun i => by
      simp only [ClassicalSeries.rootWeightPairing, dotProduct, ClassicalSeries.vectorWeight,
        hS, ne_eq, not_false_eq_true, true_and, Fin.rev_rev, ← mul_neg, ← Finset.sum_neg_distrib,
        neg_sub]
    simp only [hf, h1, h2, mul_neg, Finset.sum_neg_distrib]
    ring
  have := a.isLt
  have := a.rev.isLt
  have h1 := hconst (S.dim n - 1 - a) a ⟨S.dim n - 1, by omega⟩ (by omega) (by simp; omega)
  have h2 := hconst (S.dim n - 1 - a.rev) a.rev ⟨S.dim n - 1, by omega⟩ (by omega)
    (by simp; omega)
  have h3 : f a = 0 := by omega
  simp only [hf] at h3
  linarith

omit hn ht hπ

/-- The vector representation in the basis of the closed formula for its braiding: the basis is
rescaled by the gauge of the series and taken in the opposite order, so that the first vector has
the highest weight. -/
noncomputable def frontRep
    (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) :
    Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
  (Matrix.reindexAlgEquiv k k Fin.revPerm).toAlgHom.comp (rescaleRep (S.gauge_ne_zero n t) π)

/-- The entries of the representation in the new basis. -/
theorem frontRep_apply (π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k)
    (x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))) (a b : Fin (S.dim n)) :
    frontRep π x a b = (S.gauge n t a.rev)⁻¹ * S.gauge n t b.rev * π x a.rev b.rev := by
  rfl

include hπ in
/-- The torus in the new basis. -/
theorem frontRep_K (μ : Fin (S.rank n) →₀ ℤ) :
    frontRep π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) μ) =
      diagonal fun a => ((t ^ ∑ i, μ i * S.rootWeightPairing n i a.rev : kˣ) : k) := by
  ext a b
  rw [frontRep_apply, ClassicalSeries.IsVectorRepresentation.map_K hπ]
  rcases eq_or_ne a b with rfl | h
  · simp only [diagonal_apply_eq]
    rw [inv_mul_cancel₀ (S.gauge_ne_zero n t _), one_mul]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Fin.rev_injective.ne h), mul_zero]

include hπ in
/-- The twist of the quantum trace in the new basis. -/
theorem frontRep_K_neg_twoRho (hS : S ≠ A) (hn : S.minParam ≤ n) :
    frontRep π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) (-(S.cartanDatum n).twoRho)) =
      diagonal fun a => ((t ^ S.scale : kˣ) : k) ^
        (-YangBaxter.vectorRho S.formParity (S.dim n) a) := by
  rw [frontRep_K hπ]
  congr 1
  funext a
  have h1 := sum_twoRho_mul hS hn a.rev
  have h2 := ClassicalSeries.rhoExponent_rev hS n a
  have h3 := ClassicalSeries.scale_mul_vectorRho hS n a
  rw [← Units.val_zpow_eq_zpow_val, ← zpow_natCast t S.scale, ← zpow_mul]
  congr 2
  simp only [Finsupp.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg, h1, h2, h3]
  ring

include hπ in
/-- Every matrix is the matrix of an element of the quantum group in the new basis. -/
theorem frontRep_surjective (hn : S.minParam ≤ n) (ht : ∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1) :
    Function.Surjective (frontRep π) := fun M => by
  have hg := S.gauge_ne_zero n t
  obtain ⟨x, hx⟩ := surjective hπ hn ht
    (Matrix.of fun a b => S.gauge n t a * (S.gauge n t b)⁻¹ * M a.rev b.rev)
  refine ⟨x, Matrix.ext fun a b => ?_⟩
  have h1 := hg a.rev
  have h2 := hg b.rev
  rw [frontRep_apply, hx, Matrix.of_apply, Fin.rev_rev, Fin.rev_rev]
  field_simp

end MixedLemmas.VectorRep
