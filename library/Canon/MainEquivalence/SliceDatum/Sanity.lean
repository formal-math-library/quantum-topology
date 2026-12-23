/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BorelTorus.Sanity
import Canon.Lemmas.ComplementaryLemmas.MainEquivalence.RationalSolutions
import Canon.Lemmas.MainEquivalence.Slice.CentralTwists
import Canon.Lemmas.SatakeTheory.Parabolic.Regular
import Canon.Lemmas.SatakeTheory.Parabolic.Triangular
import Canon.MainEquivalence.SpecialLinearDatum

/-!
# Tests of the conditions on a connection under a Levi subgroup

Over the rational functions in `t` the connection `d + t l` under a maximal torus satisfies them, if
the torus is the centraliser of `l`.
-/

noncomputable section

universe u

open ComplementaryLemmas HopfAlgebra Polynomial PositiveGradedBialgebra SatakeTheory.Parabolic TrivSqZeroExt

namespace MainEquivalence.SliceDatumSanity

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {n : ℕ}

omit [IsAlgClosed k] in
/-- A matrix of rational functions with the derivative `[t w, Y] + α A` is zero, and so is the
constant `α`, if `w` is diagonal with integral entries and `A` has one constant entry, at different
weights. -/
theorem eq_zero_of_map_derivation [CharZero k] {w : Fin n → ℤ} {i j : Fin n} (hij : w i ≠ w j)
    {Y : Matrix (Fin n) (Fin n) (FractionRing k[X])} {α : FractionRing k[X]}
    (hα : rationalDerivation k α = 0) (hY : ∀ p q, w p = w q → Y p q = 0)
    {C : Matrix (Fin n) (Fin n) (FractionRing k[X])}
    (hC : C = algebraMap k[X] (FractionRing k[X]) X •
      Matrix.diagonal fun i => (w i : FractionRing k[X]))
    (h : Y.map (rationalDerivation k) = C * Y - Y * C + α • Matrix.single i j 1) :
    Y = 0 ∧ α = 0 := by
  have e (p q : Fin n) : rationalDerivation k (Y p q) = algebraMap _ _
      (Polynomial.C ((w p - w q : ℤ) : k) * X) * Y p q + α * Matrix.single i j 1 p q := by
    have := congrFun (congrFun h p) q
    simp only [hC, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul] at this
    rw [this, map_mul, map_intCast, map_intCast]
    push_cast
    ring
  have hc (p q : Fin n) : rationalDerivation k (α * Matrix.single i j 1 p q) = 0 := by
    rw [Matrix.single_apply]
    split_ifs <;> simp [hα]
  have key (p q : Fin n) (hpq : w p ≠ w q) : Y p q = 0 ∧ α * Matrix.single i j 1 p q = 0 :=
    eq_zero_of_derivation_eq (Int.cast_ne_zero.2 (sub_ne_zero.2 hpq)) (hc p q) (e p q)
  refine ⟨Matrix.ext fun p q => ?_, by simpa using (key i j hij).2⟩
  by_cases hpq : w p = w q
  · exact hY p q hpq
  · exact (key p q hpq).1

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- A maximal torus lies in every parabolic subgroup which it defines. -/
theorem attractorIdeal_le_ker (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (x : Λ →+ ℤ) :
    attractorIdeal (innerAction φ) x ≤ RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k Λ) := by
  intro a ha
  have h := mem_attractorPoints.1
    (torusPoint_mem_attractorPoints φ x (AddMonoidAlgebra.of k Λ)) a ha
  have e : AddMonoidAlgebra.lift k _ Λ (AddMonoidAlgebra.of k Λ) = AlgHom.id k _ := by
    ext x
    simp
  exact (congrArg (fun f : _ →ₐ[k] AddMonoidAlgebra k Λ => f (φ a)) e).symm.trans h

/-- The trivial connection does not satisfy the conditions: it has horizontal matrices of weight
`1`. -/
theorem not_isSliceDatum_one {E : Type u} [Field E] [Algebra k E] (V : WeightRep P.torus n)
    (D : Derivation k E E) (l : Λ →+ ℤ) (A B : Matrix (Fin n) (Fin n) E) :
    ¬ IsSliceDatum V D l 1 A B := by
  intro h
  have h1 : (V.mat (1 : Points k H (DualNumber E))).map snd = 0 := by
    ext i j
    rw [V.mat_one, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hA : A ≠ 0 := fun hA => one_ne_zero (h.not_exact_A 0 1 D.map_one_eq_zero (fun _ _ _ => rfl)
    (by ext; simp [hA])).2
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h0
    exact hA (Matrix.ext h0)
  have hw : l (V.χ i) = l (V.χ j) + 1 := not_not.1 (mt (h.weight_A i j) hij)
  have := (h.not_exact_A (Matrix.single i j 1) 0 (map_zero D) (fun p q hpq => ?_) ?_).1
  · simpa using congrFun (congrFun this i) j
  · rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    omega
  · rw [h1]
    ext p q
    rw [Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp

omit [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAlgClosed k] in
/-- The ideal of the centraliser of `l` lies in each ideal that contains those of the attractors of
`l` and `-l`. -/
theorem fixedIdeal_le {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {I : Ideal H}
    (h₁ : attractorIdeal (innerAction φ) l ≤ I) (h₂ : attractorIdeal (innerAction φ) (-l) ≤ I) :
    fixedIdeal (innerAction φ) l ≤ I := by
  refine Ideal.span_le.2 ?_
  rintro a ⟨y, hy, ha⟩
  rcases hy.lt_or_gt with hy | hy
  · exact h₁ (Ideal.subset_span ⟨y, hy, ha⟩)
  · exact h₂ (Ideal.subset_span ⟨y, neg_lt_zero.2 hy, ha⟩)

/-- A connection with values in a maximal torus is reducible under every larger centraliser. -/
theorem fixedIdeal_eq_ker_of_isSliceDatum [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {E : Type u} [Field E] [Algebra k E] {V : WeightRep P.torus n}
    {D : Derivation k E E} {l : Λ →+ ℤ} {c₀ : Points k H (DualNumber E)}
    {A B : Matrix (Fin n) (Fin n) E} (h : IsSliceDatum V D l c₀ A B)
    (h₀ : ∀ f, P.torus f = 0 → pointHom c₀ f = 0) :
    fixedIdeal (innerAction P.torus) l = RingHom.ker (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) := by
  classical
  have := hH.1
  have : P.borel.IsHopfIdeal k := P.isBorel.1.1.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨x, -, hx, -⟩ := P.exists_isPositiveGrading_radical hH
  have h₁ (f) := subgroupPoints_vanish (k := k) (fixedIdeal (innerAction P.torus) l)
    (1 : Points _ _ E) (a := f)
  rw [map_one] at h₁
  have key (z : Λ →+ ℤ) : attractorIdeal (innerAction P.torus) z ≤
      fixedIdeal (innerAction P.torus) l := by
    refine h.attractorIdeal_le 1 h₁ z fun f hf => ?_
    have e : gauge D c₀ 1 = c₀ := by simp [gauge]
    exact e.symm ▸ h₀ f (attractorIdeal_le_ker P.torus z hf)
  refine le_antisymm (fixedIdeal_le (attractorIdeal_le_ker _ l) (attractorIdeal_le_ker _ (-l))) ?_
  rw [← fixedIdeal_eq_ker hH P fun α hα => (hx α hα).ne']
  exact fixedIdeal_le (key x) (key (-x))

/-- Let a torus be the centraliser of the cocharacter `l`. The connection `d + t l` over the
rational functions in `t` satisfies the conditions, with two constant matrices. -/
theorem isSliceDatum_twistPoint [CharZero k] {l : Λ →+ ℤ}
    (hl : fixedIdeal (innerAction P.torus) l = RingHom.ker (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))
    (V : WeightRep P.torus n) {i j : Fin n} (hij : l (V.χ i) = l (V.χ j) + 1) :
    IsSliceDatum V (rationalDerivation k) l
      (twistPoint P.torus l (algebraMap k[X] (FractionRing k[X]) X))
      (Matrix.single i j 1) (Matrix.single j i 1) := by
  have hC := map_snd_mat_twistPoint P.torus l V (algebraMap k[X] (FractionRing k[X]) X)
  refine
    { fst_eq_one := pointsMap_fst_twistPoint ..
      mem_levi := fun f hf => ?_
      weight_A := fun p q h => ?_
      weight_B := fun p q h => ?_
      attractorIdeal_le := fun _ _ x _ => hl ▸ attractorIdeal_le_ker P.torus x
      not_exact_A := fun Y α hα hY h => eq_zero_of_map_derivation (w := fun i => l (V.χ i))
        (by omega) hα (fun p q hpq => hY p q hpq.le) hC h
      not_exact_B := fun Y α hα hY h => eq_zero_of_map_derivation (w := fun i => l (V.χ i))
        (by omega) hα (fun p q hpq => hY p q hpq.ge) hC h }
  · have hf' : P.torus f = 0 := hl.le hf
    change AddMonoidAlgebra.lift k _ Λ _ (P.torus f) = 0
    rw [hf', map_zero]
  · rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h hij
  · rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h hij.symm

/-- Every root is the difference of two weights of a faithful representation, at which it has a
coefficient that is not zero. -/
theorem exists_c_ne_zero [CharZero k] [Algebra.FiniteType k H] (V : WeightRep P.torus n) {α : Λ}
    (hα : α ∈ P.roots) : ∃ i j, V.c i j ≠ 0 ∧ V.χ i = V.χ j + α := by
  obtain ⟨ξ, hξ, h0⟩ := (Submodule.ne_bot_iff _).1 hα.2
  by_contra! h
  refine h0 (V.ext_formMat (Matrix.ext fun i j => ?_))
  rcases V.formMat_eq_zero_or (P.mem_weightSpace_iff_forall_lie.1 hξ) i j with h1 | h1
  · rw [h1]
    simp
  · have h2 : V.c i j = 0 := not_not.1 fun h3 => h i j h3 h1
    simp [WeightRep.formMat_apply, h2]

/-- A cocharacter is central only if all roots vanish on it. -/
theorem fixedIdeal_ne_bot [CharZero k] [Algebra.FiniteType k H] {α : Λ} (hα : α ∈ P.roots)
    {l : Λ →+ ℤ} (hl : l α ≠ 0) : fixedIdeal (innerAction P.torus) l ≠ ⊥ := by
  obtain ⟨n, -, V, -⟩ := exists_weightRep P.torus
  obtain ⟨i, j, h0, h⟩ := exists_c_ne_zero V hα
  refine (Submodule.ne_bot_iff _).2 ⟨V.c i j, Ideal.subset_span ⟨_, ?_, c_mem_grading V i j⟩, h0⟩
  rwa [h, add_sub_cancel_left]

/-- The centraliser of `l` need not be a maximal Levi subgroup: there is such a connection under the
diagonal matrices of the special linear group of degree `3`. They lie in the parabolic subgroup of a
cocharacter `x` that is no multiple of `l` up to a central cocharacter. -/
theorem exists_isSliceDatum_not_maximal (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H) (Λ : Type u) (_ : AddCommGroup Λ)
      (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ) (P : BorelTorus k H Λ) (n : ℕ)
      (V : WeightRep P.torus n) (l x : Λ →+ ℤ) (c₀ : Points k H (DualNumber (FractionRing k[X])))
      (A B : Matrix (Fin n) (Fin n) (FractionRing k[X])),
      IsSliceDatum V (rationalDerivation k) l c₀ A B ∧
        attractorIdeal (innerAction P.torus) x ≤ fixedIdeal (innerAction P.torus) l ∧
          ∀ r : ℤ, fixedIdeal (innerAction P.torus) (x - r • l) ≠ ⊥ := by
  obtain ⟨H, _, _, hH, _, P, hroots, -⟩ := BorelTorusSanity.exists_of_rootDatum k
    (specialLinear (ULift.{u} (Fin 3))) (specialLinearBase 2)
  have := hH.1
  obtain ⟨n, -, V, -⟩ := exists_weightRep P.torus
  let I := ULift.{u} (Fin 3)
  let ev (a b : Fin 3) : Module.Dual ℤ (sumZero I) →+ ℤ :=
    (Module.Dual.eval ℤ _ (coordinateDifference (⟨a⟩ : I) ⟨b⟩)).toAddMonoidHom
  have hev (a b : Fin 3) (c : DistinctPair I) : ev a b ((specialLinear I).root c) =
      (Pi.single a 1 - Pi.single b 1 : Fin 3 → ℤ) c.1.1.down -
        (Pi.single a 1 - Pi.single b 1 : Fin 3 → ℤ) c.1.2.down := by
    have h (x y : I) : (Pi.single x 1 : I → ℤ) y = (Pi.single x.down 1 : Fin 3 → ℤ) y.down := by
      simp [Pi.single_apply]
    change (coordinateDifference (⟨a⟩ : I) ⟨b⟩).1 c.1.1 -
      (coordinateDifference (⟨a⟩ : I) ⟨b⟩).1 c.1.2 = _
    simp only [coordinateDifference, Pi.sub_apply, h]
  have hl : ∀ α ∈ P.roots, ev 0 2 α ≠ 0 := by
    rw [hroots]
    rintro _ ⟨⟨⟨⟨a⟩, ⟨b⟩⟩, h⟩, rfl⟩
    rw [hev]
    have : a ≠ b := fun h' => h (congrArg ULift.up h')
    revert a b
    decide
  have hfix := fixedIdeal_eq_ker hH P fun α hα => hl α (P.positiveRoots_subset hα)
  have h01 : (specialLinear I).root ⟨(⟨0⟩, ⟨1⟩), by decide⟩ ∈ P.roots := hroots ▸ ⟨_, rfl⟩
  have h12 : (specialLinear I).root ⟨(⟨1⟩, ⟨2⟩), by decide⟩ ∈ P.roots := hroots ▸ ⟨_, rfl⟩
  obtain ⟨i, j, -, hij⟩ := exists_c_ne_zero V h01
  refine ⟨H, _, _, _, _, _, _, P, n, V, ev 0 2, ev 0 1, _, _, _, isSliceDatum_twistPoint hfix V
    (i := i) (j := j) ?_, hfix ▸ attractorIdeal_le_ker P.torus _, fun r => ?_⟩
  · rw [hij, map_add, hev]
    rfl
  · by_cases hr : r = 2
    · refine fixedIdeal_ne_bot h12 ?_
      subst hr
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hev, hev]
      decide
    · refine fixedIdeal_ne_bot h01 ?_
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hev, hev]
      simpa [sub_eq_zero] using Ne.symm hr

end MainEquivalence.SliceDatumSanity

end
