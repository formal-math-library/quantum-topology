import Canon.Bridge.Proofs.QuantumGroup.Formal.Monomials
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup

/-!
# Root vectors and monomials of the quantum group over formal power series

The root vectors of a word in `Canon.FormalQuantumGroup` are the values at the generators of
Lusztig's symmetries, which descend to this algebra in finite type.  The isomorphism with the
official quantum group at `q = e^{ℏ / 2}` takes them, and the monomials
`F^(m) K_m H^κ E^(n)` formed with them, to the official ones.

## Main results

* `Published3.Links.FormalQuantumGroup.equiv_rootVectorE`,
  `Published3.Links.FormalQuantumGroup.equiv_rootVectorF`: the root vectors of a word.
* `Published3.Links.FormalQuantumGroup.equiv_pbwMonomial`: the monomials of a word.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ}

omit [DecidableEq I] in
/-- The element of a simple root is the exponential `K_i`. -/
theorem K_single (i : I) :
    K C.toOther.a d (Finsupp.single i (1 : ℤ)) = mk C.toOther.a d (kSeries d i (freeH i)) := by
  rw [K, kSeries, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp)]
  simp

omit [DecidableEq I] in
/-- The element `K_γ` of the root lattice. -/
theorem equiv_K (hd : ∀ i, (d i : k) = C.d i) (γ : I →₀ ℤ) :
    equiv C d hd (K C.toOther.a d γ) = UhB.rootK k C (halfParameter k) γ := by
  refine (equiv_mk hd _).trans (congrArg (UhB.mk k C (halfParameter k)) ?_)
  have h : symbols I k (∑ i, (algebraMap ℤ k (γ i) * half d i) • freeH i) =
      algebraMap ℚ k (1 / 2) • UhB.preRootH k C γ := by
    rw [Bridge.UhFormal.half_smul_preRootH, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, symbols_freeH, half, hd, eq_intCast]
  rw [series_apply, halfParameter, exp_subst_cartanArg]
  refine (mapAlgHom_expSeries_apply (symbols I k).toAlgHom _).trans ?_
  refine Eq.trans ?_ (mapAlgHom_expSeries_apply (Polynomial.aeval (R := k)
    (UhB.preRootH k C γ)) _).symm
  rw [map_smul, Polynomial.aeval_X]
  exact congrArg expSeries h

omit [DecidableEq I] in
/-- The element of the negative of a simple root is the exponential `K_i⁻¹`. -/
theorem K_single_neg (i : I) :
    K C.toOther.a d (Finsupp.single i (-1 : ℤ)) = mk C.toOther.a d (kSeries d i (-freeH i)) := by
  rw [K, kSeries, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp)]
  simp

variable (C d) in
/-- The four kinds of symbols of the official substitutions, read in the quantum group. -/
def symbolLift : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I) →ₐ[k⟦X⟧] Canon.FormalQuantumGroup C.toOther.a d :=
  FreeAlgebra.lift k⟦X⟧ (Sum.elim (E C.toOther.a d) (Sum.elim (F C.toOther.a d)
    (Sum.elim (fun j => K C.toOther.a d (Finsupp.single j (1 : ℤ)))
      fun j => K C.toOther.a d (Finsupp.single j (-1 : ℤ)))))

/-- The official substitution at a letter is the symmetry of the letter. -/
theorem symbolLift_comp_braidSubst (hd : ∀ i, (d i : k) = C.d i) (i : I)
    (T : Canon.FormalQuantumGroup C.toOther.a d →ₐ[k⟦X⟧] Canon.FormalQuantumGroup C.toOther.a d)
    (hT : ∀ u, T (mk C.toOther.a d u) =
      mk C.toOther.a d (Canon.HAdic.extend (braidSymmetry C.toOther.a d i) u)) :
    (symbolLift C d).comp (braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i) =
      T.comp (symbolLift C d) := by
  have hK : ∀ (γ : I →₀ ℤ), T (K C.toOther.a d γ) =
      K C.toOther.a d (C.toOther.rootLattice.reflection i γ) := braidSymmetry_K hT hd
  have hrefl : ∀ (j : I) (e : ℤ), C.toOther.rootLattice.reflection i (Finsupp.single j e) =
      Finsupp.single j e - Finsupp.single i (C.cartan i j * e) := fun j e => by
    rw [← Canon.CartanDatum.simpleReflection, CartanDatum.simpleReflection_toOther_apply,
      CartanDatum.rootLatticeReflection_apply]
    simp [CartanDatum.simpleCoroot, mul_comm]
  refine FreeAlgebra.hom_ext (funext fun z => ?_)
  simp only [Function.comp_apply, AlgHom.comp_apply, braidSubst, FreeAlgebra.lift_ι_apply]
  rcases z with j | j | j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [show symbolLift C d (FreeAlgebra.ι k⟦X⟧ (Sum.inl j)) = E C.toOther.a d j by
      simp [symbolLift], E, hT, Canon.HAdic.extend_apply_C,
      (braidSymmetry_generators C.toOther.a d i j).2.1]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, map_neg, map_mul, map_neg, map_mul, ← K_single]
      simp [symbolLift, F]
    · rw [if_neg hji, if_neg hji, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mk_scalarSeries_mul]
      simp only [dividedPowerB, map_mul, map_smul, map_pow, symbolLift, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, smul_mul_assoc, mul_smul_comm, smul_smul, ← q_eq hd, E]
      congr 1
      simp only [invFactorial, otherQFactorial_eq, CartanDatum.toOther_a]
      ring
  · rw [show symbolLift C d (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl j))) = F C.toOther.a d j by
      simp [symbolLift], F, hT, Canon.HAdic.extend_apply_C,
      (braidSymmetry_generators C.toOther.a d i j).2.2]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, if_pos rfl, map_neg, map_mul, map_neg, map_mul, ← K_single_neg]
      simp [symbolLift, E]
    · rw [if_neg hji, if_neg hji, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mk_scalarSeries_mul]
      simp only [dividedPowerB, map_mul, map_smul, map_pow, symbolLift, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, Sum.elim_inr, smul_mul_assoc, mul_smul_comm, smul_smul, ← q_eq hd, F]
      congr 1
      simp only [invFactorial, otherQFactorial_eq, CartanDatum.toOther_a]
      ring
  all_goals
    simp only [symbolLift, map_mul, map_pow, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hK, hrefl, K_pow, K_pow, K_mul_K, K_mul_K]
    congr 1
    ext l
    by_cases hl : l = i
    · subst hl
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        smul_eq_mul]
      omega
    · simp [Finsupp.single_eq_of_ne hl]

/-- The official substitutions along a word compute the composite of the symmetries. -/
theorem symbolLift_foldr (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (z : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) (x : Free I k)
    (hx : symbolLift C d z = mk C.toOther.a d (PowerSeries.C x)) :
    symbolLift C d (w.foldr (fun i y => braidSubst k⟦X⟧ (UhB.q k (halfParameter k)) C i y) z) =
      mk C.toOther.a d (braidWord C.toOther.a d w x) := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling (d := d) (D := C.toOther)
      (C.isFiniteType_toOther hC) one_ne_zero (fun l => by simp [hd]) i
    rw [List.foldr_cons, ← AlgHom.comp_apply, symbolLift_comp_braidSubst hd i T hT,
      AlgHom.comp_apply, ih, hT]
    rfl

/-- The symbols after the isomorphism are the official generators. -/
theorem equiv_comp_symbolLift (hd : ∀ i, (d i : k) = C.d i) :
    (equiv C d hd).toAlgHom.comp (symbolLift C d) =
      FreeAlgebra.lift k⟦X⟧ (Sum.elim (UhB.E k C (halfParameter k))
        (Sum.elim (UhB.F k C (halfParameter k))
          (Sum.elim (fun i => (UhB.K k C (halfParameter k) i : UhB k C (halfParameter k)))
            fun i => ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ)))) := by
  refine FreeAlgebra.hom_ext (funext fun z => ?_)
  rcases z with j | j | j | j
  · simp [symbolLift]
  · simp [symbolLift]
  · simp [symbolLift, K_single, equiv_kSeries]
  · have h : equiv C d hd (K C.toOther.a d (Finsupp.single j (1 : ℤ))) =
        UhB.K k C (halfParameter k) j := by rw [K_single, equiv_kSeries]
    have h1 : K C.toOther.a d (Finsupp.single j (1 : ℤ)) *
        K C.toOther.a d (Finsupp.single j (-1 : ℤ)) = 1 := by
      rw [K_mul_K, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, K_zero_eq_one]
    have h2 := congrArg (equiv C d hd) h1
    rw [map_mul, h, map_one] at h2
    have h3 := Units.eq_inv_of_mul_eq_one_left h2
    simp only [Function.comp_apply, AlgHom.comp_apply, symbolLift, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
    exact h3

/-- **The root vectors `E_γ`** of a word are the official ones. -/
theorem equiv_rootVectorE (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (r : Fin w.length) :
    equiv C d hd (rootVectorE C.toOther.a d w r) = UhB.posRootVector k C (halfParameter k) w r := by
  rw [Canon.FormalQuantumGroup.rootVectorE, ← symbolLift_foldr hd hC (w.take r)
    (FreeAlgebra.ι k⟦X⟧ (Sum.inl (w.get r))) _ (by simp [symbolLift, E])]
  exact DFunLike.congr_fun (equiv_comp_symbolLift hd) _

/-- **The root vectors `F_γ`** of a word are the official ones. -/
theorem equiv_rootVectorF (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (r : Fin w.length) :
    equiv C d hd (rootVectorF C.toOther.a d w r) = UhB.negRootVector k C (halfParameter k) w r := by
  rw [Canon.FormalQuantumGroup.rootVectorF, ← symbolLift_foldr hd hC (w.take r)
    (FreeAlgebra.ι k⟦X⟧ (Sum.inr (Sum.inl (w.get r)))) _ (by simp [symbolLift, F])]
  exact DFunLike.congr_fun (equiv_comp_symbolLift hd) _

omit [DecidableEq I] in
/-- The monomials in the Cartan elements of the simple roots are the official ones. -/
theorem equiv_cartanMonomial (hd : ∀ i, (d i : k) = C.d i) (n : I →₀ ℕ) :
    equiv C d hd (cartanMonomial C.toOther.a d n) = UhB.cartanMonomial k C (halfParameter k) n := by
  classical
  have h (j : I) : equiv C d hd ((d j : k) • H C.toOther.a d j) =
      UhB.simpleRootH k C (halfParameter k) j := by
    rw [hd, Nat.cast_smul_eq_nsmul, map_nsmul, equiv_H, UhB.simpleRootH]
  refine (Finset.map_noncommProd _ _ _ (equiv C d hd)).trans ?_
  refine (Finset.noncommProd_congr (s₁ := Finset.univ)
    (s₂ := n.support ∪ (Finset.univ \ n.support))
    (g := fun j => UhB.simpleRootH k C (halfParameter k) j ^ n j)
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
    (fun j _ => by rw [map_pow, h]) _).trans ?_
  refine (Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff _ _).trans ?_
  rw [Finset.noncommProd_eq_pow_card (Finset.univ \ n.support) _ _ 1 (fun j hj => by
    rw [Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hj).2, pow_zero]), one_pow, mul_one]
  rfl

/-- **The monomials `F^(m) K_m H^κ E^(n)`** of a word are the official ones. -/
theorem equiv_pbwMonomial (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) (w : List I)
    (m : Fin w.length → ℕ) (κ : I →₀ ℕ) (n : Fin w.length → ℕ) :
    equiv C d hd (pbwMonomial C.toOther d w m κ n) =
      UhB.pbwElement k C (halfParameter k) w (m, κ, n) := by
  have hdp (i : I) (x : Canon.FormalQuantumGroup C.toOther.a d) (l : ℕ) :
      equiv C d hd (algebraMap k⟦X⟧ _ (invFactorial d i l) * x ^ l) =
        dividedPowerB (UhB.q k (halfParameter k) ^ C.d i) (equiv C d hd x) l := by
    rw [← Algebra.smul_def, map_smul, map_pow, invFactorial, otherQFactorial_eq, q_eq hd]
    rfl
  rw [pbwMonomial, UhB.pbwElement, map_mul, map_mul, map_mul, equiv_cartanMonomial, equiv_K,
    map_list_prod, map_list_prod, List.map_reverse, List.map_reverse, List.map_ofFn,
    List.map_ofFn]
  simp only [Function.comp_def, hdp, equiv_rootVectorE hd hC, equiv_rootVectorF hd hC,
    Bridge.UhFormal.wordRoot_toOther]
  rfl

end Published3.Links.FormalQuantumGroup
