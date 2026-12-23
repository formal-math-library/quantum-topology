import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CoreMembership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedCompletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.SlotValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormEven
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootRepresentation

/-!
# Slot values on the completion that keeps track of the mixed form

Twist forms and quantum traces send the even part of the mixed form into `ℤ[v, v⁻¹]`. Since its
monomials lie in the core subalgebra only after multiplication by a power of `t = √ℏ`, this is read
off a table of values at the rescaled monomials up to such a power. Tables of this kind in all
slots but one take the powers of the mixed form to the mixed form in one leg, so integral tables of
this kind take the mixed completion of the plain core to that in one leg.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Theorem 8.11 and Proposition 8.15.

## Main definitions

* `Canon.FormalQuantumGroup.IsLaurentTable`: tables with values in `ℤ[v, v⁻¹]` at a family.
* `Canon.FormalQuantumGroup.evenMixedMonomial`: the monomials of the even part of the mixed form.

## Main results

* `Canon.FormalQuantumGroup.mem_parameterSpan_of_slotValues`: all slots but one on a span.
* `Canon.FormalQuantumGroup.IsStandardData.mem_mixedCompletion_of_slotValues`: on the completion.
* `Canon.FormalQuantumGroup.isLaurentTable_of_linearMap`, `isIntegralTable_of_linearMap`: tables
  of linear functionals, as the quantum traces.
-/

open PowerSeries
open scoped LaurentPolynomial
open LaurentPolynomial (T)

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {n : ℕ}

include h in
/-- One leg of `U_√ℏ` has no torsion. -/
theorem IsStandardData.eq_zero_of_smul_eq_zero_rootPower {r : PowerSeries ℂ} (hr : r ≠ 0)
    {x : RootPower D.a d 1} (hx : r • x = 0) : x = 0 := by
  classical
  obtain ⟨c, -, hcx⟩ := exists_rootExpansion h.isTopologicalBasis x
  suffices hc : c = 0 by
    refine hasAdicSum_rootPower_unique hcx ?_
    simpa [hc, Pi.zero_def] using HasAdicSum.zero (t := (X : PowerSeries ℂ))
      (M := RootPower D.a d 1) (ι := PBWIndex w)
  funext J
  obtain ⟨χ, hχ⟩ := h.isTopologicalBasis.exists_coordinate J
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate (a := D.a) (d := d) (n := 1) fun _ ↦ χ
  have hJ : ∀ K : PBWIndex w, Φ (rootLeg D.a d 0 (pbwMonomial D d w K.1 K.2.1 K.2.2)) =
      if K = J then 1 else 0 := fun K ↦ by
    have := hΦ fun _ ↦ pbwMonomial D d w K.1 K.2.1 K.2.2
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
    rw [this, hχ, apply_ite (HAdic.squareParameter (k := ℂ)), map_one, map_zero]
  have e := hcx.apply_eq Φ hJ
  have : r * Φ x = 0 := by rw [← smul_eq_mul, ← map_smul, hx, map_zero]
  rw [Pi.zero_apply, ← mul_one (c J), ← e]
  exact (mul_eq_zero.1 this).resolve_left hr

section Table

variable {ι : Type*} (E : ι → FormalQuantumGroup D.a d)

/-- The table `f` of values at the rescaled monomials gives Laurent polynomials in `v` at the
family: a power of `t` times each member is in the core subalgebra and has that power times a
Laurent polynomial in `v` as value. -/
def IsLaurentTable (f : PBWIndex w → PowerSeries ℂ) : Prop :=
  ∀ g, ∃ (N : ℕ) (b : PBWIndex w → PowerSeries ℂ), ∃ v ∈ parameterHom.range,
    IsAdicNull (X : PowerSeries ℂ) b ∧
    HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
      ((X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (E g)) ∧
    HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K * f K) ((X : PowerSeries ℂ) ^ N * v)

variable {h E}

/-- An element of the core subalgebra in one leg has an expansion along the indices of one leg. -/
theorem exists_expansion_one {x : RootPower D.a d 1} (hx : x ∈ coreTensorPower D d w h 1) :
    ∃ b : PBWIndex w → PowerSeries ℂ, IsAdicNull (X : PowerSeries ℂ) b ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K) x :=
    by
  obtain ⟨b, hb, hsum⟩ := hx
  let σ : PBWIndex w ≃ (Fin 1 → PBWIndex w) := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  exact ⟨b ∘ σ, fun N ↦ (hb N).preimage σ.injective.injOn, hsum.comp_equiv σ⟩

/-- The table of a linear functional with values in `ℤ[v, v⁻¹]` at the family. -/
theorem isLaurentTable_of_linearMap (σ : RootPower D.a d 1 →ₗ[PowerSeries ℂ] PowerSeries ℂ)
    (hE : ∀ g, ∃ N : ℕ, (X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (E g) ∈
      coreTensorPower D d w h 1)
    (hval : ∀ g, σ (rootLeg D.a d 0 (E g)) ∈ parameterHom.range) :
    IsLaurentTable h E fun K ↦ σ (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) := fun g ↦ by
  obtain ⟨N, hN⟩ := hE g
  obtain ⟨b, hb, hsum⟩ := exists_expansion_one hN
  refine ⟨N, b, _, hval g, hb, hsum, ?_⟩
  simpa [Function.comp_def, smul_eq_mul] using hsum.map σ

/-- The table of a linear functional with values in `ℤ[v, v⁻¹]` at a family is integral for its
multiples by elements of the ring of the integral core. -/
theorem isIntegralTable_of_linearMap {e : ι → FormalQuantumGroup D.a d} {s : ι → PowerSeries ℂ}
    (σ : RootPower D.a d 1 →ₗ[PowerSeries ℂ] PowerSeries ℂ)
    (hcore : ∀ J, s J • rootLeg D.a d (0 : Fin 1) (e J) ∈ coreTensorPower D d w h 1)
    (hsR : ∀ J, s J ∈ rootCyclotomicRing)
    (hval : ∀ J, σ (rootLeg D.a d 0 (e J)) ∈ parameterHom.range) :
    IsIntegralTable h e s fun K ↦ σ (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) := fun J ↦ by
  obtain ⟨b, hb, hsum⟩ := exists_expansion_one (hcore J)
  obtain ⟨g, hg⟩ := hval J
  refine ⟨b, s J * parameterHom g, hb, hsum, ?_,
    mul_mem (hsR J) (parameterHom_mem g), 1, g, one_ne_zero, by simp⟩
  rw [hg]
  simpa [Function.comp_def, smul_eq_mul] using hsum.map σ

include h in
/-- Tables with values in `ℤ[v, v⁻¹]` in all slots but one leave on a combination over
`ℤ[v, v⁻¹]` of tensors of the family a combination of the family in one leg. -/
theorem mem_parameterSpan_of_slotValues {c : (Fin n → PBWIndex w) → PowerSeries ℂ}
    {x : RootPower D.a d n}
    (hx : x ∈ parameterSpan fun J : Fin n → ι ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (E (J i)))
    (hsum : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) x)
    (hE : ∀ g, ∃ N : ℕ, (X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (E g) ∈
      coreTensorPower D d w h 1)
    (i : Fin n) {f : Fin n → PBWIndex w → PowerSeries ℂ}
    (hf : ∀ j, j ≠ i → IsLaurentTable h E (f j)) {y : RootPower D.a d 1}
    (hy : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ (c K * ∏ j ∈ Finset.univ.erase i, f j (K j)) •
      coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) y) :
    y ∈ parameterSpan fun g ↦ rootLeg D.a d (0 : Fin 1) (E g) := by
  classical
  obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  have key : ∀ (j : Fin n) (g : ι), ∃ (N : ℕ) (b : PBWIndex w → PowerSeries ℂ),
      ∃ v ∈ parameterHom.range, IsAdicNull (X : PowerSeries ℂ) b ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K)
        ((X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (E g)) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ b K * Function.update f i 0 j K)
        ((X : PowerSeries ℂ) ^ N * v) := fun j g ↦ by
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨N, hN⟩ := hE g
      obtain ⟨b, hb, hb'⟩ := exists_expansion_one hN
      refine ⟨N, b, 0, zero_mem _, hb, hb', ?_⟩
      simpa [Pi.zero_def] using HasAdicSum.zero (t := (X : PowerSeries ℂ)) (M := PowerSeries ℂ)
        (ι := PBWIndex w)
    · simpa only [Function.update_of_ne hj] using hf j hj g
  choose N b v hv hb hbsum hbv using key
  let deg : (Fin n → ι) → ℕ := fun J ↦ ∑ j, N j (J j)
  let P : ℕ := ∑ J ∈ r.support, deg J
  let q : (Fin n → ι) → PowerSeries ℂ := fun J ↦ (r J : PowerSeries ℂ) * X ^ (P - deg J)
  let val : (Fin n → ι) → PowerSeries ℂ := fun J ↦
    (r J : PowerSeries ℂ) * ∏ j ∈ Finset.univ.erase i, v j (J j)
  have hP : ∀ J ∈ r.support, P - deg J + deg J = P := fun J hJ ↦
    Nat.sub_add_cancel (Finset.single_le_sum (fun J _ ↦ Nat.zero_le _) hJ)
  -- the tensors of the expansions
  have hxq : HasAdicSum (X : PowerSeries ℂ)
      (fun K ↦ (∑ J ∈ r.support, q J * ∏ j, b j (J j) (K j)) • coreTensorBasis D d w h K)
      ((X : PowerSeries ℂ) ^ P • x) := by
    have h' := hasAdicSum_finset_sum r.support fun J _ ↦
      ((hasAdicSum_multilinearMap (legTensor D.a d n) (fun j ↦ hb j (J j))
        fun j ↦ hbsum j (J j)).smul (q J))
    convert h' using 1
    · funext K
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Pi.smul_apply, smul_smul, legTensor_apply, h.coreTensorBasis_eq_prod]
    · rw [← hr, Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      dsimp only [q]
      rw [MultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum, smul_smul, Subring.smul_def,
        smul_smul, mul_assoc, ← pow_add, hP J hJ, mul_comm]
  -- the terms of the partial evaluation
  have hyq : HasAdicSum (X : PowerSeries ℂ)
      (fun K : Fin n → PBWIndex w ↦ ((∑ J ∈ r.support, q J * ∏ j, b j (J j) (K j)) *
        ∏ j ∈ Finset.univ.erase i, f j (K j)) • coreTensorBasis D d w h fun _ : Fin 1 ↦ K i)
      ((X : PowerSeries ℂ) ^ P •
        ∑ J ∈ r.support, val J • rootLeg D.a d (0 : Fin 1) (E (J i))) := by
    have h' := hasAdicSum_finset_sum r.support fun J _ ↦
      ((hasAdicSum_multilinearMap (slotProduct i) (fun j ↦ hb j (J j))
        (v := fun j K ↦ ((Function.update f i 0 j K, coreTensorBasis D d w h fun _ : Fin 1 ↦ K) :
          PowerSeries ℂ × RootPower D.a d 1))
        (fun j ↦ by simpa using hasAdicSum_prodMk (hbv j (J j)) (hbsum j (J j)))).smul (q J))
    convert h' using 1
    · funext K
      simp only [Pi.smul_apply, slotProduct, MultilinearMap.mk'_apply, smul_smul,
        Finset.sum_mul, Finset.sum_smul, mul_assoc]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 3
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    · simp only [slotProduct, MultilinearMap.mk'_apply, Finset.smul_sum, smul_smul,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ congrArg (· • _) ?_
      have hd : deg J = ∑ j ∈ Finset.univ.erase i, N j (J j) + N i (J i) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      simp only [val, q]
      rw [show (X : PowerSeries ℂ) ^ P = X ^ (P - deg J) * X ^ deg J by rw [← pow_add, hP J hJ],
        hd, pow_add]
      ring
  have hcc := coreTensorBasis_coeff_unique h.isTopologicalBasis hxq
    (e := fun K ↦ (X : PowerSeries ℂ) ^ P * c K)
    (by simpa [Pi.smul_def, smul_smul] using hsum.smul ((X : PowerSeries ℂ) ^ P))
  have hXy := hasAdicSum_rootPower_unique (hy.smul ((X : PowerSeries ℂ) ^ P)) <| by
    simpa [Pi.smul_def, smul_smul, congrFun hcc, mul_assoc] using hyq
  rw [← sub_eq_zero, ← smul_sub] at hXy
  rw [sub_eq_zero.1 (h.eq_zero_of_smul_eq_zero_rootPower (pow_ne_zero P X_ne_zero) hXy)]
  exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _
    (⟨val J, mul_mem (r J).2 (prod_mem fun j _ ↦ hv j (J j))⟩ : ↥parameterHom.range)
    (Submodule.subset_span ⟨J i, rfl⟩)

end Table

variable (D d w) in
/-- The monomial `F^(m) K_m K_{2γ} (q; q)_n E^(n)` of the even part of the mixed form. -/
def evenMixedMonomial (J : MixedIndex w) : FormalQuantumGroup D.a d :=
  mixedMonomial D d w (J.1, 2 • J.2.1, J.2.2)

include h in
/-- The powers of the mixed form meet the lattices of the tensors of even monomials in
combinations of the tensors of its even monomials. -/
theorem IsStandardData.mem_parameterSpan_evenMixedMonomial {x : RootPower D.a d n}
    (hU : x ∈ mixedPower D d w n) (hE : x ∈ parameterSpan fun J : Fin n → PBWIndex w ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i))) :
    x ∈ parameterSpan fun J : Fin n → MixedIndex w ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMixedMonomial D d w (J i)) := by
  refine Submodule.span_le.2 ?_ (h.mem_mixedPower_inf_iff.1 ⟨hU, hE⟩)
  rintro _ ⟨J, rfl⟩
  simp only [← legTensor_rootLeg_smul]
  refine multilinearMap_mem_span (legTensor D.a d n) parameterHom.range
    (fun _ L ↦ rootLeg D.a d 0 (evenMixedMonomial D d w L))
    fun i ↦ rootLeg_mem_parameterSpan
      (Submodule.span_mono ?_ (h.scaled_evenMonomial_mem_span (J i)))
  rintro _ ⟨⟨L, γ, hγ⟩, rfl⟩
  exact ⟨(L.1, γ, L.2.2), by simp [evenMixedMonomial, ← hγ]⟩

include h in
/-- Integral tables with values in `ℤ[v, v⁻¹]` on the even part of the mixed form, in all slots
but one, leave on an element of the mixed completion of the plain core an element of that in one
leg. -/
theorem IsStandardData.mem_mixedCompletion_of_slotValues
    (hE : ∀ L, ∃ N : ℕ, (X : PowerSeries ℂ) ^ N • rootLeg D.a d 0 (evenMixedMonomial D d w L) ∈
      coreTensorPower D d w h 1)
    (i : Fin n) {f : Fin n → PBWIndex w → PowerSeries ℂ}
    (hint : ∀ j, j ≠ i → IsIntegralTable h (evenMonomial D d w) (pbwScaleRoot D) (f j))
    (hlau : ∀ j, j ≠ i → IsLaurentTable h (evenMixedMonomial D d w) (f j))
    {x : RootPower D.a d n}
    (hx : x ∈ mixedCompletion
      (braidedCore (evenMonomial D d w) (0 : PBWIndex w → I →₀ ℤ) (pbwScaleRoot D) n)
      (mixedPower D d w n).toAddSubgroup)
    {c : (Fin n → PBWIndex w) → PowerSeries ℂ}
    (hsum : HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) x)
    {y : RootPower D.a d 1} (hy : HasAdicSum (X : PowerSeries ℂ)
      (fun K ↦ (c K * ∏ j ∈ Finset.univ.erase i, f j (K j)) •
        coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) y) :
    y ∈ mixedCompletion
      (braidedCore (evenMonomial D d w) (0 : PBWIndex w → I →₀ ℤ) (pbwScaleRoot D) 1)
      (mixedPower D d w 1).toAddSubgroup := by
  obtain ⟨z, hz, hzx⟩ := hx
  choose u hu huz using fun k ↦ (mem_mixedStep.1 (hz k)).1
  have hux : HasAdicSum (X : PowerSeries ℂ) (fun k ↦ rootPochhammer ℂ k • u k) x := by
    simpa only [huz] using hzx
  have key : ∀ k, ∃ c : (Fin n → PBWIndex w) → PowerSeries ℂ,
      ∃ y ∈ braidedCore (evenMonomial D d w) (0 : PBWIndex w → I →₀ ℤ) (pbwScaleRoot D) 1,
      IsAdicNull (X : PowerSeries ℂ) c ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h K) (u k) ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ (c K * ∏ j ∈ Finset.univ.erase i, f j (K j)) •
        coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) y := fun k ↦ by
    obtain ⟨S, r, hr, hrs, hxS⟩ :=
      exists_sum_of_mem_integralPart (linearIndependent_braidedBasis_evenMonomial h 0) (hu k)
    rw [hxS]
    exact exists_slotElement_mem_braidedCore hr hrs (pbwScaleRoot_mem D)
      (linearIndependent_braidedBasis_evenMonomial h 0)
      h.pbwScaleRoot_smul_rootLeg_evenMonomial_mem i hint
  choose c' y' hy'R hnull hc' hy' using key
  have hnull' := isAdicNull_rootPochhammer ℂ
  obtain ⟨v, hv⟩ := exists_hasAdicSum_rootPochhammer_smul y'
  have hcc : c = combinedCoefficient hnull' c' := coreTensorBasis_coeff_unique h.isTopologicalBasis
    hsum (hasAdicSum_combinedCoefficient hnull' hc' hux)
  have hyv : y = v := by
    simp only [mul_smul] at hy' hy
    rw [hcc] at hy
    exact hasAdicSum_rootPower_unique hy <| hasAdicSum_combinedCoefficient hnull'
      (e := c') (g := y') (b := fun K ↦ (∏ j ∈ Finset.univ.erase i, f j (K j)) •
        coreTensorBasis D d w h fun _ : Fin 1 ↦ K i) hy' hv
  subst hyv
  refine ⟨fun k ↦ rootPochhammer ℂ k • y' k,
    fun k ↦ mem_mixedStep.2 ⟨⟨y' k, hy'R k, rfl⟩, ?_⟩, hv⟩
  have hEven : rootPochhammer ℂ k • u k ∈ parameterSpan fun J : Fin n → PBWIndex w ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i)) := by
    rw [rootPochhammer_eq_parameterHom]
    refine Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥parameterHom.range) ?_
    refine Submodule.span_mono ?_ (hu k).2
    rintro _ ⟨J, rfl⟩
    exact ⟨J, by rw [braidedBasis, show ((0 : PBWIndex w → I →₀ ℤ) ∘ J) = 0 from rfl,
      transmutedTensor_zero]⟩
  have hmem := mem_parameterSpan_of_slotValues (c := fun K ↦ rootPochhammer ℂ k * c' k K)
    (h.mem_parameterSpan_evenMixedMonomial (huz k ▸ (mem_mixedStep.1 (hz k)).2) hEven)
    (by simpa [Pi.smul_def, smul_smul] using (hc' k).smul (rootPochhammer ℂ k)) hE i hlau
    (by simpa [Pi.smul_def, smul_smul, mul_assoc] using (hy' k).smul (rootPochhammer ℂ k))
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨L, rfl⟩
  have := legTensor_mem_mixedPower (n := 1) (x := fun _ ↦ evenMixedMonomial D d w L)
    fun _ ↦ mixedMonomial_mem (D := D) (d := d) (w := w) _
  simpa [legTensor_apply, rootPlace_rootLeg] using this

end Canon.FormalQuantumGroup

end
