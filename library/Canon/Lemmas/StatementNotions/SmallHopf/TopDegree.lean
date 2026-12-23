/-
The top degree of the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The top degree of the small quantum group

The products of the generators `E_i` of the small quantum group are combinations of the PBW
monomials with exponents below the order `ℓ` of `q`. So they vanish above the degree `(ℓ - 1) 2ρ`,
and so do the products of the `F_i`.

## Main results

* `StatementNotions.SmallHopf.prod_map_E_apply_mem`, `StatementNotions.SmallHopf.prod_map_F_apply_mem`:
  products of generators move the degrees.
* `StatementNotions.SmallHopf.posMonomial_apply_mem`,
  `StatementNotions.SmallHopf.negMonomial_apply_mem`: so do the PBW monomials.
* `StatementNotions.SmallHopf.prod_map_eq_zero`: the top degree.
-/

open QuantumGroup LusztigAlgebraB

noncomputable section

namespace StatementNotions.SmallHopf

section Degree

variable {I : Type*} {C : CartanDatum I}

/-- A map of Lusztig's algebra to a quantum group takes the elements of one degree to combinations
of monomials of this degree. -/
theorem map_mem_monomialSpan {q : (RatFunc ℚ)ˣ}
    (φ : LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) q (RootDatum.rootLattice C))
    {X : I → Uq (RatFunc ℚ) q (RootDatum.rootLattice C)} (hX : ∀ i, φ (theta C i) = X i)
    {ν : I →₀ ℕ} {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) :
    φ x ∈ Uq.monomialSpan (RatFunc ℚ) q C X (ν.mapRange Int.ofNat rfl) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    refine Submodule.subset_span ⟨l, ?_, ?_⟩
    · induction l with
      | nil => simp [LusztigFree.weight]
      | cons i l ih =>
        classical
        rw [List.map_cons, List.sum_cons, ih, LusztigFree.weight_cons]
        ext j
        by_cases h : i = j <;> simp [h]
    · rw [LusztigFree.word, map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => hX i)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)

/-- The degree of a PBW monomial. -/
theorem exists_pbwMonomial_mem_weightSpace (c : Fin w.length → ℕ) :
    ∃ ν : I →₀ ℕ, ν.mapRange Int.ofNat rfl = ∑ r, c r • C.wordRoot w r ∧
      pbwMonomial hC hw c ∈ weightSpace C ν := by
  refine exists_mem_weightSpace_of_toUq_mem_gradedPart hC ?_ fun h => ?_
  · rw [toUq_pbwMonomial, rootVectorProd, Uq.prod_dividedPower_rootVectorInv_eq_sigma]
    exact Uq.sigma_mem_gradedPart
      (Uq.pbwDividedE_mem_gradedPart_of_isFiniteType hC inv_mk0_X_pow_ne_one w c)
  · have h1 := form_pbwMonomial hC hw c c
    rw [h, map_zero, if_pos rfl] at h1
    exact inv_ne_zero (pbwInvNorm_ne_zero c) h1.symm

end Degree

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A combination of operators which move the degrees by other amounts than it does is zero. -/
theorem rho_eq_zero_of_mem_span (V : LusztigRep G ℂ q) {S : Set (RestrictedUq G.latticeDatum ℂ q)}
    {a : RestrictedUq G.latticeDatum ℂ q} (ha : a ∈ Submodule.span ℂ S) {z : Λ}
    (haz : ∀ x, ∀ v ∈ V.weight x, V.ρ a v ∈ V.weight (x + z))
    (hS : ∀ s ∈ S, ∃ y ≠ z, ∀ x, ∀ v ∈ V.weight x, V.ρ s v ∈ V.weight (x + y)) : V.ρ a = 0 := by
  refine V.linearMap_ext fun x v hv => ?_
  have h1 : V.ρ a v ∈ ⨆ (y) (_ : y ≠ x + z), V.weight y := by
    clear haz
    induction ha using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨y, hy, h⟩ := hS s hs
      exact Submodule.mem_iSup_of_mem (x + y) (Submodule.mem_iSup_of_mem
        (fun e => hy (add_left_cancel e)) (h x v hv))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  exact Submodule.disjoint_def.1 (V.iSupIndep_weight (x + z)) _ (haz x v hv) h1

/-- A sum of roots of a longest word with coefficients below `ℓ` is at most `(ℓ - 1) 2ρ`. -/
theorem sum_smul_wordRoot_le [DecidableEq I] {w : List I} (hw : G.cartan.IsLongestWord w) {ℓ : ℕ}
    (b : Fin w.length → Fin ℓ) (i : I) :
    (∑ r, (b r : ℕ) • G.cartan.wordRoot w r) i ≤ (ℓ - 1 : ℤ) * G.cartan.twoRho i := by
  rw [← G.cartan.sum_wordRoot_eq_twoRho hw, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have h1 := (b r).2
  exact mul_le_mul_of_nonneg_right (by omega) (CartanDatum.IsReducedWord.wordRoot_nonneg _ hw.1 r i)

/-- A product of generators which acts by zero everywhere is zero. -/
theorem prod_map_mk_eq_zero {g : I → RestrictedUq G.latticeDatum ℂ q}
    (hg : ∀ i, g i ∈ G.smallSubalgebra q) {l : List I}
    (h : ∀ V : FreeLusztigRep G ℂ q, V.obj.ρ (l.map g).prod = 0) :
    (l.map fun i => Ideal.Quotient.mk (kernel G q) ⟨g i, hg i⟩).prod = 0 := by
  have h1 : (l.map fun i => Ideal.Quotient.mk (kernel G q) ⟨g i, hg i⟩).prod =
      Ideal.Quotient.mk (kernel G q) (l.map fun i => ⟨g i, hg i⟩).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [h1]
  refine Ideal.Quotient.eq_zero_iff_mem.2 fun V => ?_
  rw [← Subalgebra.val_apply, map_list_prod, List.map_map]
  exact h V

/-- A product of the `E_i` raises the degree by the sum of the simple roots. -/
theorem prod_map_E_apply_mem (V : LusztigRep G ℂ q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x)
    (l : List I) : V.ρ (l.map fun i => RestrictedUq.E G.latticeDatum ℂ q i 1).prod v ∈
      V.weight (x + (l.map G.root).sum) := by
  induction l with
  | nil => simpa using hv
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Module.End.mul_apply]
    have h1 := V.E_mem i 1 _ _ ih
    rwa [one_smul, add_assoc, add_comm (List.sum _)] at h1

/-- A product of the `F_i` lowers the degree by the sum of the simple roots. -/
theorem prod_map_F_apply_mem (V : LusztigRep G ℂ q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x)
    (l : List I) : V.ρ (l.map fun i => RestrictedUq.F G.latticeDatum ℂ q i 1).prod v ∈
      V.weight (x - (l.map G.root).sum) := by
  induction l with
  | nil => simpa using hv
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Module.End.mul_apply]
    have h1 := V.F_mem i 1 _ _ ih
    rwa [one_smul, sub_sub, add_comm (List.sum _)] at h1

section Monomials

variable [DecidableEq I] {w : List I} (hw : G.cartan.IsLongestWord w) (b : Fin w.length → ℕ)
  (V : LusztigRep G ℂ q) {x : Λ} {v : V.V} (hv : v ∈ V.weight x)

include hv

/-- A PBW monomial of the positive half raises the degree by the sum of its roots. -/
theorem posMonomial_apply_mem : V.ρ (RestrictedUq.ofRootLattice G.latticeDatum ℂ q
      (RestrictedUq.posMonomial G.isFiniteType q hw b)) v ∈
    V.weight (x + Finsupp.linearCombination ℤ G.root (∑ r, b r • G.cartan.wordRoot w r)) := by
  obtain ⟨ν, hν, hb⟩ := exists_pbwMonomial_mem_weightSpace G.isFiniteType hw b
  rw [← hν]
  refine (V.ofRootLattice_pos_apply hv
    ⟨_, RestrictedUq.posFormMap_mem G.isFiniteType _ (RestrictedUq.pbwElt _ hw _).2⟩ ?_
      (map_mem_monomialSpan _ (fun i => liftOfSerre_theta _ _ _ i) hb)).1
  exact (map_integralForm_liftOfSerre G.isFiniteType _
    (Uq.lift_E_eq_zero_iff (RatFunc ℚ) (genericParameter ℚ) _)).le
    ⟨_, (RestrictedUq.pbwElt G.isFiniteType hw b).2, rfl⟩

/-- A PBW monomial of the negative half lowers the degree by the sum of its roots. -/
theorem negMonomial_apply_mem : V.ρ (RestrictedUq.ofRootLattice G.latticeDatum ℂ q
      (RestrictedUq.negMonomial G.isFiniteType q hw b)) v ∈
    V.weight (x - Finsupp.linearCombination ℤ G.root (∑ r, b r • G.cartan.wordRoot w r)) := by
  obtain ⟨ν, hν, hb⟩ := exists_pbwMonomial_mem_weightSpace G.isFiniteType hw b
  rw [← hν]
  refine V.ofRootLattice_neg_apply hv
    ⟨_, RestrictedUq.negFormMap_mem G.isFiniteType _ (RestrictedUq.pbwElt _ hw _).2⟩ ?_
      (map_mem_monomialSpan _ (fun i => liftOfSerre_theta _ _ _ i) hb)
  exact (map_integralForm_liftOfSerre G.isFiniteType _
    (Uq.lift_F_eq_zero_iff (RatFunc ℚ) (genericParameter ℚ) _)).le
    ⟨_, (RestrictedUq.pbwElt G.isFiniteType hw b).2, rfl⟩

end Monomials

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The top degree** of both halves of the small quantum group is `(ℓ - 1) 2ρ`. -/
theorem prod_map_eq_zero [DecidableEq I] {l : List I} {i : I}
    (hl : (orderOf q - 1 : ℤ) * G.cartan.twoRho i < l.count i) :
    (l.map (E G q)).prod = 0 ∧ (l.map (F G q)).prod = 0 := by
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let f : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₐ[ℂ]
      RestrictedUq G.latticeDatum ℂ q := RestrictedUq.ofRootLattice G.latticeDatum ℂ q
  have hne (b : Fin w.length → Fin (orderOf q)) : Finsupp.linearCombination ℤ G.root
      (∑ r, (b r : ℕ) • G.cartan.wordRoot w r) ≠ (l.map G.root).sum := fun h => by
    have h1 : (l.map G.root).sum =
        Finsupp.linearCombination ℤ G.root (l.map fun j => Finsupp.single j 1).sum := by
      rw [map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun j _ => by simp)
    have h2 : (l.map fun j => Finsupp.single j (1 : ℤ)).sum i = l.count i := by
      clear hl h h1
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons]
        by_cases hj : j = i <;> simp [hj, add_comm]
    rw [h1] at h
    have h3 := sum_smul_wordRoot_le hw b i
    rw [G.linearCombination_root_injective h, h2] at h3
    exact h3.not_gt hl
  constructor
  · refine prod_map_mk_eq_zero (RestrictedUq.E_one_mem_firstPowers G.latticeDatum ℂ q) fun V =>
      rho_eq_zero_of_mem_span V.obj (S := f '' Set.range fun b : Fin w.length → Fin (orderOf q) =>
        RestrictedUq.posMonomial G.isFiniteType q hw fun r => b r) ?_
        (fun x v hv => prod_map_E_apply_mem V.obj hv l) ?_
    · have h1 := Submodule.mem_map_of_mem (f := f.toLinearMap)
        (RestrictedUq.adjoin_E_le_span G.isFiniteType q hw hq.1.isPrimitiveRoot_pow_d hq.1.odd
          hq.1.one_lt (x := (l.map fun i => RestrictedUq.E _ ℂ q i 1).prod)
          (Subalgebra.list_prod_mem _ fun x hx => by
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
            exact Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [Submodule.map_span, AlgHom.toLinearMap_apply, map_list_prod, List.map_map] at h1
      rwa [List.map_congr_left fun i _ =>
        (RestrictedUq.ofRootLattice_E G.latticeDatum ℂ q i 1).symm]
    · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hne b, fun x v hv => posMonomial_apply_mem hw _ V.obj hv⟩
  · refine prod_map_mk_eq_zero (RestrictedUq.F_one_mem_firstPowers G.latticeDatum ℂ q) fun V =>
      rho_eq_zero_of_mem_span V.obj (S := f '' Set.range fun b : Fin w.length → Fin (orderOf q) =>
        RestrictedUq.negMonomial G.isFiniteType q hw fun r => b r) (z := -(l.map G.root).sum) ?_
        (fun x v hv => by simpa [sub_eq_add_neg] using prod_map_F_apply_mem V.obj hv l) ?_
    · have h1 := Submodule.mem_map_of_mem (f := f.toLinearMap)
        (RestrictedUq.adjoin_F_le_span G.isFiniteType q hw hq.1.isPrimitiveRoot_pow_d hq.1.odd
          hq.1.one_lt (x := (l.map fun i => RestrictedUq.F _ ℂ q i 1).prod)
          (Subalgebra.list_prod_mem _ fun x hx => by
            obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
            exact Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [Submodule.map_span, AlgHom.toLinearMap_apply, map_list_prod, List.map_map] at h1
      rwa [List.map_congr_left fun i _ =>
        (RestrictedUq.ofRootLattice_F G.latticeDatum ℂ q i 1).symm]
    · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨_, neg_injective.ne (hne b), fun x v hv => ?_⟩
      rw [← sub_eq_add_neg]
      exact negMonomial_apply_mem hw _ V.obj hv

end StatementNotions.SmallHopf

end
