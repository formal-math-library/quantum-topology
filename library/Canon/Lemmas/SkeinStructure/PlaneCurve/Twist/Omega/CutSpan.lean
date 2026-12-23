/-
The nilpotent pairs span the polynomials of the type strata.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Degree
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutPoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Value
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pattern.SchurExpansion

/-!
# The cut polynomials of nilpotent pairs span

The cut polynomial has degree `n` in the variables `U` and the symmetric functions together.  A
pattern of `b` cells and strings of total length `n - b` killed by the covector give a product
of variables `U` times a signed Schur function, up to terms of lower degree in the symmetric
functions; so the cut polynomials of nilpotent pairs span.  As the complete functions below and
above are recovered from the cut polynomial, a combination of the strata that vanishes on
nilpotent pairs vanishes on all pairs.

## Main results

* `SkeinStructure.PlaneCurve.cutPoly_mem_span_nilpotent`
* `SkeinStructure.PlaneCurve.sum_typeCut_eq_zero_of_isNilpotent`
-/

open Set Module MvPolynomial
open SymmetricFunction (complete schur schurBasis partWeight)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The polynomials of degree `n` in the variables `U` and the symmetric functions together. -/
def cutDegree (n : ℕ) : Submodule ℤ (MvPolynomial ℕ (MvPolynomial ℕ ℤ)) :=
  Submodule.span ℤ {q | ∃ (a b : ℕ) (g f : MvPolynomial ℕ ℤ), a + b = n ∧
    g.IsWeightedHomogeneous partWeight a ∧ f.IsWeightedHomogeneous partWeight b ∧
    q = MvPolynomial.map C g * C f}

/-- Degrees add. -/
theorem mul_mem_cutDegree {i j : ℕ} {p q : MvPolynomial ℕ (MvPolynomial ℕ ℤ)}
    (hp : p ∈ cutDegree i) (hq : q ∈ cutDegree j) : p * q ∈ cutDegree (i + j) := by
  refine (show cutDegree i * cutDegree j ≤ cutDegree (i + j) from ?_) (Submodule.mul_mem_mul hp hq)
  rw [cutDegree, cutDegree, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨a, b, g, f, rfl, hg, hf, rfl⟩, _, ⟨a', b', g', f', rfl, hg', hf', rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨a + a', b + b', g * g', f * f', by ring, hg.mul hg', hf.mul hf',
    by simp only [map_mul]; ring⟩

/-- The image of a complete function keeps its degree. -/
theorem cutVar_mem_cutDegree (k : ℕ) : cutVar k ∈ cutDegree k := by
  refine Submodule.sum_mem _ fun l hl => Submodule.subset_span ⟨l, k - l, _, _, ?_,
    isWeightedHomogeneous_completeFn l, ?_, rfl⟩
  · have := Finset.mem_range.1 hl
    lia
  · simpa using (((isWeightedHomogeneous_one ℤ partWeight).neg).pow (k - l)).mul
      (isWeightedHomogeneous_elementary (k - l))

/-- The substitution keeps the degree. -/
theorem cutHom_mem_cutDegree {n : ℕ} {x : MvPolynomial ℕ ℤ}
    (hx : x.IsWeightedHomogeneous partWeight n) : cutHom x ∈ cutDegree n := by
  classical
  have hmon : ∀ d : ℕ →₀ ℕ, cutHom (monomial d 1) ∈ cutDegree (Finsupp.weight partWeight d) := by
    intro d
    induction d using Finsupp.induction with
    | zero => exact Submodule.subset_span ⟨0, 0, 1, 1, by simp, isWeightedHomogeneous_one ℤ _,
        isWeightedHomogeneous_one ℤ _, by simp⟩
    | single_add i e d _ he ih =>
      clear he
      rw [monomial_single_add, map_mul, map_pow, map_add]
      refine mul_mem_cutDegree ?_ ih
      rw [show Finsupp.weight partWeight (Finsupp.single i e) = e * (i + 1) by
        simp [Finsupp.weight_single, partWeight]]
      induction e with
      | zero =>
        refine Submodule.subset_span ?_
        exact ⟨0, 0, 1, 1, by simp, isWeightedHomogeneous_one ℤ partWeight,
          isWeightedHomogeneous_one ℤ partWeight, by simp⟩
      | succ e ihe =>
        rw [pow_succ, add_mul, one_mul]
        refine mul_mem_cutDegree ihe ?_
        simpa [cutHom] using cutVar_mem_cutDegree (i + 1)
  rw [x.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [show monomial d (coeff d x) = coeff d x • monomial d (1 : ℤ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_zsmul, ← hx (mem_support_iff.1 hd)]
  exact Submodule.smul_mem _ _ (hmon d)

/-- The cut polynomial has the dimension as degree. -/
theorem cutPoly_mem_cutDegree (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    cutPoly a η ∈ cutDegree (Fintype.card ι) := by
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hne : (typeCutSet a η p.1 p.2).Nonempty
  · obtain ⟨U, -, hs, hx, hy⟩ := hne
    refine Submodule.smul_mem _ _ ?_
    rw [← hx, ← hy, show Fintype.card ι = finrank ℂ U + finrank ℂ ((ι → ℂ) ⧸ U) by
      rw [add_comm, U.finrank_quotient_add_finrank, Module.finrank_fintype_fun_eq_card]]
    refine mul_mem_cutDegree
      (cutHom_mem_cutDegree (isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn _))
      (Submodule.subset_span ⟨0, _, 1, _, zero_add _, isWeightedHomogeneous_one ℤ _,
        isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn (U.mapQ U a hs),
        by simp⟩)
  · rw [subspaceChi, not_nonempty_iff_eq_empty.1 hne, image_empty, Constructible.chi_empty,
      zero_smul]
    exact zero_mem _

/-- Away from the constant term the symmetric functions have lower degree. -/
theorem sub_C_constantCoeff_mem {n : ℕ} {M : Submodule ℤ (MvPolynomial ℕ (MvPolynomial ℕ ℤ))}
    (hM : ∀ a b g f, a + b = n → 0 < a → IsWeightedHomogeneous partWeight g a →
      IsWeightedHomogeneous partWeight f b → MvPolynomial.map C g * C f ∈ M)
    {q : MvPolynomial ℕ (MvPolynomial ℕ ℤ)} (hq : q ∈ cutDegree n) :
    q - C (constantCoeff q) ∈ M := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, b, g, f, hab, hg, hf, rfl⟩ := hq
    rw [map_mul constantCoeff, constantCoeff_map, constantCoeff_C]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · obtain ⟨r, rfl⟩ : ∃ r, g = C r := ⟨constantCoeff g, by
        refine MvPolynomial.ext _ _ fun d => ?_
        rw [coeff_C]
        split_ifs with hd
        · rw [← hd]; rfl
        · by_contra hne
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hd)
          have hle := Finsupp.le_weight partWeight (s := i) (Nat.succ_ne_zero i) d
          rw [hg hne] at hle
          exact Finsupp.mem_support_iff.1 hi (Nat.le_zero.1 hle)⟩
      simp
    · have h0 : constantCoeff g = 0 := by
        by_contra hne
        exact ha.ne' ((hg hne).symm.trans (map_zero _))
      simpa [h0] using hM a b g f hab ha hg hf
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, map_add, show p + q - (C (constantCoeff p) + C (constantCoeff q)) =
      (p - C (constantCoeff p)) + (q - C (constantCoeff q)) by abel]
    exact add_mem hp hq
  | smul r p _ hp =>
    rw [map_zsmul, map_zsmul, ← smul_sub]
    exact Submodule.smul_mem _ _ hp

/-- A monomial is a product of complete functions of positive sizes. -/
theorem exists_monomial_eq_prod_complete (d : ℕ →₀ ℕ) :
    ∃ (m : ℕ) (L : Fin m → ℕ), monomial d (1 : ℤ) = ∏ i, complete ℤ (L i : ℤ) ∧
      ∑ i, L i = Finsupp.weight partWeight d := by
  induction d using Finsupp.induction with
  | zero => exact ⟨0, Fin.elim0, by simp, by simp⟩
  | single_add i e d _ _ ih =>
    obtain ⟨m, L, hp, hs⟩ := ih
    refine ⟨e + m, Fin.append (fun _ => i + 1) L, ?_, ?_⟩
    · rw [monomial_single_add, hp, Fin.prod_univ_add]
      simp [← complete_natCast_succ]
    · rw [Fin.sum_univ_add, map_add, ← hs]
      simp [Finsupp.weight_single, partWeight]

/-- **Spanning.** The cut polynomials of nilpotent pairs of dimension `n` span the degree `n`. -/
theorem cutDegree_le_span_nilpotent (n : ℕ) :
    cutDegree n ≤ Submodule.span ℤ {q | ∃ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
      IsNilpotent a ∧ q = cutPoly a η} := by
  classical
  set S := Submodule.span ℤ {q | ∃ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
      IsNilpotent a ∧ q = cutPoly a η}
  suffices key : ∀ b a g f, a + b = n → IsWeightedHomogeneous partWeight g a →
      IsWeightedHomogeneous partWeight f b → MvPolynomial.map C g * C f ∈ S by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, g, f, hab, hg, hf, rfl⟩
    exact key b a g f hab hg hf
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a g f hab hg hf
  rw [g.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨m, L, hp, hs⟩ := exists_monomial_eq_prod_complete d
  rw [hg (mem_support_iff.1 hd)] at hs
  rw [show monomial d (coeff d g) = coeff d g • monomial d (1 : ℤ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_zsmul, smul_mul_assoc, hp]
  refine Submodule.smul_mem _ _ ?_
  rw [eq_sum_repr_of_forall_card (n := b) (f := f) fun μ hμ => by_contra fun h =>
    hμ (Macdonald.card_eq_of_repr_ne_zero hf h), map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  rw [map_zsmul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hcard : ν.cells.card = b := YoungDiagram.mem_ofCard.1 hν
  -- the pattern of `ν` beside the strings
  set e := Fintype.equivFinOfCardEq (α := ν.cells ⊕ Σ i : Fin m, Fin (L i)) (n := n)
    (by simp [hcard, hs]; lia)
  set E := (LinearEquiv.funCongrLeft ℂ ℂ e).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ) with hE
  set A : End ℂ (Fin n → ℂ) := E.symm.conj ((cellOp ν).prodMap (stringOp L))
  set θ : Dual ℂ (Fin n → ℂ) := cellDual ν ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ E.toLinearMap
  have hA : ∀ v, E (A v) = (cellOp ν (E v).1, stringOp L (E v).2) := fun v => by
    simp [A, LinearEquiv.conj_apply]
  have hnil : IsNilpotent A :=
    isNilpotent_of_prod E (isGoodBasis_cellOp ν).isNilpotent (isNilpotent_stringOp L) hA
  have hmul : MvPolynomial.map C (∏ i, complete ℤ (L i : ℤ)) *
      cutPoly (cellOp ν) (cellDual ν) ∈ S := Submodule.subset_span ⟨A, θ, hnil, by
    rw [cutPoly_eq_mul E hA (η₁ := cellDual ν) (fun v => rfl), cutPoly_stringOp, mul_comm]⟩
  set q := cutPoly (cellOp ν) (cellDual ν)
  have hq : q - C (constantCoeff q) ∈ S.comap (LinearMap.mulLeft ℤ
      (MvPolynomial.map C (∏ i, complete ℤ (L i : ℤ)))) := by
    refine sub_C_constantCoeff_mem (n := b) (fun a' b' g' f' h' ha' hg' hf' => ?_)
      (by simpa [hcard] using cutPoly_mem_cutDegree (cellOp ν) (cellDual ν))
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul]
    refine ih b' (by lia) (a + a') _ f' (by lia) (IsWeightedHomogeneous.mul ?_ hg') hf'
    rw [← hp]
    exact isWeightedHomogeneous_monomial _ _ _ (hg (mem_support_iff.1 hd))
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_sub, Submodule.sub_mem_iff_right _ hmul,
    constantCoeff_cutPoly (isGoodBasis_cellOp ν).isNilpotent,
    omega_of_isGoodBasis (isGoodBasis_cellOp ν), map_zsmul, mul_smul_comm] at hq
  have h2 : schurSign ν * schurSign ν = 1 := by
    rw [schurSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have h' := S.smul_mem (schurSign ν) hq
  rwa [smul_smul, h2, one_smul] at h' 

/-- The cut polynomial of any pair is a combination of those of nilpotent pairs. -/
theorem cutPoly_mem_span_nilpotent {n : ℕ} (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) :
    cutPoly a η ∈ Submodule.span ℤ {q | ∃ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
      IsNilpotent a ∧ q = cutPoly a η} :=
  cutDegree_le_span_nilpotent n (by simpa using cutPoly_mem_cutDegree a η)

/-- The variable of size `k` as the sum over the blocks below: `∑ x_d h_(k - d)`. -/
def uncutVar (k : ℕ) : MvPolynomial ℕ (MvPolynomial ℕ ℤ) :=
  ∑ d ∈ Finset.range (k + 1), MvPolynomial.map C (complete ℤ (d : ℤ)) *
    C (complete ℤ ((k - d : ℕ) : ℤ))

/-- The substitution inverse to that of the cut polynomial. -/
def uncutHom : MvPolynomial ℕ (MvPolynomial ℕ ℤ) →+* MvPolynomial ℕ (MvPolynomial ℕ ℤ) :=
  eval₂Hom C fun i => uncutVar (i + 1)

/-- The inverse recovers the complete function of a block below. -/
theorem uncutHom_cutVar (k : ℕ) :
    uncutHom (cutVar k) = MvPolynomial.map C (complete ℤ (k : ℤ)) := by
  have hU : ∀ k : ℕ, uncutHom (MvPolynomial.map C (complete ℤ (k : ℤ))) = uncutVar k := by
    intro k
    cases k with
    | zero => simp [uncutVar, uncutHom]
    | succ k => rw [complete_natCast_succ, map_X, uncutHom, eval₂Hom_X']
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := congrArg uncutHom (sum_cutVar_mul_complete k)
    rw [hU, map_sum, uncutVar, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl (fun l hl => by
        rw [map_mul, ih l (Finset.mem_range.1 hl), uncutHom, eval₂Hom_C])] at h
    simpa [uncutHom, complete_zero] using add_left_cancel h

/-- The inverse recovers the types. -/
theorem uncutHom_cutHom_mul_C (x y : MvPolynomial ℕ ℤ) :
    uncutHom (cutHom x * C y) = MvPolynomial.map C x * C y := by
  rw [map_mul, show uncutHom (C y) = C y by simp [uncutHom]]
  congr 1
  induction x using MvPolynomial.induction_on with
  | C a => simp [cutHom, uncutHom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, ← complete_natCast_succ, cutHom_complete, uncutHom_cutVar]

/-- The types are monomials. -/
theorem exists_eq_monomial_of_mem_typeSet {n : ℕ} {x : MvPolynomial ℕ ℤ} (hx : x ∈ typeSet n) :
    ∃ s, x = monomial s 1 := by
  classical
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨∑ k : Fin n, Finsupp.single (k : ℕ) (e k : ℕ), ?_⟩
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [complete_natCast_succ, X_pow_eq_monomial]

/-- **Determination by nilpotent pairs.** A combination of the strata of the types that vanishes
on nilpotent pairs vanishes on all pairs. -/
theorem sum_typeCut_eq_zero_of_isNilpotent (n : ℕ) (c : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ)
    (h : ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)), IsNilpotent a →
      (c.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2)) = 0)
    (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) :
    (c.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2)) = 0 := by
  classical
  set B := (basisMonomials ℕ ℤ).smulTower (basisMonomials ℕ (MvPolynomial ℕ ℤ)) with hB
  set Φ : MvPolynomial ℕ (MvPolynomial ℕ ℤ) →ₗ[ℤ] ℤ :=
    B.constr ℤ (fun ts => c (monomial ts.2 1, monomial ts.1 1)) ∘ₗ
      uncutHom.toAddMonoidHom.toIntLinearMap
  have hΦ : ∀ p ∈ typeSet n ×ˢ typeSet n, Φ (cutHom p.1 * C p.2) = c p := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hp
    obtain ⟨s, rfl⟩ := exists_eq_monomial_of_mem_typeSet hx
    obtain ⟨t, rfl⟩ := exists_eq_monomial_of_mem_typeSet hy
    have hb : MvPolynomial.map C (monomial s (1 : ℤ)) * C (monomial t 1) = B (t, s) := by
      rw [hB, Module.Basis.smulTower_apply, map_monomial, map_one, mul_comm, C_mul', smul_eq_C_mul]
      simp [basisMonomials]
      rw [C_mul_monomial, mul_one]
      rfl
    simp only [Φ, LinearMap.comp_apply]
    show B.constr ℤ _ (uncutHom (cutHom _ * C _)) = _
    rw [uncutHom_cutHom_mul_C, hb, B.constr_basis]
  have hsum : ∀ a η, Φ (cutPoly a η) =
      c.sum fun xy k => k * subspaceChi (typeCutSet (ι := Fin n) a η xy.1 xy.2) := by
    intro a η
    rw [cutPoly_eq_sum a η (T := typeSet n ×ˢ typeSet n) (by simp), map_sum, Finsupp.sum]
    calc _ = ∑ p ∈ typeSet n ×ˢ typeSet n,
          c p * subspaceChi (typeCutSet a η p.1 p.2) :=
        Finset.sum_congr rfl fun p hp => by
          rw [map_zsmul, hΦ p hp, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ typeSet n ×ˢ typeSet n ∪ c.support,
          c p * subspaceChi (typeCutSet a η p.1 p.2) :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp => by
          rw [subspaceChi_typeCutSet_eq_zero (by simpa using hp), mul_zero]
      _ = _ := (Finset.sum_subset Finset.subset_union_right fun p _ hp => by
          rw [Finsupp.notMem_support_iff.1 hp, zero_mul]).symm
  rw [← hsum]
  have hle : Submodule.span ℤ {q | ∃ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
      IsNilpotent a ∧ q = cutPoly a η} ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a', η', ha', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hsum]
    exact h a' η' ha'
  exact LinearMap.mem_ker.1 (hle (cutPoly_mem_span_nilpotent a η))

end SkeinStructure.PlaneCurve

end
