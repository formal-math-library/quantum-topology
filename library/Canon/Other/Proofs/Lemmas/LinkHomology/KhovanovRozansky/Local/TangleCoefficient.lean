import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TangleChain
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Coefficients of the chains over a tangle in the other marks of the diagram

The marks of a marked diagram are the marks and boundary points of a tangle inside it and the
others, so its polynomials are those in the others with coefficients in the polynomials of the
tangle. The chains that only use rows and crossings of the tangle are the sums of monomials in the
others times chains of the tangle, in one way.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.TangleEmbedding

open MvPolynomial

variable {D : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {μ : LinkMarking D}
  {ν : Marking T} (ι : TangleEmbedding μ ν)

/-- A mark of the diagram that is neither a mark nor a boundary point of the tangle. -/
abbrev OuterMark : Type := {m : μ.InternalMark // m ∉ Set.range ι.mark}

/-- The marks of the diagram as polynomials in the others over the polynomials of the tangle. -/
def splitMark (m : μ.InternalMark) : MvPolynomial ι.OuterMark ν.Ring :=
  open scoped Classical in
  if h : m ∈ Set.range ι.mark then
    Sum.elim (fun i => C (X i)) (fun j => C (C (X j))) h.choose
  else X ⟨m, h⟩

/-- The polynomials of the diagram as polynomials in the other marks over those of the tangle. -/
def split : μ.Ring →+* MvPolynomial ι.OuterMark ν.Ring :=
  eval₂Hom (eval₂Hom (algebraMap ℚ _) isEmptyElim) ι.splitMark

/-- The inverse of the splitting. -/
def join : MvPolynomial ι.OuterMark ν.Ring →+* μ.Ring :=
  eval₂Hom ι.eval fun m => X m.1

lemma splitMark_mark (i : ν.InternalMark ⊕ Fin b) :
    ι.splitMark (ι.mark i) = Sum.elim (fun i => C (X i)) (fun j => C (C (X j))) i := by
  rw [splitMark, dif_pos ⟨i, rfl⟩, ι.mark.injective (Exists.choose_spec (⟨i, rfl⟩ :
    ι.mark i ∈ Set.range ι.mark))]

lemma split_eval (P : ν.Ring) : ι.split (ι.eval P) = C P := by
  refine congrFun (congrArg DFunLike.coe (?_ : ι.split.comp ι.eval = C)) P
  refine ringHom_ext (fun r => ?_) fun i => ?_
  · refine congrFun (congrArg DFunLike.coe
      (?_ : (ι.split.comp ι.eval).comp C = (C : ν.Ring →+* _).comp C)) r
    refine ringHom_ext (fun q => ?_) fun j => ?_
    · exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
        (((ι.split.comp ι.eval).comp C).comp C)
        (((C : ν.Ring →+* MvPolynomial ι.OuterMark ν.Ring).comp C).comp C))) q
    · simp [split, ι.splitMark_mark]
  · simp [split, ι.splitMark_mark]

@[simp] lemma split_X (m : ι.OuterMark) : ι.split (X m.1) = X m := by
  simp [split, splitMark, dif_neg m.2]

lemma split_join (P : MvPolynomial ι.OuterMark ν.Ring) : ι.split (ι.join P) = P := by
  refine congrFun (congrArg DFunLike.coe (?_ : ι.split.comp ι.join = RingHom.id _)) P
  exact ringHom_ext (fun r => by simp [join, ι.split_eval]) fun m => by simp [join]

lemma join_split (P : μ.Ring) : ι.join (ι.split P) = P := by
  refine congrFun (congrArg DFunLike.coe (?_ : ι.join.comp ι.split = RingHom.id _)) P
  refine ringHom_ext (fun r => ?_) fun m => ?_
  · refine congrFun (congrArg DFunLike.coe
      (?_ : (ι.join.comp ι.split).comp C = (RingHom.id μ.Ring).comp C)) r
    refine ringHom_ext (fun q => ?_) isEmptyElim
    exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
      (((ι.join.comp ι.split).comp C).comp C) (((RingHom.id μ.Ring).comp C).comp C))) q
  · by_cases h : m ∈ Set.range ι.mark
    · obtain ⟨i | j, rfl⟩ := h <;> simp [split, join, ι.splitMark_mark]
    · simp [split, join, splitMark, dif_neg h]

/-- A monomial in the other marks. -/
def outerMonomial (a : ι.OuterMark →₀ ℕ) : μ.Ring :=
  ι.join (monomial a 1)

lemma outerMonomial_zero : ι.outerMonomial 0 = 1 := by
  simp [outerMonomial]

lemma X_mul_outerMonomial (m : ι.OuterMark) (a : ι.OuterMark →₀ ℕ) :
    X m.1 * ι.outerMonomial a = ι.outerMonomial (Finsupp.single m 1 + a) := by
  rw [outerMonomial, outerMonomial, show (X m.1 : μ.Ring) = ι.join (X m) by simp [join],
    ← map_mul, X, monomial_mul, one_mul]

/-- A chain that only uses crossings and rows of the tangle. -/
def IsSupported (v : μ.Chain) : Prop :=
  ∀ s S, v s S ≠ 0 → (∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s) ∧
    ∃ S' : Finset (Fin ν.numRows), S'.map ι.row = S

lemma isSupported_smul_extend (P : μ.Ring) (w : ν.StateChain) :
    ι.IsSupported (P • ι.extend w) := by
  intro s S h
  by_cases ht : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · refine ⟨ht, ?_⟩
    obtain ⟨t, rfl⟩ := ht
    by_contra hS
    push Not at hS
    exact h (by rw [Pi.smul_apply, ι.extend_apply_map, Pi.smul_apply, Pi.smul_apply,
      pushChain_apply_of_forall_ne _ _ _ hS, smul_zero, smul_zero])
  · push Not at ht
    exact absurd (by rw [Pi.smul_apply, ι.extend_apply_of_forall_ne _ ht, smul_zero,
      Pi.zero_apply]) h

variable {W : Type*} [AddCommGroup W]

/-- The additive map whose value at the monomial `a` times a chain `w` of the tangle is
`Φ a w`. -/
def expand (Φ : (ι.OuterMark →₀ ℕ) → ν.StateChain →+ W) : μ.Chain →+ W :=
  AddMonoidHom.mk' (fun v => ∑ t, ∑ S,
    ∑ a ∈ (ι.split (v (t.map ι.crossing) (S.map ι.row))).support,
      Φ a (Pi.single t (Pi.single S (embeddingSign ι.crossing t * embeddingSign ι.row S *
        (ι.split (v (t.map ι.crossing) (S.map ι.row))).coeff a)))) fun v v' => by
    classical
    simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => ?_
    generalize ι.split (v (t.map ι.crossing) (S.map ι.row)) = P
    generalize ι.split (v' (t.map ι.crossing) (S.map ι.row)) = Q
    have hz : ∀ (R : MvPolynomial ι.OuterMark ν.Ring) (U : Finset (ι.OuterMark →₀ ℕ)),
        R.support ⊆ U → ∑ a ∈ R.support, Φ a (Pi.single t (Pi.single S
          (embeddingSign ι.crossing t * embeddingSign ι.row S * R.coeff a))) =
        ∑ a ∈ U, Φ a (Pi.single t (Pi.single S
          (embeddingSign ι.crossing t * embeddingSign ι.row S * R.coeff a))) := fun R U hU =>
      Finset.sum_subset hU fun a _ ha => by
        rw [notMem_support_iff.1 ha, mul_zero, Pi.single_zero, Pi.single_zero, map_zero]
    rw [hz _ (P.support ∪ Q.support) support_add, hz P _ Finset.subset_union_left,
      hz Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [coeff_add, mul_add, Pi.single_add, Pi.single_add, map_add]

/-- The expansion at a monomial times a chain of the tangle. -/
lemma expand_outerMonomial_smul_extend (Φ : (ι.OuterMark →₀ ℕ) → ν.StateChain →+ W)
    (a : ι.OuterMark →₀ ℕ) (w : ν.StateChain) :
    ι.expand Φ (ι.outerMonomial a • ι.extend w) = Φ a w := by
  classical
  have hw : w = ∑ t, ∑ S, Pi.single t (Pi.single S (w t S)) := by
    refine (Finset.univ_sum_single w).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    refine (congrArg (Pi.single t) (Finset.univ_sum_single (w t)).symm).trans ?_
    exact map_sum (AddMonoidHom.single (fun _ => Finset (Fin ν.numRows) → ν.Ring) t) _ _
  conv_rhs => rw [hw]
  simp only [map_sum, expand, AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun S _ => ?_
  have hv : (ι.outerMonomial a • ι.extend w) (t.map ι.crossing) (S.map ι.row) =
      ι.join (monomial a (embeddingSign ι.crossing t * embeddingSign ι.row S * w t S)) := by
    rw [Pi.smul_apply, Pi.smul_apply, ι.extend_apply_map, Pi.smul_apply, pushChain_apply_map,
      ← mul_one (embeddingSign ι.crossing t * embeddingSign ι.row S * w t S), ←
          smul_eq_mul (b := 1),
      ← smul_monomial, smul_eq_C_mul, map_mul]
    simp only [smul_eq_mul, outerMonomial, join, eval₂Hom_C, map_mul, map_embeddingSign]
    ring
  rw [hv, ι.split_join]
  have hsq : ∀ x : ν.Ring, embeddingSign ι.crossing t * embeddingSign ι.row S *
      (embeddingSign ι.crossing t * embeddingSign ι.row S * x) = x := fun x => by
    linear_combination (embeddingSign ι.row S * embeddingSign ι.row S * x) *
      embeddingSign_mul_self (R := ν.Ring) ι.crossing t +
      x * embeddingSign_mul_self (R := ν.Ring) ι.row S
  by_cases hc : embeddingSign ι.crossing t * embeddingSign ι.row S * w t S = 0
  · rw [hc, monomial_zero, support_zero, Finset.sum_empty]
    rw [show w t S = 0 by rw [← hsq (w t S), hc, mul_zero], Pi.single_zero, Pi.single_zero,
      map_zero]
  · rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl, hsq]

/-- The supported chains are the sums of monomials times chains of the tangle. -/
lemma induction_supported {P : μ.Chain → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (monomial_smul : ∀ a w, P (ι.outerMonomial a • ι.extend w)) {v : μ.Chain}
    (hv : ι.IsSupported v) : P v := by
  classical
  have hsum : v = ∑ t : Finset (Fin T.numCrossings), ∑ S : Finset (Fin ν.numRows),
      Pi.single (t.map ι.crossing) (Pi.single (S.map ι.row)
        (v (t.map ι.crossing) (S.map ι.row))) := by
    funext s U
    simp only [Finset.sum_apply]
    by_cases h : v s U = 0
    · rw [h, Finset.sum_eq_zero]
      intro t _
      rw [Finset.sum_eq_zero]
      intro S _
      by_cases e : t.map ι.crossing = s
      · subst e
        by_cases e' : S.map ι.row = U
        · subst e'
          simp [h]
        · simp [Pi.single_eq_of_ne (Ne.symm e')]
      · simp [Pi.single_eq_of_ne (Ne.symm e)]
    · obtain ⟨⟨t, rfl⟩, S, rfl⟩ := hv s U h
      rw [Finset.sum_eq_single t, Finset.sum_eq_single S]
      · simp
      · intro S' _ hS
        simp [Pi.single_eq_of_ne fun h => hS (Finset.map_injective _ h).symm]
      · simp
      · intro t' _ ht
        exact Finset.sum_eq_zero fun S _ => by
          simp [Pi.single_eq_of_ne fun h => ht (Finset.map_injective _ h).symm]
      · simp
  rw [hsum]
  refine Finset.sum_induction _ P add zero fun t _ => Finset.sum_induction _ P add
      zero fun S _ => ?_
  generalize v (t.map ι.crossing) (S.map ι.row) = x
  rw [← ι.join_split x, (ι.split x).as_sum, map_sum]
  rw [show (Pi.single (S.map ι.row) (∑ a ∈ (ι.split x).support, _) :
    Finset (Fin μ.numRows) → μ.Ring) = _ from map_sum (AddMonoidHom.single _ _) _ _,
    show (Pi.single (t.map ι.crossing) (∑ a ∈ (ι.split x).support, _) : μ.Chain) = _ from
      map_sum (AddMonoidHom.single _ _) _ _]
  refine Finset.sum_induction _ P add zero fun a _ => ?_
  convert monomial_smul a (Pi.single t (Pi.single S
    (embeddingSign ι.crossing t * embeddingSign ι.row S * (ι.split x).coeff a))) using 1
  funext s U
  by_cases ht : ∃ t' : Finset (Fin T.numCrossings), t'.map ι.crossing = s
  · obtain ⟨t', rfl⟩ := ht
    rw [Pi.smul_apply, Pi.smul_apply, ι.extend_apply_map, Pi.smul_apply]
    by_cases hU : ∃ S' : Finset (Fin ν.numRows), S'.map ι.row = U
    · obtain ⟨S', rfl⟩ := hU
      rw [pushChain_apply_map]
      by_cases e : t' = t
      · subst e
        by_cases e' : S' = S
        · subst e'
          rw [← mul_one ((ι.split x).coeff a), ← smul_eq_mul (b := 1), ← smul_monomial,
            smul_eq_C_mul, map_mul]
          simp only [AddMonoidHom.single_apply, Pi.single_eq_same, smul_eq_mul, map_mul,
            map_embeddingSign, outerMonomial, join, eval₂Hom_C, mul_one]
          linear_combination -(ι.eval ((ι.split x).coeff a) *
            eval₂Hom ι.eval (fun m : ι.OuterMark => X m.1) (monomial a 1) *
            embeddingSign ι.row S' * embeddingSign ι.row S') *
              embeddingSign_mul_self (R := μ.Ring) ι.crossing t' -
            (ι.eval ((ι.split x).coeff a) *
              eval₂Hom ι.eval (fun m : ι.OuterMark => X m.1) (monomial a 1)) *
              embeddingSign_mul_self (R := μ.Ring) ι.row S'
        · simp [Pi.single_eq_of_ne e', Pi.single_eq_of_ne fun h => e' (Finset.map_injective _ h)]
      · simp [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun h => e (Finset.map_injective _ h)]
    · push Not at hU
      rw [pushChain_apply_of_forall_ne _ _ _ hU]
      by_cases e : t' = t
      · subst e
        simp [Pi.single_eq_of_ne (Ne.symm (hU S))]
      · simp [Pi.single_eq_of_ne fun h => e (Finset.map_injective _ h)]
  · push Not at ht
    rw [Pi.smul_apply, ι.extend_apply_of_forall_ne _ ht, smul_zero]
    simp [Pi.single_eq_of_ne (Ne.symm (ht t))]

/-- The coefficient of a monomial in the other marks. -/
def coefficient (a : ι.OuterMark →₀ ℕ) : μ.Chain →+ ν.StateChain :=
  open scoped Classical in
  ι.expand fun c => if c = a then AddMonoidHom.id _ else 0

lemma coefficient_outerMonomial_smul_extend [DecidableEq (ι.OuterMark →₀ ℕ)]
    (a c : ι.OuterMark →₀ ℕ) (w : ν.StateChain) :
    ι.coefficient a (ι.outerMonomial c • ι.extend w) = if c = a then w else 0 := by
  rw [coefficient, ι.expand_outerMonomial_smul_extend]
  split <;> simp_all

lemma coefficient_zero_extend (w : ν.StateChain) : ι.coefficient 0 (ι.extend w) = w := by
  classical
  have h := ι.coefficient_outerMonomial_smul_extend 0 0 w
  rwa [ι.outerMonomial_zero, one_smul, if_pos rfl] at h

end Canon.LinkHomology.KhovanovRozansky.TangleEmbedding

end
