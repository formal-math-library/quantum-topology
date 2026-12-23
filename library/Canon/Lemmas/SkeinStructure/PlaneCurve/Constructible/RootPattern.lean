/-
The numbers of roots of complex polynomials with parameters.
-/
import Canon.Lemmas.RealAlgebraic.RootCount
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Matrices
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The numbers of roots as functions of zero patterns

For a complex monic polynomial with parameters the number of distinct roots is the rank of the
derivative matrix, so it is fixed by which minors vanish.  By inclusion and exclusion over products
the same holds for the number of common roots of finitely many polynomials one of which is monic.
The polynomial whose roots are the sums `z + z̄'` of a root and a conjugate root is a resultant, so
at real parameters it is again one with polynomial coefficients.

## Main definitions

* `SkeinStructure.Constructible.commonRoots`: the common roots of a monic polynomial and a family.
* `SkeinStructure.Constructible.conjugateSums`: the sums of a root and a conjugate root.

## Main results

* `SkeinStructure.Constructible.exists_polynomials_ncard_commonRoots`.
* `SkeinStructure.Constructible.exists_polynomial_conjugateSums`.
-/

open Set Polynomial

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type}

/-- The distinct roots of `P` that are roots of all members of `F`. -/
def commonRoots (P : ℂ[X]) (F : Finset ℂ[X]) : Set ℂ :=
  {z | P.IsRoot z ∧ ∀ q ∈ F, q.IsRoot z}

/-- The sums of a root of `P` and the conjugate of a root of `P`. -/
def conjugateSums (P : ℂ[X]) : Set ℂ :=
  {u | ∃ z w, P.IsRoot z ∧ P.IsRoot w ∧ z + starRingEnd ℂ w = u}

/-- A nonzero polynomial has finitely many roots, counted by the finite set of its roots. -/
theorem setOf_isRoot_eq_roots {P : ℂ[X]} (hP : P ≠ 0) :
    {z | P.IsRoot z} = (P.roots.toFinset : Set ℂ) := by
  ext z
  simp [mem_roots hP]

/-- **Roots by minors.** Finitely many polynomials in the parameters have the property that the
number of distinct roots of a monic polynomial depends only on which of them vanish. -/
theorem exists_polynomials_card_roots {P : (MvPolynomial σ ℂ)[X]} (hP : P.Monic) :
    ∃ T : Finset (MvPolynomial σ ℂ), ∀ a b : σ → ℂ,
      (∀ t ∈ T, MvPolynomial.eval a t = 0 ↔ MvPolynomial.eval b t = 0) →
      {z | (P.map (MvPolynomial.eval a)).IsRoot z}.ncard =
        {z | (P.map (MvPolynomial.eval b)).IsRoot z}.ncard := by
  classical
  set d := P.natDegree with hd
  set M := RealAlgebraic.derivativeMatrix d P with hM
  refine ⟨(Finset.range (d + 1)).biUnion fun r =>
    (Finset.univ : Finset ((Fin (r + 1) → Fin d) × (Fin (r + 1) → Fin d))).image
      fun t => (M.submatrix t.1 t.2).det, fun a b h => ?_⟩
  have hcard : ∀ a : σ → ℂ, {z | (P.map (MvPolynomial.eval a)).IsRoot z}.ncard =
      (M.map (MvPolynomial.eval a)).rank := fun a => by
    have hm := hP.map (MvPolynomial.eval a)
    have h1 := RealAlgebraic.card_roots_gcd_derivative hm
    have h2 := RealAlgebraic.rank_derivativeMatrix_add_natDegree_gcd hm
    rw [hM, RealAlgebraic.derivativeMatrix_map _ _ hP, setOf_isRoot_eq_roots hm.ne_zero,
      Set.ncard_coe_finset, hd, ← hP.natDegree_map (MvPolynomial.eval a)]
    omega
  rw [hcard, hcard]
  have key : ∀ a b : σ → ℂ,
      (∀ (r : ℕ) (f g : Fin (r + 1) → Fin d), r ≤ d →
        MvPolynomial.eval b (M.submatrix f g).det = 0 →
          MvPolynomial.eval a (M.submatrix f g).det = 0) →
      (M.map (MvPolynomial.eval a)).rank ≤ (M.map (MvPolynomial.eval b)).rank := fun a b h => by
    refine (rank_le_iff_det_submatrix_eq_zero _ _).2 fun f g => ?_
    have hb : MvPolynomial.eval b (M.submatrix f g).det = 0 := by
      rw [RingHom.map_det]
      exact (rank_le_iff_det_submatrix_eq_zero _ _).1 le_rfl f g
    have ha := h _ f g ((Matrix.rank_le_card_width _).trans (Fintype.card_fin d).le) hb
    rwa [RingHom.map_det] at ha
  have hmem : ∀ (r : ℕ) (f g : Fin (r + 1) → Fin d), r ≤ d → (M.submatrix f g).det ∈
      (Finset.range (d + 1)).biUnion fun r =>
        (Finset.univ : Finset ((Fin (r + 1) → Fin d) × (Fin (r + 1) → Fin d))).image
          fun t => (M.submatrix t.1 t.2).det := fun r f g hr =>
    Finset.mem_biUnion.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_le hr),
      Finset.mem_image.2 ⟨(f, g), Finset.mem_univ _, rfl⟩⟩
  exact le_antisymm (key a b fun r f g hr h0 => (h _ (hmem r f g hr)).2 h0)
    (key b a fun r f g hr h0 => (h _ (hmem r f g hr)).1 h0)

/-- The cardinality of an intersection of finitely many finite sets depends only on those of
their unions. -/
theorem card_inf'_eq_of_card_biUnion_eq {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {A B : ι → Finset α} (h : ∀ T : Finset ι, (T.biUnion A).card = (T.biUnion B).card)
    {S : Finset ι} (hS : S.Nonempty) :
    (S.inf' hS A).card = (S.inf' hS B).card := by
  suffices ∀ T : Finset ι,
      (S.inf' hS A ∪ T.biUnion A).card = (S.inf' hS B ∪ T.biUnion B).card by simpa using this ∅
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => exact fun T => by simpa [Finset.biUnion_insert] using h (insert i T)
  | cons i S _ hne ih =>
    intro T
    simp only [Finset.inf'_cons hne, Finset.inf_eq_inter]
    have key : ∀ C : ι → Finset α, ((C i ∩ S.inf' hne C) ∪ T.biUnion C).card +
        (S.inf' hne C ∪ (insert i T).biUnion C).card =
          ((insert i T).biUnion C).card + (S.inf' hne C ∪ T.biUnion C).card := fun C => by
      rw [Finset.inter_union_distrib_right, Finset.biUnion_insert,
        ← Finset.card_inter_add_card_union (C i ∪ T.biUnion C)]
      congr 2
      ext x
      simp only [Finset.mem_union]
      tauto
    have hA := key A
    have hB := key B
    rw [h, ih, ih] at hA
    omega

/-- The roots of a product of polynomials are the roots of its factors. -/
theorem isRoot_prod_iff {ι : Type*} (s : Finset ι) (q : ι → ℂ[X]) (z : ℂ) :
    (∏ i ∈ s, q i).IsRoot z ↔ ∃ i ∈ s, (q i).IsRoot z := by
  simp [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]

/-- **Common roots by zero patterns.** The number of common roots of a monic polynomial and
finitely many others depends only on which of finitely many polynomials in the parameters
vanish. -/
theorem exists_polynomials_ncard_commonRoots {P : (MvPolynomial σ ℂ)[X]} (hP : P.Monic)
    (F : Finset (MvPolynomial σ ℂ)[X]) :
    ∃ T : Finset (MvPolynomial σ ℂ), ∀ a b : σ → ℂ,
      (∀ t ∈ T, MvPolynomial.eval a t = 0 ↔ MvPolynomial.eval b t = 0) →
      (commonRoots (P.map (MvPolynomial.eval a))
          (F.image fun q => q.map (MvPolynomial.eval a))).ncard =
        (commonRoots (P.map (MvPolynomial.eval b))
          (F.image fun q => q.map (MvPolynomial.eval b))).ncard := by
  classical
  set N := P.natDegree + (F.sup natDegree) + 1 with hN
  let Q : Option F → (MvPolynomial σ ℂ)[X] := fun o =>
    o.elim P fun q => q.1 + Polynomial.X ^ (N - P.natDegree) * P
  have hQ : ∀ o, (Q o).Monic := by
    rintro (_ | q)
    · exact hP
    · refine ((monic_X_pow _).mul hP).add_of_right (degree_le_natDegree.trans_lt ?_)
      rw [degree_eq_natDegree ((monic_X_pow _).mul hP).ne_zero, Nat.cast_lt,
        (monic_X_pow _).natDegree_mul hP, natDegree_X_pow]
      have := Finset.le_sup (f := natDegree) q.2
      omega
  choose T hT using fun S : Finset (Option F) =>
    exists_polynomials_card_roots (monic_prod_of_monic S Q fun o _ => hQ o)
  refine ⟨Finset.univ.biUnion T, fun a b h => ?_⟩
  set R : (σ → ℂ) → Option F → Finset ℂ := fun a o =>
    ((Q o).map (MvPolynomial.eval a)).roots.toFinset
  have hmem : ∀ a o z, z ∈ R a o ↔ ((Q o).map (MvPolynomial.eval a)).IsRoot z := fun a o z => by
    simp [R, mem_roots ((hQ o).map (MvPolynomial.eval a)).ne_zero]
  have hcommon : ∀ a, commonRoots (P.map (MvPolynomial.eval a))
      (F.image fun q => q.map (MvPolynomial.eval a)) =
        ↑((Finset.univ : Finset (Option F)).inf' Finset.univ_nonempty (R a) : Finset ℂ) := fun a => by
    ext z
    simp only [commonRoots, mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_coe,
      Finset.mem_inf', hmem, Finset.mem_univ, forall_const, Option.forall, Q, Option.elim_none,
      Option.elim_some, Subtype.forall]
    refine and_congr_right fun hz => forall₂_congr fun q _ => ?_
    simp [IsRoot.def, hz.eq_zero]
  have hunion : ∀ S : Finset (Option F), (S.biUnion (R a)).card = (S.biUnion (R b)).card :=
    fun S => by
      have key : ∀ a, (S.biUnion (R a) : Set ℂ) =
          {z | ((∏ o ∈ S, Q o).map (MvPolynomial.eval a)).IsRoot z} := fun a => by
        ext z
        simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, hmem, Polynomial.map_prod,
          mem_ofPred_eq, isRoot_prod_iff, exists_prop]
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, key, key]
      exact hT S a b fun t ht => h t (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, ht⟩)
  rw [hcommon, hcommon, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact card_inf'_eq_of_card_biUnion_eq hunion _

/-- At real parameters a polynomial and its conjugate take conjugate values. -/
theorem eval_map_conj (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) p) =
      starRingEnd ℂ (MvPolynomial.eval (fun i => (x i : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- **The sums of roots and conjugate roots.** At real parameters the sums of a root and a
conjugate root of a monic polynomial are the roots of another one with polynomial
coefficients. -/
theorem exists_polynomial_conjugateSums {P : (MvPolynomial σ ℂ)[X]} (hP : P.Monic) :
    ∃ M : (MvPolynomial σ ℂ)[X], M.Monic ∧ ∀ x : σ → ℝ,
      {u | (M.map (MvPolynomial.eval fun i => (x i : ℂ))).IsRoot u} =
        conjugateSums (P.map (MvPolynomial.eval fun i => (x i : ℂ))) := by
  classical
  set d := P.natDegree with hd
  let f : (MvPolynomial σ ℂ)[X][X] := P.map Polynomial.C
  let g : (MvPolynomial σ ℂ)[X][X] := ((P.map (MvPolynomial.map (starRingEnd ℂ))).map Polynomial.C).comp
    (Polynomial.C Polynomial.X - Polynomial.X)
  set M : (MvPolynomial σ ℂ)[X] := resultant f g d d with hMdef
  have hgd : ∀ (ρ : MvPolynomial σ ℂ →+* ℂ), (g.map (mapRingHom ρ)).natDegree ≤ d := fun ρ => by
    refine natDegree_map_le.trans (natDegree_comp_le.trans ?_)
    calc _ ≤ d * 1 := Nat.mul_le_mul (natDegree_map_le.trans (natDegree_map_le))
          ((natDegree_sub_le _ _).trans (by simp))
      _ = d := mul_one d
  have key : ∀ ρ : MvPolynomial σ ℂ →+* ℂ, M.map ρ = ((P.map ρ).roots.map fun z =>
      ((P.map (MvPolynomial.map (starRingEnd ℂ))).map ρ).comp
        (Polynomial.X - Polynomial.C z)).prod := fun ρ => by
    have hm := hP.map ρ
    have hf : f.map (mapRingHom ρ) = (P.map ρ).map Polynomial.C := by
      simp only [f, Polynomial.map_map]
      congr 1
      ext <;> simp
    have hfd : (f.map (mapRingHom ρ)).natDegree = d := by
      rw [hf, hm.natDegree_map, hP.natDegree_map]
    rw [hMdef, ← coe_mapRingHom, ← resultant_map_map, ← hfd]
    have hsplit : (f.map (mapRingHom ρ)).Splits := by
      rw [hf]
      exact (IsAlgClosed.splits _).map _
    rw [resultant_eq_prod_eval _ _ _ (hfd.symm ▸ hgd ρ) hsplit, hf,
      (hm.map Polynomial.C).leadingCoeff, one_pow, one_mul,
      (IsAlgClosed.splits _).roots_map_of_injective Polynomial.C_injective,
      Multiset.map_map]
    simp only [coe_mapRingHom]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => ?_)
    simp only [Function.comp_apply, g, Polynomial.map_comp, Polynomial.map_sub, map_C,
      coe_mapRingHom, map_X, eval_comp, eval_sub, eval_C, eval_X, Polynomial.map_map]
    simp only [Polynomial.eval_map, Polynomial.comp, Polynomial.eval₂_map]
    congr 1
    · ext <;> simp
  have hmonic : ∀ ρ : MvPolynomial σ ℂ →+* ℂ, (M.map ρ).Monic ∧ (M.map ρ).natDegree = d * d := fun ρ => by
    have hc : ∀ z : ℂ, (((P.map (MvPolynomial.map (starRingEnd ℂ))).map ρ).comp
        (Polynomial.X - Polynomial.C z)).Monic ∧
        (((P.map (MvPolynomial.map (starRingEnd ℂ))).map ρ).comp
        (Polynomial.X - Polynomial.C z)).natDegree = d := fun z => by
      have hm := (hP.map (MvPolynomial.map (starRingEnd ℂ))).map ρ
      refine ⟨hm.comp_X_sub_C z, ?_⟩
      rw [natDegree_comp, natDegree_X_sub_C, mul_one, (hP.map _).natDegree_map, hP.natDegree_map]
    rw [key ρ]
    refine ⟨monic_multiset_prod_of_monic _ _ fun z _ => (hc z).1, ?_⟩
    rw [natDegree_multiset_prod_of_monic _ fun q hq => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hq
        exact (hc z).1,
      Multiset.map_map,
      show (natDegree ∘ fun z => ((P.map (MvPolynomial.map (starRingEnd ℂ))).map ρ).comp
        (Polynomial.X - Polynomial.C z)) = fun _ => d from funext fun z => (hc z).2,
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_map]
  refine ⟨M, monic_of_natDegree_le_of_coeff_eq_one (d * d) ?_ ?_, fun x => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => MvPolynomial.funext fun a => ?_
    rw [map_zero, ← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt ((hmonic _).2.symm ▸ hk)
  · refine MvPolynomial.funext fun a => ?_
    rw [map_one, ← coeff_map, ← (hmonic (MvPolynomial.eval a)).2]
    exact (hmonic _).1.coeff_natDegree
  · set ρ := MvPolynomial.eval fun i => (x i : ℂ)
    have hc : (P.map (MvPolynomial.map (starRingEnd ℂ))).map ρ =
        (P.map ρ).map (starRingEnd ℂ) := by
      rw [Polynomial.map_map, Polynomial.map_map]
      exact congrArg (P.map ·) (RingHom.ext fun p => eval_map_conj p x)
    ext u
    rw [mem_ofPred_eq, key ρ, hc, IsRoot.def, eval_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, Function.comp_apply, eval_comp, eval_sub, eval_X, eval_C,
      mem_roots (hP.map ρ).ne_zero, conjugateSums, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hu⟩
      refine ⟨z, starRingEnd ℂ (u - z), hz, ?_, by simp⟩
      have := congrArg (starRingEnd ℂ) hu
      rw [map_zero, ← Complex.conj_conj (u - z), Polynomial.eval_map, Polynomial.eval₂_at_apply,
        Complex.conj_conj] at this
      exact this
    · rintro ⟨z, w, hz, hw, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [add_sub_cancel_left, Polynomial.eval_map, Polynomial.eval₂_at_apply, hw.eq_zero,
        map_zero]

end SkeinStructure.Constructible

end
