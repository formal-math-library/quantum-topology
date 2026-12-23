import Mathlib.Algebra.Module.Presentation.Differentials
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# The Jacobian criterion

Finitely many equations in affine space over any ring cut out an algebra that is standard smooth
near a prime, of relative dimension the number of variables less the number of equations, exactly
when the derivatives of the equations are linearly independent over the residue field.

## Main results

* `exists_notMem_isStandardSmooth_of_linearIndependent` and
  `linearIndependent_of_isStandardSmooth`: the two directions.
-/

open MvPolynomial

namespace JacobianCriterion

/-- Linearly independent rows over a field have a non-zero minor. -/
theorem exists_injective_det_ne_zero {K : Type*} [Field K] {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] [Finite ι] {v : σ → ι → K} (hv : LinearIndependent K v) :
    ∃ m : σ → ι, Function.Injective m ∧ (Matrix.of fun a b => v a (m b)).det ≠ 0 := by
  cases nonempty_fintype ι
  let M : Matrix σ ι K := Matrix.of v
  have hM : Fintype.card σ = Module.finrank K (Submodule.span K (Set.range M.col)) :=
    (LinearIndependent.rank_matrix (M := M) hv).symm.trans M.rank_eq_finrank_span_cols
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  choose m hm using hf
  let e : σ ≃ Fin (Module.finrank K (Submodule.span K (Set.range M.col))) :=
    (Fintype.equivFin σ).trans (finCongr hM)
  have hcol : (Matrix.of fun a b => v a (m (e b))).col = f ∘ e :=
    funext fun b => hm (e b)
  refine ⟨m ∘ e, fun a b hab => e.injective (hli.injective ?_), ?_⟩
  · rw [← hm, ← hm]
    exact congrArg M.col hab
  · have h := Matrix.linearIndependent_cols_iff_isUnit.1 (hcol ▸ hli.comp e e.injective)
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero

variable {k : Type*} [CommRing k] {σ ι : Type*} (g : σ → MvPolynomial ι k)

/-- The presentation of the functions by the equations is the quotient map. -/
theorem algebraMap_naive : (algebraMap (Algebra.Presentation.naive (R := k) (v := g)).Ring
    (MvPolynomial ι k ⧸ Ideal.span (Set.range g)) : MvPolynomial ι k →+* _) =
      Ideal.Quotient.mk _ :=
  ringHom_ext (fun c => by simp; rfl) fun i => by simp

variable [Finite σ] [Finite ι]

/-- Where the derivatives of the equations are independent, the zero locus is standard smooth
nearby, of dimension the number of variables less the number of equations. -/
theorem exists_notMem_isStandardSmooth_of_linearIndependent {n : ℕ}
    (hn : Nat.card ι = n + Nat.card σ) (p : Ideal (MvPolynomial ι k ⧸ Ideal.span (Set.range g)))
    [p.IsPrime] (h : LinearIndependent p.ResidueField fun (j : σ) (i : ι) =>
      algebraMap _ p.ResidueField (Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv i (g j)))) :
    ∃ f ∉ p, Algebra.IsStandardSmoothOfRelativeDimension n k (Localization.Away f) := by
  classical
  cases nonempty_fintype σ
  obtain ⟨m, hm, hdet⟩ := exists_injective_det_ne_zero h
  let P := Algebra.PreSubmersivePresentation.naive (R := k) (v := g) m hm
  have hP : P.jacobian = (Matrix.of fun (a b : σ) =>
      (Ideal.Quotient.mk (Ideal.span (Set.range g)) (pderiv (m b) (g a)))).det := by
    have hQ : (algebraMap P.Ring (MvPolynomial ι k ⧸ Ideal.span (Set.range g)) :
        MvPolynomial ι k →+* _) = Ideal.Quotient.mk _ := algebraMap_naive g
    rw [P.jacobian_eq_jacobiMatrix_det, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext a b
    rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hQ,
      P.jacobiMatrix_apply]
    rfl
  refine ⟨P.jacobian, fun hmem => hdet ?_, ?_⟩
  · have h0 := Ideal.algebraMap_residueField_eq_zero.2 hmem
    rw [hP, RingHom.map_det] at h0
    exact h0
  · let Q := Algebra.PreSubmersivePresentation.localizationAway
      (Localization.Away P.jacobian) P.jacobian
    have hQ : IsUnit (Q.comp P).jacobian := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
      exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
    exact Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨Q.comp P, hQ⟩ (by
      rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
      simp [Algebra.Presentation.dimension, hn])

/-- Conversely, near a point where the zero locus is standard smooth of that dimension the
derivatives of the equations are independent. -/
theorem linearIndependent_of_isStandardSmooth {n : ℕ} (hn : Nat.card ι = n + Nat.card σ)
    (p : Ideal (MvPolynomial ι k ⧸ Ideal.span (Set.range g))) [p.IsPrime]
    {f : MvPolynomial ι k ⧸ Ideal.span (Set.range g)} (hf : f ∉ p)
    [Algebra.IsStandardSmoothOfRelativeDimension n k (Localization.Away f)] :
    LinearIndependent p.ResidueField fun (j : σ) (i : ι) =>
      algebraMap _ p.ResidueField (Ideal.Quotient.mk (Ideal.span (Set.range g))
        (pderiv i (g j))) := by
  classical
  let 𝒪 := MvPolynomial ι k ⧸ Ideal.span (Set.range g)
  let B := Localization.Away f
  cases nonempty_fintype σ
  cases nonempty_fintype ι
  let K := p.ResidueField
  let r : σ → ι → K := fun j i => algebraMap 𝒪 K (Ideal.Quotient.mk _ (pderiv i (g j)))
  -- the cokernel of the matrix of derivatives at the point
  let N := (ι → K) ⧸ Submodule.span K (Set.range r)
  let P := Algebra.Presentation.naive (R := k) (v := g)
  let e : ι → N := fun i => Submodule.Quotient.mk (Pi.single i 1)
  have he (c : ι →₀ 𝒪) : Finsupp.linearCombination 𝒪 e c =
      Submodule.Quotient.mk fun i => algebraMap 𝒪 K (c i) := by
    induction c using Finsupp.induction_linear with
    | zero => simp; rfl
    | add c d hc hd =>
      rw [map_add, hc, hd, ← Submodule.Quotient.mk_add]
      congr 1
      ext i
      simp
    | single i a =>
      rw [Finsupp.linearCombination_single]
      change (Submodule.Quotient.mk (a • Pi.single i 1) : N) = _
      congr 1
      ext l
      obtain rfl | h := eq_or_ne i l <;> simp [Algebra.smul_def, *, Ne.symm]
  have hrel (j : σ) : Finsupp.linearCombination 𝒪 e (P.differentialsRelations.relation j) = 0 := by
    refine (he _).trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, ?_⟩))
    ext i
    change _ = algebraMap 𝒪 K (algebraMap P.Ring 𝒪
      ((KaehlerDifferential.mvPolynomialBasis k ι).repr (KaehlerDifferential.D k _ (g j)) i))
    rw [KaehlerDifferential.mvPolynomialBasis_repr_apply, algebraMap_naive]
  -- the differentials map onto the cokernel
  let s : P.differentialsRelations.Solution N := ⟨e, hrel⟩
  let L : Ω[𝒪⁄k] →ₗ[𝒪] N := P.differentialsSolution_isPresentation.desc s
  have hf0 (m : Submonoid.powers f) : algebraMap 𝒪 K m ≠ 0 := fun h0 => by
    obtain ⟨a, d, rfl⟩ := m
    exact hf (Ideal.IsPrime.mem_of_pow_mem ‹_› d (Ideal.algebraMap_residueField_eq_zero.1 h0))
  have hsmul (a : 𝒪) (v : N) : a • v = algebraMap 𝒪 K a • v :=
    (algebraMap_smul K a v).symm
  have hu (m : Submonoid.powers f) : IsUnit (algebraMap 𝒪 (Module.End 𝒪 N) m) := by
    refine (Module.End.isUnit_iff _).2 ⟨fun v w hvw => ?_, fun v => ⟨(algebraMap 𝒪 K m)⁻¹ • v, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, hsmul] at hvw
      exact smul_right_injective _ (hf0 m) hvw
    · simp [Module.algebraMap_end_apply, hsmul, smul_smul, hf0 m]
  let L' : Ω[B⁄k] →ₗ[𝒪] N := IsLocalizedModule.lift (Submonoid.powers f)
    (KaehlerDifferential.map k k 𝒪 B) L hu
  -- so the dimension of the cokernel is at most the rank of the differentials near the point
  have hN : Module.finrank K N ≤ n := by
    have : Algebra.IsStandardSmooth k B :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
    have : Nontrivial B := (IsLocalization.Away.lift (S := B) (g := algebraMap 𝒪 K) f
      (hf0 ⟨f, Submonoid.mem_powers f⟩).isUnit).domain_nontrivial
    obtain ⟨κ, b⟩ := (Module.Free.exists_basis (R := B) (M := Ω[B⁄k])).some
    have hκ : Cardinal.mk κ = n := by
      rw [b.mk_eq_rank'', Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n]
    have : Finite κ := Cardinal.mk_lt_aleph0_iff.1 (hκ ▸ Cardinal.natCast_lt_aleph0)
    cases nonempty_fintype κ
    let S := Submodule.span K (Set.range fun i => L' (b i))
    have hmem (ω : Ω[B⁄k]) : L' ω ∈ S := by
      rw [← b.sum_repr ω, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      obtain ⟨⟨a, m⟩, ham⟩ := IsLocalization.surj (Submonoid.powers f) (b.repr ω i)
      have h0 : algebraMap 𝒪 K m • L' (b.repr ω i • b i) = algebraMap 𝒪 K a • L' (b i) := by
        rw [← hsmul, ← hsmul, ← L'.map_smul (m : 𝒪), ← L'.map_smul a, ← algebraMap_smul B (m : 𝒪),
          smul_smul, mul_comm, ham, algebraMap_smul]
      rw [← inv_smul_smul₀ (hf0 m) (L' _), h0]
      exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
    have hS : S = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [← (Pi.basisFun K ι).sum_repr v, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, Pi.basisFun_apply]
      refine S.smul_mem _ ?_
      have h2 : L (P.differentialsSolution.var i) = e i :=
        P.differentialsSolution_isPresentation.desc_var s i
      have h3 := hmem (KaehlerDifferential.map k k 𝒪 B (P.differentialsSolution.var i))
      rw [IsLocalizedModule.lift_apply, h2] at h3
      exact h3
    have h3 := finrank_range_le_card (R := K) fun i => L' (b i)
    rw [Set.finrank] at h3
    change Module.finrank K S ≤ _ at h3
    rw [hS, finrank_top, ← Nat.card_eq_fintype_card, Nat.card, hκ, Cardinal.toNat_natCast] at h3
    exact h3
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K (Set.range r))
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hn] at h1
  refine linearIndependent_iff_card_le_finrank_span.2 ?_
  rw [← Nat.card_eq_fintype_card, Set.finrank]
  change Module.finrank K N + _ = _ at h1
  change _ ≤ Module.finrank K (Submodule.span K (Set.range r))
  omega

end JacobianCriterion
