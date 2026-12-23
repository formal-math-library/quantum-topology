import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AdjointAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenDualAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.HalfReversal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.EvenTriangular

/-!
# The antipode on the even monomials

The map `x ↦ K γ * S x` on the elements of weight `γ` keeps the lattice of the even monomials and
the even dual lattice: it reverses the two halves, inverts the Cartan elements, and exchanges the
order of the three parts.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Sections 5.4 and 5.5.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.K_mul_antipode_pbwE_mem`,
  `K_mul_antipode_scaled_pbwE_mem`: the positive half.
* `Canon.FormalQuantumGroup.IsStandardData.K_mul_antipode_evenMonomial_mem`,
  `smul_K_mul_antipode_evenMonomial_mem`: the even monomials.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

section Cartan

/-- The series `exp ∑ z_i y_i` in the rows of the diagonal matrix is `K (2 z)`. -/
theorem seriesInRows_variableExp (z : I → ℤ) :
    seriesInRows D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) (variableExp z) =
      K D.a d (2 • Finsupp.equivFunOnFinite.symm z) := by
  rw [variableExp, seriesInRows_expSeries
    (x := ∑ i, (z i : ℂ) • cartanRow (Matrix.diagonal fun i ↦ (d i : ℂ)) i) _
    (by simp [rowHom_X]), mk_expSeries_diagonal_cartanRow]

variable (hd : ∀ i, (d i : ℂ) = D.d i)
include hd

/-- The `K (2 γ)` lie in the lattice of the even binomials. -/
theorem K_two_nsmul_mem_evenCartanSpan (γ : I →₀ ℤ) :
    K D.a d (2 • γ) ∈ evenCartanSpan D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  refine (mem_evenCartanSpan_iff hd).2 ⟨variableExp (γ : I → ℤ), ?_, ?_⟩
  · simpa using variableExp_mul_mem (fun i ↦ (D.d_pos i).ne') (γ : I → ℤ) one_mem_binomialSpan
  · rw [seriesInRows_variableExp]
    simp

end Cartan

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- The antipode inverts the exponentials and keeps the lattice of the even binomials. -/
theorem antipode_evenCartanMonomial_mem (κ : I → ℕ) :
    (h.antipode (evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) κ)).unop ∈
      evenCartanSpan D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) := by
  classical
  set M := Matrix.diagonal fun i ↦ (d i : ℂ)
  have he : ∀ i, D.d i ≠ 0 := fun i ↦ (D.d_pos i).ne'
  set neg : VariableSeries I →ₐ[ℂ] VariableSeries I :=
    PowerSeries.mapAlgHom (MvPolynomial.aeval fun i ↦ -(MvPolynomial.X i : MvPolynomial I ℂ))
  have hexp : ∀ z, neg (variableExp z) = variableExp (-z) := fun z ↦ by
    rw [variableExp, variableExp, mapAlgHom_expSeries_apply]
    exact congrArg _ (by simp [Finset.sum_neg_distrib])
  obtain ⟨hval, s, hs, hs0, hsf⟩ := isIntegerValued_variableBinomial (e := D.d) he κ
  have hneg : ∀ f ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))),
      neg f ∈ Submodule.span ↥formalParameterHom.range (Set.range (variableExp (I := I))) ∧
        seriesInRows D.a d M (neg f) = (h.antipode (seriesInRows D.a d M f)).unop := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      refine ⟨hexp z ▸ Submodule.subset_span ⟨_, rfl⟩, ?_⟩
      rw [hexp, seriesInRows_variableExp, seriesInRows_variableExp, IsStandardData.antipode,
        antipodeHom_K]
      congr 1
      ext i
      simp
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, MulOpposite.unop_add]
      exact ⟨add_mem ha.1 hb.1, by rw [ha.2, hb.2]⟩
    | smul r a _ ha =>
      rw [subring_smul_eq, map_mul, show neg (scalarSeries (r : PowerSeries ℂ)) =
          scalarSeries (r : PowerSeries ℂ) from mapAlgHom_scalarSeries _ _,
        seriesInRows_scalarSeries_mul, seriesInRows_scalarSeries_mul, ha.2, map_smul,
        MulOpposite.unop_smul]
      exact ⟨scalarSeries_mul_mem r.2 ha.1, rfl⟩
  obtain ⟨hn1, hn2⟩ := hneg _ hsf
  rw [map_mul, show neg (scalarSeries s) = scalarSeries s from mapAlgHom_scalarSeries _ _]
    at hn1 hn2
  have hiv : IsIntegerValued D.d (neg (variableBinomial D.d κ)) := by
    refine ⟨fun z ↦ ?_, s, hs, hs0, hn1⟩
    have e : variableValue D.d z (neg (variableBinomial D.d κ)) =
        variableValue D.d (-z) (variableBinomial D.d κ) := by
      refine PowerSeries.ext fun m ↦ ?_
      simp only [variableValue, neg, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
        RingHom.coe_coe]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext i
      simp
    exact e ▸ hval (-z)
  refine (mem_evenCartanSpan_iff h.coe_scaling).2 ⟨_, hiv.mem_binomialSpan he, ?_⟩
  rw [seriesInRows_scalarSeries_mul, seriesInRows_scalarSeries_mul,
    seriesInRows_variableBinomial h.coe_scaling, map_smul, MulOpposite.unop_smul] at hn2
  exact sub_eq_zero.1 ((isTopologicalBasis_pbwMonomial h.isFiniteType h.isLongestWord one_ne_zero
    (fun i ↦ by rw [one_mul, h.coe_scaling] : ∀ i, (d i : ℂ) = 1 * D.d i)).eq_zero_of_smul_eq_zero
      hs0 (by rw [smul_sub, hn2, sub_self]))

omit [DecidableEq I] in
/-- The antipode keeps the lattice of the `K (2 γ)`. -/
theorem antipode_mem_evenCartanLattice {x : FormalQuantumGroup D.a d}
    (hx : x ∈ evenCartanLattice D.a d) : (h.antipode x).unop ∈ evenCartanLattice D.a d := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨γ, rfl⟩ := hy
    simp only [IsStandardData.antipode, antipodeHom_K]
    exact Submodule.subset_span ⟨-γ, by simp only [smul_neg]⟩
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, MulOpposite.unop_add]; exact add_mem hy hz
  | smul r y _ hy =>
    simp only [Subring.smul_def, map_smul, MulOpposite.unop_smul] at hy ⊢
    exact Submodule.smul_mem _ r hy

/-- `K ν * S` keeps the span of the monomials in the `E i`. -/
theorem K_mul_antipode_pbwE_mem (n : Fin w.length → ℕ) :
    K D.a d (∑ r, n r • D.wordRoot w r) * (h.antipode (pbwMonomial D d w 0 0 n)).unop ∈
      Submodule.span ↥formalParameterHom.range
        (Set.range fun l ↦ pbwMonomial D d w 0 0 l) := by
  simpa [twistedAntipode_apply, IsStandardData.antipode, K_zero_eq_one] using
    h.twistedAntipode_pbwE_mem (fun _ ↦ 1) (fun _ ↦ ⟨1, one_mem _, by simp⟩)
      (fun n ↦ by simpa using NegativeHalf.rev_pbwHalf_mem_span h.isFiniteType h.isLongestWord n) n

/-- `K ν * S` keeps `V⁺`. -/
theorem K_mul_antipode_scaled_pbwE_mem (n : Fin w.length → ℕ) :
    K D.a d (∑ r, n r • D.wordRoot w r) *
        (h.antipode
          (formalParameterHom (NegativeHalf.halfScale D n) • pbwMonomial D d w 0 0 n)).unop ∈
      positiveHalf D d w := by
  simpa [twistedAntipode_apply, IsStandardData.antipode, K_zero_eq_one, positiveHalf] using
    h.twistedAntipode_pbwE_mem (NegativeHalf.halfScale D) NegativeHalf.exists_barQ_halfScale
      (NegativeHalf.halfScale_smul_rev_pbwHalf_mem_span h.isFiniteType h.isLongestWord) n

/-- `K γ * S` on an even monomial, by its three parts. -/
theorem exists_K_mul_antipode_evenMonomial_eq (J : PBWIndex w) : ∃ z : ℤ,
    K D.a d (pbwWeight D J) * (h.antipode (evenMonomial D d w J)).unop =
      formalParameterHom (T z) •
        (K D.a d (∑ r, J.2.2 r • D.wordRoot w r) * (h.antipode (pbwMonomial D d w 0 0 J.2.2)).unop *
          (h.antipode (evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) J.2.1)).unop *
          (K D.a d (-∑ r, J.1 r • D.wordRoot w r) *
            (h.antipode (pbwMonomial D d w J.1 0 0)).unop)) := by
  set ν := ∑ r, J.2.2 r • D.wordRoot w r
  set μ := ∑ r, J.1 r • D.wordRoot w r
  set Q := pbwMonomial D d w 0 0 J.2.2
  set C := evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) J.2.1
  refine ⟨-D.form μ (pbwWeight D ((0, 0, J.2.2) : PBWIndex w)), ?_⟩
  set z := D.form μ (pbwWeight D ((0, 0, J.2.2) : PBWIndex w))
  have hQ : K D.a d μ * Q = formalParameterHom (T z) • (Q * K D.a d μ) := by
    refine rootLeg_injective ?_
    have hwt := (isRootWeight_evenMonomial h ((0, 0, J.2.2) : PBWIndex w)).K_mul h.coe_scaling μ
    rw [evenMonomial_cartan_zero, ← formalParameterHom_T] at hwt
    rw [map_mul, hwt, rootLeg_smul, map_mul]
  have hSQ : K D.a d (-μ) * (h.antipode Q).unop =
      formalParameterHom (T (-z)) • ((h.antipode Q).unop * K D.a d (-μ)) := by
    have := congrArg (fun x ↦ (h.antipode x).unop) hQ
    simp only [map_mul, map_smul, MulOpposite.unop_smul, MulOpposite.unop_mul,
      IsStandardData.antipode, antipodeHom_K] at this
    simp only [IsStandardData.antipode]
    rw [this, smul_smul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, map_one, one_smul]
  have hC : Commute (K D.a d (-μ)) ((h.antipode C).unop) :=
    commute_K_evenCartanSpan _ h.coe_scaling (h.antipode_evenCartanMonomial_mem _)
  have hw : pbwWeight D J = ν + -μ := by simp [pbwWeight, ν, μ, sub_eq_add_neg]
  rw [hw, ← K_mul_K,
    show (h.antipode (evenMonomial D d w J)).unop = (h.antipode Q).unop *
        ((h.antipode C).unop * (h.antipode (pbwMonomial D d w J.1 0 0)).unop) by
      simp [evenMonomial, Q, C],
    mul_assoc (K D.a d ν), ← mul_assoc (K D.a d (-μ)), hSQ, smul_mul_assoc, mul_smul_comm,
    mul_assoc ((h.antipode Q).unop), ← mul_assoc (K D.a d (-μ)), hC.eq]
  simp only [mul_assoc]

/-- The even monomials are sent by `K γ * S` into their span. -/
theorem K_mul_antipode_evenMonomial_mem (J : PBWIndex w) :
    K D.a d (pbwWeight D J) * (h.antipode (evenMonomial D d w J)).unop ∈
      integralSpan D d (evenMonomial D d w) := by
  set L := integralSpan D d (evenMonomial D d w)
  have hC : evenCartanSpan D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) ≤ L :=
    Submodule.span_le.2 (by
      rintro _ ⟨κ, rfl⟩
      exact Submodule.subset_span ⟨(0, κ, 0), by simp [evenMonomial, pbwMonomial_zero]⟩)
  have hP : Submodule.span ↥formalParameterHom.range
      (Set.range fun l ↦ pbwMonomial D d w 0 0 l) ≤ L :=
    Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨(0, 0, l), evenMonomial_cartan_zero D d w 0 l⟩)
  have hN : Submodule.span ↥formalParameterHom.range
      (Set.range fun l ↦ pbwMonomial D d w l 0 0) ≤ L :=
    Submodule.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨(l, 0, 0), evenMonomial_cartan_zero D d w l 0⟩)
  obtain ⟨y, hy, hF⟩ := h.exists_twistedAntipode_pbwF_eq (fun _ ↦ 1)
    (fun _ ↦ ⟨1, one_mem _, by simp⟩)
    (fun n ↦ by simpa using NegativeHalf.rev_pbwHalf_mem_span h.isFiniteType h.isLongestWord n) J.1
  simp only [twistedAntipode_apply, K_zero_eq_one, mul_one, map_one,
    one_smul] at hF hy
  obtain ⟨z, hz⟩ := h.exists_K_mul_antipode_evenMonomial_eq J
  rw [hz]
  refine Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range) ?_
  simp only [IsStandardData.antipode]
  rw [hF, ← smul_neg]
  exact h.mul_mem_integralSpan_evenMonomial
    (h.mul_mem_integralSpan_evenMonomial (hP (h.K_mul_antipode_pbwE_mem _))
      (hC (h.antipode_evenCartanMonomial_mem _)))
    (h.mul_mem_integralSpan_evenMonomial (hN hy)
      (hC (K_two_nsmul_mem_evenCartanSpan h.coe_scaling _)))

/-- The scaled even monomials are sent by `K γ * S` into the even dual lattice, when it is closed
under products. -/
theorem smul_K_mul_antipode_evenMonomial_mem
    (hmul : evenDualLattice D d w * evenDualLattice D d w ≤ evenDualLattice D d w)
    (J : PBWIndex w) :
    formalParameterHom (pbwScale D J) •
        (K D.a d (pbwWeight D J) * (h.antipode (evenMonomial D d w J)).unop) ∈
      evenDualLattice D d w := by
  set L := evenDualLattice D d w
  have hL := h.evenDualLattice_eq_mul
  have hP : positiveHalf D d w ≤ L := fun x hx ↦ by
    rw [show L = _ from hL, ← one_mul x, ← one_mul (1 : FormalQuantumGroup D.a d)]
    exact Submodule.mul_mem_mul
      (Submodule.mul_mem_mul one_mem_evenNegativeHalf one_mem_evenCartanLattice) hx
  have hC : evenCartanLattice D.a d ≤ L := fun x hx ↦ by
    rw [show L = _ from hL, ← mul_one x, ← one_mul x]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul one_mem_evenNegativeHalf hx)
      one_mem_positiveHalf
  have hN : evenNegativeHalf D d w ≤ L := fun x hx ↦ by
    rw [show L = _ from hL, ← mul_one x, ← mul_one (x * 1)]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hx one_mem_evenCartanLattice)
      one_mem_positiveHalf
  have hm : ∀ {x y}, x ∈ L → y ∈ L → x * y ∈ L := fun hx hy ↦
    hmul (Submodule.mul_mem_mul hx hy)
  obtain ⟨y, hy, hF⟩ := h.exists_twistedAntipode_pbwF_eq (NegativeHalf.halfScale D)
    NegativeHalf.exists_barQ_halfScale
    (NegativeHalf.halfScale_smul_rev_pbwHalf_mem_span h.isFiniteType h.isLongestWord) J.1
  simp only [twistedAntipode_apply, K_zero_eq_one, mul_one] at hF
  obtain ⟨z, hz⟩ := h.exists_K_mul_antipode_evenMonomial_eq J
  rw [hz, smul_comm]
  refine Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range) ?_
  have hscale : formalParameterHom (pbwScale D J) =
      formalParameterHom (NegativeHalf.halfScale D J.2.2) *
        (∏ i, formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i))) *
        formalParameterHom (NegativeHalf.halfScale D J.1) := by
    simp only [pbwScale, NegativeHalf.halfScale, map_mul, map_prod]
    ring
  rw [hscale, ← smul_mul_smul_comm, ← smul_mul_smul_comm]
  refine hm (hm (hP ?_) (hC ?_)) ?_
  · rw [← mul_smul_comm, ← MulOpposite.unop_smul, ← map_smul]
    exact h.K_mul_antipode_scaled_pbwE_mem _
  · rw [← MulOpposite.unop_smul, ← map_smul]
    refine h.antipode_mem_evenCartanLattice ?_
    rw [← span_scaled_evenCartanMonomial h.coe_scaling fun i ↦ (D.d_pos i).ne']
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [← mul_smul_comm, ← MulOpposite.unop_smul, ← map_smul]
    simp only [IsStandardData.antipode]
    rw [hF, ← smul_neg]
    exact hm (hN (by simpa [evenNegativeHalf] using hy)) (hC (Submodule.subset_span ⟨_, rfl⟩))

end IsStandardData

end Canon.FormalQuantumGroup

end
