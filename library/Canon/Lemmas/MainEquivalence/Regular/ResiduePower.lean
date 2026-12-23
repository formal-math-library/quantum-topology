import Canon.Lemmas.MainEquivalence.Regular.RegularForm

/-!
# A simple pole with a regular residue

A tangent vector over Laurent series that has, in some frame, a simple pole whose residue is a
regular element of the nilradical of a Borel subalgebra is regular over the field of Laurent series.

## Main results

* `HopfAlgebra.IsReductive.exists_eq_bigCellTangent_of_trace_ofId`: vectors over a field with given
  trace form.
* `HopfAlgebra.RegularityTest.pow_ne_zero_of_residue`: a fixed power of the matrix is not zero.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup)
open Matrix
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

variable {k H : Type u} {ι Λ Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [Fintype ι] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y}
  {b b' : D.P.Base} {L : Type u} [Field L] [Algebra k L]

/-- A vector over a field is a sum of negative root vectors, with all simple ones, if its form
kills the tangent vectors at the negative roots and in the torus, but not those at simple roots. -/
theorem IsReductive.exists_eq_bigCellTangent_of_trace_ofId (hG : IsReductive k H) {n : ℕ}
    {V : WeightRep D.torus n}
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {v : tangentSpace k H L}
    (h0 : ∀ w ∈ D.borelTangent b' k,
      (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k L) w)).trace = 0)
    (h1 : ∀ i, b.height i = 1 → (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k L)
      ((D.isRootHom i).rootTangent k))).trace ≠ 0) :
    ∃ a : ι → L, (∀ i, b.IsPos i → a i = 0) ∧ (∀ i, b.height i = -1 → a i ≠ 0) ∧
      v = bigCellTangent D.isRootHom (0, a) := by
  classical
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_trace_eq_sum (D := D) hV
  let := D.P.indexNeg
  let t (i : ι) : L := (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k L)
    ((D.isRootHom i).rootTangent k))).trace
  have ht {i : ι} (hi : ¬ b.IsPos i) : t i = 0 := h0 _ <| by
    have h : (D.isRootHom i).rootTangent k =
        bigCellTangent D.isRootHom ((0 : Λ →+ k), Pi.single i 1) := by
      simp [bigCellTangent_apply, Pi.single_apply]
    rw [h, D.bigCellTangent_mem_borelTangent_iff]
    exact fun j hj ↦ Pi.single_eq_of_ne (by rintro rfl; exact hj ((hb' j).2 hi)) _
  refine ⟨fun i ↦ (algebraMap k L (κ (-i)))⁻¹ * t (-i), fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · exact mul_eq_zero_of_right _ (ht fun h ↦ (RootPairing.Base.IsPos.neg_iff_not b i).1 h hi)
  · exact mul_ne_zero (inv_ne_zero ((map_ne_zero _).2 (hκ _)))
      (h1 _ (by rw [b.height_reflectionPerm_self, hi, neg_neg]))
  · obtain ⟨m, e, f, he⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV L
    refine (he v).symm.trans (.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (he _))
    obtain ⟨c, a, hca⟩ := D.exists_bigCellTangent_eq (f j)
    have hc := h0 (bigCellTangent D.isRootHom (c, 0))
      ((D.bigCellTangent_mem_borelTangent_iff b').2 fun _ _ ↦ rfl)
    have hf : tangentBaseChange (Algebra.ofId k L) (f j) =
        bigCellTangent D.isRootHom ((Algebra.ofId k L : k →+ L).comp c, Algebra.ofId k L ∘ a) := by
      rw [← hca, bigCellTangent_apply, bigCellTangent_apply, tangentBaseChange_add,
        tangentBaseChange_sum, tangentBaseChange_torusTangent]
      simp only [tangentBaseChange_smul, (D.isRootHom _).tangentBaseChange_rootTangent]
      rfl
    have hf' : tangentBaseChange (Algebra.ofId k L) (f j) =
        tangentBaseChange (Algebra.ofId k L) (bigCellTangent D.isRootHom (c, 0)) +
          ∑ i, Algebra.ofId k L (a i) • tangentBaseChange (Algebra.ofId k L)
            ((D.isRootHom i).rootTangent k) := by
      rw [← hca, bigCellTangent_apply, bigCellTangent_apply, tangentBaseChange_add,
        tangentBaseChange_sum]
      simp [tangentBaseChange_smul]
    have h₁ : (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k L) (f j))).trace =
        ∑ i, Algebra.ofId k L (a i) * t i := by
      rw [hf', map_add, mul_add, trace_add, hc, zero_add, map_sum, Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [trace_mul_comm, h₁, trace_mul_comm, hf, hκ']
    refine congrArg (· • _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : D.P.reflectionPerm i i = -i := rfl
    rw [hi, neg_neg, mul_inv_cancel_left₀ ((map_ne_zero _).2 (hκ i)), mul_comm]
    rfl

/-- **A simple pole with a regular residue.**  Let a tangent vector over Laurent series have at most
a simple pole in the frame `h`, with a residue whose form kills the tangent vectors of the opposite
Borel subgroup, but not the simple root vectors.  Then the vector passes the test for regularity. -/
theorem RegularityTest.pow_ne_zero_of_residue (T : RegularityTest D b) (hG : IsReductive k H)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {v : tangentSpace k H L⸨X⸩} (h : LoopGroup k H L)
    (h0 : ∀ (w : tangentSpace k H k) (s : ℕ), 0 < s ∨ w ∈ D.borelTangent b' k →
      (Matrix.trace (T.rep.tangentMat v * T.rep.tangentMat (tangentAdjoint h
        ((HahnSeries.single (s : ℤ) (1 : L) : L⸨X⸩) •
          tangentBaseChange (Algebra.ofId k L⸨X⸩) w)))).coeff (-1) = 0)
    (h1 : ∀ i, b.height i = 1 → (Matrix.trace (T.rep.tangentMat v * T.rep.tangentMat
      (tangentAdjoint h (tangentBaseChange (Algebra.ofId k L⸨X⸩)
        ((D.isRootHom i).rootTangent k))))).coeff (-1) ≠ 0) :
    T.rep.tangentMat v ^ T.exponent ≠ 0 := by
  set V := T.rep
  let u : tangentSpace k H L⸨X⸩ :=
    (HahnSeries.single 1 (1 : L) : L⸨X⸩) • tangentAdjoint h⁻¹ v
  have hu (w : tangentSpace k H k) : (V.tangentMat u *
      V.tangentMat (tangentBaseChange (Algebra.ofId k L⸨X⸩) w)).trace =
        HahnSeries.single 1 1 * (V.tangentMat v * V.tangentMat (tangentAdjoint h
          (tangentBaseChange (Algebra.ofId k L⸨X⸩) w))).trace := by
    rw [V.tangentMat.map_smul, V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint,
      inv_inv, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  -- the form of the moved vector is integral
  have hcoeff (w : tangentSpace k H k) (s : ℕ) (hs : 0 < s ∨ w ∈ D.borelTangent b' k) :
      (V.tangentMat u * V.tangentMat (tangentBaseChange (Algebra.ofId k L⸨X⸩) w)).trace.coeff
        (-(s : ℤ)) = 0 := by
    have h' := h0 w s hs
    rw [map_smul, V.tangentMat.map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      HahnSeries.coeff_single_mul, one_mul] at h'
    rw [hu, HahnSeries.coeff_single_mul, one_mul, ← h']
    congr 1
    omega
  have hint (w : tangentSpace k H k) : ∃ f : L⟦X⟧, HahnSeries.ofPowerSeries ℤ L f =
      (V.tangentMat u * V.tangentMat (tangentBaseChange (Algebra.ofId k L⸨X⸩) w)).trace := by
    refine LaurentSeries.mem_degreeGE_zero_iff.1 fun m hm ↦ ?_
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (a := -m) (by omega)
    rw [← neg_neg m, hs]
    exact hcoeff w s (.inl (by omega))
  choose f hf using hint
  obtain ⟨m, e, e', he⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) T.adjoin_eq_top L⸨X⸩
  let u₁ : tangentSpace k H L⟦X⟧ :=
    ∑ i, f (e' i) • tangentBaseChange (Algebra.ofId k L⟦X⟧) (e i)
  have hu₁ : integral u₁ = u := by
    rw [integral, tangentBaseChange_sum, ← he u]
    refine Finset.sum_congr rfl fun i _ ↦ (integral_smul_ofId _ _).trans ?_
    rw [trace_mul_comm, hf]
  -- its value
  let u₀ : tangentSpace k H L := tangentBaseChange (constantAlgHom k L) u₁
  have hu₀ (w : tangentSpace k H k) :
      (V.tangentMat u₀ * V.tangentMat (tangentBaseChange (Algebra.ofId k L) w)).trace =
        (f w).constantCoeff := by
    have hw : (V.tangentMat u₁ *
        V.tangentMat (tangentBaseChange (Algebra.ofId k L⟦X⟧) w)).trace = f w := by
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((V.trace_tangentBaseChange_mul
        (LaurentSeries.ofPowerSeriesAlgHom k L) _ _).symm.trans (Eq.trans ?_ (hf w).symm))
      rw [← hu₁, tangentBaseChange_comp]
      congr!
    have hw' : tangentBaseChange (constantAlgHom k L)
        (tangentBaseChange (Algebra.ofId k L⟦X⟧) w) = tangentBaseChange (Algebra.ofId k L) w := by
      rw [tangentBaseChange_comp, Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k L)]
    rw [← hw, ← hw', V.trace_tangentBaseChange_mul]
    rfl
  have hf₀ (w : tangentSpace k H k) : (f w).constantCoeff = (V.tangentMat u *
      V.tangentMat (tangentBaseChange (Algebra.ofId k L⸨X⸩) w)).trace.coeff 0 := by
    rw [← hf]
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans
      (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (f w) 0).symm
  obtain ⟨a, ha, ha', hau⟩ := hG.exists_eq_bigCellTangent_of_trace_ofId T.adjoin_eq_top hb'
    (v := u₀) (fun w hw ↦ (hu₀ w).trans ((hf₀ w).trans (hcoeff w 0 (.inr hw)))) fun i hi ↦ by
      rw [hu₀, hf₀, hu, HahnSeries.coeff_single_mul, one_mul]
      exact h1 i hi
  intro hpow
  refine T.pow_ne_zero ha ha' (?_ : V.tangentMat _ ^ _ = 0)
  have hpow' : V.tangentMat u ^ T.exponent = 0 := by
    rw [V.tangentMat.map_smul, smul_pow, V.tangentMat_pow_eq h⁻¹⁻¹,
      tangentAdjoint_inv_tangentAdjoint, hpow, mul_zero, zero_mul, smul_zero]
  rw [← hu₁, V.tangentMat_tangentBaseChange_pow] at hpow'
  have h1 := Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    (hpow'.trans (Matrix.map_zero _ (map_zero _)).symm)
  rw [← hau, V.tangentMat_tangentBaseChange_pow, h1, Matrix.map_zero _ (map_zero _)]

end HopfAlgebra
