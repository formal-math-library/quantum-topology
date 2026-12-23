/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Regular.ExistsRegularityTest
import Canon.Lemmas.MainEquivalence.Regular.RationalBorel
import Canon.Lemmas.MainEquivalence.Regular.TraceCoordinates

/-!
# Linear forms that are regular at one place

A linear form on the tangent vectors over a field is given by a tangent vector, through the trace
form.  If its expansion at one place is, in some frame and up to a factor, an integral form with a
regular nilpotent value, then a fixed power of the matrix of this vector is not zero.  So nilpotent
forms of this kind have a normal form over the field.

## Main results

* `HopfAlgebra.IsReductive.exists_forall_eq_trace_mul`: linear forms are given by the trace form.
* `HopfAlgebra.RegularityTest.pow_ne_zero_of_place`: regularity at one place.
* `HopfAlgebra.IsReductive.exists_forall_apply_tangentAdjoint_eq_sum`: the normal form.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup)
open Matrix Module TensorProduct
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n : ℕ} {V : WeightRep D.torus n}

/-- The trace form is natural. -/
theorem WeightRep.trace_tangentBaseChange_mul (V : WeightRep D.torus n) {R S : Type*} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (v w : tangentSpace k H R) :
    (V.tangentMat (tangentBaseChange φ v) * V.tangentMat (tangentBaseChange φ w)).trace =
      φ (V.tangentMat v * V.tangentMat w).trace := by
  rw [V.map_tangentMat, V.map_tangentMat, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace (φ : R →+ S) _).symm

/-- Powers of the matrix are natural. -/
theorem WeightRep.tangentMat_tangentBaseChange_pow (V : WeightRep D.torus n) {R S : Type*}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (v : tangentSpace k H R)
    (m : ℕ) : V.tangentMat (tangentBaseChange φ v) ^ m = (V.tangentMat v ^ m).map φ :=
  (map_pow φ.mapMatrix _ m).symm

/-- A linear form that is given by the trace form on constant tangent vectors is so everywhere. -/
theorem CellDatum.eq_trace_mul_of_forall [Finite ι] [Module.Finite ℤ Λ] {R : Type*} [CommRing R]
    [Algebra k R] {φ : tangentSpace k H R →ₗ[R] R} {v : tangentSpace k H R}
    (h : ∀ w : tangentSpace k H k, φ (tangentBaseChange (Algebra.ofId k R) w) =
      (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k R) w)).trace)
    (w : tangentSpace k H R) : φ w = (V.tangentMat v * V.tangentMat w).trace :=
  DFunLike.congr_fun (LinearMap.ext_on_range (g := traceLinearMap _ R R ∘ₗ
    LinearMap.mulLeft R (V.tangentMat v) ∘ₗ V.tangentMat) (D.span_tangentBaseChange R) h) w

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Fintype ι] {b b' : D.P.Base}

/-- A vector over the field is a sum of negative root vectors, with all simple ones, if its form
kills the tangent vectors at the negative roots and in the torus, but not those at simple roots. -/
theorem IsReductive.exists_eq_bigCellTangent_of_trace (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {v : tangentSpace k H k}
    (h0 : ∀ w ∈ D.borelTangent b' k, (V.tangentMat v * V.tangentMat w).trace = 0)
    (h1 : ∀ i, b.height i = 1 →
      (V.tangentMat v * V.tangentMat ((D.isRootHom i).rootTangent k)).trace ≠ 0) :
    ∃ a : ι → k, (∀ i, b.IsPos i → a i = 0) ∧ (∀ i, b.height i = -1 → a i ≠ 0) ∧
      v = bigCellTangent D.isRootHom (0, a) := by
  classical
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_trace_eq_sum (D := D) hV
  let := D.P.indexNeg
  let t (i : ι) : k := (V.tangentMat v * V.tangentMat ((D.isRootHom i).rootTangent k)).trace
  have ht {i : ι} (hi : ¬ b.IsPos i) : t i = 0 := h0 _ <| by
    have h : (D.isRootHom i).rootTangent k =
        bigCellTangent D.isRootHom ((0 : Λ →+ k), Pi.single i 1) := by
      simp [bigCellTangent_apply, Pi.single_apply]
    rw [h, D.bigCellTangent_mem_borelTangent_iff]
    exact fun j hj ↦ Pi.single_eq_of_ne (by rintro rfl; exact hj ((hb' j).2 hi)) _
  refine ⟨fun i ↦ (κ (-i))⁻¹ * t (-i), fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · exact mul_eq_zero_of_right _ (ht fun h ↦ (RootPairing.Base.IsPos.neg_iff_not b i).1 h hi)
  · exact mul_ne_zero (inv_ne_zero (hκ _))
      (h1 _ (by rw [b.height_reflectionPerm_self, hi, neg_neg]))
  · refine sub_eq_zero.1 (hG.eq_zero_of_forall_trace hV fun w ↦ ?_)
    obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq w
    rw [map_sub, sub_mul, trace_sub, hκ', sub_eq_zero]
    have hc := h0 (bigCellTangent D.isRootHom (c, 0))
      ((D.bigCellTangent_mem_borelTangent_iff b').2 fun _ _ ↦ rfl)
    have hca : bigCellTangent D.isRootHom (c, a) = bigCellTangent D.isRootHom (c, 0) +
        ∑ i, a i • (D.isRootHom i).rootTangent k := by
      simp [bigCellTangent_apply]
    rw [hca, map_add, mul_add, trace_add, hc, zero_add, map_sum, Finset.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : D.P.reflectionPerm i i = -i := rfl
    rw [map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, hi, neg_neg, Algebra.algebraMap_self,
      RingHom.id_apply, mul_inv_cancel_left₀ (hκ i), mul_comm]

variable [Module.Finite ℤ Λ]

/-- Linear forms on the tangent vectors over an algebra are given by the trace form. -/
theorem IsReductive.exists_forall_eq_trace_mul (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤) {R : Type*}
    [CommRing R] [Algebra k R] (φ : tangentSpace k H R →ₗ[R] R) :
    ∃ v : tangentSpace k H R, ∀ w, φ w = (V.tangentMat v * V.tangentMat w).trace := by
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace hV (R := R)
    { toFun := fun w ↦ φ (tangentBaseChange (Algebra.ofId k R) w)
      map_add' := fun v w ↦ by rw [tangentBaseChange_add, map_add]
      map_smul' := fun r w ↦ by
        rw [tangentBaseChange_smul, map_smul, RingHom.id_apply]
        exact (Algebra.smul_def r _).symm }
  exact ⟨v, CellDatum.eq_trace_mul_of_forall hv⟩

/-- **Regularity at one place.**  Let the expansion of a linear form at a place, in the frame `h`
and up to the factor `c`, be an integral form whose value kills the tangent vectors of the opposite
Borel subgroup, but not the simple root vectors.  Then the form belongs to a vector that passes the
test. -/
theorem RegularityTest.pow_ne_zero_of_place (T : RegularityTest D b) (hG : IsReductive k H)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {K : Type u} [Field K] [Algebra k K]
    {φ : tangentSpace k H K →ₗ[K] K} {v : tangentSpace k H K}
    (hv : ∀ w, φ w = (T.rep.tangentMat v * T.rep.tangentMat w).trace) (ψ : K →ₐ[k] k⸨X⸩)
    {φ' : tangentSpace k H k⸨X⸩ →ₗ[k⸨X⸩] k⸨X⸩} (hφ' : ∀ v, φ' (tangentBaseChange ψ v) = ψ (φ v))
    (h : LoopGroup k H k) (c : k⸨X⸩) {f : tangentSpace k H k → k⟦X⟧}
    (hf : ∀ v, c * φ' (tangentAdjoint h (tangentBaseChange (Algebra.ofId k k⸨X⸩) v)) = f v)
    (h0 : ∀ v ∈ D.borelTangent b' k, (f v).constantCoeff = 0)
    (h1 : ∀ i, b.height i = 1 → (f ((D.isRootHom i).rootTangent k)).constantCoeff ≠ 0) :
    T.rep.tangentMat v ^ T.exponent ≠ 0 := by
  set V := T.rep
  have hψ : (ψ.comp (Algebra.ofId k K)) = Algebra.ofId k k⸨X⸩ := Subsingleton.elim _ _
  -- the form over the Laurent series
  have hv' := CellDatum.eq_trace_mul_of_forall (V := V) (φ := φ') (v := tangentBaseChange ψ v)
    fun w ↦ by rw [← hψ, ← tangentBaseChange_comp, hφ', hv, V.trace_tangentBaseChange_mul]
  -- the moved vector is integral
  let u : tangentSpace k H k⸨X⸩ := c • tangentAdjoint h⁻¹ (tangentBaseChange ψ v)
  have hu (w : tangentSpace k H k) : (V.tangentMat u *
      V.tangentMat (tangentBaseChange (Algebra.ofId k k⸨X⸩) w)).trace = f w := by
    rw [← hf, hv', V.tangentMat.map_smul, V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint,
      inv_inv, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  obtain ⟨m, e, e', he⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) T.adjoin_eq_top k⸨X⸩
  let u₁ : tangentSpace k H k⟦X⟧ :=
    ∑ i, f (e' i) • tangentBaseChange (Algebra.ofId k k⟦X⟧) (e i)
  have hu₁ : integral u₁ = u := by
    rw [integral, tangentBaseChange_sum, ← he u]
    refine Finset.sum_congr rfl fun i _ ↦ (integral_smul_ofId _ _).trans ?_
    rw [trace_mul_comm, hu]
  -- its value
  let u₀ : tangentSpace k H k := tangentBaseChange (constantAlgHom k k) u₁
  have hu₀ (w : tangentSpace k H k) :
      (V.tangentMat u₀ * V.tangentMat w).trace = (f w).constantCoeff := by
    have hw : (V.tangentMat u₁ *
        V.tangentMat (tangentBaseChange (Algebra.ofId k k⟦X⟧) w)).trace = f w := by
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((V.trace_tangentBaseChange_mul
        (LaurentSeries.ofPowerSeriesAlgHom k k) _ _).symm.trans (Eq.trans ?_ (hu w)))
      rw [← hu₁, tangentBaseChange_comp]
      congr!
    have hw' : tangentBaseChange (constantAlgHom k k)
        (tangentBaseChange (Algebra.ofId k k⟦X⟧) w) = w := by
      rw [tangentBaseChange_comp, Subsingleton.elim (AlgHom.comp _ _) (AlgHom.id k k)]
      rfl
    rw [← hw, ← hw', V.trace_tangentBaseChange_mul, hw']
    rfl
  obtain ⟨a, ha, ha', hau⟩ := hG.exists_eq_bigCellTangent_of_trace T.adjoin_eq_top hb' (v := u₀)
    (fun w hw ↦ (hu₀ w).trans (h0 w hw)) fun i hi ↦ (hu₀ _).trans_ne (h1 i hi)
  intro hpow
  refine T.pow_ne_zero ha ha' (?_ : V.tangentMat _ ^ _ = 0)
  have hpow' : V.tangentMat u ^ T.exponent = 0 := by
    rw [V.tangentMat.map_smul, smul_pow, V.tangentMat_pow_eq h⁻¹⁻¹,
      tangentAdjoint_inv_tangentAdjoint, V.tangentMat_tangentBaseChange_pow, hpow,
      Matrix.map_zero _ (map_zero ψ), mul_zero, zero_mul, smul_zero]
  rw [← hu₁, V.tangentMat_tangentBaseChange_pow] at hpow'
  have h1 := Matrix.map_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    (hpow'.trans (Matrix.map_zero _ (map_zero _)).symm)
  rw [← hau, V.tangentMat_tangentBaseChange_pow, h1, Matrix.map_zero _ (map_zero _)]

/-- **Nilpotent linear forms that are regular at one place.**  Let the expansion of a nilpotent form
at a place, in the frame `h` and up to the factor `c`, be an integral form whose value kills the
tangent vectors of the opposite Borel subgroup, but not the simple root vectors.  Then the form is
conjugate, over the field, to a combination of the coordinates at positive roots, with all simple
ones. -/
theorem IsReductive.exists_forall_apply_tangentAdjoint_eq_sum (hG : IsReductive k H)
    {Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b b' : D.P.Base}
    {F : RootDecomposition D.torus D.P} (hF : D.root = F.rootCurve)
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) {K : Type u} [Field K]
    [Algebra k K] {φ : tangentSpace k H K →ₗ[K] K}
    {s : K ⊗[k] Dual k (PointDerivation k H)}
    (hs : ∀ ξ, coadjointValue s ξ = φ (tangentBaseChange (Algebra.ofId k K) (toTangent ξ)))
    (hφ : IsNilpotentCoadjoint s) (ψ : K →ₐ[k] k⸨X⸩)
    {φ' : tangentSpace k H k⸨X⸩ →ₗ[k⸨X⸩] k⸨X⸩} (hφ' : ∀ v, φ' (tangentBaseChange ψ v) = ψ (φ v))
    (h : LoopGroup k H k) (c : k⸨X⸩) {f : tangentSpace k H k → k⟦X⟧}
    (hf : ∀ v, c * φ' (tangentAdjoint h (tangentBaseChange (Algebra.ofId k k⸨X⸩) v)) = f v)
    (h0 : ∀ v ∈ D.borelTangent b' k, (f v).constantCoeff = 0)
    (h1 : ∀ i, b.height i = 1 → (f ((D.isRootHom i).rootTangent k)).constantCoeff ≠ 0) :
    ∃ (g : Points k H K) (r : ι → K), (∀ i, ¬ b.IsPos i → r i = 0) ∧
      (∀ i, b.height i = 1 → r i ≠ 0) ∧
        ∀ c a, φ (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))) = ∑ i, r i * a i := by
  classical
  obtain hι | hι := isEmpty_or_nonempty ι
  · -- no roots: the form is zero
    obtain ⟨n, -, V, hV⟩ := exists_weightRep D.torus
    obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace_mul hV φ
    obtain ⟨m, hm⟩ := (hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV
      fun ξ ↦ (hs ξ).trans (hv _)).1 hφ
    obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
    rw [V.tangentMat_bigCellTangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      diagonal_pow, diagonal_eq_zero] at hm
    have h0 : V.tangentMat (bigCellTangent D.isRootHom (c, a)) = 0 := by
      rw [V.tangentMat_bigCellTangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        diagonal_eq_zero]
      exact funext fun i ↦ IsReduced.eq_zero _ ⟨m, congrFun hm i⟩
    exact ⟨1, 0, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, fun c a ↦ by
      rw [hv, h0, zero_mul, trace_zero, Finset.univ_eq_empty, Finset.sum_empty]⟩
  · obtain ⟨T⟩ := F.nonempty_regularityTest b
    obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace_mul T.adjoin_eq_top φ
    obtain ⟨g, a, ha, ha', hg⟩ := hG.exists_tangentAdjoint_eq_of_pow_ne_zero hF T hb
      ((hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) T.adjoin_eq_top
        fun ξ ↦ (hs ξ).trans (hv _)).1 hφ)
      (T.pow_ne_zero_of_place hG hb' hv ψ hφ' h c hf h0 h1)
    obtain ⟨κ, hκ, hκ'⟩ := hG.exists_trace_eq_sum (D := D) T.adjoin_eq_top
    refine ⟨g⁻¹, fun i ↦ algebraMap k K (κ i) * a (D.P.reflectionPerm i i), fun i hi ↦ ?_,
      fun i hi ↦ ?_, fun c a' ↦ ?_⟩
    · exact mul_eq_zero_of_right _ (ha _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi))
    · exact mul_ne_zero ((map_ne_zero _).2 (hκ i))
        (ha' _ ((b.height_reflectionPerm_self i).trans (by rw [hi])))
    · rw [hv, T.rep.tangentMat_tangentAdjoint, inv_inv, ← hκ' a a' c, ← hg,
        T.rep.tangentMat_tangentAdjoint, ← mul_assoc, trace_mul_comm]
      simp only [mul_assoc]

end HopfAlgebra
