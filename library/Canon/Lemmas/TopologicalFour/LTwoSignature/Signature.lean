/-
The L²-signature as a function of hermitian matrices on any finite index type.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureInvariance
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The L²-signature as a function

For a hermitian matrix over `ℂ[Γ]` on any finite index type the `L²`-signature of its reindexing
by an interval of natural numbers does not depend on the reindexing.  The resulting function is
unchanged by congruences with invertible matrices, additive on blocks, odd, natural in injective
group maps, and on a scalar matrix it is the ordinary signature.
-/

open MeasureTheory Set GroupVonNeumann
open scoped Matrix

noncomputable section

namespace TopologicalFour.LTwo

variable {Γ : Type} [Group Γ] {I J J' : Type*}

/-- The conjugate transpose of a matrix over the group algebra. -/
def adjointMatrix (A : Matrix I J (MonoidAlgebra ℂ Γ)) : Matrix J I (MonoidAlgebra ℂ Γ) :=
  Matrix.of fun j i => GroupRing.adjointElement (A i j)

/-- The entries of the conjugate transpose. -/
theorem adjointMatrix_apply (A : Matrix I J (MonoidAlgebra ℂ Γ)) (j : J) (i : I) :
    adjointMatrix A j i = GroupRing.adjointElement (A i j) := rfl

/-- Reindexing commutes with the conjugate transpose. -/
theorem adjointMatrix_reindex {I' : Type*} (e : I ≃ I') (f : J ≃ J')
    (A : Matrix I J (MonoidAlgebra ℂ Γ)) :
    adjointMatrix (A.reindex e f) = (adjointMatrix A).reindex f e := rfl

/-- Reindexing keeps the `L²`-signature. -/
theorem isL2Signature_reindex {n m : ℕ} {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)} {s : ℝ}
    (h : GroupRing.IsL2Signature A s) (e : Fin n ≃ Fin m) :
    GroupRing.IsL2Signature (A.reindex e e) s := by
  obtain ⟨hA, μ, hμ, hR, hm, rfl⟩ := h
  refine ⟨fun i j => hA _ _, μ, hμ, hR, fun k => (hm k).trans ?_, rfl⟩
  rw [GroupRing.powerTrace, GroupRing.powerTrace, ← Matrix.coe_reindexAlgEquiv ℂ
    (MonoidAlgebra ℂ Γ) e, ← map_pow]
  refine congrArg (fun r : MonoidAlgebra ℂ Γ => r.coeff 1) ?_
  rw [← e.sum_comp]
  simp

variable [Fintype J] [Fintype J']

/-- The **`L²`-signature** of a hermitian matrix over the group algebra on a finite index type,
read through some numbering of the indices; it does not depend on the numbering. -/
def l2Signature (A : Matrix J J (MonoidAlgebra ℂ Γ)) : ℝ :=
  Classical.epsilon (GroupRing.IsL2Signature (A.reindex (Fintype.equivFin J) (Fintype.equivFin J)))

/-- A hermitian matrix has its `L²`-signature through every numbering. -/
theorem isL2Signature_l2Signature {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : adjointMatrix A = A)
    {n : ℕ} (e : J ≃ Fin n) : GroupRing.IsL2Signature (A.reindex e e) (l2Signature A) := by
  have hA' : ∀ i j, A.reindex (Fintype.equivFin J) (Fintype.equivFin J) i j =
      GroupRing.adjointElement (A.reindex (Fintype.equivFin J) (Fintype.equivFin J) j i) :=
    fun i j => (congrFun (congrFun hA _) _).symm
  have h : GroupRing.IsL2Signature (A.reindex (Fintype.equivFin J) (Fintype.equivFin J))
      (l2Signature A) := Classical.epsilon_spec (exists_isL2Signature hA')
  simpa [Matrix.reindex_apply, Function.comp_def] using
    isL2Signature_reindex h ((Fintype.equivFin J).symm.trans e)

/-- The function takes the value of any numbering. -/
theorem l2Signature_eq {A : Matrix J J (MonoidAlgebra ℂ Γ)} {n : ℕ} (e : J ≃ Fin n) {s : ℝ}
    (h : GroupRing.IsL2Signature (A.reindex e e) s) : l2Signature A = s := by
  refine isL2Signature_unique (isL2Signature_l2Signature ?_ e) h
  refine Matrix.ext fun i j => ?_
  simpa [adjointMatrix_apply] using (h.1 (e i) (e j)).symm

/-- The function is unchanged by renaming the indices. -/
theorem l2Signature_reindex {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : adjointMatrix A = A)
    (f : J ≃ J') : l2Signature (A.reindex f f) = l2Signature A := by
  refine l2Signature_eq (Fintype.equivFin J') ?_
  simpa [Matrix.reindex_apply, Function.comp_def] using
    isL2Signature_l2Signature hA (f.trans (Fintype.equivFin J'))

/-- A congruence by a matrix with a right inverse keeps the signature. -/
theorem l2Signature_congr [DecidableEq J] {A : Matrix J J (MonoidAlgebra ℂ Γ)}
    (hA : adjointMatrix A = A) {C C' : Matrix J J (MonoidAlgebra ℂ Γ)} (hC : C * C' = 1) :
    adjointMatrix (C * A * adjointMatrix C) = C * A * adjointMatrix C ∧
      l2Signature (C * A * adjointMatrix C) = l2Signature A := by
  set e := Fintype.equivFin J
  have hmul : ∀ X Y : Matrix J J (MonoidAlgebra ℂ Γ),
      (X * Y).reindex e e = X.reindex e e * Y.reindex e e := fun X Y =>
    (Matrix.reindexAlgEquiv ℂ (MonoidAlgebra ℂ Γ) e).map_mul X Y
  have hone : (1 : Matrix J J (MonoidAlgebra ℂ Γ)).reindex e e = 1 :=
    (Matrix.reindexAlgEquiv ℂ (MonoidAlgebra ℂ Γ) e).map_one
  have hinj : Function.Injective (regularOperator (C.reindex e e)) := by
    refine Function.LeftInverse.injective (g := regularOperator (C'.reindex e e)) fun v => ?_
    rw [← mul_apply_eq_comp, ← regularOperator_mul, ← hmul, hC, hone, regularOperator_one]
    rfl
  have h := isL2Signature_congr (isL2Signature_l2Signature hA e) (C.reindex e e) hinj
  rw [show (Matrix.of fun i j => GroupRing.adjointElement (C.reindex e e j i)) =
    (adjointMatrix C).reindex e e from rfl, ← hmul, ← hmul] at h
  exact ⟨Matrix.ext fun i j => by rw [adjointMatrix_apply]; simpa using (h.1 (e i) (e j)).symm,
    l2Signature_eq e h⟩

/-- The signature is additive on blocks. -/
theorem l2Signature_fromBlocks {A : Matrix J J (MonoidAlgebra ℂ Γ)}
    {B : Matrix J' J' (MonoidAlgebra ℂ Γ)} (hA : adjointMatrix A = A) (hB : adjointMatrix B = B) :
    l2Signature (Matrix.fromBlocks A 0 0 B) = l2Signature A + l2Signature B := by
  refine l2Signature_eq
    (((Fintype.equivFin J).sumCongr (Fintype.equivFin J')).trans finSumFinEquiv) ?_
  have h := isL2Signature_fromBlocks finSumFinEquiv
    (isL2Signature_l2Signature hA (Fintype.equivFin J))
    (isL2Signature_l2Signature hB (Fintype.equivFin J'))
  convert h using 1
  refine Matrix.ext fun i j => ?_
  rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩ <;> simp

/-- The signature of the opposite matrix is the opposite number. -/
theorem l2Signature_neg {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : adjointMatrix A = A) :
    l2Signature (-A) = -l2Signature A := by
  obtain ⟨hA', μ, hμ, ⟨R, hR⟩, hm, hs⟩ := isL2Signature_l2Signature hA (Fintype.equivFin J)
  obtain ⟨hn, hRn⟩ := powerTrace_neg_of_moments hR hm
  refine l2Signature_eq (Fintype.equivFin J) ⟨fun i j => ?_, μ.map (fun x => -x), inferInstance,
    ⟨R, hRn⟩, hn, ?_⟩
  · show -(A _ _) = GroupRing.adjointElement (-(A _ _))
    refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    have h := congrArg (fun r : MonoidAlgebra ℂ Γ => r.coeff g) (hA' i j)
    simp only [coeff_adjointElement, Matrix.reindex_apply, Matrix.submatrix_apply] at h
    simp [coeff_adjointElement, h]
  · rw [hs, Measure.map_apply measurable_neg measurableSet_Ioi,
      Measure.map_apply measurable_neg measurableSet_Iio,
      show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext x; simp,
      show (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 by ext x; simp]
    ring

/-- An injective map of groups keeps the signature. -/
theorem l2Signature_map {Γ' : Type} [Group Γ'] (f : Γ →* Γ') (hf : Function.Injective f)
    {A : Matrix J J (MonoidAlgebra ℂ Γ)} (hA : adjointMatrix A = A) :
    l2Signature (A.map (MonoidAlgebra.mapDomainRingHom ℂ f)) = l2Signature A := by
  obtain ⟨hA', μ, hμ, hR, hm, hs⟩ := isL2Signature_l2Signature hA (Fintype.equivFin J)
  set e := Fintype.equivFin J
  have hcoeff : ∀ (r : MonoidAlgebra ℂ Γ) (g : Γ),
      (MonoidAlgebra.mapDomainRingHom ℂ f r).coeff (f g) = r.coeff g :=
    fun r g => Finsupp.mapDomain_apply hf r.coeff g
  refine l2Signature_eq e ⟨fun i j => ?_, μ, hμ, hR, fun k => ?_, hs⟩
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g' => ?_)
    rw [coeff_adjointElement]
    by_cases hg : g' ∈ Set.range f
    · obtain ⟨g, rfl⟩ := hg
      rw [← map_inv]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, hcoeff]
      rw [← coeff_adjointElement]
      exact congrArg (fun r : MonoidAlgebra ℂ Γ => r.coeff g) (hA' i j)
    · have h0 : ∀ (r : MonoidAlgebra ℂ Γ) (x : Γ'), x ∉ Set.range f →
          (MonoidAlgebra.mapDomainRingHom ℂ f r).coeff x = 0 :=
        fun r x hx => Finsupp.mapDomain_of_notMem_range r.coeff x hx
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
      rw [h0 _ _ hg, h0 _ _ fun ⟨g, hg'⟩ => hg ⟨g⁻¹, by rw [map_inv, hg', inv_inv]⟩, map_zero]
  · rw [hm k, GroupRing.powerTrace, GroupRing.powerTrace,
      show (A.map (MonoidAlgebra.mapDomainRingHom ℂ f)).reindex e e =
        (A.reindex e e).map (MonoidAlgebra.mapDomainRingHom ℂ f) from rfl,
      ← RingHom.mapMatrix_apply, ← map_pow (RingHom.mapMatrix
        (MonoidAlgebra.mapDomainRingHom ℂ f)) (A.reindex e e) k, RingHom.mapMatrix_apply]
    simp only [Matrix.map_apply, ← map_sum]
    rw [← map_one f, hcoeff]

/-- A scalar hermitian matrix has the ordinary signature: the number of positive minus the number
of negative eigenvalues. -/
theorem l2Signature_map_single [DecidableEq J] {M : Matrix J J ℂ} (hM : M.IsHermitian) :
    l2Signature (M.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ))) =
      ((Finset.univ.filter fun i => 0 < hM.eigenvalues i).card : ℝ) -
        (Finset.univ.filter fun i => hM.eigenvalues i < 0).card := by
  set e := Fintype.equivFin J
  set φ := MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ)
  obtain ⟨R, hR⟩ := Finite.exists_le fun i => |hM.eigenvalues i|
  refine l2Signature_eq e ⟨fun i j => ?_, ∑ i, Measure.dirac (hM.eigenvalues i), inferInstance,
    ⟨R, ?_⟩, fun k => ?_, ?_⟩
  · have h : M (e.symm i) (e.symm j) = starRingEnd ℂ (M (e.symm j) (e.symm i)) :=
      (hM.apply (e.symm i) (e.symm j)).symm
    simp [φ, GroupRing.adjointElement, h]
  · simp [Measure.dirac_apply' _ measurableSet_Icc.compl, fun i => abs_le.1 (hR i)]
  · have htr : (M ^ k).trace = ∑ i, ((hM.eigenvalues i : ℂ)) ^ k := by
      conv_lhs => rw [hM.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
        Matrix.trace_diagonal]
      simp
    rw [integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
    simp only [integral_dirac, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [← htr, GroupRing.powerTrace, show (M.map φ).reindex e e = (M.reindex e e).map φ from rfl,
      ← RingHom.mapMatrix_apply, ← map_pow φ.mapMatrix (M.reindex e e) k, RingHom.mapMatrix_apply,
      ← Matrix.coe_reindexAlgEquiv ℂ ℂ e, ← map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) M k]
    simp only [Matrix.map_apply, ← map_sum]
    rw [show ∑ i, (Matrix.reindexAlgEquiv ℂ ℂ e (M ^ k)) i i = (M ^ k).trace by
      rw [← e.sum_comp]; simp [Matrix.trace]]
    simp [φ]
  · simp only [Measure.finsetSum_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator_apply]

end TopologicalFour.LTwo

end
