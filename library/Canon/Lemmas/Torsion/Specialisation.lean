/-
Lemmas only: the torsion of a complex of matrices over a ring under specialisations.
-/
import Canon.Lemmas.Torsion.Contraction
import Canon.Lemmas.Torsion.MappingCone
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Torsions under specialisations

Let `M i` be matrices over a commutative ring `R` with `M i * M (i + 1) = 0` whose images under a
homomorphism `κ` to a field form an acyclic complex.  A contraction over the field lifts, up to a
scalar, to `R`, so the complex is contractible over the localisation of `R` away from one element
`b` with `κ b ≠ 0`.  Hence its torsions under all homomorphisms to fields that do not kill `b`
are the images of one fraction.

## Main results

* `Torsion.exists_unit_forall_acyclicTorsion_of_contraction`: the unit of a contraction does not
  depend on the field.
* `Torsion.exists_fraction_acyclicTorsion`: the fraction.
-/

universe u w

namespace Torsion

open Matrix

section Unit

variable {R : Type w} [CommRing R] {κ : ℕ → Type} [∀ n, Fintype (κ n)]
  [∀ n, DecidableEq (κ n)]

/-- A contractible complex of matrices has one unit of the ring for torsion in every field. -/
theorem exists_unit_forall_acyclicTorsion_of_contraction
    (M : ∀ i, Matrix (κ i) (κ (i + 1)) R) (hM : ∀ i, M i * M (i + 1) = 0)
    (S : ∀ i, Matrix (κ (i + 1)) (κ i) R) (h0 : M 0 * S 0 = 1)
    (hS : ∀ i, M (i + 1) * S (i + 1) + S i * M i = 1) (m : ℕ)
    (hm : ∀ i, m < i → IsEmpty (κ i)) {N : ℕ → ℕ} (e : ∀ n, κ n ≃ Fin (N n)) :
    ∃ v : Rˣ, ∀ {K : Type u} [Field K] (ι : R →+* K),
      acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
        (matrixBasis _ _ e) = ι v := by
  induction m using Nat.strong_induction_on generalizing κ N with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · -- two terms: the inverse of the determinant
    have hκ : ∀ i, 2 ≤ i → IsEmpty (κ i) := fun i hi => hm i (hlt.trans_le hi)
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact ⟨1, fun {K} _ ι => absurd (congrArg ι (Subsingleton.elim (1 : R) 0)) (by simp)⟩
    have hN : ∀ i, 2 ≤ i → N i = 0 := fun i hi => by
      have := hκ i hi
      simpa using (Fintype.card_congr (e i)).symm
    have h10 : S 0 * M 0 = 1 := by
      have hz : M 1 * S 1 = 0 := by
        have := hκ 2 le_rfl
        ext a b
        simp [Matrix.mul_apply]
      simpa [hz] using hS 0
    have h01 : N 0 = N 1 := by
      simpa [Fintype.card_congr (e 0), Fintype.card_congr (e 1)] using
        Matrix.square_of_invertible (M 0) (S 0) h0 h10
    let g : Fin (N 0) ≃ κ 1 := (finCongr h01).trans (e 1).symm
    have hdet : ((M 0).submatrix (e 0).symm g).det * ((S 0).submatrix g (e 0).symm).det = 1 := by
      rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_one_equiv,
        Matrix.det_one]
    refine ⟨(Units.mkOfMulEqOne _ _ hdet)⁻¹, fun {K} _ ι => ?_⟩
    rw [acyclicTorsion_matrixComplex _ _ e hN h01, map_units_inv, Units.val_mkOfMulEqOne,
      RingHom.map_det]
    rfl
  · -- more terms: fold
    have hfold : ∀ i, m - 1 < i → IsEmpty (foldIndex κ i) := by
      intro i hi
      match i with
      | 0 => omega
      | 1 => omega
      | (i + 2) => exact hm (i + 3) (by omega)
    obtain ⟨v, hv⟩ := ih (m - 1) (by omega) (foldMatrix M S) (foldMatrix_mul hM)
      (foldContraction M S) (foldMatrix_mul_foldContraction_zero hS)
      (foldMatrix_mul_foldContraction_succ hM h0 hS) hfold (foldEquiv e)
    refine ⟨v⁻¹, fun {K} _ ι => ?_⟩
    have hA0 : (M 0).map ι * (S 0).map ι = 1 := by
      rw [← Matrix.map_mul, h0, Matrix.map_one _ (map_zero ι) (map_one ι)]
    have hAS : ∀ i, (M (i + 1)).map ι * (S (i + 1)).map ι + (S i).map ι * (M i).map ι = 1 :=
      fun i => by
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add ι), hS i,
          Matrix.map_one _ (map_zero ι) (map_one ι)]
    have h2 : ∀ (X Y : ∀ i, Matrix (foldIndex κ i) (foldIndex κ (i + 1)) K)
        (hX : ∀ i, X i * X (i + 1) = 0) (hY : ∀ i, Y i * Y (i + 1) = 0), X = Y →
        acyclicTorsion (matrixComplex X hX) (matrixBasis X hX (foldEquiv e)) =
          acyclicTorsion (matrixComplex Y hY) (matrixBasis Y hY (foldEquiv e)) := by
      rintro X Y hX hY rfl
      rfl
    have h := hv ι
    rw [h2 _ _ _ (foldMatrix_mul (map_mul_map_eq_zero ι hM)) (map_foldMatrix ι M S),
      acyclicTorsion_matrixComplex_fold (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)
        (fun i => (S i).map ι) e hA0 hAS (m - 1) (by omega)
        (fun i hi => hm i (by omega))] at h
    rw [map_units_inv, ← h, inv_inv]

end Unit

variable {R : Type w} [CommRing R] {K : Type u} [Field K]

/-- The values of a homomorphism to a field generate the field of fractions of the values. -/
theorem exists_mul_map_eq_of_mem_closure_range (κ : R →+* K) {x : K}
    (hx : x ∈ Subfield.closure (Set.range κ)) : ∃ a b, κ b ≠ 0 ∧ x * κ b = κ a := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  rw [← RingHom.coe_range, Subring.closure_eq, RingHom.mem_range] at hy hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  rcases eq_or_ne (κ b) 0 with h | h
  · exact ⟨0, 1, by simp, by simp [h]⟩
  · exact ⟨a, b, h, div_mul_cancel₀ _ h⟩

variable {N : ℕ → ℕ} (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) R)

/-- A contraction of the image of a complex under a homomorphism to a field lifts, up to a
scalar that is not killed. -/
theorem exists_scaled_lift_contraction (hM : ∀ i, M i * M (i + 1) = 0) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (κ : R →+* K)
    (hC : (matrixComplex (fun i => (M i).map κ) (map_mul_map_eq_zero κ hM)).Acyclic) :
    ∃ (c : R) (S : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) R), κ c ≠ 0 ∧
      (M 0 * S 0).map κ = κ c • (1 : Matrix (Fin (N 0)) (Fin (N 0)) K) ∧
      ∀ i, (M (i + 1) * S (i + 1) + S i * M i).map κ =
        κ c • (1 : Matrix (Fin (N (i + 1))) (Fin (N (i + 1))) K) := by
  classical
  obtain ⟨hs, hs'⟩ := (acyclic_matrixComplex_iff_forall_exists _ _).1 hC
  obtain ⟨s, h0, hs⟩ := exists_contraction_of_exact _ (map_mul_map_eq_zero κ hM) hs hs'
  let k := Subfield.closure (Set.range κ)
  obtain ⟨r, hr⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hκ : ∀ x, κ x ∈ k := fun x => Subfield.subset_closure ⟨x, rfl⟩
  let ρ : K →+ K := k.subtype.toAddMonoidHom.comp r.toAddMonoidHom
  have hρl : ∀ x y, ρ (κ x * y) = κ x * ρ y := fun x y => by
    have h := congrArg Subtype.val (map_smul r (⟨κ x, hκ x⟩ : k) y)
    exact h
  have hρ1 : ρ 1 = 1 := by
    have h := congrArg Subtype.val (LinearMap.congr_fun hr (1 : k))
    exact h
  have hρr : ∀ x y, ρ (y * κ x) = ρ y * κ x := fun x y => by rw [mul_comm, hρl, mul_comm]
  -- common denominators
  let ε := Σ i : Fin (m + 1), Fin (N (i + 1)) × Fin (N i)
  choose a b hb hab using fun x : ε =>
    exists_mul_map_eq_of_mem_closure_range κ (r (s x.1 x.2.1 x.2.2)).2
  let c := ∏ x : ε, b x
  let S : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) R := fun i => Matrix.of fun p q =>
    if h : i < m + 1 then
      a ⟨⟨i, h⟩, p, q⟩ * ∏ x ∈ Finset.univ.erase (⟨⟨i, h⟩, p, q⟩ : ε), b x
    else 0
  have hS : ∀ i p q, κ (S i p q) = κ c * ρ (s i p q) := fun i p q => by
    by_cases h : i < m + 1
    · have he := hab (⟨⟨i, h⟩, p, q⟩ : ε)
      simp only [S, Matrix.of_apply, dif_pos h, c]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨⟨i, h⟩, p, q⟩ : ε)), map_mul, map_mul,
        ← he]
      show ρ (s i p q) * κ _ * κ _ = κ _ * κ _ * ρ (s i p q)
      ring
    · exact ((hm i (by omega)) ▸ q).elim0
  refine ⟨c, S, by simp [c, Finset.prod_ne_zero_iff, hb], ?_, fun i => ?_⟩
  · ext p q
    have h := congrArg ρ (congrFun (congrFun h0 p) q)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, hρl] at h
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, hS, Matrix.smul_apply,
      smul_eq_mul]
    rw [show ∑ x, κ (M 0 p x) * (κ c * ρ (s 0 x q)) = κ c * ∑ x, κ (M 0 p x) * ρ (s 0 x q) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, h, Matrix.one_apply]
    split_ifs <;> simp [hρ1]
  · ext p q
    have h := congrArg ρ (congrFun (congrFun (hs i) p) q)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_sum, map_add, hρl,
      hρr] at h
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, map_add, map_mul,
      hS, Matrix.smul_apply, smul_eq_mul]
    rw [show ∑ x, κ (M (i + 1) p x) * (κ c * ρ (s (i + 1) x q)) +
          ∑ x, κ c * ρ (s i p x) * κ (M i x q) =
        κ c * (∑ x, κ (M (i + 1) p x) * ρ (s (i + 1) x q) + ∑ x, ρ (s i p x) * κ (M i x q)) by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ _ (Finset.sum_congr rfl fun x _ => by ring)
        (Finset.sum_congr rfl fun x _ => by ring), h, Matrix.one_apply]
    split_ifs <;> simp [hρ1]

/-- **Torsions under specialisations**: if the images of the matrices under `κ` form an acyclic
complex, then there are `a` and `b` with `κ b ≠ 0` such that under every homomorphism to a field
which does not kill `b` the complex is acyclic with torsion `a / b`. -/
theorem exists_fraction_acyclicTorsion (hM : ∀ i, M i * M (i + 1) = 0) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (κ : R →+* K)
    (hC : (matrixComplex (fun i => (M i).map κ) (map_mul_map_eq_zero κ hM)).Acyclic) :
    ∃ a b : R, κ b ≠ 0 ∧ ∀ {L : Type u} [Field L] (ι : R →+* L), ι b ≠ 0 →
      (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM)).Acyclic ∧
        acyclicTorsion (matrixComplex (fun i => (M i).map ι) (map_mul_map_eq_zero ι hM))
          (matrixBasis _ _ fun _ => Equiv.refl _) * ι b = ι a := by
  classical
  obtain ⟨c, S₁, hc, h0, h1⟩ := exists_scaled_lift_contraction M hM m hm κ hC
  let E : ∀ i, Matrix (Fin (N i)) (Fin (N i)) R
    | 0 => M 0 * S₁ 0
    | i + 1 => M (i + 1) * S₁ (i + 1) + S₁ i * M i
  have hE : ∀ i, (E i).map κ = κ c • 1 := fun i => by cases i <;> simp only [E, h0, h1]
  have hcomm : ∀ i, E i * M i = M i * E (i + 1) := fun i => by
    have hr : M i * E (i + 1) = M i * S₁ i * M i := by
      show M i * (M (i + 1) * S₁ (i + 1) + S₁ i * M i) = _
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hM i, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
    rw [hr]
    cases i with
    | zero => rfl
    | succ i =>
      show (M (i + 1) * S₁ (i + 1) + S₁ i * M i) * M (i + 1) = _
      rw [Matrix.add_mul, Matrix.mul_assoc (S₁ i), hM i, Matrix.mul_zero, add_zero]
  let d := c * ∏ i ∈ Finset.range (m + 1), (E i).det
  have hd : κ d ≠ 0 := by
    simp only [d, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    refine ⟨hc, fun i _ => ?_⟩
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hE]
    simp [hc]
  let j := algebraMap R (Localization.Away d)
  have hunit : ∀ i, IsUnit ((E i).map j).det := fun i => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    by_cases hi : i ≤ m
    · refine isUnit_of_dvd_unit (map_dvd j ?_) (IsLocalization.Away.algebraMap_isUnit d)
      exact (Finset.dvd_prod_of_mem (fun i => (E i).det)
        (Finset.mem_range.2 (by omega : i < m + 1))).trans (dvd_mul_left _ _)
    · have := hm i (by omega)
      have : IsEmpty (Fin (N i)) := by rw [this]; infer_instance
      simp
  let M' : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) (Localization.Away d) := fun i => (M i).map j
  let S : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) (Localization.Away d) := fun i =>
    (S₁ i).map j * ((E i).map j)⁻¹
  have hM' : ∀ i, M' i * M' (i + 1) = 0 := fun i => by
    simp only [M', ← Matrix.map_mul, hM i, Matrix.map_zero _ (map_zero j)]
  have hflip : ∀ i, ((E i).map j)⁻¹ * M' i = M' i * ((E (i + 1)).map j)⁻¹ := fun i => by
    have h : (E i).map j * M' i = M' i * (E (i + 1)).map j := by
      simp only [M', ← Matrix.map_mul, hcomm i]
    calc ((E i).map j)⁻¹ * M' i
        = ((E i).map j)⁻¹ * (M' i * (E (i + 1)).map j) * ((E (i + 1)).map j)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hunit (i + 1)),
            Matrix.mul_one]
      _ = M' i * ((E (i + 1)).map j)⁻¹ := by
          rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hunit _), Matrix.one_mul]
  have hS0 : M' 0 * S 0 = 1 := by
    show M' 0 * ((S₁ 0).map j * ((E 0).map j)⁻¹) = 1
    rw [← Matrix.mul_assoc, ← Matrix.map_mul]
    exact Matrix.mul_nonsing_inv _ (hunit 0)
  have hS1 : ∀ i, M' (i + 1) * S (i + 1) + S i * M' i = 1 := fun i => by
    show M' (i + 1) * ((S₁ (i + 1)).map j * ((E (i + 1)).map j)⁻¹) +
      (S₁ i).map j * ((E i).map j)⁻¹ * M' i = 1
    rw [Matrix.mul_assoc ((S₁ i).map j), hflip, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.add_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add j)]
    exact Matrix.mul_nonsing_inv _ (hunit (i + 1))
  obtain ⟨v, hv⟩ := exists_unit_forall_acyclicTorsion_of_contraction M' hM' S hS0 hS1 m
    (fun i hi => by rw [hm i hi]; infer_instance) fun _ => Equiv.refl _
  obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj d (v : Localization.Away d)
  refine ⟨a * d, d ^ (n + 1), by simp [hd], fun {L} _ ι hι => ?_⟩
  have hd' : IsUnit (ι d) := isUnit_iff_ne_zero.2 fun h => hι (by simp [h])
  let ι' : Localization.Away d →+* L := IsLocalization.Away.lift d hd'
  have hj : ∀ x, ι' (j x) = ι x := IsLocalization.Away.lift_eq d hd'
  have hA0 : (M' 0).map ι' * (S 0).map ι' = 1 := by
    rw [← Matrix.map_mul, hS0, Matrix.map_one _ (map_zero ι') (map_one ι')]
  have hA1 : ∀ i, (M' (i + 1)).map ι' * (S (i + 1)).map ι' + (S i).map ι' * (M' i).map ι' = 1 :=
    fun i => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add ι'), hS1 i,
        Matrix.map_one _ (map_zero ι') (map_one ι')]
  have hmap : (fun i => (M' i).map ι') = fun i => (M i).map ι := by
    funext i
    ext p q
    exact hj _
  have key : ∀ (X : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) L) (hX : ∀ i, X i * X (i + 1) = 0),
      X = (fun i => (M' i).map ι') →
      (matrixComplex X hX).Acyclic ∧
        acyclicTorsion (matrixComplex X hX) (matrixBasis X hX fun _ => Equiv.refl _) = ι' v := by
    rintro X hX rfl
    exact ⟨acyclic_matrixComplex_of_contraction _ _ (fun i => (S i).map ι') hA0 hA1, hv ι'⟩
  obtain ⟨hac, hτ⟩ := key _ (map_mul_map_eq_zero ι hM) hmap.symm
  refine ⟨hac, ?_⟩
  have h := congrArg ι' hna
  rw [map_mul, map_pow, hj, hj] at h
  rw [hτ, map_mul ι a, map_pow, pow_succ, ← mul_assoc, h]

end Torsion
