import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities

/-!
# Relations between traces in `SL(2)`

Identities between the traces of words in a few matrices of determinant one, the criterion by
which a unipotent matrix forces two others to have a common eigenvector, and the determination of
the character of a representation of a free group by the traces of the increasing products of the
generators.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.sTr_mul_inv_mul_mul`;
* `Canon.CharacterVariety.CharacterRigidity.det_commutator_eq_zero_of_sTr_mul`;
* `Canon.CharacterVariety.CharacterRigidity.sTr_freeGroup_congr`.
-/

open Matrix Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Canon.CharacterVariety.CharacterRigidity

variable {R : Type*} [CommRing R]

/-- The identity has trace `2`. -/
@[simp] lemma sTr_one : sTr (1 : SL(2, R)) = 2 := by simp [sTr_eq, one_add_one_eq_two]

/-- An element and its inverse have one trace. -/
lemma sTr_inv (A : SL(2, R)) : sTr A⁻¹ = sTr A := by
  simp [sTr_eq, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two, add_comm]

/-- Conjugate elements of a group have one trace in every representation. -/
lemma sTr_map_eq_of_isConj {G : Type*} [Group G] (σ : G →* SL(2, R)) {a b : G} (h : IsConj a b) :
    sTr (σ a) = sTr (σ b) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [map_mul, map_mul, map_inv, sTr_conj]

/-- The inverse is the trace less the element. -/
lemma coe_inv_eq_sub (A : SL(2, R)) :
    (↑A⁻¹ : Matrix (Fin 2) (Fin 2) R) = sTr A • 1 - (A : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sTr_eq]

/-- The trace of a product with a conjugate of one factor by another. -/
lemma sTr_mul_inv_mul_mul (A B C : SL(2, R)) :
    sTr (A * C⁻¹ * B * C) = sTr C * sTr (A * B * C) - sTr (B * C) * sTr (A * C) +
      sTr A * sTr B - sTr (A * B) := by
  have h1 : (↑(C * B * C) : Matrix (Fin 2) (Fin 2) R) =
      sTr (B * C) • (C : Matrix (Fin 2) (Fin 2) R) -
        (sTr B • 1 - (B : Matrix (Fin 2) (Fin 2) R)) := by
    rw [show C * B * C = B⁻¹ * ((B * C) * (B * C)) by group, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul (B * C) (B * C),
      mul_self_eq_trace_smul_sub_one (B * C).2, mul_sub, mul_smul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, mul_one, coe_inv_eq_sub]
    rfl
  have h2 : (↑(C⁻¹ * (B * C)) : Matrix (Fin 2) (Fin 2) R) =
      sTr C • (↑(B * C) : Matrix (Fin 2) (Fin 2) R) - ↑(C * B * C) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_inv_eq_sub, sub_mul, smul_mul_assoc, one_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  rw [show A * C⁻¹ * B * C = A * (C⁻¹ * (B * C)) by group, mul_assoc A B C]
  simp only [sTr, Matrix.SpecialLinearGroup.coe_mul A, h2, h1, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_smul, mul_one, smul_eq_mul]
  ring

/-- The determinant of the difference of the two products measures irreducibility. -/
lemma det_commutator_eq (A B : SL(2, R)) :
    (A.1 * B.1 - B.1 * A.1).det = 2 - fricke (sTr A) (sTr B) (sTr (A * B)) := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, fricke, sTr_eq,
    mul_entry]
  linear_combination
    (4 * (B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0) - (B.1 0 0 + B.1 1 1) ^ 2) * det_eq A +
      (4 - (A.1 0 0 + A.1 1 1) ^ 2) * det_eq B

variable {K : Type*} [Field K]

/-- A unipotent element other than `1` whose products with two others keep their traces shows a
common eigenvector of the two. -/
lemma det_commutator_eq_zero_of_sTr_mul {U C D : SL(2, K)} (hU : sTr U = 2) (hU1 : U ≠ 1)
    (hC : sTr (U * C) = sTr C) (hD : sTr (U * D) = sTr D) :
    (C.1 * D.1 - D.1 * C.1).det = 0 := by
  rw [sTr_eq] at hU
  rw [sTr_eq, sTr_eq, mul_entry, mul_entry] at hC hD
  have hd := det_eq U
  set a := U.1 0 0 - 1 with ha
  set b := U.1 0 1 with hb
  set c := U.1 1 0 with hc
  have h11 : U.1 1 1 = 1 - a := by rw [ha]; linear_combination hU
  have h00 : U.1 0 0 = 1 + a := by rw [ha]; ring
  rw [h11, h00] at hC hD hd
  have hq : a ^ 2 + b * c = 0 := by linear_combination -hd
  simp only [det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  set p := C.1 0 0 - C.1 1 1
  set p' := D.1 0 0 - D.1 1 1
  have e : a * p + b * C.1 1 0 + c * C.1 0 1 = 0 := by linear_combination hC
  have e' : a * p' + b * D.1 1 0 + c * D.1 0 1 = 0 := by linear_combination hD
  by_contra hne
  rcases eq_or_ne b 0 with hb0 | hb0
  · have ha0 : a = 0 := by
      have : a ^ 2 = 0 := by rw [hb0] at hq; linear_combination hq
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hc0 : c ≠ 0 := fun h0 => hU1 <| by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [h00] using ha0
      · simpa [hb] using hb0
      · simpa [hc] using h0
      · simpa [h11] using ha0
    rw [ha0, hb0] at e e'
    have z : C.1 0 1 = 0 := (mul_eq_zero.1 (by linear_combination e)).resolve_left hc0
    have z' : D.1 0 1 = 0 := (mul_eq_zero.1 (by linear_combination e')).resolve_left hc0
    refine hne ?_
    rw [z, z']
    ring
  · refine hne ((mul_eq_zero.1 (?_ : b ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 hb0))
    linear_combination
      -(p * D.1 0 1 - C.1 0 1 * p') ^ 2 * hq +
      (a * (p * D.1 0 1 - C.1 0 1 * p') + b * (C.1 0 1 * D.1 1 0 - C.1 1 0 * D.1 0 1)) *
        (D.1 0 1 * e - C.1 0 1 * e') -
      b * (p * D.1 0 1 - C.1 0 1 * p') * (p' * e - p * e')

/-- A representation of a free group has the character of another once the traces agree at the
increasing products of the generators. -/
lemma sTr_freeGroup_congr {n : ℕ} {σ τ : FreeGroup (Fin n) →* SL(2, K)}
    (h : ∀ s : Finset (Fin n), sTr (σ ((s.sort (· ≤ ·)).map FreeGroup.of).prod) =
      sTr (τ ((s.sort (· ≤ ·)).map FreeGroup.of).prod)) (w : FreeGroup (Fin n)) :
    sTr (σ w) = sTr (τ w) := by
  let P : FreeGroup (Fin n) →* SL(2, K × K) := FreeGroup.lift fun i =>
    ⟨Matrix.of fun r c => ((σ (FreeGroup.of i)).1 r c, (τ (FreeGroup.of i)).1 r c), by
      rw [det_fin_two]
      ext
      · simpa using det_eq (σ (FreeGroup.of i))
      · simpa using det_eq (τ (FreeGroup.of i))⟩
  have hfst : ∀ v, Matrix.SpecialLinearGroup.map (RingHom.fst K K) (P v) = σ v := fun v =>
    DFunLike.congr_fun (f := (Matrix.SpecialLinearGroup.map (RingHom.fst K K)).comp P)
      (FreeGroup.ext_hom _ _ fun i => by
        ext r c
        rw [MonoidHom.comp_apply, show P (FreeGroup.of i) = _ from FreeGroup.lift_apply_of]
        rfl) v
  have hsnd : ∀ v, Matrix.SpecialLinearGroup.map (RingHom.snd K K) (P v) = τ v := fun v =>
    DFunLike.congr_fun (f := (Matrix.SpecialLinearGroup.map (RingHom.snd K K)).comp P)
      (FreeGroup.ext_hom _ _ fun i => by
        ext r c
        rw [MonoidHom.comp_apply, show P (FreeGroup.of i) = _ from FreeGroup.lift_apply_of]
        rfl) v
  have hmem := trace_mem_of_sortedProd (FreeGroup.closure_range_of (Fin n)) P
    (T := (RingHom.fst K K).eqLocus (RingHom.snd K K)) (fun s _ => by
      have := h s
      rw [← hfst, ← hsnd, sTr_map, sTr_map] at this
      exact this) w
  rw [← hfst, ← hsnd, sTr_map, sTr_map]
  exact hmem

variable {g : ℕ} {ρ : SurfaceGroup g →* SL(2, ℂ)}

/-- Two traces that agree at a generic point agree at every representation. -/
lemma IsGenericPoint.sTr_congr (h : IsGenericPoint ρ) (σ : SurfaceGroup g →* SL(2, ℂ))
    {v w : SurfaceGroup g} (hvw : sTr (ρ v) = sTr (ρ w)) : sTr (σ v) = sTr (σ w) := by
  obtain ⟨ι, hι, hρ⟩ := h.exists_ringHom
  rw [hρ, hρ, sTr_map, sTr_map] at hvw
  rw [← map_evalRepresentation σ v, ← map_evalRepresentation σ w, sTr_map, sTr_map, hι hvw]

/-- A trace that vanishes at a generic point vanishes at every representation. -/
lemma IsGenericPoint.sTr_eq_zero (h : IsGenericPoint ρ) (σ : SurfaceGroup g →* SL(2, ℂ))
    {w : SurfaceGroup g} (hw : sTr (ρ w) = 0) : sTr (σ w) = 0 := by
  obtain ⟨ι, hι, hρ⟩ := h.exists_ringHom
  rw [hρ, sTr_map] at hw
  rw [← map_evalRepresentation σ w, sTr_map, hι (hw.trans (map_zero ι).symm), map_zero]

end Canon.CharacterVariety.CharacterRigidity
