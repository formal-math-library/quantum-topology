/-
The families of the small vertices for the systems of two codes.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallEnds
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Ends
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.ConstantFamilies
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd

/-!
# Families of small vertices

The four matrices of signs are families without parameters, which describe the actions by signs.
What an isomorphism of two Klein vertices does at their ends is one of these matrices, and every
one of them occurs.

## Main definitions

* `LowDimensionalTopology.Fibred.signFamilies`.

## Main results

* `LowDimensionalTopology.Fibred.describes_signFamilies`.
* `LowDimensionalTopology.Fibred.IsKleinVertex.exists_actsBy_iff`.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing Computability Matrix

namespace LowDimensionalTopology.Fibred

variable {G G' : Type*} [Group G] [Group G']

/-- The four ways to send one end to another by signs. -/
def signData (e e' : ℕ) : List EndData :=
  ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (ℤ × ℤ)).map fun p =>
    [((e, e'), ((p.1, 0), (0, p.2)))]

/-- The families without parameters that send one end to another by signs. -/
def signFamilies (e e' : ℕ) : List Family :=
  (signData e e').map constFamily

/-- The families of signs describe the data that are signs. -/
theorem describes_signFamilies (e e' : ℕ) {P : Matrix (Fin 2) (Fin 2) ℤ → Prop}
    (hP : ∀ M, P M ↔ ∃ s d, M = signMatrix s d) :
    Describes (fun σ M => σ e = e' ∧ P (M e)) [e] (signFamilies e e') := by
  refine describes_constFamilies ?_ ?_ ?_ ?_
  · simp [signData]
  · simp [signData, eq_comm]
  · intro l hl σ M h
    simp only [signData, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    obtain ⟨h1, h2⟩ := h _ (List.mem_singleton_self _)
    refine ⟨h1, (hP _).2 ?_⟩
    rw [h2]
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨1, 1, by simp [signMatrix, const]⟩, ⟨1, -1, by simp [signMatrix, const]⟩,
      ⟨-1, 1, by simp [signMatrix, const]⟩, ⟨-1, -1, by simp [signMatrix, const]⟩]
  · rintro σ M ⟨hσ, h⟩
    obtain ⟨s, d, hM⟩ := (hP _).1 h
    refine ⟨[((e, e'), (((s : ℤ), 0), (0, (d : ℤ))))], ?_,
      by simp [hσ, hM, signMatrix, const]⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or d with rfl | rfl <;> simp [signData]

/-- The families of signs are primitive recursive. -/
theorem primrec_signFamilies : Primrec₂ signFamilies :=
  Primrec.list_map (Primrec.list_map (Primrec.const _)
    (Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const _))
      (Primrec.pair (Primrec.const _) (Primrec.snd.comp Primrec.snd)))) (Primrec.const _)).to₂)
    (primrec_constFamily.comp Primrec.snd).to₂

/-- An isomorphism that maps a subgroup of index two into a proper one reflects it. -/
theorem mem_iff_of_index_two {E : Subgroup G} {E' : Subgroup G'} (hE : E.index = 2) {t' : G'}
    (ht' : t' ∉ E') (ψ : G ≃* G') (h : ∀ z ∈ E, ψ z ∈ E') (z : G) : z ∈ E ↔ ψ z ∈ E' := by
  refine ⟨h z, fun hz => ?_⟩
  by_contra hzE
  refine ht' ?_
  by_cases hw : ψ.symm t' ∈ E
  · simpa using h _ hw
  · have := mul_mem (h _ (mul_inv_mem_of_index_two hE hzE hw)) hz
    simpa using this

/-- The matrix of signs is diagonal. -/
theorem signMatrix_eq_diagonal (s d : ℤˣ) : signMatrix s d = diagonal ![(s : ℤ), (d : ℤ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signMatrix]

namespace IsKleinVertex

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {a t : G} {a' t' : G'}

/-- The marking of a Klein vertex is injective. -/
theorem injective (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) : Function.Injective ι := by
  refine (injective_iff_map_eq_one ι).2 fun x hx => ?_
  rw [torusEnd_eq x, map_mul, map_zpow, map_zpow, ha, ht] at hx
  obtain ⟨h0, h1⟩ := h.basis.eq_zero _ _ hx
  rw [torusEnd_eq x, h0, h1, zpow_zero, zpow_zero, one_mul]

/-- Conjugation acts at the end of a Klein vertex by a sign at the first vector. -/
theorem exists_conj (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) (x : G) :
    ∃ u : ℤˣ, ∀ y, x * ι y * x⁻¹ = ι (torusMap (signMatrix u 1) y) := by
  have hmem : ∀ x ∈ ι.range, ∀ y, x * ι y * x⁻¹ = ι y := fun x hx y => by
    rw [(h.basis.commute_of_mem hx ⟨y, rfl⟩).eq, mul_inv_cancel_right]
  by_cases hx : x ∈ ι.range
  · refine ⟨1, fun y => ?_⟩
    have h1 : signMatrix 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [signMatrix]
    rw [hmem x hx, h1, torusMap_one]
    rfl
  · have hflip : (MulAut.conj t).toMonoidHom.comp ι = ι.comp (torusMap (signMatrix (-1) 1)) := by
      rw [signMatrix_eq_diagonal]
      obtain ⟨h0, h1⟩ := torusMap_diagonal ((-1 : ℤˣ) : ℤ) ((1 : ℤˣ) : ℤ)
      refine torusEnd_hom_ext ?_ ?_
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h0]
        simp [ha, h.conj]
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1]
        simp [ht, mul_assoc]
    refine ⟨-1, fun y => ?_⟩
    have h2 := hmem (x * t⁻¹) (mul_inv_mem_of_index_two h.index_eq h.not_mem hx)
      (torusMap (signMatrix (-1) 1) y)
    calc x * ι y * x⁻¹ = x * t⁻¹ * (t * ι y * t⁻¹) * (x * t⁻¹)⁻¹ := by group
      _ = _ := by
        rw [show t * ι y * t⁻¹ = ι (torusMap (signMatrix (-1) 1) y) from DFunLike.congr_fun hflip y,
          h2]

/-- **The matrices of the isomorphisms of two Klein vertices are those of signs.** -/
theorem exists_actsBy_iff (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) (h' : IsKleinVertex ι'.range a' t') (ha' : ι' firstVec = a')
    (ht' : ι' secondVec = t' * t') (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (∃ ψ : G ≃* G', ActsBy torusMap ψ.toMonoidHom ι ι' M) ↔ ∃ s d, M = signMatrix s d := by
  constructor
  · rintro ⟨ψ, x, hx⟩
    have hrange : ∀ z ∈ ι.range, ψ z ∈ ι'.range := by
      rintro _ ⟨y, rfl⟩
      rw [show ψ (ι y) = x * ι' (torusMap M y) * x⁻¹ from hx y]
      exact conj_mem_of_index_two h'.index_eq ⟨_, rfl⟩ x
    obtain ⟨s, d, hsd⟩ := h.exists_torusMap ha ht h' ha' ht' ψ
      (mem_iff_of_index_two h.index_eq h'.not_mem ψ hrange)
    obtain ⟨u, hu⟩ := h'.exists_conj ha' ht' x
    have hM : torusMap (signMatrix u 1 * M) = torusMap (signMatrix s d) :=
      MonoidHom.ext fun y => h'.injective ha' ht' <| by
        rw [torusMap_mul, MonoidHom.comp_apply, ← hu, ← hx, signMatrix_eq_diagonal]
        exact DFunLike.congr_fun hsd y
    have hM' : signMatrix u 1 * M = signMatrix s d :=
      (existsUnique_torusMap _).unique hM.symm rfl
    refine ⟨u * s, d, ?_⟩
    have e : signMatrix u 1 * signMatrix u 1 = 1 := by
      rw [signMatrix_mul, Int.units_mul_self, one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [signMatrix]
    calc M = signMatrix u 1 * signMatrix u 1 * M := by rw [e, Matrix.one_mul]
      _ = signMatrix (u * s) d := by rw [Matrix.mul_assoc, hM', signMatrix_mul, one_mul]
  · rintro ⟨s, d, rfl⟩
    obtain ⟨ψ, -, hψ⟩ := h.exists_equiv_torusMap ha ht h' ha' ht' s d
    refine ⟨ψ, 1, fun y => ?_⟩
    rw [signMatrix_eq_diagonal, one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun hψ y

end IsKleinVertex

namespace IsMoebiusVertex

variable {ι : AnnulusEnd →* G} {ι' : AnnulusEnd →* G'} {g : G} {g' : G'}

end IsMoebiusVertex

namespace IsMirroredCusp

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {r : G} {r' : G'}

end IsMirroredCusp

end LowDimensionalTopology.Fibred
