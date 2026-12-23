/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.LevelMat
import Canon.Lemmas.Subfactor.Connection.FlatHom

/-!
# The sectors of connections through the matrices on pairs of an index and a path

The dictionary `Subfactor.StringGraph.ofLevelMat` turns a matrix on the pairs of an index and a
path of length `n` into a matrix over the string algebra.  It turns products into products as
soon as one factor is a level matrix (`Subfactor.StringGraph.ofLevelMat_mul`,
`Subfactor.StringGraph.ofLevelMat_mul'`).  Through it, the sector of a connection on the level
`n` is the transport (`Subfactor.Connection.sector_ofLevel_eq_ofLevelMat`), the matrix of a flat
field is the field at any level (`Subfactor.Connection.flatMat_eq_ofLevelMat`), and an
intertwiner of level `n` of the sectors of two connections is the matrix of a field on the pairs
of parallel vertical edges (`Subfactor.Connection.exists_field_of_sector_intertwiner`).
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace StringGraph

variable (L : StringGraph) {J J' J'' : Type*} [Fintype J'] {n : ℕ}

variable {L} in
/-- A product of level matrices is a level matrix. -/
theorem IsLevelMat.mul {A : Matrix (J'' × L.Path n) (J' × L.Path n) ℂ}
    {B : Matrix (J' × L.Path n) (J × L.Path n) ℂ} (hA : L.IsLevelMat n A)
    (hB : L.IsLevelMat n B) : L.IsLevelMat n (A * B) := by
  intro q q' h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : q.2.last = r.2.last
  · rw [hB r q' fun h2 => h (h1.trans h2), mul_zero]
  · rw [hA q r h1, zero_mul]

/-- The matrix over the string algebra of a product of two matrices on the pairs of an index and
a path, when no path with another end point contributes to the entries between two paths with
the same end point. -/
theorem ofLevelMat_mul_of_forall (A : Matrix (J'' × L.Path n) (J' × L.Path n) ℂ)
    (B : Matrix (J' × L.Path n) (J × L.Path n) ℂ)
    (h : ∀ q r q', q.2.last = q'.2.last → q.2.last ≠ r.2.last → A q r * B r q' = 0) :
    L.ofLevelMat n (A * B) = L.ofLevelMat n A * L.ofLevelMat n B := by
  ext f e
  rw [Matrix.mul_apply]
  simp only [ofLevelMat, Matrix.of_apply, ← map_mul, ← map_sum]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  simp only [MulMemClass.coe_mul, Matrix.mul_apply, Matrix.of_apply]
  by_cases hl : η.last = η'.last
  · rw [if_pos hl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun η₁ _ => ?_
    by_cases h1 : η.last = η₁.last
    · rw [if_pos h1, if_pos (h1.symm.trans hl)]
    · rw [if_neg h1, zero_mul]
      exact h (f, η) (f', η₁) (e, η') hl h1
  · rw [if_neg hl]
    refine (Finset.sum_eq_zero fun f' _ => Finset.sum_eq_zero fun η₁ _ => ?_).symm
    by_cases h1 : η.last = η₁.last
    · rw [if_neg fun h2 => hl (h1.trans h2), mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The matrix over the string algebra of a product whose left factor is a level matrix. -/
theorem ofLevelMat_mul {A : Matrix (J'' × L.Path n) (J' × L.Path n) ℂ} (hA : L.IsLevelMat n A)
    (B : Matrix (J' × L.Path n) (J × L.Path n) ℂ) :
    L.ofLevelMat n (A * B) = L.ofLevelMat n A * L.ofLevelMat n B :=
  L.ofLevelMat_mul_of_forall A B fun q r q' _ h1 => by rw [hA q r h1, zero_mul]

/-- The matrix over the string algebra of a product whose right factor is a level matrix. -/
theorem ofLevelMat_mul' (A : Matrix (J'' × L.Path n) (J' × L.Path n) ℂ)
    {B : Matrix (J' × L.Path n) (J × L.Path n) ℂ} (hB : L.IsLevelMat n B) :
    L.ofLevelMat n (A * B) = L.ofLevelMat n A * L.ofLevelMat n B :=
  L.ofLevelMat_mul_of_forall A B fun q r q' hl h1 => by
    rw [hB r q' fun h2 => h1 (hl.trans h2.symm), mul_zero]

end StringGraph

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L} {n : ℕ}

/-- The transport of a matrix on the paths is a level matrix. -/
theorem isLevelMat_transportMat (γ : Connection K L) (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) : L.IsLevelMat n (γ.transportMat n x) :=
  fun _ _ h => γ.transportMat_eq_zero_of_last_ne n x h

/-- The field of a matrix on the pairs of parallel vertical edges is a level matrix. -/
theorem isLevelMat_fieldMat {c : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) (n : ℕ) :
    L.IsLevelMat n (fieldMat γ γ' n c) := by
  intro q q' h
  rw [fieldMat_apply]
  refine Finset.sum_eq_zero fun ζ _ => Finset.sum_eq_zero fun f₁ _ =>
    Finset.sum_eq_zero fun e₁ _ => ?_
  by_cases h1 : γ'.t f₁ = q.2.last
  · by_cases h2 : γ.t e₁ = q'.2.last
    · rw [hc f₁ e₁ fun hh => h (h1.symm.trans (hh.2.trans h2)), mul_zero, zero_mul]
    · rw [γ.amp_eq_zero_of_t_ne h2, map_zero, mul_zero]
  · rw [γ'.amp_eq_zero_of_t_ne h1, zero_mul, zero_mul]

/-- The sector of a connection on the level `n` is the matrix over the string algebra of the
transport. -/
theorem sector_ofLevel_eq_ofLevelMat (γ : Connection K L) (b : K.Level n) :
    γ.sector (K.ofLevel n b) = L.ofLevelMat n (γ.transportMat n b.1) := by
  ext e e'
  rw [sector_ofLevel]
  simp only [StringGraph.ofLevelMat, Matrix.of_apply]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change γ.transportMat n b.1 (e, η) (e', η') =
    if η.last = η'.last then γ.transportMat n b.1 (e, η) (e', η') else 0
  by_cases h : η.last = η'.last
  · rw [if_pos h]
  · rw [if_neg h]
    exact γ.transportMat_eq_zero_of_last_ne n b.1 (q := (e, η)) (q' := (e', η')) h

/-- The sectors act on the left of the matrices over the string algebra through the
transports. -/
theorem sector_mul_ofLevelMat (b : K.Level n)
    (Ξ : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ) :
    γ'.sector (K.ofLevel n b) * L.ofLevelMat n Ξ =
      L.ofLevelMat n (γ'.transportMat n b.1 * Ξ) := by
  rw [sector_ofLevel_eq_ofLevelMat, L.ofLevelMat_mul (γ'.isLevelMat_transportMat n b.1)]

/-- The sectors act on the right of the matrices over the string algebra through the
transports. -/
theorem ofLevelMat_mul_sector (b : K.Level n)
    (Ξ : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ) :
    L.ofLevelMat n Ξ * γ.sector (K.ofLevel n b) =
      L.ofLevelMat n (Ξ * γ.transportMat n b.1) := by
  rw [sector_ofLevel_eq_ofLevelMat, L.ofLevelMat_mul' Ξ (γ.isLevelMat_transportMat n b.1)]

/-- The matrix of a flat field over the string algebra is the matrix of the field at any level. -/
theorem flatMat_eq_ofLevelMat {g : Matrix γ'.E γ.E ℂ} (hg : g ∈ Flat γ γ') (n : ℕ) :
    flatMat γ γ' g = L.ofLevelMat n (fieldMat γ γ' n g) := by
  ext f e
  rw [flatMat_apply, ← L.ofLevel_startProj n, ← map_smul]
  simp only [StringGraph.ofLevelMat, Matrix.of_apply]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change g f e * (L.startProj n (γ.t e)).1 η η' =
    if η.last = η'.last then fieldMat γ γ' n g (f, η) (e, η') else 0
  rw [StringGraph.startProj_apply, Flat.fieldMat_apply hg]
  by_cases h : η = η' ∧ η.1 0 = γ.t e
  · rw [if_pos h, if_pos (by rw [h.1]), if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero, ite_self]

/-- An intertwiner of level `n` of the sectors of two connections is the matrix of a field on
the pairs of parallel vertical edges. -/
theorem exists_field_of_sector_intertwiner {ξ : Matrix γ'.E γ.E L.Alg}
    (hξ : ∀ f e, ξ f e ∈ L.level n) (hcut : γ'.sector 1 * ξ * γ.sector 1 = ξ)
    (hint : ∀ b ∈ K.level n, γ'.sector b * ξ = ξ * γ.sector b) :
    ∃ c : Matrix γ'.E γ.E ℂ, (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) ∧
      ξ = L.ofLevelMat n (fieldMat γ γ' n c) := by
  obtain ⟨Ξ, hΞ, rfl⟩ := L.exists_ofLevelMat_eq hξ
  have hcomm : ∀ b : K.Level n, γ'.transportMat n b.1 * Ξ = Ξ * γ.transportMat n b.1 := by
    intro b
    refine L.ofLevelMat_injective ((γ'.isLevelMat_transportMat n b.1).mul hΞ)
      (hΞ.mul (γ.isLevelMat_transportMat n b.1)) ?_
    rw [← sector_mul_ofLevelMat, ← ofLevelMat_mul_sector]
    exact hint _ (K.ofLevel_mem_level n b)
  have hstart : γ'.startSupp n * Ξ * γ.startSupp n = Ξ := by
    have h1 : (1 : K.Alg) = K.ofLevel n 1 := (map_one _).symm
    have h2 : ((1 : K.Level n) : Matrix (K.Path n) (K.Path n) ℂ) = 1 := rfl
    rw [← transportMat_one, ← transportMat_one, ← h2]
    refine L.ofLevelMat_injective (((γ'.isLevelMat_transportMat n _).mul hΞ).mul
      (γ.isLevelMat_transportMat n _)) hΞ ?_
    rw [← ofLevelMat_mul_sector, ← sector_mul_ofLevelMat, ← h1]
    exact hcut
  obtain ⟨c, hc, hΞc⟩ := exists_field_of_transportMat Ξ hcomm fun q q' hq => by
    by_cases hl : q.2.last = q'.2.last
    · have h := congrFun (congrFun hstart q) q'
      rw [startSupp, startSupp, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      rw [← h]
      by_cases h1 : γ'.t q.1 = q.2.1 0
      · by_cases h2 : γ.t q'.1 = q'.2.1 0
        · exact absurd ⟨h1.symm, h2.symm, hl⟩ hq
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
    · exact hΞ q q' hl
  exact ⟨c, hc, by rw [hΞc]⟩

end Connection

end Subfactor
