/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Flat
import Canon.Lemmas.Subfactor.Connection.Sector

/-!
# Flat fields intertwine the sectors

A flat field `c` from a connection `γ` to a connection `γ'` commutes with the transfer matrices
of any number of cells, hence with the transports; so the matrix `flatMat γ γ' c` over the string
algebra, with entries the multiples `c f e • p` of the vertex projections, intertwines the sectors
of `γ` and `γ'`.

## Main definitions

* `Subfactor.Connection.flatMat`: the matrix over the string algebra of a field.

## Main results

* `Subfactor.Connection.Flat.sum_mul_amp`, `Subfactor.Connection.Flat.kronecker_mul_ampMat`: a
  flat field commutes with the transfer matrices.
* `Subfactor.Connection.Flat.kronecker_mul_transportMat`: and with the transports.
* `Subfactor.Connection.flatMat_mul_sector`: a flat field intertwines the sectors.
* `Subfactor.Connection.sector_one_mul_flatMat`, `Subfactor.Connection.flatMat_mul`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' γ'' : Connection K L}

/-- A flat field commutes with the transfer matrices, entry by entry. -/
theorem Flat.sum_mul_amp {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') {n : ℕ} (ξ : K.Path n)
    (η : L.Path n) (f : γ'.E) (ê : γ.E) :
    ∑ e, c f e * γ.amp ξ η e ê = ∑ φ, γ'.amp ξ η f φ * c φ ê := by
  induction n generalizing ê with
  | zero =>
    rw [Finset.sum_eq_single ê, Finset.sum_eq_single f]
    · rw [amp_zero, amp_zero]
      by_cases h0 : c f ê = 0
      · rw [h0, zero_mul, mul_zero]
      · have hsupp : γ'.s f = γ.s ê ∧ γ'.t f = γ.t ê := by
          by_contra hh
          exact h0 (hc.1 f ê hh)
        by_cases h1 : γ.s ê = ξ.last ∧ γ.t ê = η.last
        · rw [if_pos ⟨rfl, h1.1, h1.2⟩, if_pos ⟨rfl, hsupp.1.trans h1.1, hsupp.2.trans h1.2⟩,
            mul_one, one_mul]
        · rw [if_neg fun hh => h1 ⟨hh.2.1, hh.2.2⟩,
            if_neg fun hh => h1 ⟨hsupp.1.symm.trans hh.2.1, hsupp.2.symm.trans hh.2.2⟩,
            mul_zero, zero_mul]
    · intro φ _ hφ
      rw [amp_zero, if_neg fun hh => hφ hh.1.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro e _ he
      rw [amp_zero, if_neg fun hh => he hh.1, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    have hL : ∑ e, c f e * γ.amp ξ η e ê =
        if γ.s ê = ξ.last ∧ γ.t ê = η.last then
          ∑ ĝ, γ'.amp ξ.init η.init f ĝ * ∑ φ, γ'.W ĝ φ * c φ ê else 0 := by
      by_cases h1 : γ.s ê = ξ.last ∧ γ.t ê = η.last
      · rw [if_pos h1]
        calc ∑ e, c f e * γ.amp ξ η e ê
            = ∑ e, ∑ g, c f e * γ.amp ξ.init η.init e g * γ.W g ê := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [amp_succ, if_pos h1, Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm
          _ = ∑ g, (∑ e, c f e * γ.amp ξ.init η.init e g) * γ.W g ê := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun g _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ g, (∑ ĝ, γ'.amp ξ.init η.init f ĝ * c ĝ g) * γ.W g ê :=
              Finset.sum_congr rfl fun g _ => by rw [ih]
          _ = ∑ ĝ, γ'.amp ξ.init η.init f ĝ * ∑ g, c ĝ g * γ.W g ê := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun ĝ _ => Finset.sum_congr rfl fun g _ =>
                mul_assoc _ _ _
          _ = ∑ ĝ, γ'.amp ξ.init η.init f ĝ * ∑ φ, γ'.W ĝ φ * c φ ê :=
              Finset.sum_congr rfl fun ĝ _ => by rw [Flat.sum_mul_W hc]
      · rw [if_neg h1]
        exact Finset.sum_eq_zero fun e _ => by rw [amp_succ, if_neg h1, mul_zero]
    have hR : ∑ φ, γ'.amp ξ η f φ * c φ ê =
        if γ.s ê = ξ.last ∧ γ.t ê = η.last then
          ∑ ĝ, γ'.amp ξ.init η.init f ĝ * ∑ φ, γ'.W ĝ φ * c φ ê else 0 := by
      have h2 : ∀ φ, γ'.amp ξ η f φ * c φ ê =
          if γ.s ê = ξ.last ∧ γ.t ê = η.last then
            (∑ ĝ, γ'.amp ξ.init η.init f ĝ * γ'.W ĝ φ) * c φ ê else 0 := by
        intro φ
        by_cases h0 : c φ ê = 0
        · rw [h0, mul_zero, mul_zero, ite_self]
        · have hsupp : γ'.s φ = γ.s ê ∧ γ'.t φ = γ.t ê := by
            by_contra hh
            exact h0 (hc.1 φ ê hh)
          rw [amp_succ, hsupp.1, hsupp.2]
          by_cases h1 : γ.s ê = ξ.last ∧ γ.t ê = η.last
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1, zero_mul]
      rw [Finset.sum_congr rfl fun φ _ => h2 φ]
      by_cases h1 : γ.s ê = ξ.last ∧ γ.t ê = η.last
      · simp only [if_pos h1, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ĝ _ => Finset.sum_congr rfl fun φ _ => mul_assoc _ _ _
      · simp only [if_neg h1, Finset.sum_const_zero]
    rw [hL, hR]

/-- A flat field commutes with the transfer matrices. -/
theorem Flat.kronecker_mul_ampMat {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') (n : ℕ) :
    (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) * γ.ampMat n =
      γ'.ampMat n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) := by
  ext q p
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL : ∀ e, (∑ η₁, (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) q (e, η₁) *
      γ.ampMat n (e, η₁) p) = c q.1 e * γ.amp p.1 q.2 e p.2 := by
    intro e
    rw [Finset.sum_eq_single q.2]
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one, ampMat_apply]
    · intro η₁ _ h
      rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm h), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : (∑ ξ₁, ∑ φ, γ'.ampMat n q (ξ₁, φ) *
      ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) (ξ₁, φ) p) =
      ∑ φ, γ'.amp p.1 q.2 q.1 φ * c φ p.2 := by
    rw [Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun φ _ => ?_
      rw [kronecker_apply, Matrix.one_apply_eq, one_mul, ampMat_apply]
    · intro ξ₁ _ h
      refine Finset.sum_eq_zero fun φ _ => ?_
      rw [kronecker_apply, Matrix.one_apply_ne h, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun e _ => hL e, hR]
  exact Flat.sum_mul_amp hc p.1 q.2 q.1 p.2

/-- A flat field commutes with the transports. -/
theorem Flat.kronecker_mul_transportMat {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) :
    (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) * γ.transportMat n x =
      γ'.transportMat n x * (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) := by
  have h1 := Flat.kronecker_mul_ampMat hc n
  have h3 : ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * (γ.ampMat n)ᴴ =
      (γ'.ampMat n)ᴴ * (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) := by
    have h2 := congrArg Matrix.conjTranspose (Flat.kronecker_mul_ampMat (Flat.conjTranspose_mem hc) n)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_conjTranspose, conjTranspose_one, conjTranspose_one] at h2
    exact h2.symm
  have h4 : ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) =
      (x ⊗ₖ (1 : Matrix γ'.E γ'.E ℂ)) * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  calc (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) * γ.transportMat n x
      = (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) * γ.ampMat n *
          (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * (γ.ampMat n)ᴴ := by
        rw [transportMat]
        simp only [Matrix.mul_assoc]
    _ = γ'.ampMat n * (((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) *
          (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ))) * (γ.ampMat n)ᴴ := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = γ'.ampMat n * (x ⊗ₖ (1 : Matrix γ'.E γ'.E ℂ)) *
          (((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * (γ.ampMat n)ᴴ) := by
        rw [h4]
        simp only [Matrix.mul_assoc]
    _ = γ'.transportMat n x * (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) := by
        rw [h3, transportMat]
        simp only [Matrix.mul_assoc]

/-- A flat field commutes with the transports, entry by entry. -/
theorem Flat.sum_mul_transportMat {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) (f : γ'.E) (e' : γ.E) (η η' : L.Path n) :
    ∑ e, c f e * γ.transportMat n x (e, η) (e', η') =
      ∑ f', γ'.transportMat n x (f, η) (f', η') * c f' e' := by
  have h := congrFun (congrFun (Flat.kronecker_mul_transportMat hc n x) (f, η)) (e', η')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hL : ∀ e, (∑ η₁, (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) (f, η) (e, η₁) *
      γ.transportMat n x (e, η₁) (e', η')) = c f e * γ.transportMat n x (e, η) (e', η') := by
    intro e
    rw [Finset.sum_eq_single η]
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro η₁ _ hη
      rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm hη), mul_zero, zero_mul]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  have hR : ∀ f', (∑ η₁, γ'.transportMat n x (f, η) (f', η₁) *
      (c ⊗ₖ (1 : Matrix (L.Path n) (L.Path n) ℂ)) (f', η₁) (e', η')) =
      γ'.transportMat n x (f, η) (f', η') * c f' e' := by
    intro f'
    rw [Finset.sum_eq_single η']
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro η₁ _ hη
      rw [kronecker_apply, Matrix.one_apply_ne hη, mul_zero, mul_zero]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun f' _ => hR f'] at h
  exact h

/-- The transport vanishes on the rows whose vertical edge does not end at the start of the
path. -/
theorem transportMat_eq_zero_of_t_ne (γ : Connection K L) (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) {q : γ.E × L.Path n} (h : γ.t q.1 ≠ q.2.1 0)
    (q' : γ.E × L.Path n) : γ.transportMat n x q q' = 0 := by
  rw [transportMat_apply]
  exact Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
    Finset.sum_eq_zero fun ê _ => by rw [γ.amp_eq_zero_of_t_ne_zero h ξ ê, zero_mul, zero_mul]

/-- The transport vanishes on the columns whose vertical edge does not end at the start of the
path. -/
theorem transportMat_eq_zero_of_t_ne' (γ : Connection K L) (n : ℕ)
    (x : Matrix (K.Path n) (K.Path n) ℂ) (q : γ.E × L.Path n) {q' : γ.E × L.Path n}
    (h : γ.t q'.1 ≠ q'.2.1 0) : γ.transportMat n x q q' = 0 := by
  rw [transportMat_apply]
  exact Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ξ' _ =>
    Finset.sum_eq_zero fun ê _ => by rw [γ.amp_eq_zero_of_t_ne_zero h ξ' ê, map_zero, mul_zero]

/-- The matrix over the string algebra of a field. -/
noncomputable def flatMat (γ γ' : Connection K L) (c : Matrix γ'.E γ.E ℂ) :
    Matrix γ'.E γ.E L.Alg :=
  Matrix.of fun f e => c f e • L.vertexProj (γ.t e)

/-- The entry of `flatMat γ γ' c` at `(f, e)` is `c f e` times the vertex projection at the target
of `e`. -/
theorem flatMat_apply (c : Matrix γ'.E γ.E ℂ) (f : γ'.E) (e : γ.E) :
    flatMat γ γ' c f e = c f e • L.vertexProj (γ.t e) :=
  rfl

/-- A flat field intertwines the sectors. -/
theorem flatMat_mul_sector {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') (x : K.Alg) :
    flatMat γ γ' c * γ.sector x = γ'.sector x * flatMat γ γ' c := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  ext f e'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∀ e, flatMat γ γ' c f e * γ.sector (K.ofLevel n a) e e' =
      L.ofLevel n (c f e • ⟨γ.transport n a.1 e e', γ.transport_mem n a.1 e e'⟩) := by
    intro e
    rw [sector_ofLevel, flatMat_apply, ← L.ofLevel_startProj n, smul_mul_assoc, ← map_mul,
      map_smul]
    congr 2
    refine Subtype.ext (Matrix.ext fun η η' => ?_)
    rw [StringGraph.startProj_mul_apply]
    by_cases h : η.1 0 = γ.t e
    · rw [if_pos h]
    · rw [if_neg h]
      exact (γ.transportMat_eq_zero_of_t_ne n a.1 (q := (e, η)) (fun hh => h hh.symm)
        (e', η')).symm
  have hR : ∀ f', γ'.sector (K.ofLevel n a) f f' * flatMat γ γ' c f' e' =
      L.ofLevel n (c f' e' • ⟨γ'.transport n a.1 f f', γ'.transport_mem n a.1 f f'⟩) := by
    intro f'
    rw [sector_ofLevel, flatMat_apply, mul_smul_comm, map_smul]
    by_cases h0 : c f' e' = 0
    · rw [h0, zero_smul, zero_smul]
    · have hsupp : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e' := by
        by_contra hh
        exact h0 (hc.1 f' e' hh)
      rw [← L.ofLevel_startProj n, ← map_mul]
      congr 2
      refine Subtype.ext (Matrix.ext fun η η' => ?_)
      rw [StringGraph.mul_startProj_apply]
      by_cases h : η'.1 0 = γ.t e'
      · rw [if_pos h]
      · rw [if_neg h]
        exact (γ'.transportMat_eq_zero_of_t_ne' n a.1 (f, η) (q' := (f', η'))
          (fun hh => h (hh.symm.trans hsupp.2))).symm
  rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun f' _ => hR f', ← map_sum,
    ← map_sum]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
    Matrix.sum_apply]
  refine Eq.trans ?_ ((Flat.sum_mul_transportMat hc n a.1 f e' η η').trans ?_)
  · exact Finset.sum_congr rfl fun e _ => rfl
  · exact Finset.sum_congr rfl fun f' _ => mul_comm _ _

/-- The matrix of a flat field is cut down by the unit of the target sector. -/
theorem sector_one_mul_flatMat {c : Matrix γ'.E γ.E ℂ} (hc : c ∈ Flat γ γ') :
    γ'.sector 1 * flatMat γ γ' c = flatMat γ γ' c := by
  ext f e
  rw [sector_one, Matrix.diagonal_mul, flatMat_apply, mul_smul_comm,
    StringGraph.vertexProj_mul_vertexProj]
  by_cases h0 : c f e = 0
  · rw [h0, zero_smul, zero_smul]
  · have hsupp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e := by
      by_contra hh
      exact h0 (hc.1 f e hh)
    rw [if_pos hsupp.2, hsupp.2]

/-- The matrix of a product of fields. -/
theorem flatMat_mul {c : Matrix γ'.E γ.E ℂ} {c' : Matrix γ''.E γ'.E ℂ} (hc : c ∈ Flat γ γ') :
    flatMat γ γ'' (c' * c) = flatMat γ' γ'' c' * flatMat γ γ' c := by
  ext g e
  rw [flatMat_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [flatMat_apply, flatMat_apply, smul_mul_smul_comm, StringGraph.vertexProj_mul_vertexProj]
  by_cases h0 : c f e = 0
  · rw [h0, mul_zero, zero_smul, zero_smul]
  · have hsupp : γ'.s f = γ.s e ∧ γ'.t f = γ.t e := by
      by_contra hh
      exact h0 (hc.1 f e hh)
    rw [if_pos hsupp.2, hsupp.2]

end Connection

end Subfactor
