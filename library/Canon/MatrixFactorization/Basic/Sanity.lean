import Canon.Lemmas.Checks.MatrixFactorization.PartialDerivative
import Canon.MatrixFactorization.Basic
import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Operations
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for graded matrix factorizations

Degrees of polynomials, the potential of a nonzero factorization, the rank one factorization
`ℚ[x] → ℚ[x] → ℚ[x]` with maps `x` and `xⁿ` as an example that is not contractible, the one with
maps `1` and `xⁿ⁺¹` as a contractible example, and maps that are not homomorphisms.  In the
homotopy category the zero objects are the contractible factorizations and the isomorphisms are
the homotopy equivalences; the endomorphisms of the factorization with maps `x` and `xⁿ` are the
rational numbers, on which the quotient functor is injective, while it is not faithful on the
contractible example; multiplication by `x` is zero on the factorization with maps `x` and `xⁿ`.
For variables of degrees `3` and `2` there is a factorization of the cusp `x² + y³`, whose only
endomorphisms, in the homotopy category too, are the multiplications by rational numbers.
A direct sum of infinitely many factorizations is isomorphic, in the homotopy category, to none of
finite rank.
-/

namespace MatrixFactorization

open CategoryTheory MvPolynomial

section HasDegree

variable {ι : Type}

/-- Value. A variable has degree `2`. -/
theorem hasDegree_X (i : ι) : HasDegree (X i : MvPolynomial ι ℚ) 2 := by
  have h := MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : ι => (2 : ℤ)) i
  exact h

/-- Value. A constant has degree `0`. -/
theorem hasDegree_C (c : ℚ) : HasDegree (C c : MvPolynomial ι ℚ) 0 :=
  MvPolynomial.isWeightedHomogeneous_C _ c

/-- Value. The `m`-th power of a variable has degree `2 m`. -/
theorem hasDegree_X_pow (i : ι) (m : ℕ) : HasDegree (X i ^ m : MvPolynomial ι ℚ) (2 * m) := by
  have h : MvPolynomial.IsWeightedHomogeneous (fun _ : ι => (2 : ℤ))
      (X i ^ m : MvPolynomial ι ℚ) (m • 2) :=
    MvPolynomial.IsWeightedHomogeneous.pow (hasDegree_X i) m
  have e : m • (2 : ℤ) = 2 * m := by simp [mul_comm]
  rw [e] at h
  exact h

/-- Property. A nonzero polynomial has at most one degree. -/
theorem HasDegree.degree_unique {p : MvPolynomial ι ℚ} (hp : p ≠ 0) {k l : ℤ}
    (hk : HasDegree p k) (hl : HasDegree p l) : k = l := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp
  rw [← hk hd, ← hl hd]

/-- Non-example. A variable does not have degree `0`. -/
theorem not_hasDegree_X_zero (i : ι) : ¬ HasDegree (X i : MvPolynomial ι ℚ) 0 := fun h =>
  absurd (HasDegree.degree_unique (X_ne_zero i) h (hasDegree_X i)) (by norm_num)

/-- Non-example. The polynomial `x + 1` is not homogeneous of any degree. -/
theorem not_hasDegree_X_add_one (i : ι) (k : ℤ) : ¬ HasDegree (X i + 1 : MvPolynomial ι ℚ) k := by
  classical
  intro h
  have hne : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := fun e => by
    have := DFunLike.congr_fun e i
    simp at this
  have h0 : MvPolynomial.coeff (0 : ι →₀ ℕ) (X i + 1 : MvPolynomial ι ℚ) ≠ 0 := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero_X, MvPolynomial.coeff_zero_one]
    norm_num
  have h1 : MvPolynomial.coeff (Finsupp.single i 1) (X i + 1 : MvPolynomial ι ℚ) ≠ 0 := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_one, if_neg hne]
    norm_num
  have e0 := h h0
  have e1 := h h1
  rw [map_zero] at e0
  rw [Finsupp.weight_single] at e1
  simp at e1
  omega

/-- Property. A polynomial homogeneous of negative degree vanishes. -/
theorem HasDegree.eq_zero_of_neg {p : MvPolynomial ι ℚ} {k : ℤ} (h : HasDegree p k) (hk : k < 0) :
    p = 0 := by
  by_contra hp
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hp
  have := h hd
  have h2 : (0 : ℤ) ≤ Finsupp.weight (fun _ : ι => (2 : ℤ)) d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun i _ => nsmul_nonneg (by norm_num) _
  omega

/-- Property. A polynomial homogeneous of degree `0` is constant. -/
theorem HasDegree.eq_C_of_zero {p : MvPolynomial ι ℚ} (h : HasDegree p 0) :
    p = C (MvPolynomial.constantCoeff p) := by
  classical
  ext d
  rw [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  split_ifs with hd
  · rw [hd]
  · by_contra hne
    have hw := h hne
    rw [Finsupp.weight_apply] at hw
    apply hd
    refine Finsupp.ext fun i => ?_
    by_contra hi'
    have hi : d i ≠ 0 := fun e => hi' (by rw [e]; rfl)
    have hpos : 0 < Finsupp.sum d fun i c => c • (2 : ℤ) := by
      refine Finset.sum_pos' (fun j _ => nsmul_nonneg (by norm_num) _)
        ⟨i, Finsupp.mem_support_iff.mpr hi, ?_⟩
      have : 0 < d i := Nat.pos_of_ne_zero hi
      simp only [nsmul_eq_mul]
      positivity
    omega

end HasDegree

section GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- Property. The potential of a nonzero graded factorization is homogeneous of degree
`2 (n + 1)`, whatever the degrees of the variables are. -/
theorem GradedFactorization.hasDegree_potential {wt : ι → ℤ} (M : GradedFactorization ι n w wt)
    (g : M.Gen) : HasDegree w (2 * (n + 1)) wt := by
  have h := (M.d_graded.comp M.d_graded) g g
  have e : M.basis.repr ((M.d ∘ₗ M.d) (M.basis g)) g = w := by
    rw [LinearMap.comp_apply, M.d_sq, map_smul, Module.Basis.repr_self]
    simp
  rw [e] at h
  convert h.2 using 1
  ring

/-- Non-example. The polynomial `x + 1` is not homogeneous, and only the zero module is a graded
factorization of it. -/
theorem GradedFactorization.isEmpty_gen_of_potential_X_add_one (i : ι)
    (M : GradedFactorization ι n (X i + 1)) : IsEmpty M.Gen :=
  ⟨fun g => not_hasDegree_X_add_one i _ (M.hasDegree_potential g)⟩

/-- Property. When the potential is not zero, the differential of a graded factorization is
injective. -/
theorem GradedFactorization.d_injective (M : GradedFactorization ι n w) (hw : w ≠ 0) :
    Function.Injective M.d := by
  intro x y hxy
  have h : w • (x - y) = 0 := by rw [← M.d_sq, map_sub, hxy, sub_self, map_zero]
  have h2 : M.basis.repr (x - y) = 0 := by
    refine Finsupp.ext fun g => ?_
    have := DFunLike.congr_fun (congrArg M.basis.repr h) g
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply,
      mul_eq_zero] at this
    exact this.resolve_left hw
  exact sub_eq_zero.mp (M.basis.repr.map_eq_zero_iff.mp h2)

/-- Property. When the potential is not zero, the free modules `M⁰` and `M¹` of a graded
factorization have the same rank, for variables of any degrees. -/
theorem GradedFactorization.nonempty_even_equiv_odd {wt : ι → ℤ}
    (M : GradedFactorization ι n w wt) (hw : w ≠ 0) :
    Nonempty ({g // M.parity g = 0} ≃ {g // M.parity g = 1}) :=
  Checks.MatrixFactorization.nonempty_even_equiv_odd M hw

/-- Property. The differential exchanges the even and the odd part: it takes a basis element
into the span of the basis elements of the other parity, so that it consists of a map from the
even part to the odd part and a map from the odd part to the even part. -/
theorem GradedFactorization.d_basis_mem_span (M : GradedFactorization ι n w) (g : M.Gen) :
    M.d (M.basis g) ∈ Submodule.span (MvPolynomial ι ℚ)
      (M.basis '' {h | M.parity h = M.parity g + 1}) := by
  rw [Module.Basis.mem_span_image]
  intro h hh
  simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hh
  by_contra hne
  exact hh ((M.d_graded g h).1 hne)

/-- Property. Isomorphic graded factorizations have bases of the same cardinality. -/
theorem GradedFactorization.nonempty_gen_equiv_of_iso {M N : GradedFactorization ι n w}
    (e : M ≅ N) : Nonempty (M.Gen ≃ N.Gen) := by
  have h1 : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id := congrArg Subtype.val e.hom_inv_id
  have h2 : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id := congrArg Subtype.val e.inv_hom_id
  exact ⟨(M.basis.map (LinearEquiv.ofLinearMap e.hom.1 e.inv.1 h2 h1)).indexEquiv N.basis⟩

/-- Property. Two graded factorizations of the same potential are isomorphic as soon as there is a
bijection between their bases that preserves parities and degrees, together with a nonzero
rational factor for each basis element, such that the linear map taking each basis element of the
first to the factor times the corresponding basis element of the second commutes with the
differentials. -/
theorem GradedFactorization.nonempty_iso_of_basis_equiv {M N : GradedFactorization ι n w} :
    let G := M.Gen
    ∀ (σ : G ≃ N.Gen) (c : G → ℚ), (∀ g, c g ≠ 0) → (∀ g, N.parity (σ g) = M.parity g) →
      (∀ g, N.deg (σ g) = M.deg g) →
      (∀ g, M.basis.constr (MvPolynomial ι ℚ)
          (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g)) (M.d (M.basis g))
        = (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.d (N.basis (σ g))) →
      Nonempty (M ≅ N) := by
  intro _ σ c hc hp hd hcomm
  classical
  have hφ : ∀ g, M.basis.constr (MvPolynomial ι ℚ)
      (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g)) (M.basis g)
      = (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g) := fun g =>
    Module.Basis.constr_basis _ _ _ g
  have hψ : ∀ h, N.basis.constr (MvPolynomial ι ℚ)
      (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
      (N.basis h) = (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h) :=
    fun h => Module.Basis.constr_basis _ _ _ h
  have hCC : ∀ g, (MvPolynomial.C (c g)⁻¹ : MvPolynomial ι ℚ) * MvPolynomial.C (c g) = 1 := by
    intro g
    rw [← map_mul, inv_mul_cancel₀ (hc g), map_one]
  have h1 : N.basis.constr (MvPolynomial ι ℚ)
        (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
      ∘ₗ M.basis.constr (MvPolynomial ι ℚ)
        (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g)) = LinearMap.id := by
    refine M.basis.ext fun g => ?_
    rw [LinearMap.comp_apply, hφ, map_smul, hψ, Equiv.symm_apply_apply, smul_smul, mul_comm,
      hCC, one_smul, LinearMap.id_apply]
  have h2 : M.basis.constr (MvPolynomial ι ℚ)
        (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g))
      ∘ₗ N.basis.constr (MvPolynomial ι ℚ)
        (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
      = LinearMap.id := by
    refine N.basis.ext fun h => ?_
    rw [LinearMap.comp_apply, hψ, map_smul, hφ, Equiv.apply_symm_apply, smul_smul, hCC, one_smul,
      LinearMap.id_apply]
  have hc1 : M.basis.constr (MvPolynomial ι ℚ)
        (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g)) ∘ₗ M.d
      = N.d ∘ₗ M.basis.constr (MvPolynomial ι ℚ)
        (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g)) := by
    refine M.basis.ext fun g => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hcomm, hφ, map_smul]
  have hc2 : N.basis.constr (MvPolynomial ι ℚ)
        (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h)) ∘ₗ N.d
      = M.d ∘ₗ N.basis.constr (MvPolynomial ι ℚ)
        (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h)) := by
    calc _ = (N.basis.constr (MvPolynomial ι ℚ)
          (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
          ∘ₗ N.d) ∘ₗ (M.basis.constr (MvPolynomial ι ℚ)
            (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g))
          ∘ₗ N.basis.constr (MvPolynomial ι ℚ)
            (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ)
              • M.basis (σ.symm h))) := by rw [h2, LinearMap.comp_id]
      _ = (N.basis.constr (MvPolynomial ι ℚ)
          (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
          ∘ₗ (N.d ∘ₗ M.basis.constr (MvPolynomial ι ℚ)
            (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g))))
          ∘ₗ N.basis.constr (MvPolynomial ι ℚ)
            (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ)
              • M.basis (σ.symm h)) := by simp only [LinearMap.comp_assoc]
      _ = ((N.basis.constr (MvPolynomial ι ℚ)
          (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h))
          ∘ₗ M.basis.constr (MvPolynomial ι ℚ)
            (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g))) ∘ₗ M.d)
          ∘ₗ N.basis.constr (MvPolynomial ι ℚ)
            (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ)
              • M.basis (σ.symm h)) := by rw [← hc1]; simp only [LinearMap.comp_assoc]
      _ = _ := by rw [h1, LinearMap.id_comp]
  have hg1 : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg
      (M.basis.constr (MvPolynomial ι ℚ)
        (fun g => (MvPolynomial.C (c g) : MvPolynomial ι ℚ) • N.basis (σ g))) 0 0 := by
    intro g h
    rw [hφ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hgh : σ g = h
    · subst hgh
      rw [if_pos rfl, mul_one]
      refine ⟨fun hne => absurd (by rw [hp, add_zero]) hne, ?_⟩
      have e : M.deg g + 0 - N.deg (σ g) = 0 := by rw [hd]; ring
      rw [e]
      exact MvPolynomial.isWeightedHomogeneous_C _ _
    · rw [if_neg hgh, mul_zero]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have hg2 : IsGradedMap N.basis N.parity N.deg M.basis M.parity M.deg
      (N.basis.constr (MvPolynomial ι ℚ)
        (fun h => (MvPolynomial.C (c (σ.symm h))⁻¹ : MvPolynomial ι ℚ) • M.basis (σ.symm h)))
      0 0 := by
    intro h g
    rw [hψ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hgh : σ.symm h = g
    · subst hgh
      rw [if_pos rfl, mul_one]
      refine ⟨fun hne => absurd (by rw [← hp, Equiv.apply_symm_apply, add_zero]) hne, ?_⟩
      have e : N.deg h + 0 - M.deg (σ.symm h) = 0 := by
        rw [← hd, Equiv.apply_symm_apply]
        ring
      rw [e]
      exact MvPolynomial.isWeightedHomogeneous_C _ _
    · rw [if_neg hgh, mul_zero]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩
  exact ⟨{ hom := ⟨_, hg1, hc1⟩
           inv := ⟨_, hg2, hc2⟩
           hom_inv_id := Subtype.ext h1
           inv_hom_id := Subtype.ext h2 }⟩

end GradedFactorization

section matrices

variable {ι : Type}

/-- A map of finite free modules given by a matrix is graded exactly when the entries of the
matrix vanish where the parities do not match, and are homogeneous of the degrees prescribed. -/
theorem isGradedMap_toLin'_iff {wt : ι → ℤ} {G H : Type} [Fintype G] [DecidableEq G] [Fintype H]
    [DecidableEq H] (A : Matrix H G (MvPolynomial ι ℚ)) (pb : G → ZMod 2) (db : G → ℤ)
    (pc : H → ZMod 2) (dc : H → ℤ) (ε : ZMod 2) (k : ℤ) :
    IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) G) pb db (Pi.basisFun (MvPolynomial ι ℚ) H) pc dc
        (Matrix.toLin' A) ε k wt ↔
      ∀ g h, (pc h ≠ pb g + ε → A h g = 0) ∧ HasDegree (A h g) (db g + k - dc h) wt := by
  have e : ∀ g h, (Pi.basisFun (MvPolynomial ι ℚ) H).repr
      (Matrix.toLin' A (Pi.basisFun (MvPolynomial ι ℚ) G g)) h = A h g := by
    intro g h
    rw [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  unfold IsGradedMap
  simp only [e]

/-- The linear map `f` between the modules of two graded factorizations, of possibly different
potentials, is graded of parity `ε` and degree `j` for their bases, parities and degrees. -/
abbrev GradedFactorization.IsGradedLinearMap {n : ℕ} {w w' : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (N : GradedFactorization ι n w')
    (f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier) (ε : ZMod 2) (j : ℤ) : Prop :=
  IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg f ε j

variable (n : ℕ) {a b : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
  (hb : HasDegree b (2 * (n + 1) - k))

/-- A matrix with the entries `p`, `q`, `r`, `s` gives a graded map between two rank one Koszul
factorizations exactly when its four entries vanish or are homogeneous as the parities and
degrees of the generators prescribe. -/
theorem koszul_isGradedMap_iff {a' b' : MvPolynomial ι ℚ} {k' : ℤ} (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (A : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ))
    (ε : ZMod 2) (j : ℤ) :
    let m : ℤ := n + 1
    let p := A 0 0
    let q := A 0 1
    let r := A 1 0
    let s := A 1 1
    (koszul n a b k ha hb).IsGradedLinearMap (koszul n a' b' k' ha' hb') (Matrix.toLin' A) ε j ↔
      ((ε ≠ 0 → p = 0) ∧ HasDegree p j) ∧ ((ε ≠ 1 → r = 0) ∧ HasDegree r (j - (m - k'))) ∧
      ((ε ≠ 1 → q = 0) ∧ HasDegree q (m - k + j)) ∧
      ((ε ≠ 0 → s = 0) ∧ HasDegree s (m - k + j - (m - k'))) := by
  intro _ _ _ _ _
  show IsGradedMap (koszul n a b k ha hb).basis (koszul n a b k ha hb).parity
        (koszul n a b k ha hb).deg (koszul n a' b' k' ha' hb').basis
        (koszul n a' b' k' ha' hb').parity (koszul n a' b' k' ha' hb').deg (Matrix.toLin' A) ε j ↔
      ((ε ≠ 0 → A 0 0 = 0) ∧ HasDegree (A 0 0) j) ∧
      ((ε ≠ 1 → A 1 0 = 0) ∧ HasDegree (A 1 0) (j - (n + 1 - k'))) ∧
      ((ε ≠ 1 → A 0 1 = 0) ∧ HasDegree (A 0 1) (n + 1 - k + j)) ∧
      ((ε ≠ 0 → A 1 1 = 0) ∧ HasDegree (A 1 1) (n + 1 - k + j - (n + 1 - k')))
  refine (isGradedMap_toLin'_iff (G := Fin 2) (H := Fin 2) A (fun g => if g = 0 then 0 else 1)
    (fun g => if g = 0 then 0 else n + 1 - k) (fun g => if g = 0 then 0 else 1)
    (fun g => if g = 0 then 0 else n + 1 - k') ε j).trans ?_
  have hε : ∀ ε : ZMod 2, ((0 : ZMod 2) ≠ ε ↔ ε ≠ 0) ∧ ((1 : ZMod 2) ≠ ε ↔ ε ≠ 1) ∧
      ((0 : ZMod 2) ≠ 1 + ε ↔ ε ≠ 1) ∧ ((1 : ZMod 2) ≠ 1 + ε ↔ ε ≠ 0) := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hε ε
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp only [if_true, Fin.isValue, one_ne_zero, if_false, h1, h2, h3, h4, zero_add, sub_zero]
      at h00 h01 h10 h11
    exact ⟨h00, h01, h10, h11⟩
  · rintro ⟨h00, h01, h10, h11⟩ g h
    fin_cases g <;> fin_cases h <;>
      simp only [if_true, Fin.isValue, one_ne_zero, if_false, h1, h2, h3, h4, zero_add, sub_zero,
        Fin.zero_eta, Fin.mk_one] <;> assumption

/-- The differential of the rank one Koszul factorization `{a, b}` as a matrix. -/
theorem koszul_d_eq_toLin' :
    (koszul n a b k ha hb).d = Matrix.toLin' !![0, b; a, 0] :=
  rfl

end matrices

section weights

/-- The matrix `(x, y²; y, -x)`, whose square is `x² + y³`. -/
noncomputable def cuspMatrix : Matrix (Fin 2) (Fin 2) (MvPolynomial Bool ℚ) :=
  !![X false, X true ^ 2; X true, -X false]

/-- Value. The square of the matrix `(x, y²; y, -x)` is `x² + y³`. -/
theorem cuspMatrix_mul_self :
    cuspMatrix * cuspMatrix = (X false ^ 2 + X true ^ 3 : MvPolynomial Bool ℚ) • 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [cuspMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Value. With `x` of degree `3` and `y` of degree `2`, the entries `x`, `y²`, `y`, `-x` of the
matrix of the cusp have the degrees `3`, `4`, `2`, `3`. -/
theorem hasDegree_cuspMatrix (wt : Bool → ℤ) (hx : wt false = 3) (hy : wt true = 2) :
    HasDegree (cuspMatrix 0 0) 3 wt ∧ HasDegree (cuspMatrix 0 1) 4 wt ∧
      HasDegree (cuspMatrix 1 0) 2 wt ∧ HasDegree (cuspMatrix 1 1) 3 wt := by
  have hx : HasDegree (X false : MvPolynomial Bool ℚ) 3 wt :=
    hx ▸ MvPolynomial.isWeightedHomogeneous_X ℚ wt false
  have hy : HasDegree (X true : MvPolynomial Bool ℚ) 2 wt :=
    hy ▸ MvPolynomial.isWeightedHomogeneous_X ℚ wt true
  have hyy : HasDegree (X true ^ 2 : MvPolynomial Bool ℚ) 4 wt := by
    rw [pow_two]
    exact hy.mul hy
  exact ⟨hx, hyy, hy, hx.neg⟩

/-- Example. A graded factorization over variables of other degrees than `2`: the factorization
`R² → R² → R²` of the cusp `x² + y³`, both maps given by the matrix `(x, y²; y, -x)`, for `x` of
degree `3`, `y` of degree `2` and `n = 2`. The generators of each copy of `R²` have the degrees
`0` and `1`. -/
noncomputable def cuspFactorization :
    GradedFactorization Bool 2 (X false ^ 2 + X true ^ 3) (fun i => if i then 2 else 3) where
  carrier := Fin 2 ⊕ Fin 2 → MvPolynomial Bool ℚ
  Gen := Fin 2 ⊕ Fin 2
  basis := Pi.basisFun (MvPolynomial Bool ℚ) (Fin 2 ⊕ Fin 2)
  parity := Sum.elim (fun _ => 0) (fun _ => 1)
  deg := Sum.elim ![0, 1] ![0, 1]
  d := Matrix.toLin' (Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0)
  d_graded := by
    obtain ⟨h00, h01, h10, h11⟩ := hasDegree_cuspMatrix (fun i => if i then 2 else 3) rfl rfl
    refine (isGradedMap_toLin'_iff _ _ _ _ _ _ _).mpr ?_
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne, by simpa using h00⟩
        | exact ⟨fun hne => absurd (by decide) hne, by simpa using h01⟩
        | exact ⟨fun hne => absurd (by decide) hne, by simpa using h10⟩
        | exact ⟨fun hne => absurd (by decide) hne, by simpa using h11⟩
  d_sq m := by
    have e : Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0
          * Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0
        = (X false ^ 2 + X true ^ 3 : MvPolynomial Bool ℚ) • 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, cuspMatrix_mul_self]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, map_smul, Matrix.toLin'_one]
    rfl

/-- Example. With `x` of degree `3` and `y` of degree `2`, the cusp `x² + y³` has a nonzero graded
factorization for `n = 2`. -/
theorem GradedFactorization.exists_nonempty_gen_cusp :
    ∃ M : GradedFactorization Bool 2 (X false ^ 2 + X true ^ 3) (fun i => if i then 2 else 3),
      Nonempty M.Gen :=
  ⟨cuspFactorization, ⟨Sum.inl 0⟩⟩

/-- The factorization `M{k}`: all degrees raised by `k`, the variables having any degrees. -/
noncomputable abbrev GradedFactorization.raise {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {wt : ι → ℤ} (M : GradedFactorization ι n w wt) (k : ℤ) : GradedFactorization ι n w wt where
  carrier := M.carrier
  Gen := M.Gen
  basis := M.basis
  parity := M.parity
  deg g := M.deg g + k
  d := M.d
  d_graded g h := ⟨(M.d_graded g h).1, by
    rw [show M.deg g + k + (n + 1) - (M.deg h + k) = M.deg g + (n + 1) - M.deg h by ring]
    exact (M.d_graded g h).2⟩
  d_sq := M.d_sq

/-- Property. Multiplication by a polynomial `p` is a homomorphism `M{k} → M` of a nonzero
factorization exactly when `p` is homogeneous of degree `k`, for variables of any degrees. -/
theorem GradedFactorization.smul_id_mem_homs_raise_iff {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}
    {wt : ι → ℤ} (M : GradedFactorization ι n w wt) [Nonempty M.Gen] (p : MvPolynomial ι ℚ)
    (k : ℤ) : p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ GradedFactorization.homs (M.raise k) M ↔ HasDegree p k wt := by
  have hr : ∀ g h, M.basis.repr ((p • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier))
      (M.basis g)) h = p * M.basis.repr (M.basis g) h := fun g h =>
    DFunLike.congr_fun (map_smul M.basis.repr p (M.basis g)) h
  refine ⟨fun hp => ?_, fun hp => ⟨fun g h => ?_, LinearMap.ext fun x => (map_smul M.d p x).symm⟩⟩
  · obtain ⟨g⟩ := ‹Nonempty M.Gen›
    have h := (hp.1 g g).2
    rw [show M.basis.repr _ g = p * 1 from (hr g g).trans (by simp), mul_one] at h
    simpa using h
  · have hid := (IsGradedMap.id (b := M.basis) (pb := M.parity) (db := M.deg) (wt := wt)) g h
    refine ⟨fun hne => (hr g h).trans ?_, ?_⟩
    · rw [show M.basis.repr (M.basis g) h = 0 from hid.1 hne, mul_zero]
    · rw [show M.deg g + k + 0 - M.deg h = k + (M.deg g + 0 - M.deg h) by ring]
      exact (hr g h).symm ▸ hp.mul hid.2

/-- Property. Multiplication by a partial derivative of the potential, a homomorphism
`M{2 (n + 1) - deg x_i} → M`, is zero in the homotopy category for every graded factorization `M`:
the Jacobian algebra of `w` acts on the homomorphisms there. -/
theorem toHmfAll_map_pderiv_smul_id {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
    (M : GradedFactorization ι n w wt) [Nonempty M.Gen] (i : ι) :
    ∃ h : pderiv i w • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
        ∈ GradedFactorization.homs (M.raise (2 * (n + 1) - wt i)) M,
      (toHmfAll ι n w wt).map (⟨_, h⟩ : M.raise (2 * (n + 1) - wt i) ⟶ M) = 0 := by
  obtain ⟨g⟩ := ‹Nonempty M.Gen›
  have hw := M.hasDegree_potential g
  have : Nonempty M.Gen := ⟨g⟩
  refine ⟨(M.smul_id_mem_homs_raise_iff _ _).2 (hw.pderiv (by ring)), ?_⟩
  rw [← CategoryTheory.Functor.map_zero (toHmfAll ι n w wt), toHmfAll_map_eq_iff]
  obtain ⟨h, hh, e⟩ := Checks.MatrixFactorization.exists_homotopy_pderiv M i
  refine ⟨h, fun g g' => ⟨(hh g g').1, ?_⟩, (sub_zero _).trans e⟩
  have := (hh g g').2
  convert this using 1
  show M.deg g + (2 * (n + 1) - wt i) + -(n + 1) - M.deg g' = _
  ring

/-- With `x` of degree `3` and `y` of degree `2`, a polynomial of degree `0` is constant, and there
is no nonzero polynomial of degree `1` or `-1`. -/
theorem hasDegree_cusp_small {p : MvPolynomial Bool ℚ} {k : ℤ}
    (h : HasDegree p k fun i => if i then 2 else 3) (hk : k ≤ 1) :
    p = if k = 0 then C (coeff 0 p) else 0 := by
  classical
  ext d
  have hd : coeff d p ≠ 0 → (3 : ℤ) * d false + 2 * d true = k := fun hne => by
    rw [← h hne, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
    ring
  by_cases h0 : d = 0
  · subst h0
    split_ifs with hk0
    · simp
    · by_contra hne
      exact hk0 (by simpa using (hd (by simpa using hne)).symm)
  · have : coeff d p = 0 := by
      by_contra hne
      have h1 := hd hne
      have h2 : d false ≠ 0 ∨ d true ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h0 (Finsupp.ext fun i => by cases i <;> simp [hcon])
      omega
    rw [this]
    split_ifs
    · rw [coeff_C, if_neg (Ne.symm h0)]
    · simp

/-- Value. With `x` of degree `3` and `y` of degree `2`, the endomorphisms of the factorization of
the cusp `x² + y³` are the multiplications by rational numbers. -/
theorem GradedFactorization.mem_homs_cuspFactorization_iff
    (f : cuspFactorization.carrier →ₗ[MvPolynomial Bool ℚ] cuspFactorization.carrier) :
    f ∈ GradedFactorization.homs cuspFactorization cuspFactorization ↔
      ∃ c : ℚ, f = (C c : MvPolynomial Bool ℚ) • LinearMap.id := by
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial Bool ℚ),
      f = Matrix.toLin' A := ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' f).symm⟩
  have hsmul : ∀ p : MvPolynomial Bool ℚ, p • (LinearMap.id :
      (Fin 2 ⊕ Fin 2 → MvPolynomial Bool ℚ) →ₗ[MvPolynomial Bool ℚ] _) =
        Matrix.toLin' (p • 1) := fun p => by rw [map_smul, Matrix.toLin'_one]
  have hmat := fun B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial Bool ℚ) =>
    isGradedMap_toLin'_iff (wt := fun i => if i then 2 else 3) B (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim ![0, 1] ![0, 1]) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim ![0, 1] ![0, 1]) 0 0
  constructor
  · rintro ⟨hg, hc⟩
    have hA := (hmat A).1 hg
    have hD : A * Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0 =
        Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0 * A :=
      Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_mul]; exact hc)
    have h0 : ∀ i j, A (.inl i) (.inr j) = 0 ∧ A (.inr i) (.inl j) = 0 := fun i j =>
      ⟨(hA (.inr j) (.inl i)).1 (by decide : (0 : ZMod 2) ≠ 1 + 0),
        (hA (.inl j) (.inr i)).1 (by decide : (1 : ZMod 2) ≠ 0 + 0)⟩
    have h1 : A (.inl 0) (.inl 1) = 0 ∧ A (.inl 1) (.inl 0) = 0 ∧
        A (.inr 0) (.inr 1) = 0 ∧ A (.inr 1) (.inr 0) = 0 :=
      ⟨hasDegree_cusp_small (hA (.inl 1) (.inl 0)).2 (by simp),
        hasDegree_cusp_small (hA (.inl 0) (.inl 1)).2 (by simp),
        hasDegree_cusp_small (hA (.inr 1) (.inr 0)).2 (by simp),
        hasDegree_cusp_small (hA (.inr 0) (.inr 1)).2 (by simp)⟩
    have e : ∀ i j, (A * Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0) (.inl i) (.inr j) =
        (Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0 * A) (.inl i) (.inr j) := fun i j =>
      congrFun (congrFun hD _) _
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, cuspMatrix, h1, h0] at e00 e01 e10
    have hx : A (.inr 0) (.inr 0) = A (.inl 0) (.inl 0) :=
      mul_left_cancel₀ (X_ne_zero false) (by rw [← e00, mul_comm])
    have hy : A (.inr 1) (.inr 1) = A (.inl 0) (.inl 0) :=
      mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero true)) (by rw [← e01, mul_comm])
    have hz : A (.inl 1) (.inl 1) = A (.inl 0) (.inl 0) :=
      mul_right_cancel₀ (X_ne_zero true) (by rw [e10, hx, mul_comm])
    refine ⟨coeff 0 (A (.inl 0) (.inl 0)), ?_⟩
    rw [← hasDegree_cusp_small (hA (.inl 0) (.inl 0)).2 (by simp) |>.trans (if_pos (by simp))]
    refine .trans (congrArg _ (Matrix.ext fun i j => ?_)) (hsmul (A (.inl 0) (.inl 0))).symm
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [h0, h1, hx, hy, hz]
  · rintro ⟨c, hc⟩
    rw [hc]
    refine ⟨?_, LinearMap.ext fun x => (map_smul cuspFactorization.d _ x).symm⟩
    refine hsmul (C c) ▸ (hmat (C c • 1)).2 fun g h => ?_
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hgh
    · subst hgh
      refine ⟨fun hne => absurd (add_zero _).symm hne, ?_⟩
      rw [mul_one, add_zero, sub_self]
      exact isWeightedHomogeneous_C _ c
    · rw [mul_zero]
      exact ⟨fun _ => rfl, .zero _⟩

/-- Value. With `x` of degree `3` and `y` of degree `2`, the endomorphisms of the factorization of
the cusp `x² + y³` in the homotopy category are the classes of the multiplications by rational
numbers, one for each rational number: a homotopy would have entries of negative degree. -/
theorem existsUnique_end_toHmfAll_cuspFactorization
    (φ : (toHmfAll Bool 2 _ _).obj cuspFactorization ⟶
      (toHmfAll Bool 2 _ _).obj cuspFactorization) :
    ∃! c : ℚ, φ = (toHmfAll Bool 2 _ _).map
      ⟨_, (GradedFactorization.mem_homs_cuspFactorization_iff _).2 ⟨c, rfl⟩⟩ := by
  obtain ⟨f, rfl⟩ := (toHmfAll Bool 2 _ _).map_surjective φ
  obtain ⟨c, hc⟩ := (GradedFactorization.mem_homs_cuspFactorization_iff _).1 f.2
  refine ⟨c, congrArg _ (Subtype.ext hc), fun c' hc' => ?_⟩
  obtain ⟨h, hg, he⟩ := (toHmfAll_map_eq_iff _ _).1 hc'
  have h0 : h = 0 := cuspFactorization.basis.ext fun g => by
    refine cuspFactorization.basis.repr.injective (Finsupp.ext fun g' => ?_)
    have hd : cuspFactorization.deg g + -((2 : ℕ) + 1) - cuspFactorization.deg g' < 0 := by
      rcases g with g | g <;> rcases g' with g' | g' <;> fin_cases g <;> fin_cases g' <;> decide
    rw [hasDegree_cusp_small (hg g g').2 (by omega), if_neg hd.ne]
    simp
  subst h0
  have h1 : (C c : MvPolynomial Bool ℚ) • (LinearMap.id :
      (Fin 2 ⊕ Fin 2 → MvPolynomial Bool ℚ) →ₗ[MvPolynomial Bool ℚ] _) =
        (C c' : MvPolynomial Bool ℚ) • LinearMap.id := by
    refine hc.symm.trans (sub_eq_zero.1 (he.trans ?_))
    rw [LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
  simpa using (congrFun (LinearMap.congr_fun h1 (Pi.single (Sum.inl 0) 1)) (Sum.inl 0)).symm

/-- Value. With `x` of degree `3` and `y` of degree `2`, multiplication by `2 x²`, a homomorphism
`M{6} → M` for the factorization `M` of the cusp `x² + y³`, is zero in the homotopy category: a
homotopy has the entries `x` and `-x`, of degree `3`. -/
theorem toHmfAll_map_two_mul_X_sq_smul_id_cuspFactorization
    (h : (2 * X false ^ 2 : MvPolynomial Bool ℚ) • LinearMap.id ∈
      GradedFactorization.homs (cuspFactorization.raise 6) cuspFactorization) :
    (toHmfAll Bool 2 _ _).map (⟨_, h⟩ : cuspFactorization.raise 6 ⟶ cuspFactorization) = 0 := by
  have hX : HasDegree (X false : MvPolynomial Bool ℚ) 3 fun i => if i then 2 else 3 :=
    isWeightedHomogeneous_X ℚ (fun i : Bool => if i then (2 : ℤ) else 3) false
  let U : Matrix (Fin 2) (Fin 2) (MvPolynomial Bool ℚ) := !![X false, 0; 0, -X false]
  have hU : Matrix.fromBlocks 0 U U 0 * Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0 +
      Matrix.fromBlocks 0 cuspMatrix cuspMatrix 0 * Matrix.fromBlocks 0 U U 0 =
        (2 * X false ^ 2 : MvPolynomial Bool ℚ) • 1 := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [U, cuspMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [← CategoryTheory.Functor.map_zero (toHmfAll Bool 2 _ _), toHmfAll_map_eq_iff]
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 U U 0), (isGradedMap_toLin'_iff (G := Fin 2 ⊕ Fin 2)
    (H := Fin 2 ⊕ Fin 2) _ (Sum.elim (fun _ => 0) fun _ => 1)
    (fun g => Sum.elim ![0, 1] ![0, 1] g + 6) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim ![0, 1] ![0, 1]) 1 _).2 ?_, ?_⟩
  · rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne, hX⟩
        | exact ⟨fun hne => absurd (by decide) hne, hX.neg⟩
  · refine (sub_zero _).trans (.trans ?_ (congrArg Matrix.toLin' hU.symm |>.trans ?_))
    · rw [map_smul, Matrix.toLin'_one]
      rfl
    · rw [map_add, Matrix.toLin'_mul, Matrix.toLin'_mul]
      rfl

/-- Non-example. When both variables have degree `2` the cusp `x² + y³` is not homogeneous of any
degree. -/
theorem not_hasDegree_cusp (k : ℤ) :
    ¬ HasDegree (X false ^ 2 + X true ^ 3 : MvPolynomial Bool ℚ) k := by
  classical
  intro h
  have hne : Finsupp.single true 3 ≠ (Finsupp.single false 2 : Bool →₀ ℕ) := fun e => by
    have := DFunLike.congr_fun e true
    simp at this
  have h0 : MvPolynomial.coeff (Finsupp.single false 2)
      (X false ^ 2 + X true ^ 3 : MvPolynomial Bool ℚ) ≠ 0 := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow, if_pos rfl,
      if_neg hne]
    norm_num
  have h1 : MvPolynomial.coeff (Finsupp.single true 3)
      (X false ^ 2 + X true ^ 3 : MvPolynomial Bool ℚ) ≠ 0 := by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow, if_pos rfl,
      if_neg (Ne.symm hne)]
    norm_num
  have e0 := h h0
  have e1 := h h1
  rw [Finsupp.weight_single] at e0 e1
  simp at e0 e1
  omega

/-- Non-example. When both variables have degree `2`, only the zero module is a graded
factorization of the cusp `x² + y³`, for every `n`: the degrees of the variables matter. -/
theorem GradedFactorization.isEmpty_gen_of_potential_cusp (n : ℕ)
    (M : GradedFactorization Bool n (X false ^ 2 + X true ^ 3)) : IsEmpty M.Gen :=
  ⟨fun g => not_hasDegree_cusp _ (M.hasDegree_potential g)⟩

end weights

section examples

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The degree of `xⁿ`, in the form that the rank one factorization with maps `x` and `xⁿ`
asks for. -/
theorem hasDegree_X_pow_sub (n : ℕ) :
    HasDegree (X () ^ n : MvPolynomial Unit ℚ) (2 * (n + 1) - 2) := by
  have h := hasDegree_X_pow (ι := Unit) () n
  have e : (2 * ((n : ℤ) + 1) - 2) = 2 * n := by ring
  rw [e]
  exact h

/-- Example. The graded factorization `ℚ[x] → ℚ[x]{n - 1} → ℚ[x]` of `xⁿ⁺¹`, with maps `x`
and `xⁿ`. -/
noncomputable def xFactorization (n : ℕ) : GradedFactorization Unit n (X () * X () ^ n) :=
  koszul n (X ()) (X () ^ n) 2 (hasDegree_X ()) (hasDegree_X_pow_sub n)

/-- Example. With the variable in its default degree `2`, the potential `xⁿ⁺¹` has a nonzero
graded factorization for every `n`. -/
theorem GradedFactorization.exists_nonempty_gen_X_pow (n : ℕ) :
    ∃ M : GradedFactorization Unit n (X () * X () ^ n), Nonempty M.Gen :=
  ⟨xFactorization n, ⟨(0 : Fin 2)⟩⟩

/-- The degree of `xⁿ⁺¹`, in the form that the rank one factorization with maps `1` and `xⁿ⁺¹`
asks for. -/
theorem hasDegree_X_pow_succ (n : ℕ) :
    HasDegree (X () ^ (n + 1) : MvPolynomial Unit ℚ) (2 * (n + 1) - 0) := by
  have h := hasDegree_X_pow (ι := Unit) () (n + 1)
  have e : (2 * ((n : ℤ) + 1) - 0) = 2 * ((n + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e]
  exact h

/-- Example. The graded factorization `ℚ[x] → ℚ[x]{n + 1} → ℚ[x]` of `xⁿ⁺¹`, with maps `1`
and `xⁿ⁺¹`. -/
noncomputable def unitFactorization (n : ℕ) : GradedFactorization Unit n (1 * X () ^ (n + 1)) :=
  koszul n 1 (X () ^ (n + 1)) 0 HasDegree.one (hasDegree_X_pow_succ n)

/-- Property. Multiplication by a constant is an endomorphism of every graded factorization. -/
theorem GradedFactorization.smul_id_mem_homs (M : GradedFactorization ι n w) (c : ℚ) :
    (C c : MvPolynomial ι ℚ) • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ GradedFactorization.homs M M := by
  refine ⟨?_, LinearMap.ext fun x => by simp⟩
  intro g h
  have hid := (IsGradedMap.id (b := M.basis) (pb := M.parity) (db := M.deg)
    (wt := fun _ => 2)) g h
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at hid ⊢
  refine ⟨fun hne => by rw [hid.1 hne, mul_zero], ?_⟩
  have := (hasDegree_C (ι := ι) c).mul hid.2
  simpa using this

/-- Non-example. Multiplication by `x` is not an endomorphism of the factorization with maps `x`
and `xⁿ`: it commutes with the differential, but has degree `2`. -/
theorem GradedFactorization.X_smul_id_not_mem_homs (n : ℕ) :
    (X () : MvPolynomial Unit ℚ) • (LinearMap.id :
        (xFactorization n).carrier →ₗ[MvPolynomial Unit ℚ] (xFactorization n).carrier)
      ∉ GradedFactorization.homs (xFactorization n) (xFactorization n) := by
  rintro ⟨hg, -⟩
  have e : ((X () : MvPolynomial Unit ℚ) • (LinearMap.id :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ)))
      = Matrix.toLin' !![X (), 0; 0, X ()] := by
    rw [← Matrix.toLin'_one, ← map_smul]
    congr 1
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
  have hg' : IsGradedMap (xFactorization n).basis (xFactorization n).parity (xFactorization n).deg
      (xFactorization n).basis (xFactorization n).parity (xFactorization n).deg
      (Matrix.toLin' !![X (), 0; 0, X ()]) 0 0 := by
    rw [← e]
    exact hg
  have h := (koszul_isGradedMap_iff n (hasDegree_X ()) (hasDegree_X_pow_sub n) (hasDegree_X ())
    (hasDegree_X_pow_sub n) !![X (), 0; 0, X ()] 0 0).mp hg'
  exact not_hasDegree_X_zero () h.1.2

/-- Example. Multiplication by a variable is a homomorphism `M{2} → M`: a homomorphism has degree
`0`, yet its matrix entries between generators of different degrees may be polynomials of
positive degree. -/
theorem GradedFactorization.X_smul_id_mem_homs_gradingShift (M : GradedFactorization ι n w)
    (i : ι) :
    (X i : MvPolynomial ι ℚ) • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
      ∈ GradedFactorization.homs (M.gradingShift 2) M := by
  refine ⟨?_, LinearMap.ext fun x => ?_⟩
  · intro g h
    have hid := (IsGradedMap.id (b := M.basis) (pb := M.parity) (db := M.deg)
      (wt := fun _ => 2)) g h
    simp only [LinearMap.id_coe, id_eq] at hid
    have hr : M.basis.repr (((X i : MvPolynomial ι ℚ) • (LinearMap.id :
        M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)) (M.basis g)) h
        = X i * M.basis.repr (M.basis g) h := by
      simp
    refine ⟨fun hne => ?_, ?_⟩
    · refine hr.trans ?_
      rw [hid.1 hne, mul_zero]
    · have hd := (hasDegree_X (ι := ι) i).mul hid.2
      have e : (2 : ℤ) + (M.deg g + 0 - M.deg h) = M.deg g + 2 + 0 - M.deg h := by ring
      rw [e] at hd
      exact hr ▸ hd
  · have hx : ∀ y : M.carrier, (X i : MvPolynomial ι ℚ) • M.d y
        = M.d ((X i : MvPolynomial ι ℚ) • y) := fun y => (map_smul M.d _ y).symm
    exact hx x

/-- Non-example. The differential of the factorization with maps `x` and `xⁿ` is not an
endomorphism of it: it commutes with itself and is graded, but reverses parity. -/
theorem GradedFactorization.d_not_mem_homs (n : ℕ) :
    (xFactorization n).d ∉ GradedFactorization.homs (xFactorization n) (xFactorization n) := by
  rintro ⟨hg, -⟩
  have h := (koszul_isGradedMap_iff n (hasDegree_X ()) (hasDegree_X_pow_sub n) (hasDegree_X ())
    (hasDegree_X_pow_sub n) !![0, X () ^ n; X (), 0] 0 0).mp hg
  exact X_ne_zero () (h.2.1.1 (by decide))

/-- Non-example. The projection onto the even part of the factorization with maps `x` and `xⁿ`
is not an endomorphism of it: it preserves parity and degree, but does not commute with the
differential. -/
theorem GradedFactorization.proj_not_mem_homs (n : ℕ) :
    (Matrix.toLin' !![1, 0; 0, 0] :
        (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
      ∉ GradedFactorization.homs (xFactorization n) (xFactorization n) := by
  rintro ⟨-, hc⟩
  have hc' : Matrix.toLin' (!![1, 0; 0, 0] * !![0, X () ^ n; X (), 0] :
      Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ))
      = Matrix.toLin' (!![0, X () ^ n; X (), 0] * !![1, 0; 0, 0]) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact hc
  have h := congrFun (congrFun (Matrix.toLin'.injective hc') 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  exact X_ne_zero () h.symm

/-- Non-example. Interchanging the two generators of the factorization of `x²` with maps `x` and
`x` is not an endomorphism of it: it has degree `0` and commutes with the differential, but reverses
parity. -/
theorem GradedFactorization.swap_not_mem_homs :
    (Matrix.toLin' !![0, 1; 1, 0] :
        (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
      ∉ GradedFactorization.homs (xFactorization 1) (xFactorization 1) := by
  rintro ⟨hg, -⟩
  have h := (koszul_isGradedMap_iff 1 (hasDegree_X ()) (hasDegree_X_pow_sub 1) (hasDegree_X ())
    (hasDegree_X_pow_sub 1) !![0, 1; 1, 0] 0 0).mp hg
  exact one_ne_zero (h.2.1.1 (by decide))

/-- Value. Every endomorphism of the factorization with maps `x` and `xⁿ` is the multiplication
by a rational number. -/
theorem GradedFactorization.end_xFactorization (n : ℕ)
    (f : xFactorization n ⟶ xFactorization n) :
    ∃ c : ℚ, f.1 = (C c : MvPolynomial Unit ℚ) • LinearMap.id := by
  obtain ⟨f, hg, hc⟩ := f
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), f = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' f, (Matrix.toLin'_toMatrix' f).symm⟩
  have hA := (koszul_isGradedMap_iff n (hasDegree_X ()) (hasDegree_X_pow_sub n) (hasDegree_X ())
    (hasDegree_X_pow_sub n) A 0 0).mp hg
  obtain ⟨⟨-, h00⟩, ⟨h10, -⟩, ⟨h01, -⟩, ⟨-, h11⟩⟩ := hA
  have a10 : A 1 0 = 0 := h10 (by decide)
  have a01 : A 0 1 = 0 := h01 (by decide)
  have e11 : ((n : ℤ) + 1 - 2 + 0 - (n + 1 - 2)) = 0 := by ring
  rw [e11] at h11
  have hc' : Matrix.toLin' (A * !![0, X () ^ n; X (), 0])
      = Matrix.toLin' (!![0, X () ^ n; X (), 0] * A) := by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact hc
  have h := congrFun (congrFun (Matrix.toLin'.injective hc') 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, a10,
    add_zero] at h
  have e : A 1 1 = A 0 0 := by
    have hx : (X () : MvPolynomial Unit ℚ) ≠ 0 := X_ne_zero ()
    have : X () * A 1 1 = X () * A 0 0 := by
      rw [mul_comm, h]
    exact mul_left_cancel₀ hx this
  refine ⟨MvPolynomial.constantCoeff (A 0 0), ?_⟩
  rw [← h00.eq_C_of_zero]
  show (Matrix.toLin' A :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
    = A 0 0 • (LinearMap.id :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
  rw [← Matrix.toLin'_one, ← map_smul]
  congr 1
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [a10, a01, e]

/-- Example. The factorization with maps `1` and `xⁿ⁺¹` is contractible: its identity is
homotopic to zero. -/
theorem GradedFactorization.homotopic_id_zero_unitFactorization (n : ℕ) :
    GradedFactorization.Homotopic (𝟙 (unitFactorization n)) 0 := by
  refine ⟨Matrix.toLin' !![0, 1; 0, 0], (koszul_isGradedMap_iff n HasDegree.one
    (hasDegree_X_pow_succ n) HasDegree.one (hasDegree_X_pow_succ n) _ 1 (-(n + 1))).mpr ?_, ?_⟩
  · refine ⟨⟨fun _ => rfl, HasDegree.zero _⟩, ⟨fun h => absurd rfl h, HasDegree.zero _⟩,
      ⟨fun h => absurd rfl h, ?_⟩, ⟨fun _ => rfl, HasDegree.zero _⟩⟩
    have e : ((n : ℤ) + 1 - 0 + -(n + 1)) = 0 := by ring
    show HasDegree (1 : MvPolynomial Unit ℚ) _
    rw [e]
    exact HasDegree.one
  · have key : (LinearMap.id - 0 :
        (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
        = Matrix.toLin' !![0, 1; 0, 0] ∘ₗ Matrix.toLin' !![0, X () ^ (n + 1); 1, 0]
          + Matrix.toLin' !![0, X () ^ (n + 1); 1, 0] ∘ₗ Matrix.toLin' !![0, 1; 0, 0] := by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, sub_zero, ← Matrix.toLin'_one]
      congr 1
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp
    exact key

/-- Non-example. For `n ≥ 1` the factorization with maps `x` and `xⁿ` is not contractible: a
homotopy would have entries of negative degree. -/
theorem GradedFactorization.not_homotopic_id_zero_xFactorization (n : ℕ) (hn : 1 ≤ n) :
    ¬ GradedFactorization.Homotopic (𝟙 (xFactorization n)) 0 := by
  rintro ⟨h, hg, he⟩
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), h = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' h, (Matrix.toLin'_toMatrix' h).symm⟩
  have hA := (koszul_isGradedMap_iff n (hasDegree_X ()) (hasDegree_X_pow_sub n) (hasDegree_X ())
    (hasDegree_X_pow_sub n) A 1 (-(n + 1))).mp hg
  obtain ⟨⟨h00, -⟩, ⟨-, h10⟩, ⟨-, h01⟩, ⟨h11, -⟩⟩ := hA
  have a00 : A 0 0 = 0 := h00 (by decide)
  have a11 : A 1 1 = 0 := h11 (by decide)
  have a10 : A 1 0 = 0 := h10.eq_zero_of_neg (by omega)
  have a01 : A 0 1 = 0 := h01.eq_zero_of_neg (by omega)
  have hA0 : A = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [a00, a01, a10, a11]
  subst hA0
  have he' : (LinearMap.id - 0 :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
      = Matrix.toLin' 0 ∘ₗ Matrix.toLin' !![0, X () ^ n; X (), 0]
        + Matrix.toLin' !![0, X () ^ n; X (), 0] ∘ₗ Matrix.toLin' 0 := he
  have h1 := congrFun (LinearMap.congr_fun he' (Pi.single (0 : Fin 2) 1)) 0
  simp at h1

/-- Property. Homotopy is an equivalence relation on the homomorphisms between two graded
factorizations. -/
theorem GradedFactorization.homotopic_equivalence (M N : GradedFactorization ι n w) :
    Equivalence (GradedFactorization.Homotopic (M := M) (N := N)) :=
  ⟨GradedFactorization.Homotopic.refl, GradedFactorization.Homotopic.symm,
    GradedFactorization.Homotopic.trans⟩

/-- Property. Two homomorphisms of graded factorizations have the same class in the homotopy
category exactly when they are homotopic, and every morphism of the homotopy category between two
factorizations is the class of a homomorphism. -/
theorem toHmfAll_map_eq_iff_and_surjective (M N : GradedFactorization ι n w) :
    (∀ f g : M ⟶ N, (toHmfAll ι n w).map f = (toHmfAll ι n w).map g
        ↔ GradedFactorization.Homotopic f g)
      ∧ ∀ φ : (toHmfAll ι n w).obj M ⟶ (toHmfAll ι n w).obj N,
        ∃ f : M ⟶ N, (toHmfAll ι n w).map f = φ :=
  ⟨toHmfAll_map_eq_iff, fun φ => (toHmfAll ι n w).map_surjective φ⟩

/-- Example. The contractible factorization with maps `1` and `xⁿ⁺¹` is a zero object of the
homotopy category. -/
theorem isZero_toHmfAll_unitFactorization (n : ℕ) :
    Limits.IsZero ((toHmfAll Unit n _).obj (unitFactorization n)) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← CategoryTheory.Functor.map_zero (toHmfAll Unit n _),
    toHmfAll_map_eq_iff]
  exact GradedFactorization.homotopic_id_zero_unitFactorization n

/-- Non-example. For `n ≥ 1` the factorization with maps `x` and `xⁿ` is not a zero object of the
homotopy category. -/
theorem not_isZero_toHmfAll_xFactorization (n : ℕ) (hn : 1 ≤ n) :
    ¬ Limits.IsZero ((toHmfAll Unit n _).obj (xFactorization n)) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← CategoryTheory.Functor.map_zero (toHmfAll Unit n _),
    toHmfAll_map_eq_iff]
  exact GradedFactorization.not_homotopic_id_zero_xFactorization n hn

/-- Value. The homomorphisms from the factorization with maps `x` and `xⁿ` to itself are exactly
the multiplications by rational numbers. -/
theorem GradedFactorization.mem_homs_xFactorization_iff (n : ℕ)
    (f : (xFactorization n).carrier →ₗ[MvPolynomial Unit ℚ] (xFactorization n).carrier) :
    f ∈ GradedFactorization.homs (xFactorization n) (xFactorization n)
      ↔ ∃ c : ℚ, f = (C c : MvPolynomial Unit ℚ) • LinearMap.id :=
  ⟨fun hf => GradedFactorization.end_xFactorization n ⟨f, hf⟩, by
    rintro ⟨c, rfl⟩
    exact GradedFactorization.smul_id_mem_homs _ c⟩

/-- Property. The composite of two homomorphisms of graded factorizations is a homomorphism. -/
theorem GradedFactorization.comp_mem_homs {M N P : GradedFactorization ι n w}
    {f : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier} {g : N.carrier →ₗ[MvPolynomial ι ℚ] P.carrier}
    (hf : f ∈ GradedFactorization.homs M N) (hg : g ∈ GradedFactorization.homs N P) :
    g ∘ₗ f ∈ GradedFactorization.homs M P :=
  ⟨by simpa using hf.1.comp hg.1, by
    rw [LinearMap.comp_assoc, hf.2, ← LinearMap.comp_assoc, hg.2, LinearMap.comp_assoc]⟩

/-- Property. A graded factorization is a zero object of the homotopy category exactly when it is
contractible: its identity is homotopic to zero. -/
theorem isZero_toHmfAll_obj_iff (M : GradedFactorization ι n w) :
    Limits.IsZero ((toHmfAll ι n w).obj M) ↔ GradedFactorization.Homotopic (𝟙 M) 0 := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← CategoryTheory.Functor.map_zero (toHmfAll ι n w), toHmfAll_map_eq_iff]

/-- Property. Two graded factorizations are isomorphic in the homotopy category exactly when they
are homotopy equivalent. -/
theorem nonempty_iso_toHmfAll_obj_iff (M N : GradedFactorization ι n w) :
    Nonempty ((toHmfAll ι n w).obj M ≅ (toHmfAll ι n w).obj N) ↔
      ∃ (f : M ⟶ N) (g : N ⟶ M), GradedFactorization.Homotopic (f ≫ g) (𝟙 M) ∧
        GradedFactorization.Homotopic (g ≫ f) (𝟙 N) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := (toHmfAll ι n w).map_surjective e.hom
    obtain ⟨g, hg⟩ := (toHmfAll ι n w).map_surjective e.inv
    refine ⟨f, g, ?_, ?_⟩
    · rw [← toHmfAll_map_eq_iff, CategoryTheory.Functor.map_comp, hf, hg, e.hom_inv_id,
        CategoryTheory.Functor.map_id]
    · rw [← toHmfAll_map_eq_iff, CategoryTheory.Functor.map_comp, hf, hg, e.inv_hom_id,
        CategoryTheory.Functor.map_id]
  · rintro ⟨f, g, h1, h2⟩
    exact ⟨⟨(toHmfAll ι n w).map f, (toHmfAll ι n w).map g,
      by rw [← CategoryTheory.Functor.map_comp, (toHmfAll_map_eq_iff _ _).mpr h1,
        CategoryTheory.Functor.map_id],
      by rw [← CategoryTheory.Functor.map_comp, (toHmfAll_map_eq_iff _ _).mpr h2,
        CategoryTheory.Functor.map_id]⟩⟩

/-- Non-example. The functor to the homotopy category is not faithful: the identity of the
factorization with maps `1` and `xⁿ⁺¹` is not the zero homomorphism, but has the same class. -/
theorem exists_ne_toHmfAll_map_eq (n : ℕ) :
    (𝟙 (unitFactorization n) : unitFactorization n ⟶ unitFactorization n) ≠ 0 ∧
      (toHmfAll Unit n _).map (𝟙 (unitFactorization n)) = (toHmfAll Unit n _).map 0 := by
  refine ⟨fun h => ?_, (toHmfAll_map_eq_iff _ _).mpr
    (GradedFactorization.homotopic_id_zero_unitFactorization n)⟩
  have h1 : (LinearMap.id :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ)) = 0 :=
    congrArg Subtype.val h
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single (0 : Fin 2) 1)) 0
  simp at h2

/-- Property. For `n ≥ 1` homotopic endomorphisms of the factorization with maps `x` and `xⁿ` are
equal, a homotopy having entries of negative degree: the functor to the homotopy category is
injective on these endomorphisms. -/
theorem toHmfAll_map_injective_xFactorization (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective ((toHmfAll Unit n _).map :
      (xFactorization n ⟶ xFactorization n) → _) := by
  intro f g hfg
  obtain ⟨h, hg, he⟩ := (toHmfAll_map_eq_iff f g).mp hfg
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ), h = Matrix.toLin' A :=
    ⟨LinearMap.toMatrix' h, (Matrix.toLin'_toMatrix' h).symm⟩
  have hA := (koszul_isGradedMap_iff n (hasDegree_X ()) (hasDegree_X_pow_sub n) (hasDegree_X ())
    (hasDegree_X_pow_sub n) A 1 (-(n + 1))).mp hg
  obtain ⟨⟨h00, -⟩, ⟨-, h10⟩, ⟨-, h01⟩, ⟨h11, -⟩⟩ := hA
  have hA0 : A = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [h00 (by decide), h11 (by decide), h10.eq_zero_of_neg (by omega),
        h01.eq_zero_of_neg (by omega)]
  subst hA0
  have key : Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ))
        ∘ₗ Matrix.toLin' !![0, X () ^ n; X (), 0]
      + Matrix.toLin' !![0, X () ^ n; X (), 0]
        ∘ₗ Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℚ)) = 0 := by
    simp
  exact Subtype.ext (sub_eq_zero.mp (he.trans key))

/-- Value. For `n ≥ 1` the endomorphisms of the factorization with maps `x` and `xⁿ` in the
homotopy category are the classes of the multiplications by rational numbers, one for each
rational number. -/
theorem existsUnique_end_toHmfAll_xFactorization (n : ℕ) (hn : 1 ≤ n)
    (φ : (toHmfAll Unit n _).obj (xFactorization n) ⟶
      (toHmfAll Unit n _).obj (xFactorization n)) :
    ∃! c : ℚ, φ = (toHmfAll Unit n _).map
      ⟨(C c : MvPolynomial Unit ℚ) • LinearMap.id, GradedFactorization.smul_id_mem_homs _ c⟩ := by
  obtain ⟨f, rfl⟩ := (toHmfAll Unit n _).map_surjective φ
  obtain ⟨c, hc⟩ := GradedFactorization.end_xFactorization n f
  refine ⟨c, congrArg _ (Subtype.ext hc), fun c' hc' => ?_⟩
  have h1 : (C c : MvPolynomial Unit ℚ) • (LinearMap.id :
      (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
      = (C c' : MvPolynomial Unit ℚ) • LinearMap.id :=
    hc ▸ congrArg Subtype.val (toHmfAll_map_injective_xFactorization n hn hc')
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single (0 : Fin 2) 1)) 0
  simpa using h2.symm

/-- Value. Multiplication by `x`, a homomorphism from the grading shift by `2` of the
factorization with maps `x` and `xⁿ` to that factorization, is zero in the homotopy category. -/
theorem toHmfAll_map_X_smul_id_xFactorization (n : ℕ) :
    (toHmfAll Unit n _).map (⟨(X () : MvPolynomial Unit ℚ) • LinearMap.id,
      GradedFactorization.X_smul_id_mem_homs_gradingShift (xFactorization n) ()⟩ :
        (xFactorization n).gradingShift 2 ⟶ xFactorization n) = 0 := by
  rw [← CategoryTheory.Functor.map_zero (toHmfAll Unit n _), toHmfAll_map_eq_iff]
  refine ⟨Matrix.toLin' !![0, 1; 0, 0], (isGradedMap_toLin'_iff (G := Fin 2) (H := Fin 2) _
    (fun g => if g = 0 then 0 else 1) (fun g => (if g = 0 then 0 else (n : ℤ) + 1 - 2) + 2)
    (fun g => if g = 0 then 0 else 1) (fun g => if g = 0 then 0 else (n : ℤ) + 1 - 2) 1
    (-(n + 1))).mpr ?_, ?_⟩
  · intro g h
    fin_cases g <;> fin_cases h
    · simp [HasDegree.zero]
    · simp [HasDegree.zero]
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      have e : ((n : ℤ) + 1 - 2 + 2 + -(n + 1) - 0) = 0 := by ring
      simpa [e] using HasDegree.one (ι := Unit)
    · simp [HasDegree.zero]
  · have key : ((X () : MvPolynomial Unit ℚ) • LinearMap.id - 0 :
        (Fin 2 → MvPolynomial Unit ℚ) →ₗ[MvPolynomial Unit ℚ] (Fin 2 → MvPolynomial Unit ℚ))
        = Matrix.toLin' !![0, 1; 0, 0] ∘ₗ Matrix.toLin' !![0, X () ^ n; X (), 0]
          + Matrix.toLin' !![0, X () ^ n; X (), 0] ∘ₗ Matrix.toLin' !![0, 1; 0, 0] := by
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, sub_zero, ← Matrix.toLin'_one,
        ← map_smul]
      congr 1
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp
    exact key

end examples

/-- Property. When `x` divides the differential of a graded factorization, all factorizations of
finite rank isomorphic to it in the homotopy category tell that it has finite rank too. -/
theorem finite_gen_of_iso_toHmfAll {n : ℕ} {w : MvPolynomial Unit ℚ}
    (M N : GradedFactorization Unit n w) (hM : ∀ m, ∃ m', M.d m = (X () : MvPolynomial Unit ℚ) • m')
    (e : (toHmfAll Unit n w).obj M ≅ (toHmfAll Unit n w).obj N) [Finite N.Gen] : Finite M.Gen := by
  classical
  obtain ⟨f, hf⟩ := (toHmfAll Unit n w).map_surjective e.hom
  obtain ⟨g, hg⟩ := (toHmfAll Unit n w).map_surjective e.inv
  obtain ⟨h, -, hh⟩ := (toHmfAll_map_eq_iff (f ≫ g) (𝟙 M)).1 (by
    rw [CategoryTheory.Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id])
  let π : M.carrier →+ (M.Gen →₀ ℚ) :=
    (Finsupp.mapRange.addMonoidHom (constantCoeff : MvPolynomial Unit ℚ →+* ℚ).toAddMonoidHom).comp
      M.basis.repr.toAddEquiv.toAddMonoidHom
  have hπ (p : MvPolynomial Unit ℚ) (m) : π (p • m) = constantCoeff p • π m :=
    Finsupp.ext fun j => by simp [π]
  have key (m) : π (g.1 (f.1 m)) = π m := by
    obtain ⟨m₁, h₁⟩ := hM m
    obtain ⟨m₂, h₂⟩ := hM (h m)
    have h3 : g.1 (f.1 m) - m = (X () : MvPolynomial Unit ℚ) • (h m₁ + m₂) := by
      have h4 := LinearMap.congr_fun hh m
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h₁, h₂, map_smul,
        ← smul_add] at h4
      exact h4
    rw [← sub_eq_zero, ← map_sub, h3, hπ, constantCoeff_X, zero_smul]
  let W : Submodule ℚ (M.Gen →₀ ℚ) := Submodule.span ℚ (Set.range fun i => π (g.1 (N.basis i)))
  have hW : W = ⊤ := by
    rw [← Finsupp.basisSingleOne.span_eq, eq_comm]
    refine le_antisymm (Submodule.span_le.2 ?_) (by rw [Module.Basis.span_eq]; exact le_top)
    rintro _ ⟨k, rfl⟩
    have h1 : π (M.basis k) = Finsupp.single k 1 := Finsupp.ext fun j => by
      simp [π, Finsupp.single_apply, apply_ite]
    rw [Finsupp.coe_basisSingleOne, SetLike.mem_coe]
    change Finsupp.single k 1 ∈ W
    rw [← h1, ← key, ← N.basis.linearCombination_repr (f.1 (M.basis k)),
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hπ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite ℚ (M.Gen →₀ ℚ) := ⟨hW ▸ Submodule.fg_span (Set.finite_range _)⟩
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := M.Gen))

/-- Example. A graded factorization of `x²` of infinite rank, the direct sum of countably many
copies of `ℚ[x] → ℚ[x] → ℚ[x]` with maps `x` and `x`. -/
noncomputable def countableFactorization : GradedFactorization Unit 1 (X () * X ()) where
  carrier := ℕ × ZMod 2 →₀ MvPolynomial Unit ℚ
  Gen := ℕ × ZMod 2
  basis := Finsupp.basisSingleOne
  parity := Prod.snd
  deg _ := 0
  d := (X () : MvPolynomial Unit ℚ) • Finsupp.lmapDomain (MvPolynomial Unit ℚ)
    (MvPolynomial Unit ℚ) fun g : ℕ × ZMod 2 => (g.1, g.2 + 1)
  d_graded g h := by
    classical
    simp only [Finsupp.coe_basisSingleOne, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [show Finsupp.basisSingleOne.repr (Finsupp.single (g.1, g.2 + 1) 1) h =
      if (g.1, g.2 + 1) = h then (1 : MvPolynomial Unit ℚ) else 0 from Finsupp.single_apply]
    split_ifs with e
    · exact ⟨fun hne => absurd (congrArg Prod.snd e).symm hne, by simpa using hasDegree_X ()⟩
    · exact ⟨fun _ => mul_zero _, by simpa using HasDegree.zero _⟩
  d_sq m := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    convert Finsupp.mapDomain_id using 2
    exact funext fun g => Prod.ext rfl (by simp [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl])

/-- Property. Graded factorizations may have infinite rank: in the homotopy category one of
infinite rank is isomorphic to none of finite rank. -/
theorem exists_infinite_gen :
    ∃ M : GradedFactorization Unit 1 (X () * X ()), ∀ N : GradedFactorization Unit 1 (X () * X ()),
      Nonempty ((toHmfAll Unit 1 _).obj M ≅ (toHmfAll Unit 1 _).obj N) → Infinite N.Gen :=
  ⟨countableFactorization, fun N ⟨e⟩ => not_finite_iff_infinite.1 fun _ =>
    (inferInstance : Infinite (ℕ × ZMod 2)).not_finite
      (finite_gen_of_iso_toHmfAll countableFactorization N (fun _ => ⟨_, rfl⟩) e)⟩

end MatrixFactorization
