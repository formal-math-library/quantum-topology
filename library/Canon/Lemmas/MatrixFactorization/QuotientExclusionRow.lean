import Canon.Lemmas.MatrixFactorization.RowExclusion
import Canon.Lemmas.MatrixFactorization.MatrixForm

/-!
# Exclusion of a variable through a shifted row, and its naturality in the row

The maps of the exclusion of a variable through a Koszul row `{a, b}` with a free quotient by
`b` (`MatRep.Division.exclusionLinearMap` and its section) are graded for the row with its own
grading.  The rows of the complexes of crossings carry grading shifts, and the maps between them
are diagonal maps `(u, v) : {a, b}{j} → {a', b'}{j'}` of degree `0` only for the shifted
gradings.  Here the exclusion is regraded: for the row `{a, b}{j}` it lands in the base change
along the representation with its degrees raised by `j`, and it is natural in the row: a
diagonal map `(u, v)` of rows induces the homomorphism of the base changes given by the matrix
of the multiplication by `u` between the two quotients.

## Main definitions and results

* `MatrixFactorization.MatRep.Division.exclusionHomShift`, `exclusionInvShift`,
  `exclusionIsoShift`: the exclusion through a shifted row, its homotopy inverse, and the
  isomorphism in the homotopy category.
* `MatrixFactorization.MatRep.Division.exclusionHomShift_naturality`: naturality in the graded
  factorization.
* `MatrixFactorization.MatRep.Division.exclusionHomShift_koszulHom`: naturality in the row.
-/

open CategoryTheory Matrix

open scoped TensorProduct

namespace MatrixFactorization

variable {ι κ : Type}

/-- A graded map stays graded, of the same parity shift and degree, when the degrees of the two
bases are raised by the same integer. -/
theorem IsGradedMap.of_deg_eq {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db db' : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc dc' : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hf : IsGradedMap b pb db c pc dc f ε k) (j : ℤ) (hb : ∀ g, db' g = db g + j)
    (hc : ∀ h, dc' h = dc h + j) : IsGradedMap b pb db' c pc dc' f ε k := by
  intro g h
  refine ⟨(hf g h).1, ?_⟩
  have e : db' g + k - dc' h = db g + k - dc h := by
    rw [hb, hc]
    ring
  rw [e]
  exact (hf g h).2

namespace MatRep

variable {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ}

namespace Division

variable {f : κ → ι} {ρ : MatRep ι κ w₁ w} {b : MvPolynomial ι ℚ} (D : ρ.Division f b)
  {n : ℕ} {k : ℤ} {a u : MvPolynomial ι ℚ} (hf : Function.Injective f) (ha : HasDegree a k)
  (hb : HasDegree b (2 * (n + 1) - k)) (hab : a * b = u)
  (h : w₁ + u = MvPolynomial.rename f w) (j : ℤ) (M : GradedFactorization ι n w₁)

/-- The exclusion of a variable through a shifted row `{a, b}{j}` with a free quotient by `b`,
as a homomorphism of graded factorizations: the map `m ⊗ e₀ ↦ m mod b`, `m ⊗ e₁ ↦ 0` from
`M ⊗ {a, b}{j}`, regarded over the polynomial ring in the variables `κ`, to the base change of
`M` along the representation on the quotient by `b`, with its degrees raised by `j`. -/
noncomputable def exclusionHomShift :
    ((M.tensor (((koszul n a b k ha hb).ofEq hab).gradingShift j)).ofEq h).restrict f hf ⟶
      M.matBaseChange (ρ.degShift j) :=
  ⟨D.exclusionLinearMap M,
    (D.isGradedMap_exclusionLinearMap hf M (k := k)).of_deg_eq j
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring)
      (fun x => by
        show M.deg x.1 + (ρ.deg x.2 + j) = M.deg x.1 + ρ.deg x.2 + j
        ring),
    LinearMap.ext fun t => D.exclusionFun_d M a t⟩

/-- The homotopy inverse of the exclusion through a shifted row. -/
noncomputable def exclusionInvShift :
    M.matBaseChange (ρ.degShift j) ⟶
      ((M.tensor (((koszul n a b k ha hb).ofEq hab).gradingShift j)).ofEq h).restrict f hf :=
  ⟨D.exclusionSectionLinearMap M,
    (D.isGradedMap_exclusionSectionLinearMap hf ha hb (hab ▸ h) M).of_deg_eq j
      (fun x => by
        show M.deg x.1 + (ρ.deg x.2 + j) = M.deg x.1 + ρ.deg x.2 + j
        ring)
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring),
    LinearMap.ext fun y => (D.d_exclusionSection M a (hab ▸ h) y).symm⟩

/-- The homotopy inverse of the exclusion through a shifted row is a section of it. -/
theorem exclusionInvShift_comp_exclusionHomShift :
    D.exclusionInvShift hf ha hb hab h j M ≫ D.exclusionHomShift hf ha hb hab h j M = 𝟙 _ :=
  Subtype.ext (LinearMap.ext fun y => D.exclusionFun_exclusionSection M y)

/-- The exclusion through a shifted row followed by its homotopy inverse is homotopic to the
identity. -/
theorem homotopic_id_exclusionHomShift_comp_exclusionInvShift :
    GradedFactorization.Homotopic (𝟙 _)
      (D.exclusionHomShift hf ha hb hab h j M ≫ D.exclusionInvShift hf ha hb hab h j M) :=
  ⟨D.exclusionHomotopyLinearMap M,
    (D.isGradedMap_exclusionHomotopyLinearMap hf ha hb (hab ▸ h) M).of_deg_eq j
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring)
      (fun x => by
        show M.deg x.1.1 + ((if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k) + j)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ)
          = M.deg x.1.1 + (if x.1.2 = 0 then 0 else (n : ℤ) + 1 - k)
            + 2 * ((Finsupp.degree x.2 : ℕ) : ℤ) + j
        ring),
    LinearMap.ext fun t => D.exclusionHomotopy_d_add M a t⟩

/-- **Exclusion of a variable through a shifted row with a free quotient**: `M ⊗ {a, b}{j}`,
regarded over the polynomial ring in the variables `κ`, is isomorphic in the homotopy category
to the base change of `M` along the representation on the quotient by `b`, with its degrees
raised by `j`. -/
noncomputable def exclusionIsoShift :
    (toHmfAll κ n w).obj
        (((M.tensor (((koszul n a b k ha hb).ofEq hab).gradingShift j)).ofEq h).restrict f hf) ≅
      (toHmfAll κ n w).obj (M.matBaseChange (ρ.degShift j)) where
  hom := (toHmfAll κ n w).map (D.exclusionHomShift hf ha hb hab h j M)
  inv := (toHmfAll κ n w).map (D.exclusionInvShift hf ha hb hab h j M)
  hom_inv_id := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id, toHmfAll_map_eq_iff]
    exact (D.homotopic_id_exclusionHomShift_comp_exclusionInvShift hf ha hb hab h j M).symm
  inv_hom_id := by
    rw [← CategoryTheory.Functor.map_comp, exclusionInvShift_comp_exclusionHomShift,
      CategoryTheory.Functor.map_id]

/-- The exclusion through a shifted row is natural in the factorization `M`. -/
theorem exclusionHomShift_naturality {M M' : GradedFactorization ι n w₁} (φ : M ⟶ M') :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap φ
          (𝟙 (((koszul n a b k ha hb).ofEq hab).gradingShift j))))
        ≫ D.exclusionHomShift hf ha hb hab h j M'
      = D.exclusionHomShift hf ha hb hab h j M
        ≫ GradedFactorization.matBaseChangeMap (ρ.degShift j) φ := by
  have key : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
      D.exclusionFun M' (TensorProduct.map φ.1 LinearMap.id t)
        = ρ.mapLinear M.basis M'.basis φ.1 (D.exclusionFun M t) :=
    fun t => by
      rw [exclusionFun, koszulComponent_map, exclusionFun, MatRep.mapLinear_tmul]
  exact Subtype.ext (LinearMap.ext fun t => key t)

end Division

end MatRep

namespace MatRep.Division

variable {w₁ : MvPolynomial ι ℚ} {w : MvPolynomial κ ℚ} {f : κ → ι} {ρ ρ' : MatRep ι κ w₁ w}
  {b b' : MvPolynomial ι ℚ} (D : ρ.Division f b) (D' : ρ'.Division f b') {n : ℕ} {k k' : ℤ}
  {a a' u : MvPolynomial ι ℚ} (hf : Function.Injective f) (ha : HasDegree a k)
  (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
  (hb' : HasDegree b' (2 * (n + 1) - k')) (hab : a * b = u) (hab' : a' * b' = u)
  (h : w₁ + u = MvPolynomial.rename f w) (j j' : ℤ)

/-- **The exclusion through a row is natural in the row.**  A diagonal map
`(p, q) : {a, b}{j} → {a', b'}{j'}` of Koszul rows induces, on the base changes along the
representations on the quotients by `b` and by `b'`, the homomorphism given by a matrix `Φ`
that intertwines the two representations and takes the class of `1` to the class of `p`: the
matrix of the multiplication by `p` from the quotient by `b` to the quotient by `b'`. -/
theorem exclusionHomShift_koszulHom (p q : MvPolynomial ι ℚ) (hp : HasDegree p (j - j'))
    (hq : HasDegree q (j - j' + (k' - k))) (h₁ : a * q = p * a') (h₂ : b * p = q * b')
    (Φ : ρ.degShift j ⟶ ρ'.degShift j') (hΦ : Φ.1 *ᵥ D.one = ρ'.toAlgHom p *ᵥ D'.one)
    (M : GradedFactorization ι n w₁) :
    (restrictFunctor f hf n w).map ((ofEqFunctor h).map
        (GradedFactorization.tensorMap (𝟙 M)
          (koszulHom n ha hb ha' hb' hab hab' j j' p q hp hq h₁ h₂)))
        ≫ D'.exclusionHomShift hf ha' hb' hab' h j' M
      = D.exclusionHomShift hf ha hb hab h j M ≫ matBaseChangeHom Φ M := by
  have key : ∀ t : M.carrier ⊗[MvPolynomial ι ℚ] (Fin 2 → MvPolynomial ι ℚ),
      D'.exclusionFun M (TensorProduct.map LinearMap.id (Matrix.toLin' !![p, 0; 0, q]) t)
        = Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (D.exclusionFun M t) :=
    fun t => by
      rw [exclusionFun, koszulComponent_map_of_apply (toLin'_diagonal_two_apply p q) 0,
        Matrix.cons_val_zero, MatRep.tmul_smul, ← hΦ, exclusionFun]
      exact (MatRep.mapRange_mulVecLin_tmul Φ M.basis _ D.one).symm
  exact Subtype.ext (LinearMap.ext fun t => key t)

end MatRep.Division

end MatrixFactorization
