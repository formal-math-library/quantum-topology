import Canon.Lemmas.MatrixFactorization.MatrixBaseChange
import Canon.Lemmas.MatrixFactorization.MatrixForm
import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.MatrixFactorization.OfMatrix
import Canon.MatrixFactorization.Koszul

/-!
# The base change of a Koszul factorization of rank one, as a pair of matrices

The base change along a graded matrix representation `ρ` of a Koszul factorization `{a, b}` of
rank one, with its grading shifted, is the factorization given by the two matrices `ρ(a)` and
`ρ(b)`: `MatrixFactorization.matBaseChangeKoszulRowIso`, whose underlying map
`MatrixFactorization.koszulCoordinates` puts the even component of an element before its odd
component.  Under these isomorphisms

* the base change of the homomorphism `{a, b} → {a', b'}` that multiplies the two basis elements
  by `u` and by `v` is the homomorphism given by the matrices `ρ(u)` and `ρ(v)`
  (`MatrixFactorization.matBaseChangeMap_koszulHom_comp_matBaseChangeKoszulRowIso_hom`);
* the homomorphism given by a matrix `Θ` that intertwines two representations is the
  homomorphism given by `Θ` on the even and on the odd part
  (`MatrixFactorization.matBaseChangeHom_comp_matBaseChangeKoszulRowIso_hom`).

So a square of Koszul factorizations of rank one and diagonal maps, seen over a smaller
polynomial ring through a representation, becomes a square of factorizations and maps given by
matrices.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

/-- The bijection between the basis of the base change of a Koszul factorization of rank one and
the basis of the factorization given by the two matrices of its entries: the even generator
gives the first summand and the odd generator the second. -/
def koszulGenEquiv (C : Type) : Fin 2 × C ≃ C ⊕ C where
  toFun x := if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun := Sum.elim (fun c => (0, c)) (fun c => (1, c))
  left_inv := by
    rintro ⟨g, c⟩
    fin_cases g <;> rfl
  right_inv := by
    rintro (c | c) <;> rfl

/-- The coordinates of an element of the base change of a Koszul factorization of rank one: its
even component followed by its odd component. -/
noncomputable def koszulCoordinates (C : Type) :
    (Fin 2 →₀ (C → MvPolynomial κ ℚ)) →ₗ[MvPolynomial κ ℚ] (C ⊕ C → MvPolynomial κ ℚ) where
  toFun x := Sum.elim (x 0) (x 1)
  map_add' x y := by
    funext c
    rcases c with c | c <;> rfl
  map_smul' r x := by
    funext c
    rcases c with c | c <;> rfl

/-- The coordinates of an element. -/
theorem koszulCoordinates_apply (C : Type) (x : Fin 2 →₀ (C → MvPolynomial κ ℚ)) :
    koszulCoordinates C x = Sum.elim (x 0) (x 1) :=
  rfl

variable {w₁ : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}

/-- The coordinates of a basis element of the base change of a Koszul factorization. -/
theorem koszulCoordinates_basis (ρ : MatRep ι κ w₁ w') (g : Fin 2) (c : ρ.C) :
    koszulCoordinates ρ.C (ρ.basis (Fin 2) (g, c))
      = Pi.basisFun (MvPolynomial κ ℚ) (ρ.C ⊕ ρ.C) (koszulGenEquiv ρ.C (g, c)) := by
  rw [MatRep.basis_apply, koszulCoordinates_apply, Pi.basisFun_apply]
  fin_cases g
  · show Sum.elim ((Finsupp.single (0 : Fin 2) (Pi.single c (1 : MvPolynomial κ ℚ))) 0)
      ((Finsupp.single (0 : Fin 2) (Pi.single c (1 : MvPolynomial κ ℚ))) 1)
        = Pi.single (Sum.inl c) 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
    exact Sum.elim_single_zero c 1
  · show Sum.elim ((Finsupp.single (1 : Fin 2) (Pi.single c (1 : MvPolynomial κ ℚ))) 0)
      ((Finsupp.single (1 : Fin 2) (Pi.single c (1 : MvPolynomial κ ℚ))) 1)
        = Pi.single (Sum.inr c) 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
    exact Sum.elim_zero_single c 1

/-- In coordinates, the map induced along a matrix representation `ρ` by the map of a matrix
with two rows and two columns has the four blocks that represent its entries. -/
theorem koszulCoordinates_mapLinear (ρ : MatRep ι κ w₁ w') (p q r s : MvPolynomial ι ℚ)
    (x : Fin 2 →₀ (ρ.C → MvPolynomial κ ℚ)) :
    koszulCoordinates ρ.C (ρ.mapLinear (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) (Matrix.toLin' !![p, q; r, s]) x)
      = Matrix.toLin' (Matrix.fromBlocks (ρ.toAlgHom p) (ρ.toAlgHom q) (ρ.toAlgHom r)
          (ρ.toAlgHom s)) (koszulCoordinates ρ.C x) := by
  have key : koszulCoordinates ρ.C ∘ₗ ρ.mapLinear (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) (Matrix.toLin' !![p, q; r, s])
      = Matrix.toLin' (Matrix.fromBlocks (ρ.toAlgHom p) (ρ.toAlgHom q) (ρ.toAlgHom r)
          (ρ.toAlgHom s)) ∘ₗ koszulCoordinates ρ.C := by
    refine (ρ.basis (Fin 2)).ext ?_
    rintro ⟨g, c⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulCoordinates_basis, Pi.basisFun_apply,
      Matrix.toLin'_apply, Matrix.mulVec_single_one, MatRep.basis_apply,
      MatRep.mapLinear_single, koszulCoordinates_apply]
    funext t
    simp only [MatRep.tmul_apply, Pi.basisFun_repr, Pi.basisFun_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.col_apply]
    fin_cases g <;> rcases t with t | t <;>
      simp [koszulGenEquiv, Matrix.col_apply]
  exact LinearMap.congr_fun key x

open GradedFactorization

/-- The base change along a matrix representation `ρ` of the Koszul factorization `{a, b}` of
rank one, with its grading shifted by `j`, is the factorization given by the matrices `ρ(a)`
and `ρ(b)`. -/
noncomputable def matBaseChangeKoszulRowIso (ρ : MatRep ι κ w₁ w') {a b : MvPolynomial ι ℚ}
    {k : ℤ} (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (h : a * b = w₁) (j : ℤ) :
    (((koszul n a b k ha hb).ofEq h).gradingShift j).matBaseChange ρ
      ≅ ofMatrix (n := n) (w := w') (fun c => ρ.deg c + j) (fun c => ρ.deg c + j + (n + 1 - k))
        (ρ.toAlgHom a) (ρ.toAlgHom b)
        (fun i c => (ρ.isGradedMatrix ha i c).congr (by ring))
        (fun i c => (ρ.isGradedMatrix hb i c).congr (by ring))
        ((ρ.commute b a).eq.trans ((map_mul _ _ _).symm.trans (h ▸ ρ.map_potential)))
        ((map_mul _ _ _).symm.trans (h ▸ ρ.map_potential)) :=
  isoOfBasisEquiv (koszulCoordinates ρ.C) (koszulGenEquiv ρ.C)
    (fun x => koszulCoordinates_basis ρ x.1 x.2)
    (by
      rintro ⟨(g : Fin 2), c⟩
      fin_cases g <;> rfl)
    (by
      rintro ⟨(g : Fin 2), c⟩
      fin_cases g
      · show ρ.deg c + j = 0 + j + ρ.deg c
        ring
      · show ρ.deg c + j + (n + 1 - k) = (n + 1 - k) + j + ρ.deg c
        ring)
    (fun x => (koszulCoordinates_mapLinear ρ 0 b a 0 x).trans (by rw [map_zero]; rfl))

/-- Under the isomorphisms with the factorizations given by matrices, the base change of the
homomorphism `{a, b} → {a', b'}` that multiplies the basis elements by `u` and by `v` is the
homomorphism given by the matrices `ρ(u)` and `ρ(v)`. -/
theorem matBaseChangeMap_koszulHom_comp_matBaseChangeKoszulRowIso_hom (ρ : MatRep ι κ w₁ w')
    {a b a' b' : MvPolynomial ι ℚ} {k k' : ℤ}
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) (h : a * b = w₁) (h' : a' * b' = w₁) (j j' : ℤ)
    (u v : MvPolynomial ι ℚ) (hu : HasDegree u (j - j')) (hv : HasDegree v (j - j' + (k' - k)))
    (h₁ : a * v = u * a') (h₂ : b * u = v * b') :
    matBaseChangeMap ρ (koszulHom n ha hb ha' hb' h h' j j' u v hu hv h₁ h₂)
        ≫ (matBaseChangeKoszulRowIso ρ ha' hb' h' j').hom
      = (matBaseChangeKoszulRowIso ρ ha hb h j).hom
        ≫ homOfMatrix (ρ.toAlgHom u) (ρ.toAlgHom v)
          (fun i c => (ρ.isGradedMatrix hu i c).congr (by ring))
          (fun i c => (ρ.isGradedMatrix hv i c).congr (by ring))
          (by rw [← map_mul, ← map_mul, mul_comm, h₁, mul_comm])
          (by rw [← map_mul, ← map_mul, mul_comm, h₂, mul_comm]) :=
  hom_ext_apply fun x => (koszulCoordinates_mapLinear ρ u 0 0 v x).trans (by rw [map_zero]; rfl)

/-- Under the isomorphisms with the factorizations given by matrices, the homomorphism between
the base changes of a Koszul factorization of rank one given by an intertwining matrix is the
homomorphism given by that matrix on the even and on the odd part. -/
theorem matBaseChangeHom_comp_matBaseChangeKoszulRowIso_hom {ρ ρ' : MatRep ι κ w₁ w'}
    (Θ : ρ ⟶ ρ') {a b : MvPolynomial ι ℚ} {k : ℤ} (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (h : a * b = w₁) (j : ℤ) :
    matBaseChangeHom Θ (((koszul n a b k ha hb).ofEq h).gradingShift j)
        ≫ (matBaseChangeKoszulRowIso ρ' ha hb h j).hom
      = (matBaseChangeKoszulRowIso ρ ha hb h j).hom
        ≫ homOfMatrix Θ.1 Θ.1
          (fun i c => (Θ.2.1 i c).congr (by ring))
          (fun i c => (Θ.2.1 i c).congr (by ring))
          (MatRep.Hom.comm Θ a) (MatRep.Hom.comm Θ b) := by
  have key : ∀ y : Fin 2 →₀ (ρ.C → MvPolynomial κ ℚ),
      koszulCoordinates ρ'.C (Finsupp.mapRange.linearMap (Matrix.mulVecLin Θ.1) y)
        = Matrix.toLin' (Matrix.fromBlocks Θ.1 0 0 Θ.1) (koszulCoordinates ρ.C y) := by
    intro y
    rw [Matrix.toLin'_apply, koszulCoordinates_apply, koszulCoordinates_apply,
      Matrix.fromBlocks_mulVec]
    funext t
    rcases t with t | t <;> simp
  exact hom_ext_apply fun x => key x

end MatrixFactorization
