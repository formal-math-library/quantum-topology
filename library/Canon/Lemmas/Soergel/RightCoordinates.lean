import Canon.Lemmas.Soergel.RightFreeTensor

/-!
# Right coordinates of complexes of graded bimodules

A complex of graded bimodules over `R = k[x_1, …, x_n]` that is free of finite rank as a right
module can be written in coordinates: its elements become vectors of polynomials, the right
multiplication by `x_p` becomes the multiplication of every coordinate by `x_p`, and every map
that commutes with the right multiplications becomes a matrix of polynomials.  The left
multiplications and the differential are such maps, so a complex with right coordinates is the
same thing as a family of commuting matrices (the left multiplications) together with a matrix
of square zero that commutes with them (the differential), and the bimodule maps between two such
complexes are the matrices that intertwine the left multiplications.

## Main definitions

* `Soergel.BimoduleComplex.RCoords T C`: coordinates of `T` indexed by `C`, each coordinate with
  an internal and a homological degree.
* `Soergel.BimoduleComplex.RCoords.matOf`: the matrix of a linear map in coordinates.
* `Soergel.BimoduleComplex.RCoords.leftMat`, `Soergel.BimoduleComplex.RCoords.diffMat`: the
  matrices of the left multiplication by a variable and of the differential.

## Main results

* `Soergel.BimoduleComplex.RCoords.equiv_apply_eq_mulVec`: a map that commutes with the right
  multiplications acts on coordinates through its matrix.
* `Soergel.BimoduleComplex.RCoords.matOf_comp`: the matrix of a composite is the product of the
  matrices.
* `Soergel.BimoduleComplex.RCoords.matOf_apply_mem`, `matOf_apply_eq_zero`: the entries of the
  matrix of a homogeneous map are homogeneous, and vanish off the homological degree of the map.
-/

noncomputable section

open MvPolynomial

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- A `k`-linear map between modules over the polynomial ring that commutes with the
multiplication by every variable is linear over the polynomial ring. -/
theorem map_smul_of_map_X_smul {V W : Type*} [AddCommGroup V] [Module k V]
    [Module (MvPolynomial (Fin n) k) V] [IsScalarTower k (MvPolynomial (Fin n) k) V]
    [AddCommGroup W] [Module k W] [Module (MvPolynomial (Fin n) k) W]
    [IsScalarTower k (MvPolynomial (Fin n) k) W] (g : V →ₗ[k] W)
    (hg : ∀ p v, g ((X p : MvPolynomial (Fin n) k) • v) = (X p : MvPolynomial (Fin n) k) • g v)
    (f : MvPolynomial (Fin n) k) (v : V) : g (f • v) = f • g v := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C c => rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp => rw [mul_smul, mul_smul, hp, hg]

namespace BimoduleComplex

/-- Right coordinates of a complex of graded bimodules `T`, indexed by `C`: a linear bijection of
`T` with the vectors of polynomials indexed by `C` that turns the right multiplication by `x_p`
into the multiplication of every coordinate by `x_p`, each coordinate `c` carrying an internal
degree `ideg c` and a homological degree `hdeg c` that describe the grading of `T`. -/
structure RCoords (T : BimoduleComplex k n) (C : Type) where
  /-- the internal degree of a coordinate -/
  ideg : C → ℤ
  /-- the homological degree of a coordinate -/
  hdeg : C → ℤ
  /-- the coordinates -/
  equiv : T.carrier ≃ₗ[k] (C → MvPolynomial (Fin n) k)
  equiv_xr : ∀ p y, equiv (T.xr p y) = (X p : MvPolynomial (Fin n) k) • equiv y
  mem_piece_iff : ∀ a b y, y ∈ T.piece a b ↔
    ∀ c, (hdeg c ≠ b → equiv y c = 0) ∧ equiv y c ∈ polyPiece k n (a - ideg c)

namespace RCoords

variable {T T' T'' : BimoduleComplex k n} {C C' C'' : Type}

/-- The inverse of the coordinates turns the multiplication by `x_p` into the right
multiplication by `x_p`. -/
theorem equiv_symm_X_smul (κ : RCoords T C) (p : Fin n) (v : C → MvPolynomial (Fin n) k) :
    κ.equiv.symm ((X p : MvPolynomial (Fin n) k) • v) = T.xr p (κ.equiv.symm v) := by
  apply κ.equiv.injective
  rw [LinearEquiv.apply_symm_apply, κ.equiv_xr, LinearEquiv.apply_symm_apply]

section Matrix

variable [DecidableEq C]

/-- The element of `T` whose coordinates are `1` at `c` and `0` elsewhere. -/
def unitVec (κ : RCoords T C) (c : C) : T.carrier :=
  κ.equiv.symm (Pi.single c 1)

theorem equiv_unitVec (κ : RCoords T C) (c : C) : κ.equiv (κ.unitVec c) = Pi.single c 1 :=
  κ.equiv.apply_symm_apply _

/-- The element with a single coordinate `1` at `c` has the bidegree of the coordinate `c`. -/
theorem unitVec_mem_piece (κ : RCoords T C) (c : C) :
    κ.unitVec c ∈ T.piece (κ.ideg c) (κ.hdeg c) := by
  rw [κ.mem_piece_iff]
  intro c'
  rw [equiv_unitVec]
  by_cases h : c' = c
  · subst h
    refine ⟨fun hne => absurd rfl hne, ?_⟩
    rw [Pi.single_eq_same, sub_self, polyPiece, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one k _
  · rw [Pi.single_eq_of_ne h]
    exact ⟨fun _ => rfl, zero_mem _⟩

/-- The matrix of a linear map in coordinates: its column `c` holds the coordinates of the image
of the element with the single coordinate `1` at `c`. -/
def matOf (κ : RCoords T C) (κ' : RCoords T' C') (f : T.carrier →ₗ[k] T'.carrier) :
    Matrix C' C (MvPolynomial (Fin n) k) :=
  Matrix.of fun c' c => κ'.equiv (f (κ.unitVec c)) c'

theorem matOf_apply (κ : RCoords T C) (κ' : RCoords T' C') (f : T.carrier →ₗ[k] T'.carrier)
    (c' : C') (c : C) : κ.matOf κ' f c' c = κ'.equiv (f (κ.unitVec c)) c' := rfl

/-- A map that commutes with the right multiplications acts on coordinates through its
matrix. -/
theorem equiv_apply_eq_mulVec [Fintype C] (κ : RCoords T C) (κ' : RCoords T' C')
    {f : T.carrier →ₗ[k] T'.carrier} (hf : ∀ p y, f (T.xr p y) = T'.xr p (f y)) (y : T.carrier) :
    κ'.equiv (f y) = (κ.matOf κ' f).mulVec (κ.equiv y) := by
  set g : (C → MvPolynomial (Fin n) k) →ₗ[k] (C' → MvPolynomial (Fin n) k) :=
    κ'.equiv.toLinearMap ∘ₗ f ∘ₗ κ.equiv.symm.toLinearMap with hg
  have hgX : ∀ p v, g ((X p : MvPolynomial (Fin n) k) • v) =
      (X p : MvPolynomial (Fin n) k) • g v := by
    intro p v
    simp only [hg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [equiv_symm_X_smul, hf, κ'.equiv_xr]
  have hgy : κ'.equiv (f y) = g (κ.equiv y) := by
    simp only [hg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
  rw [hgy]
  let g' : (C → MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (C' → MvPolynomial (Fin n) k) :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := map_smul_of_map_X_smul g hgX }
  have h1 := LinearMap.pi_apply_eq_sum_univ g' (κ.equiv y)
  have h3 : ∀ c : C, (fun j => if c = j then (1 : MvPolynomial (Fin n) k) else 0) =
      Pi.single c 1 := by
    intro c
    funext c''
    simp [Pi.single_apply, eq_comm]
  have h2 : g (κ.equiv y) = ∑ c, κ.equiv y c • g (Pi.single c 1) := by
    refine h1.trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [h3]
    rfl
  rw [h2]
  funext c'
  rw [Finset.sum_apply (a := c'), Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The matrix of the identity is the identity matrix. -/
theorem matOf_id (κ : RCoords T C) : κ.matOf κ LinearMap.id = 1 := by
  ext c' c
  rw [matOf_apply, LinearMap.id_apply, equiv_unitVec, Matrix.one_apply, Pi.single_apply]

/-- The matrix of a composite is the product of the matrices. -/
theorem matOf_comp [Fintype C'] [DecidableEq C'] (κ : RCoords T C) (κ' : RCoords T' C')
    (κ'' : RCoords T'' C'') (f : T.carrier →ₗ[k] T'.carrier) {g : T'.carrier →ₗ[k] T''.carrier}
    (hg : ∀ p y, g (T'.xr p y) = T''.xr p (g y)) :
    κ.matOf κ'' (g ∘ₗ f) = κ'.matOf κ'' g * κ.matOf κ' f := by
  ext c'' c
  rw [matOf_apply, LinearMap.comp_apply, equiv_apply_eq_mulVec κ' κ'' hg, Matrix.mul_apply]
  rfl

theorem matOf_add (κ : RCoords T C) (κ' : RCoords T' C') (f g : T.carrier →ₗ[k] T'.carrier) :
    κ.matOf κ' (f + g) = κ.matOf κ' f + κ.matOf κ' g := by
  ext c' c
  simp [matOf_apply]

/-- The entries of the matrix of a homogeneous map of right modules vanish unless the
homological degrees of the two coordinates differ by the homological degree of the map. -/
theorem matOf_apply_eq_zero (κ : RCoords T C) (κ' : RCoords T' C') {a b : ℤ}
    {f : T.carrier →ₗ[k] T'.carrier} (hf : IsRHom T T' a b f) {c' : C'} {c : C}
    (h : κ'.hdeg c' ≠ κ.hdeg c + b) : κ.matOf κ' f c' c = 0 :=
  (((κ'.mem_piece_iff _ _ _).1 (hf.mem _ _ _ (κ.unitVec_mem_piece c))) c').1 h

/-- The entries of the matrix of a homogeneous map of right modules are homogeneous
polynomials. -/
theorem matOf_apply_mem (κ : RCoords T C) (κ' : RCoords T' C') {a b : ℤ}
    {f : T.carrier →ₗ[k] T'.carrier} (hf : IsRHom T T' a b f) (c' : C') (c : C) :
    κ.matOf κ' f c' c ∈ polyPiece k n (κ.ideg c + a - κ'.ideg c') :=
  (((κ'.mem_piece_iff _ _ _).1 (hf.mem _ _ _ (κ.unitVec_mem_piece c))) c').2

/-- The matrix of the left multiplication by the variable `x_p`. -/
def leftMat (κ : RCoords T C) (p : Fin n) : Matrix C C (MvPolynomial (Fin n) k) :=
  κ.matOf κ (T.xl p)

/-- The matrix of the differential. -/
def diffMat (κ : RCoords T C) : Matrix C C (MvPolynomial (Fin n) k) :=
  κ.matOf κ T.d

/-- The matrix of a map that commutes with the left multiplications intertwines the matrices of
the left multiplications. -/
theorem matOf_mul_leftMat [Fintype C] [Fintype C'] [DecidableEq C'] (κ : RCoords T C)
    (κ' : RCoords T' C') {f : T.carrier →ₗ[k] T'.carrier}
    (hr : ∀ p y, f (T.xr p y) = T'.xr p (f y)) (hl : ∀ p y, f (T.xl p y) = T'.xl p (f y))
    (p : Fin n) : κ.matOf κ' f * κ.leftMat p = κ'.leftMat p * κ.matOf κ' f := by
  rw [leftMat, leftMat, ← matOf_comp κ κ κ' _ hr,
    ← matOf_comp κ κ' κ' _ (fun q y => T'.xl_xr_comm_apply p q y)]
  congr 1
  ext y
  exact hl p y

end Matrix

end RCoords

end BimoduleComplex

end Soergel
