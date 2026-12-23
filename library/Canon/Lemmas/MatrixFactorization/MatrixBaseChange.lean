import Canon.Lemmas.MatrixFactorization.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Base change of graded factorizations along a matrix representation

A homomorphism of algebras `ρ : ℚ[x_i : i ∈ ι] → Mat_C(ℚ[x_j : j ∈ κ])` into square matrices over
another polynomial ring makes the free module `ℚ[x_j]^C` a bimodule, and turns a graded
factorization `M` of `w` over `ℚ[x_i]` into the graded factorization `ℚ[x_j]^C ⊗ M` over
`ℚ[x_j]`: the free module on `M.Gen × C` whose differential has the matrix of the differential of
`M` with `ρ` applied to every entry.  For `C` a point this is the base change along a change of
variables.  For `ρ` the multiplication by `t` on `S[t]/(g)` in the basis `1, t, …` it is
`M ⊗_{S[t]} S[t]/(g)`, the result of excluding the variable `t` through a monic row.

Matrices that intertwine two representations give homomorphisms between the two base changes,
natural in `M`; so identities between such matrices become identities between homomorphisms of
graded factorizations, for every `M` at once.

## Main definitions

* `MatrixFactorization.IsGradedMatrix`: a matrix of polynomials homogeneous of a degree, for given
  degrees of the rows and columns.
* `MatrixFactorization.MatRep`: a graded matrix representation of a polynomial ring that takes
  a potential `w` to the scalar matrix of a potential `w'`.
* `MatrixFactorization.GradedFactorization.matBaseChange`, `matBaseChangeMap`,
  `MatrixFactorization.matBaseChangeFunctor`: the base change along a representation.
* `MatrixFactorization.MatRep.Hom`: homogeneous intertwining matrices, the morphisms of a
  preadditive category of representations.
* `MatrixFactorization.matBaseChangeHom`: the homomorphism of base changes given by an
  intertwining matrix.
-/

open CategoryTheory Matrix

namespace MatrixFactorization

variable {ι κ : Type}

/-! ### Homogeneous matrices -/

section GradedMatrix

variable {C C' C'' : Type}

/-- The matrix `A` of polynomials is homogeneous of degree `k`, for the degrees `dC` of its
columns and `dC'` of its rows: the entry in the row `c'` and the column `c` is homogeneous of
degree `k + dC c - dC' c'`, every variable having degree `2`. -/
def IsGradedMatrix (dC : C → ℤ) (dC' : C' → ℤ) (A : Matrix C' C (MvPolynomial κ ℚ)) (k : ℤ) :
    Prop :=
  ∀ c' c, HasDegree (A c' c) (k + dC c - dC' c')

variable {dC : C → ℤ} {dC' : C' → ℤ} {dC'' : C'' → ℤ}

/-- The zero matrix is homogeneous of every degree. -/
theorem IsGradedMatrix.zero (k : ℤ) :
    IsGradedMatrix dC dC' (0 : Matrix C' C (MvPolynomial κ ℚ)) k :=
  fun _ _ => HasDegree.zero _

/-- A sum of matrices homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem IsGradedMatrix.add {A B : Matrix C' C (MvPolynomial κ ℚ)} {k : ℤ}
    (hA : IsGradedMatrix dC dC' A k) (hB : IsGradedMatrix dC dC' B k) :
    IsGradedMatrix dC dC' (A + B) k :=
  fun c' c => (hA c' c).add (hB c' c)

/-- The negative of a homogeneous matrix is homogeneous of the same degree. -/
theorem IsGradedMatrix.neg {A : Matrix C' C (MvPolynomial κ ℚ)} {k : ℤ}
    (hA : IsGradedMatrix dC dC' A k) : IsGradedMatrix dC dC' (-A) k :=
  fun c' c => (hA c' c).neg

/-- A difference of matrices homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem IsGradedMatrix.sub {A B : Matrix C' C (MvPolynomial κ ℚ)} {k : ℤ}
    (hA : IsGradedMatrix dC dC' A k) (hB : IsGradedMatrix dC dC' B k) :
    IsGradedMatrix dC dC' (A - B) k :=
  fun c' c => (hA c' c).sub (hB c' c)

/-- The degree of a homogeneous matrix can be rewritten along an equality. -/
theorem IsGradedMatrix.congr {A : Matrix C' C (MvPolynomial κ ℚ)} {k k' : ℤ}
    (hA : IsGradedMatrix dC dC' A k) (h : k = k') : IsGradedMatrix dC dC' A k' :=
  h ▸ hA

/-- A homogeneous polynomial times a homogeneous matrix is homogeneous, and the degrees add. -/
theorem IsGradedMatrix.smul {A : Matrix C' C (MvPolynomial κ ℚ)} {k l : ℤ}
    {p : MvPolynomial κ ℚ} (hp : HasDegree p l) (hA : IsGradedMatrix dC dC' A k) :
    IsGradedMatrix dC dC' (p • A) (l + k) := by
  intro c' c
  have h := hp.mul (hA c' c)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact h.congr (by ring)

/-- The identity matrix is homogeneous of degree `0`. -/
theorem IsGradedMatrix.one [DecidableEq C] :
    IsGradedMatrix dC dC (1 : Matrix C C (MvPolynomial κ ℚ)) 0 := by
  intro c' c
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h
    exact HasDegree.one.congr (by ring)
  · exact HasDegree.zero _

/-- A product of homogeneous matrices is homogeneous, and the degrees add. -/
theorem IsGradedMatrix.mul [Fintype C'] {A : Matrix C'' C' (MvPolynomial κ ℚ)}
    {B : Matrix C' C (MvPolynomial κ ℚ)} {k l : ℤ} (hA : IsGradedMatrix dC' dC'' A k)
    (hB : IsGradedMatrix dC dC' B l) : IsGradedMatrix dC dC'' (A * B) (k + l) := by
  intro c'' c
  rw [Matrix.mul_apply]
  refine HasDegree.sum _ _ _ fun c' _ => ?_
  exact ((hA c'' c').mul (hB c' c)).congr (by ring)

/-- A power of a homogeneous square matrix is homogeneous. -/
theorem IsGradedMatrix.pow [Fintype C] [DecidableEq C] {A : Matrix C C (MvPolynomial κ ℚ)}
    {k : ℤ} (hA : IsGradedMatrix dC dC A k) (m : ℕ) : IsGradedMatrix dC dC (A ^ m) (m * k) := by
  induction m with
  | zero => simpa using IsGradedMatrix.one (dC := dC)
  | succ m ih =>
    rw [pow_succ]
    exact (ih.mul hA).congr (by push_cast; ring)

/-- A finite sum of matrices homogeneous of degree `k` is homogeneous of degree `k`. -/
theorem IsGradedMatrix.sum {α : Type} (s : Finset α) (A : α → Matrix C' C (MvPolynomial κ ℚ))
    (k : ℤ) (h : ∀ a ∈ s, IsGradedMatrix dC dC' (A a) k) :
    IsGradedMatrix dC dC' (∑ a ∈ s, A a) k := by
  intro c' c
  rw [Matrix.sum_apply]
  exact HasDegree.sum _ _ _ fun a ha => h a ha c' c

/-- A rational multiple of a homogeneous matrix is homogeneous of the same degree. -/
theorem IsGradedMatrix.smul_rat {A : Matrix C' C (MvPolynomial κ ℚ)} {k : ℤ} (q : ℚ)
    (hA : IsGradedMatrix dC dC' A k) : IsGradedMatrix dC dC' (q • A) k := by
  intro c' c
  rw [Matrix.smul_apply, MvPolynomial.smul_eq_C_mul]
  exact ((HasDegree.C q).mul (hA c' c)).congr (by ring)

end GradedMatrix

/-! ### Matrix representations of a polynomial ring -/

/-- A graded matrix representation of the polynomial ring `ℚ[x_i : i ∈ ι]` over the polynomial
ring `ℚ[x_j : j ∈ κ]` that takes the potential `w` to the potential `w'`: a finite set `C` with
degrees, and a homomorphism of algebras from `ℚ[x_i]` to the `C × C` matrices over `ℚ[x_j]` under
which every variable goes to a matrix homogeneous of degree `2` and `w` goes to the scalar matrix
`w'`.  It describes the free module `ℚ[x_j]^C` with a compatible action of `ℚ[x_i]`. -/
structure MatRep (ι κ : Type) (w : MvPolynomial ι ℚ) (w' : MvPolynomial κ ℚ) where
  /-- the index set of the basis of the free module -/
  C : Type
  /-- the index set is finite -/
  [fintype : Fintype C]
  /-- equality of indices is decidable -/
  [decEq : DecidableEq C]
  /-- the degrees of the basis elements -/
  deg : C → ℤ
  /-- the action of the polynomials in the variables `x_i` by matrices -/
  toAlgHom : MvPolynomial ι ℚ →ₐ[ℚ] Matrix C C (MvPolynomial κ ℚ)
  graded : ∀ i, IsGradedMatrix deg deg (toAlgHom (MvPolynomial.X i)) 2
  map_potential : toAlgHom w = w' • (1 : Matrix C C (MvPolynomial κ ℚ))

namespace MatRep

variable {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ} (ρ : MatRep ι κ w w')

instance : Fintype ρ.C := ρ.fintype

instance : DecidableEq ρ.C := ρ.decEq

/-- A monomial acts by a homogeneous matrix. -/
theorem isGradedMatrix_monomial (d : ι →₀ ℕ) :
    IsGradedMatrix ρ.deg ρ.deg (ρ.toAlgHom (MvPolynomial.monomial d 1))
      (Finsupp.weight (fun _ : ι => (2 : ℤ)) d) := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    have e : (MvPolynomial.monomial (0 : ι →₀ ℕ) (1 : ℚ)) = 1 := rfl
    rw [e, map_one, map_zero]
    exact IsGradedMatrix.one
  | single_add i m d hi hm ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, map_add]
    refine (((ρ.graded i).pow m).mul ih).congr ?_
    simp [Finsupp.weight_single]

/-- A homogeneous polynomial acts by a homogeneous matrix of the same degree. -/
theorem isGradedMatrix {p : MvPolynomial ι ℚ} {k : ℤ} (hp : HasDegree p k) :
    IsGradedMatrix ρ.deg ρ.deg (ρ.toAlgHom p) k := by
  classical
  rw [p.as_sum, map_sum]
  refine IsGradedMatrix.sum _ _ _ fun d hd => ?_
  have e : MvPolynomial.monomial d (MvPolynomial.coeff d p)
      = MvPolynomial.coeff d p • MvPolynomial.monomial d (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact ((ρ.isGradedMatrix_monomial d).smul_rat _).congr
    (hp (MvPolynomial.mem_support_iff.1 hd))

/-- The matrices of two polynomials commute. -/
theorem commute (p q : MvPolynomial ι ℚ) : Commute (ρ.toAlgHom p) (ρ.toAlgHom q) := by
  show ρ.toAlgHom p * ρ.toAlgHom q = ρ.toAlgHom q * ρ.toAlgHom p
  rw [← map_mul, ← map_mul, mul_comm]

/-! ### The induced maps of free modules -/

section LinearMap

variable {M N P : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [AddCommGroup N]
  [Module (MvPolynomial ι ℚ) N] [AddCommGroup P] [Module (MvPolynomial ι ℚ) P] {G H K : Type}

/-- The element `v ⊗ x` of `ℚ[x_j]^C ⊗ M` in coordinates, for a basis `b` of the free module `M`:
its coordinate at the basis element `b g` is the vector `ρ(x_g) v`, where `x_g` is the coordinate
of `x`.  It is additive in `x` and linear in `v`. -/
noncomputable def tmul (b : Module.Basis G (MvPolynomial ι ℚ) M) :
    M →+ ((ρ.C → MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ] (G →₀ (ρ.C → MvPolynomial κ ℚ))) :=
  AddMonoidHom.mk' (fun x => (b.repr x).sum fun g p =>
    (Finsupp.lsingle g).comp (Matrix.mulVecLin (ρ.toAlgHom p))) (by
    intro x y
    rw [map_add, Finsupp.sum_add_index']
    · intro g
      simp
    · intro g p q
      rw [map_add, Matrix.mulVecLin_add, LinearMap.comp_add])

variable {ρ} {b : Module.Basis G (MvPolynomial ι ℚ) M} {c : Module.Basis H (MvPolynomial ι ℚ) N}
  {e : Module.Basis K (MvPolynomial ι ℚ) P}

/-- The coordinates of `v ⊗ x`. -/
theorem tmul_apply (x : M) (v : ρ.C → MvPolynomial κ ℚ) (g : G) :
    ρ.tmul b x v g = ρ.toAlgHom (b.repr x g) *ᵥ v := by
  classical
  show ((b.repr x).sum fun g p =>
    (Finsupp.lsingle g).comp (Matrix.mulVecLin (ρ.toAlgHom p))) v g = _
  rw [Finsupp.sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Finsupp.lsingle_apply,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hg
  · rfl
  · rw [Finsupp.notMem_support_iff.1 hg, map_zero, Matrix.zero_mulVec]

/-- `v ⊗ (p x) = (ρ(p) v) ⊗ x`. -/
theorem tmul_smul (p : MvPolynomial ι ℚ) (x : M) (v : ρ.C → MvPolynomial κ ℚ) :
    ρ.tmul b (p • x) v = ρ.tmul b x (ρ.toAlgHom p *ᵥ v) := by
  ext g : 1
  rw [tmul_apply, tmul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
    ← map_mul, mul_comm]

/-- `v ⊗ b_g` is the vector `v` at the place `g`. -/
theorem tmul_basis (g : G) (v : ρ.C → MvPolynomial κ ℚ) :
    ρ.tmul b (b g) v = Finsupp.single g v := by
  classical
  ext g' : 1
  rw [tmul_apply, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · rw [map_one, Matrix.one_mulVec]
  · rw [map_zero, Matrix.zero_mulVec]

variable (ρ b c) in
/-- The linear map `1 ⊗ h` induced by a linear map `h` of free modules: in the bases `b` and `c`
its matrix is the matrix of `h` with `ρ` applied to every entry. -/
noncomputable def mapLinear (h : M →ₗ[MvPolynomial ι ℚ] N) :
    (G →₀ (ρ.C → MvPolynomial κ ℚ)) →ₗ[MvPolynomial κ ℚ] (H →₀ (ρ.C → MvPolynomial κ ℚ)) :=
  Finsupp.lsum (MvPolynomial κ ℚ) fun g => ρ.tmul c (h (b g))

/-- The induced map on a vector at the place `g`. -/
theorem mapLinear_single (h : M →ₗ[MvPolynomial ι ℚ] N) (g : G)
    (v : ρ.C → MvPolynomial κ ℚ) :
    ρ.mapLinear b c h (Finsupp.single g v) = ρ.tmul c (h (b g)) v := by
  rw [mapLinear, Finsupp.lsum_single]

/-- The induced map takes `v ⊗ x` to `v ⊗ h x`. -/
theorem mapLinear_tmul (h : M →ₗ[MvPolynomial ι ℚ] N) (x : M) (v : ρ.C → MvPolynomial κ ℚ) :
    ρ.mapLinear b c h (ρ.tmul b x v) = ρ.tmul c (h x) v := by
  classical
  have hx : h x = (b.repr x).sum fun g p => p • h (b g) := by
    conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply,
      map_finsuppSum]
    simp only [map_smul]
  have hv : ρ.tmul b x v
      = (b.repr x).sum fun g p => Finsupp.single g (ρ.toAlgHom p *ᵥ v) := by
    ext g : 1
    rw [tmul_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hg
    · rfl
    · rw [Finsupp.notMem_support_iff.1 hg, map_zero, Matrix.zero_mulVec]
  rw [hv, hx, map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mapLinear_single, tmul_smul]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem mapLinear_comp (h : M →ₗ[MvPolynomial ι ℚ] N) (h' : N →ₗ[MvPolynomial ι ℚ] P) :
    ρ.mapLinear b e (h' ∘ₗ h) = ρ.mapLinear c e h' ∘ₗ ρ.mapLinear b c h := by
  refine Finsupp.lhom_ext fun g v => ?_
  rw [LinearMap.comp_apply, mapLinear_single, mapLinear_single, mapLinear_tmul]
  rfl

/-- The map induced by the identity is the identity. -/
theorem mapLinear_id : ρ.mapLinear b b LinearMap.id = LinearMap.id := by
  refine Finsupp.lhom_ext fun g v => ?_
  rw [mapLinear_single, LinearMap.id_apply, tmul_basis, LinearMap.id_apply]

/-- The map induced by the multiplication by the potential `w` is the multiplication by `w'`. -/
theorem mapLinear_potential_smul_id :
    ρ.mapLinear b b (w • LinearMap.id) = w' • LinearMap.id := by
  refine Finsupp.lhom_ext fun g v => ?_
  rw [mapLinear_single, LinearMap.smul_apply, LinearMap.id_apply, tmul_smul, tmul_basis,
    ρ.map_potential, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.smul_single]

variable (ρ) in
/-- The basis of the free module `ℚ[x_j]^C ⊗ M`, indexed by the pairs of a basis element of `M`
and an element of `C`. -/
noncomputable def basis (G : Type) :
    Module.Basis (G × ρ.C) (MvPolynomial κ ℚ) (G →₀ (ρ.C → MvPolynomial κ ℚ)) :=
  (Finsupp.basis fun _ : G => Pi.basisFun (MvPolynomial κ ℚ) ρ.C).reindex
    (Equiv.sigmaEquivProd G ρ.C)

/-- The basis element at `(g, a)` is the `a`-th unit vector at the place `g`. -/
theorem basis_apply (g : G) (a : ρ.C) :
    ρ.basis G (g, a) = Finsupp.single g (Pi.single a 1) := by
  rw [basis, Module.Basis.reindex_apply, Finsupp.coe_basis]
  simp [Pi.basisFun_apply]

/-- The coordinate at `(g, a)` of an element is its `a`-th entry at the place `g`. -/
theorem basis_repr (x : G →₀ (ρ.C → MvPolynomial κ ℚ)) (g : G) (a : ρ.C) :
    (ρ.basis G).repr x (g, a) = x g a := by
  rw [basis, Module.Basis.repr_reindex_apply, Finsupp.basis_repr]
  simp [Pi.basisFun_repr]

/-- The matrix of an induced map: the entry at `(g, a)`, `(g', a')` is the entry at `a'`, `a` of
the matrix that represents the entry at `g`, `g'` of the matrix of `h`. -/
theorem basis_repr_mapLinear (h : M →ₗ[MvPolynomial ι ℚ] N) (g : G) (a : ρ.C) (g' : H)
    (a' : ρ.C) :
    (ρ.basis H).repr (ρ.mapLinear b c h (ρ.basis G (g, a))) (g', a')
      = ρ.toAlgHom (c.repr (h (b g)) g') a' a := by
  rw [basis_repr, basis_apply, mapLinear_single, tmul_apply, Matrix.mulVec_single_one]
  rfl

/-- The map induced by a graded map is graded, of the same parity shift and degree, when a
basis element at `(g, a)` has the parity of `g` and the sum of the degrees of `g` and `a`. -/
theorem _root_.MatrixFactorization.IsGradedMap.matBaseChange (ρ : MatRep ι κ w w')
    {pb : G → ZMod 2} {db : G → ℤ} {pc : H → ZMod 2} {dc : H → ℤ}
    {h : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ}
    (hh : IsGradedMap b pb db c pc dc h ε k) :
    IsGradedMap (ρ.basis G) (fun x => pb x.1) (fun x => db x.1 + ρ.deg x.2)
      (ρ.basis H) (fun x => pc x.1) (fun x => dc x.1 + ρ.deg x.2) (ρ.mapLinear b c h) ε k := by
  rintro ⟨g, a⟩ ⟨g', a'⟩
  rw [basis_repr_mapLinear]
  refine ⟨fun hne => ?_, ?_⟩
  · rw [(hh g g').1 hne, map_zero]
    rfl
  · exact (ρ.isGradedMatrix (hh g g').2 a' a).congr (by ring)

end LinearMap

end MatRep

/-! ### The base change of a graded factorization -/

namespace GradedFactorization

variable {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ} (ρ : MatRep ι κ w w')

/-- The base change `ℚ[x_j]^C ⊗ M` of a graded factorization `M` of `w` along a graded matrix
representation `ρ` on `ℚ[x_j]^C` that takes `w` to the scalar matrix `w'`: the free module on the
pairs `(g, a)` of a basis element of `M` and an element of `C`, of the parity of `g` and of the
degree `deg g + deg a`, with the differential whose matrix is the matrix of the differential of
`M` with `ρ` applied to every entry.  It is a graded factorization of `w'`. -/
noncomputable def matBaseChange (M : GradedFactorization ι n w) : GradedFactorization κ n w' where
  carrier := M.Gen →₀ (ρ.C → MvPolynomial κ ℚ)
  Gen := M.Gen × ρ.C
  basis := ρ.basis M.Gen
  parity x := M.parity x.1
  deg x := M.deg x.1 + ρ.deg x.2
  d := ρ.mapLinear M.basis M.basis M.d
  d_graded := M.d_graded.matBaseChange ρ
  d_sq m := by
    have h : M.d ∘ₗ M.d = w • LinearMap.id := LinearMap.ext fun x => M.d_sq x
    have h' := congrArg (ρ.mapLinear M.basis M.basis) h
    rw [MatRep.mapLinear_comp (c := M.basis), MatRep.mapLinear_potential_smul_id] at h'
    exact LinearMap.congr_fun h' m

/-- The matrix of the differential of a base change: the entry at `(g, a)`, `(g', a')` is the
entry at `a'`, `a` of the matrix that represents the entry at `g`, `g'` of the matrix of the
differential. -/
theorem matBaseChange_repr_d (M : GradedFactorization ι n w) (g g' : M.Gen) (a a' : ρ.C) :
    (M.matBaseChange ρ).basis.repr ((M.matBaseChange ρ).d ((M.matBaseChange ρ).basis (g, a)))
        (g', a')
      = ρ.toAlgHom (M.basis.repr (M.d (M.basis g)) g') a' a :=
  MatRep.basis_repr_mapLinear M.d g a g' a'

/-- The homomorphism of base changes induced by a homomorphism of graded factorizations. -/
noncomputable def matBaseChangeMap {M N : GradedFactorization ι n w} (φ : M ⟶ N) :
    M.matBaseChange ρ ⟶ N.matBaseChange ρ :=
  ⟨ρ.mapLinear M.basis N.basis φ.1, φ.2.1.matBaseChange ρ, by
    show ρ.mapLinear M.basis N.basis φ.1 ∘ₗ ρ.mapLinear M.basis M.basis M.d
      = ρ.mapLinear N.basis N.basis N.d ∘ₗ ρ.mapLinear M.basis N.basis φ.1
    rw [← MatRep.mapLinear_comp, ← MatRep.mapLinear_comp, φ.2.2]⟩

end GradedFactorization

/-- Base change along a graded matrix representation that takes `w` to the scalar matrix `w'`, as
a functor from the graded factorizations of `w` to the graded factorizations of `w'`. -/
noncomputable def matBaseChangeFunctor {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    (ρ : MatRep ι κ w w') (n : ℕ) : GradedFactorization ι n w ⥤ GradedFactorization κ n w' where
  obj M := M.matBaseChange ρ
  map φ := GradedFactorization.matBaseChangeMap ρ φ
  map_id _ := Subtype.ext MatRep.mapLinear_id
  map_comp φ χ := Subtype.ext (MatRep.mapLinear_comp φ.1 χ.1)

/-! ### Intertwining matrices -/

namespace MatRep

variable {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}

/-- The homomorphisms `ρ → ρ'` of graded matrix representations, as a subgroup of the matrices:
the matrices homogeneous of degree `0` that intertwine the actions of every variable. -/
def homs (ρ ρ' : MatRep ι κ w w') : AddSubgroup (Matrix ρ'.C ρ.C (MvPolynomial κ ℚ)) where
  carrier := {Φ | IsGradedMatrix ρ.deg ρ'.deg Φ 0 ∧
    ∀ i, Φ * ρ.toAlgHom (MvPolynomial.X i) = ρ'.toAlgHom (MvPolynomial.X i) * Φ}
  add_mem' hΦ hΨ := ⟨hΦ.1.add hΨ.1, fun i => by
    rw [Matrix.add_mul, Matrix.mul_add, hΦ.2, hΨ.2]⟩
  zero_mem' := ⟨IsGradedMatrix.zero 0, fun i => by rw [Matrix.zero_mul, Matrix.mul_zero]⟩
  neg_mem' hΦ := ⟨hΦ.1.neg, fun i => by rw [Matrix.neg_mul, Matrix.mul_neg, hΦ.2]⟩

noncomputable instance : Category (MatRep ι κ w w') where
  Hom ρ ρ' := homs ρ ρ'
  id ρ := ⟨1, IsGradedMatrix.one, fun i => by rw [Matrix.one_mul, Matrix.mul_one]⟩
  comp Φ Ψ := ⟨Ψ.1 * Φ.1, (Ψ.2.1.mul Φ.2.1).congr (add_zero 0), fun i => by
    rw [Matrix.mul_assoc, Φ.2.2, ← Matrix.mul_assoc, Ψ.2.2, Matrix.mul_assoc]⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

noncomputable instance : Preadditive (MatRep ι κ w w') where
  homGroup ρ ρ' := inferInstanceAs (AddCommGroup (homs ρ ρ'))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)

/-- The identity homomorphism is the identity matrix. -/
@[simp]
theorem id_val (ρ : MatRep ι κ w w') : (𝟙 ρ : ρ ⟶ ρ).1 = 1 :=
  rfl

/-- The zero homomorphism is the zero matrix. -/
@[simp]
theorem zero_val (ρ ρ' : MatRep ι κ w w') : (0 : ρ ⟶ ρ').1 = 0 :=
  rfl

/-- The sum of two homomorphisms is the sum of the matrices. -/
@[simp]
theorem add_val {ρ ρ' : MatRep ι κ w w'} (Φ Ψ : ρ ⟶ ρ') : (Φ + Ψ).1 = Φ.1 + Ψ.1 :=
  rfl

/-- Two homomorphisms with the same matrix are equal. -/
theorem hom_ext {ρ ρ' : MatRep ι κ w w'} {Φ Ψ : ρ ⟶ ρ'} (h : Φ.1 = Ψ.1) : Φ = Ψ :=
  Subtype.ext h

/-- A homomorphism of representations intertwines the matrices of every polynomial. -/
theorem Hom.comm {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') (p : MvPolynomial ι ℚ) :
    Φ.1 * ρ.toAlgHom p = ρ'.toAlgHom p * Φ.1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, Φ.2.2 i, Matrix.mul_assoc]

/-- An intertwining matrix `Φ` takes `v ⊗ x` to `Φ v ⊗ x`. -/
theorem mapRange_mulVecLin_tmul {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') {M : Type}
    [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] {G : Type}
    (b : Module.Basis G (MvPolynomial ι ℚ) M) (x : M) (v : ρ.C → MvPolynomial κ ℚ) :
    Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (ρ.tmul b x v)
      = ρ'.tmul b x (Φ.1 *ᵥ v) := by
  ext g : 1
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, tmul_apply, tmul_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Hom.comm]

end MatRep

/-- The homomorphism between the base changes of a graded factorization along two
representations that is given by an intertwining matrix `Φ`: it takes `v ⊗ x` to `Φ v ⊗ x`. -/
noncomputable def matBaseChangeHom {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') (M : GradedFactorization ι n w) :
    M.matBaseChange ρ ⟶ M.matBaseChange ρ' :=
  ⟨Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1), by
    classical
    rintro ⟨g, a⟩ ⟨g', a'⟩
    have e : (ρ'.basis M.Gen).repr (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1)
        (ρ.basis M.Gen (g, a))) (g', a') = if g = g' then Φ.1 a' a else 0 := by
      rw [MatRep.basis_repr, MatRep.basis_apply, Finsupp.mapRange.linearMap_apply,
        Finsupp.mapRange_single, Finsupp.single_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one]
      split_ifs <;> rfl
    show (M.parity g' ≠ M.parity g + 0 → (ρ'.basis M.Gen).repr
        (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (ρ.basis M.Gen (g, a))) (g', a') = 0) ∧
      HasDegree ((ρ'.basis M.Gen).repr (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1)
        (ρ.basis M.Gen (g, a))) (g', a')) (M.deg g + ρ.deg a + 0 - (M.deg g' + ρ'.deg a'))
    rw [e]
    split_ifs with hg
    · subst hg
      exact ⟨fun h => absurd (add_zero _).symm h, (Φ.2.1 a' a).congr (by ring)⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩, by
    refine Finsupp.lhom_ext fun g v => ?_
    show Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1)
        (ρ.mapLinear M.basis M.basis M.d (Finsupp.single g v))
      = ρ'.mapLinear M.basis M.basis M.d
        (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (Finsupp.single g v))
    rw [MatRep.mapLinear_single, MatRep.mapRange_mulVecLin_tmul, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, MatRep.mapLinear_single, Matrix.mulVecLin_apply]⟩

/-- The homomorphisms given by an intertwining matrix are natural in the graded factorization. -/
theorem matBaseChangeHom_naturality {n : ℕ} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    {ρ ρ' : MatRep ι κ w w'} (Φ : ρ ⟶ ρ') {M N : GradedFactorization ι n w} (φ : M ⟶ N) :
    GradedFactorization.matBaseChangeMap ρ φ ≫ matBaseChangeHom Φ N
      = matBaseChangeHom Φ M ≫ GradedFactorization.matBaseChangeMap ρ' φ := by
  refine Subtype.ext (Finsupp.lhom_ext fun g v => ?_)
  show Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1)
      (ρ.mapLinear M.basis N.basis φ.1 (Finsupp.single g v))
    = ρ'.mapLinear M.basis N.basis φ.1
      (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (Finsupp.single g v))
  rw [MatRep.mapLinear_single, MatRep.mapRange_mulVecLin_tmul, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, MatRep.mapLinear_single, Matrix.mulVecLin_apply]

/-- Base change as a functor of the representation and of the graded factorization: a
homomorphism of representations goes to the natural transformation given by its matrix. -/
noncomputable def matBaseChangeBifunctor (ι κ : Type) (w : MvPolynomial ι ℚ)
    (w' : MvPolynomial κ ℚ) (n : ℕ) :
    MatRep ι κ w w' ⥤ GradedFactorization ι n w ⥤ GradedFactorization κ n w' where
  obj ρ := matBaseChangeFunctor ρ n
  map Φ := { app := fun M => matBaseChangeHom Φ M
             naturality := fun _ _ φ => matBaseChangeHom_naturality Φ φ }
  map_id ρ := by
    ext M
    refine Subtype.ext (Finsupp.lhom_ext fun g v => ?_)
    show Finsupp.mapRange.linearMap (Matrix.mulVecLin (1 : Matrix ρ.C ρ.C (MvPolynomial κ ℚ)))
      (Finsupp.single g v) = Finsupp.single g v
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Matrix.mulVecLin_apply,
      Matrix.one_mulVec]
  map_comp Φ Ψ := by
    ext M
    refine Subtype.ext (Finsupp.lhom_ext fun g v => ?_)
    show Finsupp.mapRange.linearMap (Matrix.mulVecLin (Ψ.1 * Φ.1)) (Finsupp.single g v)
      = Finsupp.mapRange.linearMap (Matrix.mulVecLin Ψ.1)
        (Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (Finsupp.single g v))
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]

/-- For a fixed graded factorization, base change is additive in the representation. -/
instance (w : MvPolynomial ι ℚ) (w' : MvPolynomial κ ℚ) (n : ℕ)
    (M : GradedFactorization ι n w) :
    ((matBaseChangeBifunctor ι κ w w' n).flip.obj M).Additive where
  map_add {ρ ρ' Φ Ψ} := by
    refine Subtype.ext (Finsupp.lhom_ext fun g v => ?_)
    show Finsupp.mapRange.linearMap (Matrix.mulVecLin (Φ.1 + Ψ.1)) (Finsupp.single g v)
      = Finsupp.mapRange.linearMap (Matrix.mulVecLin Φ.1) (Finsupp.single g v)
        + Finsupp.mapRange.linearMap (Matrix.mulVecLin Ψ.1) (Finsupp.single g v)
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Matrix.mulVecLin_apply,
      Matrix.add_mulVec, Finsupp.single_add]

end MatrixFactorization
