import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Extension
import Canon.Lemmas.Soergel.Invariance

/-!
# Adding a strand to a Rouquier complex

Adding a variable `M ↦ M[y]` (`Soergel.BimoduleComplex.extend`) to a complex of graded bimodules
over the polynomial ring in `n` variables is compatible with everything that enters the Rouquier
complex of a braid word:

* it respects homotopy equivalence (`BimoduleComplex.HtpyEquiv.extend`);
* it commutes with the explicit models `Fp i j` and `Fm i j` of the tensor product with the
  complexes of a positive and a negative crossing of two old strands
  (`BimoduleComplex.HtpyEquiv.extend_Fp`, `BimoduleComplex.HtpyEquiv.extend_Fm`);
* it sends the polynomial ring in `n` variables to the polynomial ring in `n + 1` variables
  (`htpyEquiv_extend_regular`).

Therefore the Rouquier complex of a braid word on `n` strands, read as a word on `n + 1`
strands, is homotopy equivalent to the Rouquier complex of the word on `n` strands with a
variable added (`htpyEquiv_rouquierEH_map_extend`).
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Functoriality

variable {M N : BimoduleComplex k n}

/-- A homogeneous right-linear map applied to the coefficients of the polynomials in the new
variable is a homogeneous right-linear map of the same bidegree between the extended
complexes. -/
theorem IsRHom.extend {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier} (hf : IsRHom M N a b f) :
    IsRHom M.extend N.extend a b (Finsupp.mapRange.linearMap f) where
  xr i u := by
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xr_last, extend_xr_last]
      exact (mulVar_mapRange f u).symm
    | cast i =>
      rw [extend_xr_castSucc, extend_xr_castSucc]
      exact Finsupp.ext fun m => hf.xr i ((show ℕ →₀ M.carrier from u) m)
  mem _ _ _ hu := M.mapRange_mem_extendPiece hf.mem hu

/-- A homogeneous bimodule map applied to the coefficients of the polynomials in the new
variable is a homogeneous bimodule map of the same bidegree between the extended complexes. -/
theorem IsBimodHom.extend {a b : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N a b f) :
    IsBimodHom M.extend N.extend a b (Finsupp.mapRange.linearMap f) :=
  hf.isRHom.extend.isBimodHom fun i u => by
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xl_last, extend_xl_last]
      exact (mulVar_mapRange f u).symm
    | cast i =>
      rw [extend_xl_castSucc, extend_xl_castSucc]
      exact Finsupp.ext fun m => hf.xl i ((show ℕ →₀ M.carrier from u) m)

/-- A homotopy equivalence of complexes of graded bimodules, applied to the coefficients, is a
homotopy equivalence between the extended complexes. -/
def HtpyData.extend (e : HtpyData M N) : HtpyData M.extend N.extend where
  f := Finsupp.mapRange.linearMap e.f
  g := Finsupp.mapRange.linearMap e.g
  h := Finsupp.mapRange.linearMap e.h
  h' := Finsupp.mapRange.linearMap e.h'
  hf := e.hf.extend
  hg := e.hg.extend
  hh := e.hh.extend
  hh' := e.hh'.extend
  f_d u := Finsupp.ext fun m => e.f_d ((show ℕ →₀ M.carrier from u) m)
  g_d u := Finsupp.ext fun m => e.g_d ((show ℕ →₀ N.carrier from u) m)
  gf u := Finsupp.ext fun m => e.gf ((show ℕ →₀ M.carrier from u) m)
  fg u := Finsupp.ext fun m => e.fg ((show ℕ →₀ N.carrier from u) m)

/-- Adding a variable respects homotopy equivalence. -/
theorem HtpyEquiv.extend (h : HtpyEquiv M N) : HtpyEquiv M.extend N.extend :=
  h.elim fun e => ⟨e.extend⟩

end Functoriality

section Model

variable (i j : Fin n) (X : BimoduleComplex k n)

/-- The coefficient of the Demazure operator on an old variable is not changed by adding a
variable. -/
theorem eps_castSucc_castSucc (p : Fin n) :
    eps k i.castSucc j.castSucc p.castSucc = eps k i j p := by
  simp [eps]

/-- The Demazure operator of two old variables kills the new variable. -/
theorem eps_castSucc_last : eps k i.castSucc j.castSucc (Fin.last n) = 0 :=
  eps_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne'

/-- The comparison map `(Fp i j X)[y] → Fp i j (X[y])`, coefficient by coefficient. -/
def extendFpHom : (Fp i j X).extend.carrier →ₗ[k] (Fp i.castSucc j.castSucc X.extend).carrier :=
  Fp.lift i.castSucc j.castSucc (Finsupp.mapRange.linearMap (Fp.p0 i j))
    (Finsupp.mapRange.linearMap (Fp.p1 i j)) (Finsupp.mapRange.linearMap (Fp.p2 i j))

/-- The inverse comparison map `Fp i j (X[y]) → (Fp i j X)[y]`. -/
def extendFpInv : (Fp i.castSucc j.castSucc X.extend).carrier →ₗ[k] (Fp i j X).extend.carrier :=
  Finsupp.mapRange.linearMap (Fp.i0 i j) ∘ₗ Fp.p0 i.castSucc j.castSucc +
    Finsupp.mapRange.linearMap (Fp.i1 i j) ∘ₗ Fp.p1 i.castSucc j.castSucc +
    Finsupp.mapRange.linearMap (Fp.i2 i j) ∘ₗ Fp.p2 i.castSucc j.castSucc

/-- An element of `Fp i j X` is the sum of its three components. -/
theorem Fp.i0_p0_add (u : (Fp i j X).carrier) :
    Fp.i0 i j (Fp.p0 i j u) + Fp.i1 i j (Fp.p1 i j u) + Fp.i2 i j (Fp.p2 i j u) = u := by
  refine Fp.ext ?_ ?_ ?_
  · simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, add_zero]
  · simp only [map_add, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero, zero_add]
  · simp only [map_add, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, zero_add]

/-- Adding a variable commutes with the model of the tensor product with the complex of a
positive crossing of two old strands, as an isomorphism of modules. -/
def extendFpEquiv :
    (Fp i j X).extend.carrier ≃ₗ[k] (Fp i.castSucc j.castSucc X.extend).carrier :=
  LinearEquiv.ofLinearMap (extendFpHom i j X) (extendFpInv i j X)
    (LinearMap.ext fun v => Fp.ext
      (Finsupp.ext fun m => by
        show Fp.p0 i j (Fp.i0 i j _ + Fp.i1 i j _ + Fp.i2 i j _) = _
        simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, add_zero]
        rfl)
      (Finsupp.ext fun m => by
        show Fp.p1 i j (Fp.i0 i j _ + Fp.i1 i j _ + Fp.i2 i j _) = _
        simp only [map_add, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, add_zero, zero_add]
        rfl)
      (Finsupp.ext fun m => by
        show Fp.p2 i j (Fp.i0 i j _ + Fp.i1 i j _ + Fp.i2 i j _) = _
        simp only [map_add, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, zero_add]
        rfl))
    (LinearMap.ext fun u => Finsupp.ext fun m =>
      Fp.i0_p0_add i j X ((show ℕ →₀ (Fp i j X).carrier from u) m))

/-- The comparison map `(Fp i j X)[y] → Fp i j (X[y])` is right-linear and preserves the
bidegree. -/
theorem extendFpHom_isRHom :
    IsRHom (Fp i j X).extend (Fp i.castSucc j.castSucc X.extend) 0 0 (extendFpHom i j X) :=
  Fp.lift_isRHom i.castSucc j.castSucc
    ((Fp.p0_isRHom i j).extend.congr_deg (zero_add 1).symm rfl)
    ((Fp.p1_isRHom i j).extend.congr_deg (zero_sub 1).symm rfl)
    ((Fp.p2_isRHom i j).extend.congr_deg (zero_add 1).symm (zero_sub 1).symm)

/-- The comparison map `(Fp i j X)[y] → Fp i j (X[y])` is a degree-preserving bimodule map. -/
theorem extendFpHom_isBimodHom :
    IsBimodHom (Fp i j X).extend (Fp i.castSucc j.castSucc X.extend) 0 0 (extendFpHom i j X) :=
  (extendFpHom_isRHom i j X).isBimodHom fun p u => by
    induction p using Fin.lastCases with
    | last =>
      refine Fp.ext ?_ ?_ ?_
      · rw [Fp.p0_xl, eps_castSucc_last, zero_smul, add_zero, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fp.p0 i j) u).symm
      · rw [Fp.p1_xl, eps_castSucc_last, zero_smul, add_zero, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fp.p1 i j) u).symm
      · rw [Fp.p2_xl, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fp.p2 i j) u).symm
    | cast p =>
      refine Fp.ext ?_ ?_ ?_
      · rw [Fp.p0_xl, eps_castSucc_castSucc]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fp.p0_xl i j p ((show ℕ →₀ (Fp i j X).carrier from u) m)
      · rw [Fp.p1_xl, eps_castSucc_castSucc]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fp.p1_xl i j p ((show ℕ →₀ (Fp i j X).carrier from u) m)
      · rw [Fp.p2_xl]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fp.p2_xl i j p ((show ℕ →₀ (Fp i j X).carrier from u) m)

/-- The comparison map `(Fp i j X)[y] → Fp i j (X[y])` commutes with the differentials. -/
theorem extendFpHom_d (u : (Fp i j X).extend.carrier) :
    extendFpHom i j X ((Fp i j X).extend.d u) =
      (Fp i.castSucc j.castSucc X.extend).d (extendFpHom i j X u) := by
  refine Fp.ext ?_ ?_ ?_
  · rw [Fp.p0_d]
    exact Finsupp.ext fun m => Fp.p0_d i j ((show ℕ →₀ (Fp i j X).carrier from u) m)
  · rw [Fp.p1_d]
    exact Finsupp.ext fun m => Fp.p1_d i j ((show ℕ →₀ (Fp i j X).carrier from u) m)
  · rw [Fp.p2_d, extend_xl_castSucc]
    exact Finsupp.ext fun m => Fp.p2_d i j ((show ℕ →₀ (Fp i j X).carrier from u) m)

/-- Adding a variable commutes with the model of the tensor product with the complex of a
positive crossing of two old strands. -/
theorem HtpyEquiv.extend_Fp :
    HtpyEquiv (Fp i j X).extend (Fp i.castSucc j.castSucc X.extend) :=
  ⟨HtpyData.ofEquiv' (extendFpEquiv i j X) (extendFpHom_isBimodHom i j X) (extendFpHom_d i j X)⟩

/-- The comparison map `(Fm i j X)[y] → Fm i j (X[y])`, coefficient by coefficient. -/
def extendFmHom : (Fm i j X).extend.carrier →ₗ[k] (Fm i.castSucc j.castSucc X.extend).carrier :=
  Fm.lift i.castSucc j.castSucc (Finsupp.mapRange.linearMap (Fm.p0 i j))
    (Finsupp.mapRange.linearMap (Fm.p1 i j)) (Finsupp.mapRange.linearMap (Fm.p2 i j))

/-- The inverse comparison map `Fm i j (X[y]) → (Fm i j X)[y]`. -/
def extendFmInv : (Fm i.castSucc j.castSucc X.extend).carrier →ₗ[k] (Fm i j X).extend.carrier :=
  Finsupp.mapRange.linearMap (Fm.i0 i j) ∘ₗ Fm.p0 i.castSucc j.castSucc +
    Finsupp.mapRange.linearMap (Fm.i1 i j) ∘ₗ Fm.p1 i.castSucc j.castSucc +
    Finsupp.mapRange.linearMap (Fm.i2 i j) ∘ₗ Fm.p2 i.castSucc j.castSucc

/-- An element of `Fm i j X` is the sum of its three components. -/
theorem Fm.i0_p0_add (u : (Fm i j X).carrier) :
    Fm.i0 i j (Fm.p0 i j u) + Fm.i1 i j (Fm.p1 i j u) + Fm.i2 i j (Fm.p2 i j u) = u := by
  refine Fm.ext ?_ ?_ ?_
  · simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, add_zero]
  · simp only [map_add, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, add_zero, zero_add]
  · simp only [map_add, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, zero_add]

/-- Adding a variable commutes with the model of the tensor product with the complex of a
negative crossing of two old strands, as an isomorphism of modules. -/
def extendFmEquiv :
    (Fm i j X).extend.carrier ≃ₗ[k] (Fm i.castSucc j.castSucc X.extend).carrier :=
  LinearEquiv.ofLinearMap (extendFmHom i j X) (extendFmInv i j X)
    (LinearMap.ext fun v => Fm.ext
      (Finsupp.ext fun m => by
        show Fm.p0 i j (Fm.i0 i j _ + Fm.i1 i j _ + Fm.i2 i j _) = _
        simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, add_zero]
        rfl)
      (Finsupp.ext fun m => by
        show Fm.p1 i j (Fm.i0 i j _ + Fm.i1 i j _ + Fm.i2 i j _) = _
        simp only [map_add, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, add_zero, zero_add]
        rfl)
      (Finsupp.ext fun m => by
        show Fm.p2 i j (Fm.i0 i j _ + Fm.i1 i j _ + Fm.i2 i j _) = _
        simp only [map_add, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, zero_add]
        rfl))
    (LinearMap.ext fun u => Finsupp.ext fun m =>
      Fm.i0_p0_add i j X ((show ℕ →₀ (Fm i j X).carrier from u) m))

/-- The comparison map `(Fm i j X)[y] → Fm i j (X[y])` is right-linear and preserves the
bidegree. -/
theorem extendFmHom_isRHom :
    IsRHom (Fm i j X).extend (Fm i.castSucc j.castSucc X.extend) 0 0 (extendFmHom i j X) :=
  Fm.lift_isRHom i.castSucc j.castSucc
    ((Fm.p0_isRHom i j).extend.congr_deg (zero_sub 1).symm (zero_add 1).symm)
    ((Fm.p1_isRHom i j).extend.congr_deg (zero_add 1).symm rfl)
    ((Fm.p2_isRHom i j).extend.congr_deg (zero_sub 1).symm rfl)

/-- The comparison map `(Fm i j X)[y] → Fm i j (X[y])` is a degree-preserving bimodule map. -/
theorem extendFmHom_isBimodHom :
    IsBimodHom (Fm i j X).extend (Fm i.castSucc j.castSucc X.extend) 0 0 (extendFmHom i j X) :=
  (extendFmHom_isRHom i j X).isBimodHom fun p u => by
    induction p using Fin.lastCases with
    | last =>
      refine Fm.ext ?_ ?_ ?_
      · rw [Fm.p0_xl, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fm.p0 i j) u).symm
      · rw [Fm.p1_xl, eps_castSucc_last, zero_smul, add_zero, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fm.p1 i j) u).symm
      · rw [Fm.p2_xl, eps_castSucc_last, zero_smul, add_zero, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange (Fm.p2 i j) u).symm
    | cast p =>
      refine Fm.ext ?_ ?_ ?_
      · rw [Fm.p0_xl]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fm.p0_xl i j p ((show ℕ →₀ (Fm i j X).carrier from u) m)
      · rw [Fm.p1_xl, eps_castSucc_castSucc]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fm.p1_xl i j p ((show ℕ →₀ (Fm i j X).carrier from u) m)
      · rw [Fm.p2_xl, eps_castSucc_castSucc]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => Fm.p2_xl i j p ((show ℕ →₀ (Fm i j X).carrier from u) m)

/-- The comparison map `(Fm i j X)[y] → Fm i j (X[y])` commutes with the differentials. -/
theorem extendFmHom_d (u : (Fm i j X).extend.carrier) :
    extendFmHom i j X ((Fm i j X).extend.d u) =
      (Fm i.castSucc j.castSucc X.extend).d (extendFmHom i j X u) := by
  refine Fm.ext ?_ ?_ ?_
  · rw [Fm.p0_d]
    exact Finsupp.ext fun m => Fm.p0_d i j ((show ℕ →₀ (Fm i j X).carrier from u) m)
  · rw [Fm.p1_d, extend_xl_castSucc]
    exact Finsupp.ext fun m => Fm.p1_d i j ((show ℕ →₀ (Fm i j X).carrier from u) m)
  · rw [Fm.p2_d]
    exact Finsupp.ext fun m => Fm.p2_d i j ((show ℕ →₀ (Fm i j X).carrier from u) m)

/-- Adding a variable commutes with the model of the tensor product with the complex of a
negative crossing of two old strands. -/
theorem HtpyEquiv.extend_Fm :
    HtpyEquiv (Fm i j X).extend (Fm i.castSucc j.castSucc X.extend) :=
  ⟨HtpyData.ofEquiv' (extendFmEquiv i j X) (extendFmHom_isBimodHom i j X) (extendFmHom_d i j X)⟩

end Model

end BimoduleComplex

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

section Regular

/-- A polynomial in the first `n` of `n + 1` variables has the same internal degree as the
polynomial in `n` variables it comes from. -/
theorem rename_castSucc_mem_polyPiece {a : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polyPiece k n a) :
    MvPolynomial.rename Fin.castSucc f ∈ polyPiece k (n + 1) a := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf ⊢
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  rw [← hf hu]
  simp [Finsupp.weight, Finsupp.linearCombination_mapDomain, Function.comp_def]

/-- The power `x_last ^ m` of the last variable has internal degree `2 m`. -/
theorem X_last_pow_mem_polyPiece (m : ℕ) :
    (MvPolynomial.X (Fin.last n) ^ m : MvPolynomial (Fin (n + 1)) k) ∈
      polyPiece k (n + 1) (2 * m) := by
  induction m with
  | zero => simpa using one_mem_polyPiece k (n + 1)
  | succ m ih =>
    have := X_mul_mem_polyPiece k (n + 1) (Fin.last n) _ _ ih
    rw [pow_succ']
    rwa [show (2 : ℤ) * ((m + 1 : ℕ) : ℤ) = 2 * m + 2 by push_cast; ring]

/-- The map from polynomials in a new variable `y` with coefficients in `k[x_1, …, x_n]` to
`k[x_1, …, x_(n+1)]` which reads `y` as the last variable. -/
def extendRegularHom : (ℕ →₀ MvPolynomial (Fin n) k) →ₗ[k] MvPolynomial (Fin (n + 1)) k :=
  Finsupp.lsum k fun m : ℕ =>
    LinearMap.mulLeft k (MvPolynomial.X (Fin.last n) ^ m) ∘ₗ
      (MvPolynomial.rename Fin.castSucc).toLinearMap

variable {k n}

/-- The monomial `f y ^ m` is sent to `x_last ^ m` times `f` read in the first `n` variables. -/
@[simp]
theorem extendRegularHom_single (m : ℕ) (f : MvPolynomial (Fin n) k) :
    extendRegularHom k n (Finsupp.single m f) =
      MvPolynomial.X (Fin.last n) ^ m * MvPolynomial.rename Fin.castSucc f := by
  simp [extendRegularHom]

/-- Multiplication by `y` becomes multiplication by the last variable. -/
theorem extendRegularHom_mulVar (u : ℕ →₀ MvPolynomial (Fin n) k) :
    extendRegularHom k n (mulVar (k := k) _ u) =
      MvPolynomial.X (Fin.last n) * extendRegularHom k n u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, mul_add]
  | single m f => rw [mulVar_single, extendRegularHom_single, extendRegularHom_single, pow_succ',
      mul_assoc]

/-- Multiplication of the coefficients by an old variable becomes multiplication by that
variable. -/
theorem extendRegularHom_mapRange (p : Fin n) (u : ℕ →₀ MvPolynomial (Fin n) k) :
    extendRegularHom k n
        (Finsupp.mapRange.linearMap (LinearMap.mulLeft k (MvPolynomial.X p)) u) =
      MvPolynomial.X p.castSucc * extendRegularHom k n u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, mul_add]
  | single m f =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, extendRegularHom_single,
      extendRegularHom_single, LinearMap.mulLeft_apply, map_mul, MvPolynomial.rename_X,
      mul_left_comm]

/-- The algebra map `k[x_1, …, x_(n+1)] → k[x_1, …, x_n][y]` which reads the last variable as
`y`. -/
def lastVarHom : MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X fun p => Polynomial.C (MvPolynomial.X p))

/-- A polynomial in the first `n` variables is sent to a constant polynomial in `y`. -/
theorem lastVarHom_rename (f : MvPolynomial (Fin n) k) :
    lastVarHom (MvPolynomial.rename Fin.castSucc f) = Polynomial.C f := by
  rw [lastVarHom, MvPolynomial.aeval_rename]
  induction f using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]; simp

/-- The coefficient of `y ^ m` is recovered from the polynomial in `n + 1` variables. -/
theorem coeff_lastVarHom_extendRegularHom (u : ℕ →₀ MvPolynomial (Fin n) k) (m : ℕ) :
    (lastVarHom (extendRegularHom k n u)).coeff m = u m := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, Polynomial.coeff_add, hu, hv, Finsupp.add_apply]
  | single m' f =>
    rw [extendRegularHom_single, map_mul, map_pow, lastVarHom_rename, lastVarHom,
      MvPolynomial.aeval_X, Fin.lastCases_last, mul_comm, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]

/-- Reading `y` as the last variable is injective. -/
theorem extendRegularHom_injective : Function.Injective (extendRegularHom k n) := by
  intro u v h
  refine Finsupp.ext fun m => ?_
  rw [← coeff_lastVarHom_extendRegularHom u m, h, coeff_lastVarHom_extendRegularHom]

/-- Every polynomial in `n + 1` variables is a polynomial in the last variable with
coefficients in the first `n` variables. -/
theorem extendRegularHom_surjective : Function.Surjective (extendRegularHom k n) := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Finsupp.single 0 (MvPolynomial.C a), by simp⟩
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u + v, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨u, rfl⟩ := hp
    induction i using Fin.lastCases with
    | last => exact ⟨mulVar (k := k) _ u, by rw [extendRegularHom_mulVar, mul_comm]⟩
    | cast i =>
      exact ⟨Finsupp.mapRange.linearMap (LinearMap.mulLeft k (MvPolynomial.X i)) u, by
        rw [extendRegularHom_mapRange, mul_comm]⟩

/-- Reading `y` as the last variable preserves the bidegree. -/
theorem extendRegularHom_mem {a b : ℤ} {u : ℕ →₀ MvPolynomial (Fin n) k}
    (hu : u ∈ (regular k n).extendPiece a b) :
    extendRegularHom k n u ∈ (regular k (n + 1)).piece a b := by
  by_cases hb : b = 0
  · subst hb
    rw [regular_piece_zero]
    have hu' : ∀ m : ℕ, u m ∈ polyPiece k n (a - 2 * m) := fun m => by
      have := hu m
      rwa [regular_piece_zero] at this
    rw [extendRegularHom, Finsupp.lsum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    have := mul_mem_polyPiece k (n + 1) _ _ _ _ (X_last_pow_mem_polyPiece k n m)
      (rename_castSucc_mem_polyPiece k n (hu' m))
    rwa [show 2 * (m : ℤ) + (a - 2 * m) = a by ring] at this
  · have hu' : u = 0 := Finsupp.ext fun m => by
      have := hu m
      rwa [regular_piece_of_ne k n _ hb, Submodule.mem_bot] at this
    rw [hu', map_zero]
    exact zero_mem _

variable (k n)

/-- The polynomials in a new variable with coefficients in `k[x_1, …, x_n]` are the polynomials
in `n + 1` variables. -/
def extendRegularEquiv : (regular k n).extend.carrier ≃ₗ[k] (regular k (n + 1)).carrier :=
  LinearEquiv.ofBijective (extendRegularHom k n)
    ⟨extendRegularHom_injective, extendRegularHom_surjective⟩

/-- Reading `y` as the last variable is a degree-preserving bimodule map from `R[y]` to the
polynomial ring in `n + 1` variables. -/
theorem extendRegularEquiv_isBimodHom :
    IsBimodHom (regular k n).extend (regular k (n + 1)) 0 0
      (extendRegularEquiv k n).toLinearMap where
  xl i u := by
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xl_last]
      exact extendRegularHom_mulVar u
    | cast i =>
      rw [extend_xl_castSucc]
      exact extendRegularHom_mapRange i u
  xr i u := by
    induction i using Fin.lastCases with
    | last =>
      rw [extend_xr_last]
      exact extendRegularHom_mulVar u
    | cast i =>
      rw [extend_xr_castSucc]
      exact extendRegularHom_mapRange i u
  mem p q u hu := by
    rw [add_zero, add_zero]
    exact extendRegularHom_mem hu

/-- Adding a variable to the regular bimodule gives the regular bimodule. -/
theorem htpyEquiv_extend_regular : HtpyEquiv (regular k n).extend (regular k (n + 1)) :=
  ⟨HtpyData.ofEquiv' (extendRegularEquiv k n) (extendRegularEquiv_isBimodHom k n) fun u => by
    have h : (regular k n).extend.d u = 0 := Finsupp.ext fun m => rfl
    rw [h, map_zero]
    rfl⟩

end Regular

section Words

/-- **Adding a strand to a Rouquier complex.** The Rouquier complex of a braid word on `n`
strands, read as a word on `n + 1` strands with the same letters, is homotopy equivalent to the
Rouquier complex of the word on `n` strands with a variable added. -/
theorem htpyEquiv_rouquierEH_map_extend (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEH k (n + 1) (w.map fun x => (⟨x.1.val, by omega⟩, x.2)))
      (rouquierEH k n w).extend := by
  induction w with
  | nil => exact (htpyEquiv_extend_regular k n).symm
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b with
    | true =>
      exact ((htpyEquiv_positiveEH_tensor_of _ ih).trans
        (HtpyEquiv.extend_Fp (lo n i) (hi n i) (rouquierEH k n w)).symm).trans
        (positiveEH_tensor k n i (rouquierEH k n w)).symm.extend
    | false =>
      exact ((htpyEquiv_negativeEH_tensor_of _ ih).trans
        (HtpyEquiv.extend_Fm (lo n i) (hi n i) (rouquierEH k n w)).symm).trans
        (negativeEH_tensor k n i (rouquierEH k n w)).symm.extend

end Words

end Soergel
