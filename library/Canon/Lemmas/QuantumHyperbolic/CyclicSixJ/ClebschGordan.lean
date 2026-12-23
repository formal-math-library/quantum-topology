/-
The Clebsch–Gordan operators of the standard cyclic representations of the quantum Borel algebra.
-/
import Canon.Lemmas.QuantumHyperbolic.CyclicSixJ.Borel
import Canon.Lemmas.SpineCalculus.Dilogarithm.Pentagon
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Clebsch–Gordan operators

Let `ρ` and `μ` be standard cyclic representations of the quantum Borel algebra. Their tensor
product is a sum of `N` copies of a standard representation `σ`, a product of `ρ` and `μ`
(`StandardRep.IsProduct`). The Clebsch–Gordan operators embed `σ` into the tensor product. Their
coordinates are entries of the matrix quantum dilogarithm, at a point of the curve
`x ^ N + y ^ N = z ^ N` given by `ρ`, `μ` and `σ`.

## Main definitions

* `QuantumHyperbolic.StandardRep.IsProduct N ρ μ σ`: products of standard representations.
* `QuantumHyperbolic.clebschGordan N ρ μ σ α`: the Clebsch–Gordan operators.

## Main results

* `QuantumHyperbolic.StandardRep.IsProduct.clebschGordan_mem`: the operators are equivariant.
* `QuantumHyperbolic.StandardRep.IsProduct.exists_basis`: they form a basis of the space of
  equivariant maps.
-/

noncomputable section

open scoped TensorProduct
open SpineCalculus.Dilogarithm

namespace QuantumHyperbolic

variable (N : ℕ) [NeZero N]

/-- The coordinates of the tensors of two vectors, for the standard bases. -/
def coord : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ) ≃ₗ[ℂ] ZMod N × ZMod N → ℂ :=
  ((Pi.basisFun ℂ (ZMod N)).tensorProduct (Pi.basisFun ℂ (ZMod N))).equivFun

variable {N}

theorem coord_tmul (v w : ZMod N → ℂ) (p : ZMod N × ZMod N) :
    coord N (v ⊗ₜ w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [coord, Module.Basis.equivFun_apply, mul_comm]

theorem coord_tensor_E (ρ μ : StandardRep) (T : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ))
    (i j : ZMod N) : coord N (Borel.tensor (ρ.rep N) (μ.rep N) (Borel.gen _ .E) T) (i, j) =
      ρ.t ^ 2 * μ.t ^ 2 * ZMod.stdAddChar (i + j) * coord N T (i, j) := by
  induction T with
  | zero => simp
  | tmul v w =>
    rw [Borel.tensor_E_tmul, coord_tmul, coord_tmul, StandardRep.rep_E_apply,
      StandardRep.rep_E_apply, AddChar.map_add_eq_mul]
    ring
  | add T T' h h' => simp only [map_add, Pi.add_apply, h, h', mul_add]

theorem coord_tensor_D (ρ μ : StandardRep) (T : (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ))
    (i j : ZMod N) : coord N (Borel.tensor (ρ.rep N) (μ.rep N) (Borel.gen _ .D) T) (i, j) =
      ρ.t ^ 2 * ZMod.stdAddChar i * (μ.t * μ.x) * coord N T (i, j - 1) +
        ρ.t * ρ.x * coord N T (i - 1, j) := by
  induction T with
  | zero => simp
  | tmul v w =>
    rw [Borel.tensor_D_tmul, map_add, Pi.add_apply, coord_tmul, coord_tmul, coord_tmul, coord_tmul,
      StandardRep.rep_E_apply, StandardRep.rep_D_apply, StandardRep.rep_D_apply]
    ring
  | add T T' h h' =>
    simp only [map_add, Pi.add_apply, h, h']
    ring

/-- The entries of the matrix quantum dilogarithm that can differ from zero. -/
theorem matrixDilog_add (x y z : ℂ) (α i j : ZMod N) : matrixDilog N x y z α (i + j) i j =
    dilogH N (z / x) * chi N (α * j + half N * α ^ 2) * omega N (x / z) (y / z) 1 (i - α) := by
  rw [matrixDilog, if_pos rfl, ← omega_eq_ratio, half]

/-- Vectors of a submodule with linearly independent images under a map to `ι → k` that is injective
on the submodule form a basis of it. -/
theorem exists_basis_of_linearIndependent {k P ι : Type*} [Field k] [AddCommGroup P] [Module k P]
    [Fintype ι] {M : Submodule k P} (ev : P →ₗ[k] ι → k) (hev : ∀ U ∈ M, ev U = 0 → U = 0)
    (K : ι → P) (hK : ∀ i, K i ∈ M) (h : LinearIndependent k (ev ∘ K)) :
    ∃ b : Module.Basis ι k M, ∀ i, (b i : P) = K i := by
  have hinj : Function.Injective (ev ∘ₗ M.subtype) :=
    (injective_iff_map_eq_zero _).2 fun U hU => Subtype.ext (hev U U.2 hU)
  have : Module.Finite k M := Module.Finite.of_injective _ hinj
  have hK' : LinearIndependent k fun i => (⟨K i, hK i⟩ : M) :=
    LinearIndependent.of_comp (ev ∘ₗ M.subtype) h
  have hc : Fintype.card ι = Module.finrank k M := hK'.fintype_card_le_finrank.antisymm <| by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hK' hc, fun i => by simp⟩

/-! ### Clebsch–Gordan operators -/

variable (N) in
/-- The standard representation `σ` is a *product* of `ρ` and `μ`: the upper triangular matrix with
the entries `t ^ N`, `x ^ N` and `t ^ (-N)` of `σ` is the product of those of `ρ` and `μ`. -/
structure StandardRep.IsProduct (ρ μ σ : StandardRep) : Prop where
  /-- The numbers `t` are multiplied. -/
  t_eq : σ.t = ρ.t * μ.t
  /-- The relation of the `N`-th powers of the numbers `x`. -/
  x_pow : (σ.x : ℂ) ^ N = ρ.t ^ N * μ.x ^ N + ρ.x ^ N / μ.t ^ N

variable (N) in
/-- The *Clebsch–Gordan operator* with number `α` for a product `σ` of `ρ` and `μ`: it takes the
basis vector `e k` to the sum of the `R α k i j • e i ⊗ e j`, where `R` is the matrix quantum
dilogarithm at the point `(t x', x / t', x'')`, with the numbers `t, x` of `ρ`, `t', x'` of `μ` and
`x''` of `σ`. -/
def clebschGordan (ρ μ σ : StandardRep) (α : ZMod N) :
    (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ) :=
  Matrix.toLin (Pi.basisFun ℂ (ZMod N))
    ((Pi.basisFun ℂ (ZMod N)).tensorProduct (Pi.basisFun ℂ (ZMod N)))
    (Matrix.of fun p k => matrixDilog N (ρ.t * μ.x) (ρ.x / μ.t) σ.x α k p.1 p.2)

theorem coord_clebschGordan (ρ μ σ : StandardRep) (α : ZMod N) (v : ZMod N → ℂ) (i j : ZMod N) :
    coord N (clebschGordan N ρ μ σ α v) (i, j) =
      matrixDilog N (ρ.t * μ.x) (ρ.x / μ.t) σ.x α (i + j) i j * v (i + j) := by
  rw [coord, Module.Basis.equivFun_apply, clebschGordan, Matrix.repr_toLin]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (i + j)]
  · simp
  · intro k _ hk
    simp [matrixDilog, hk.symm]
  · simp

namespace StandardRep.IsProduct

variable {ρ μ σ : StandardRep} (h : IsProduct N ρ μ σ)
include h

omit [NeZero N] in
/-- The parameters of the Clebsch–Gordan operators are a point of the curve. -/
theorem curve : (ρ.t * μ.x / σ.x : ℂ) ^ N + (ρ.x / μ.t / σ.x : ℂ) ^ N = 1 := by
  have hσ : (σ.x : ℂ) ^ N ≠ 0 := pow_ne_zero _ σ.x.ne_zero
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq hσ, mul_pow, div_pow, h.x_pow]

/-- The Clebsch–Gordan operators are equivariant. -/
theorem clebschGordan_mem (α : ZMod N) : clebschGordan N ρ μ σ α ∈
    Borel.intertwiners (σ.rep N) (Borel.tensor (ρ.rep N) (μ.rep N)) := by
  have ht : (σ.t : ℂ) = ρ.t * μ.t := congrArg Units.val h.t_eq
  refine Borel.mem_intertwiners_iff.2 ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩ <;>
    refine (coord N).injective (funext fun ⟨i, j⟩ => ?_) <;>
    simp only [LinearMap.comp_apply]
  · rw [coord_clebschGordan, coord_tensor_E, coord_clebschGordan, StandardRep.rep_E_apply, ht]
    ring
  · rw [coord_clebschGordan, coord_tensor_D, coord_clebschGordan, coord_clebschGordan,
      StandardRep.rep_D_apply, ht, matrixDilog_add, matrixDilog_add, matrixDilog_add,
      show i + (j - 1) = i + j - 1 by ring, show i - 1 + j = i + j - 1 by ring,
      show i - 1 - α = i - α - 1 by ring]
    have hv : (ρ.x / μ.t / σ.x : ℂ) ≠ 0 := by simp
    have hr := omega_rec h.curve hv (i - α)
    have h₁ : chi N i * chi N (α * (j - 1) + half N * α ^ 2) =
        chi N (i - α) * chi N (α * j + half N * α ^ 2) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have hx : (σ.x : ℂ) * (ρ.t * μ.x / σ.x) = ρ.t * μ.x := by field_simp
    have hy : (σ.x : ℂ) * (ρ.x / μ.t / σ.x) * μ.t = ρ.x := by field_simp
    generalize (ρ.t * μ.x / σ.x : ℂ) = a at *
    generalize (ρ.x / μ.t / σ.x : ℂ) = b at *
    generalize dilogH N _ = H, omega N a b 1 (i - α) = w, omega N a b 1 (i - α - 1) = w',
      v (i + j - 1) = V, chi N (α * (j - 1) + half N * α ^ 2) = C',
      chi N (α * j + half N * α ^ 2) = C at *
    linear_combination -(ρ.t ^ 2 * μ.t * μ.x * H * w * V) * h₁ +
      H * V * C * ρ.t * μ.t * σ.x * hr + H * V * C * ρ.t * μ.t * chi N (i - α) * w * hx +
      H * V * C * ρ.t * w' * hy

omit h in
/-- An equivariant map vanishes if the coordinates `(0, j)` of the images of the vectors `e j`
do. -/
theorem eq_zero_of_coord {U : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)}
    (hσ : σ.t = ρ.t * μ.t)
    (hU : U ∈ Borel.intertwiners (σ.rep N) (Borel.tensor (ρ.rep N) (μ.rep N)))
    (h0 : ∀ j, coord N (U (Pi.single j 1)) (0, j) = 0) : U = 0 := by
  obtain ⟨hE, hD⟩ := Borel.mem_intertwiners_iff.1 hU
  have ht : (σ.t : ℂ) = ρ.t * μ.t := congrArg Units.val hσ
  have hne (i j k : ZMod N) (hk : i + j ≠ k) : coord N (U (Pi.single k 1)) (i, j) = 0 := by
    have h := congrFun (congrArg (coord N) (LinearMap.congr_fun hE (Pi.single k 1))) (i, j)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coord_tensor_E, rep_E_single, map_smul,
      map_smul, Pi.smul_apply, smul_eq_mul, ht, mul_pow] at h
    have h' : (ρ.t ^ 2 * μ.t ^ 2 : ℂ) * ((chi N k - chi N (i + j)) *
        coord N (U (Pi.single k 1)) (i, j)) = 0 := by linear_combination h
    have hc : chi N k - chi N (i + j) ≠ 0 :=
      sub_ne_zero.2 fun e => hk (ZMod.injective_stdAddChar e).symm
    simpa [hc] using h'
  have hstep (i : ZMod N) (hi : ∀ j, coord N (U (Pi.single (i + j) 1)) (i, j) = 0) (j : ZMod N) :
      coord N (U (Pi.single (i - 1 + j) 1)) (i - 1, j) = 0 := by
    have h := congrFun (congrArg (coord N) (LinearMap.congr_fun hD (Pi.single (i - 1 + j) 1)))
      (i, j)
    have e' : i - 1 + j = i + (j - 1) := by ring
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coord_tensor_D, rep_D_single, map_smul,
      map_smul, Pi.smul_apply, show i - 1 + j + 1 = i + j by ring, hi j, e', hi (j - 1)] at h
    rw [e']
    simpa using h
  have hrow (n : ZMod N) : ∀ j, coord N (U (Pi.single (-n + j) 1)) (-n, j) = 0 := by
    induction n using zmod_induction with
    | h0 => simpa using h0
    | hs n ih => simpa [sub_eq_add_neg, add_comm, add_left_comm] using hstep (-n) ih
  refine (Pi.basisFun ℂ (ZMod N)).ext fun k => (coord N).injective (funext fun ⟨i, j⟩ => ?_)
  rw [Pi.basisFun_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply]
  obtain rfl | hk := eq_or_ne (i + j) k
  · simpa using hrow (-i) j
  · exact hne i j k hk

/-- **The Clebsch–Gordan operators form a basis** of the space of equivariant maps from a product of
two standard representations to their tensor product. -/
theorem exists_basis : ∃ b : Module.Basis (ZMod N) ℂ
      (Borel.intertwiners (σ.rep N) (Borel.tensor (ρ.rep N) (μ.rep N))),
    ∀ α, (b α : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) =
      clebschGordan N ρ μ σ α := by
  let ev : ((ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) ⊗[ℂ] (ZMod N → ℂ)) →ₗ[ℂ] ZMod N → ℂ :=
    LinearMap.pi fun j => LinearMap.proj (0, j) ∘ₗ (coord N).toLinearMap ∘ₗ
      LinearMap.applyₗ (Pi.single j 1)
  have hev (U) (j : ZMod N) : ev U j = coord N (U (Pi.single j 1)) (0, j) := rfl
  refine exists_basis_of_linearIndependent
    (M := Borel.intertwiners (σ.rep N) (Borel.tensor (ρ.rep N) (μ.rep N))) ev
    (fun U hU h0 => eq_zero_of_coord h.t_eq hU fun j => by rw [← hev, h0, Pi.zero_apply])
    (clebschGordan N ρ μ σ) h.clebschGordan_mem ?_
  have hb : (ρ.x / μ.t / σ.x : ℂ) ≠ 0 := by simp
  have ha : (ρ.t * μ.x / σ.x : ℂ) ≠ 0 := by simp
  have hH : dilogH N (σ.x / (ρ.t * μ.x)) ≠ 0 := by
    rw [← inv_div]
    refine dilogH_ne_zero (inv_ne_zero ha) ?_
    rw [inv_pow, Ne, inv_eq_one]
    exact pow_ne_one h.curve hb
  have hli := ((AddChar.linearIndependent (ZMod N) ℂ).comp _ <|
    AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N)).units_smul fun α =>
    Units.mk0 (dilogH N (σ.x / (ρ.t * μ.x)) * chi N (half N * α ^ 2) *
      omega N (ρ.t * μ.x / σ.x) (ρ.x / μ.t / σ.x) 1 (0 - α))
      (mul_ne_zero (mul_ne_zero hH (chi_ne_zero _)) (omega_ne_zero h.curve hb _))
  convert hli using 1
  refine funext fun α => funext fun j => ?_
  rw [Function.comp_apply, hev, coord_clebschGordan, matrixDilog_add]
  simp [Units.smul_def, AddChar.map_add_eq_mul]
  ring

end StandardRep.IsProduct

end QuantumHyperbolic
