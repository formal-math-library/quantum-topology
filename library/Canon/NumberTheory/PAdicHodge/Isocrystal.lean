import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Isocrystal

set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped Isocrystal TensorProduct

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (D : Type*) [AddCommGroup D] [Isocrystal p k D]

/-- A `φ`-isocrystal over `K`: a `(φ, N)`-module `D` over `K₀ = K(p, k)` with `dim_{K₀} D < ∞` and
`φ` bijective. `(D, φ)` is the Mathlib isocrystal on `D`, with `φ = Φ(p, k)` a `σ`-semilinear
automorphism. The structure adds finite-dimensionality and the monodromy `N`, a `K₀`-linear map
with `N φ = p φ N`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.47, p. 137,
unnumbered.
Catalogue: nt-def-isocrystal-2. -/
structure PhiIsocrystal where
  /-- `dim_{K₀} D < ∞`. -/
  finiteDimensional : FiniteDimensional K(p, k) D
  /-- The monodromy operator `N`. -/
  monodromy : D →ₗ[K(p, k)] D
  /-- `N φ = p φ N`. -/
  monodromy_frobenius : ∀ d, monodromy (Isocrystal.frobenius p k (V := D) d) =
    (p : K(p, k)) • Isocrystal.frobenius p k (V := D) (monodromy d)

/-- The scalar extension `K₀ → K̂₀^un = W(k̄)[1/p]` induced by `k → k̄` (an algebraic closure).
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
@[instance_reducible]
def FractionRing.algebraAlgebraicClosure : Algebra K(p, k) K(p, AlgebraicClosure k) :=
  (IsFractionRing.map (WittVector.map_injective (p := p) _
    (algebraMap k (AlgebraicClosure k)).injective) : K(p, k) →+* _).toAlgebra

attribute [local instance] FractionRing.algebraAlgebraicClosure

namespace Isocrystal

variable {p k} in
/-- `τ ⊗ ψ` on `K̄₀ ⊗_{K₀} D`, for `τ` on `K̄₀` and `ψ` an `s`-semilinear map with `τ|_{K₀} = s`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def baseChangeAddHom {s : K(p, k) →+* K(p, k)}
    {τ : K(p, AlgebraicClosure k) →+* K(p, AlgebraicClosure k)}
    (h : ∀ a, τ (algebraMap K(p, k) _ a) = algebraMap K(p, k) _ (s a)) (ψ : D →ₛₗ[s] D) :
    K(p, AlgebraicClosure k) ⊗[K(p, k)] D →+ K(p, AlgebraicClosure k) ⊗[K(p, k)] D :=
  TensorProduct.liftAddHom
    { toFun := fun c =>
        { toFun := fun d => τ c ⊗ₜ ψ d
          map_zero' := by simp only [map_zero, TensorProduct.tmul_zero]
          map_add' := fun _ _ => by simp only [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        ext
        simp only [map_zero, TensorProduct.zero_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          AddMonoidHom.zero_apply]
      map_add' := fun _ _ => by
        ext
        simp only [map_add, TensorProduct.add_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          AddMonoidHom.add_apply] }
    fun a c d => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.map_smulₛₗ, TensorProduct.tmul_smul]
      rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def, TensorProduct.smul_tmul']

/-- The scalar extension `D̂ = K̂₀^un ⊗_{K₀} D` of an isocrystal, `K̂₀^un = K(p, k̄)`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def BaseChange : Type _ := K(p, AlgebraicClosure k) ⊗[K(p, k)] D
deriving AddCommGroup, Module K(p, AlgebraicClosure k)

/-- The Frobenius `φ_D̂(c ⊗ d) = σ(c) ⊗ φ_D(d)` of `D̂`, a bijective semilinear map.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
def baseChangeFrobenius : (K(p, AlgebraicClosure k) ⊗[K(p, k)] D) ≃ᶠˡ[p, AlgebraicClosure k]
  (K(p, AlgebraicClosure k) ⊗[K(p, k)] D) := by
  have h : ∀ a, φ(p, AlgebraicClosure k) (algebraMap K(p, k) _ a) =
      algebraMap K(p, k) K(p, AlgebraicClosure k) (φ(p, k) a) := fun a => by
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (WittVector p k))
      (j := φ(p, AlgebraicClosure k).comp (algebraMap K(p, k) K(p, AlgebraicClosure k)))
      (k := (algebraMap K(p, k) K(p, AlgebraicClosure k)).comp φ(p, k))
      (RingHom.ext fun w => ?_)) a
    simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, IsFractionRing.map,
      IsLocalization.map_eq, FractionRing.frobeniusRingHom, RingEquiv.coe_toRingHom,
      FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    ext n
    simp only [frobeniusEquiv_apply, coeff_frobenius_charP, map_coeff, map_pow]
  have h' : ∀ a, (FractionRing.frobenius p (AlgebraicClosure k)).symm (algebraMap K(p, k) _ a) =
      algebraMap K(p, k) K(p, AlgebraicClosure k) ((FractionRing.frobenius p k).symm a) := fun a =>
    (FractionRing.frobenius p (AlgebraicClosure k)).symm_apply_eq.2 <|
      ((h _).trans (congrArg _ ((FractionRing.frobenius p k).apply_symm_apply a))).symm
  exact
    { toFun := baseChangeAddHom D h (Isocrystal.frobenius p k (V := D)).toLinearMap
      invFun := baseChangeAddHom D (s := ((FractionRing.frobenius p k).symm : K(p, k) →+* _))
        (τ := ((FractionRing.frobenius p (AlgebraicClosure k)).symm : _ →+* _)) h'
        (Isocrystal.frobenius p k (V := D)).symm.toLinearMap
      map_add' := map_add _
      map_smul' := fun c t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul a d => simp only [baseChangeAddHom, TensorProduct.smul_tmul',
            TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul,
            map_mul]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      left_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a d =>
          simp only [baseChangeAddHom, RingHom.coe_coe, FractionRing.frobeniusRingHom,
            LinearEquiv.coe_coe, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, RingEquiv.symm_apply_apply]
          exact congrArg _ ((Isocrystal.frobenius p k (V := D)).symm_apply_apply d)
        | add x y hx hy => simp only [map_add, hx, hy]
      right_inv := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul a d =>
          simp only [baseChangeAddHom, FractionRing.frobeniusRingHom, RingHom.coe_coe,
            LinearEquiv.coe_coe, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, RingEquiv.apply_symm_apply]
          exact congrArg _ ((Isocrystal.frobenius p k (V := D)).apply_symm_apply d)
        | add x y hx hy => simp only [map_add, hx, hy] }

/-- `D̂` as an isocrystal over `K(p, k̄)`, with Frobenius `σ ⊗ φ_D`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
instance BaseChange.instIsocrystal : Isocrystal p (AlgebraicClosure k) (BaseChange p k D) where
  frob := baseChangeFrobenius p k D

/-- For `D` finite-dimensional over `K₀`, `D̂ = K̂₀^un ⊗_{K₀} D` is finite over `K̂₀^un`, of the
same dimension.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 8.1.5.
Catalogue: nt-def-slope-and-isoclinic-isocrystal. -/
instance BaseChange.instModuleFinite [FiniteDimensional K(p, k) D] :
    Module.Finite K(p, AlgebraicClosure k) (BaseChange p k D) :=
  inferInstanceAs (Module.Finite K(p, AlgebraicClosure k) (K(p, AlgebraicClosure k) ⊗[K(p, k)] D))

/-- The part `D_α` of slope `α` of an isocrystal `D` over `K₀`. If `k` is algebraically closed and
`α = r/s` in lowest terms (`r = α.num`, `s = α.den ≥ 1`), it is the subspace generated by the `d`
with `φ^s d = p^r d`. Over any other perfect `k` such `d` may be missing, and `D_α` consists of the
`d ∈ D` that lie in the subspace so generated of the scalar extension of `D` to `k̄`. For
`dim D < ∞`, `D = ⊕_α D_α`, a finite sum (Dieudonné–Manin).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.47, p. 137-138,
unnumbered.
Catalogue: nt-con-dieudonn-manin-slope-decomposition. -/
def slopePart (α : ℚ) : Submodule K(p, k) D :=
  ((Submodule.span K(p, AlgebraicClosure k)
    {x | (⇑(baseChangeFrobenius p k D))^[α.den] x =
      (p : K(p, AlgebraicClosure k)) ^ α.num • x}).restrictScalars K(p, k)).comap
    (TensorProduct.mk K(p, k) K(p, AlgebraicClosure k) D 1)

/-- The Newton number `t_N(D) = v_p(λ)`, where `λ` is the determinant of the matrix of `φ` in a
basis of `D` (the basis `Module.finBasis`). In dimension `1`, `λ` is the matrix of `φ` itself. In
dimension `h`, `λ` is the matrix of `φ` on `∧^h D`. `v_p` is the normalised (`v_p(p) = 1`) valuation
of `K₀ = Frac W(k)`: this is `-log` of the adic valuation of the maximal ideal of the DVR `W(k)`.
Since `v_p ∘ σ = v_p`, the value does not depend on the basis.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.38.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.4.1 i), ii).
Catalogue: nt-def-newton-number-of-a-filtered-isocrystal. -/
def newtonNumber [FiniteDimensional K(p, k) D] : ℤ :=
  -WithZero.log ((IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
    (Matrix.of fun i j ↦ (finBasis K(p, k) D).repr
      (Isocrystal.frobenius p k (V := D) (finBasis K(p, k) D j)) i).det)

end Isocrystal

end WittVector

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Hodge number `t_H(Δ)` of a finite-dimensional filtered `K`-vector space `(Δ, Fil^•)`:
`Σ_i i · dim_K (Fil^i Δ / Fil^{i+1} Δ)`. In dimension `1` this is the unique `i` with
`Fil^i Δ = Δ` and `Fil^{i+1} Δ = 0`. In dimension `h` it is `t_H(∧^h Δ)`. The family `F` is the
filtration `i ↦ Fil^i Δ`. The value is `0` (junk) if infinitely many jumps occur.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.44.
Catalogue: nt-def-hodge-number-of-a-filtered-vector-space. -/
def hodgeNumber (F : ℤ → Submodule K V) : ℤ :=
  FilteredPhiNModule.tH F ⊤

end Submodule

namespace FilteredPhiNModule

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} {G : Type*}
  [Group G] [MulSemiringAction G L₀] {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- The Hodge number `t_H(D) := t_H(D_K)` of a filtered `(φ, N)`-module. It is the Hodge number of
the filtration `Fil^•` on the base change `D_L = L ⊗_{L₀} D`. For `L = K` this is `D_K`; the
source's filtered `(φ, N)`-modules over `K` are the case of trivial `G`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, equation (6.18), p. 138.
Catalogue: nt-not-hodge-number-of-a-filtered-n-module. -/
def hodgeNumber (M : FilteredPhiNModule p σ G L hG D) : ℤ :=
  Submodule.hodgeNumber M.fil

end FilteredPhiNModule
