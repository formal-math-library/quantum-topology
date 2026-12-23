import Canon.NumberTheory.PAdicHodge.Admissible
import Canon.RingTheory.WittVector.Cohen
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open Matrix TensorProduct

noncomputable section

namespace PhiModule

variable {R : Type*} [CommRing R] (σ : R →+* R) {n : Type*} [Fintype n] [DecidableEq n]

/-- The φ-module `M_A` of a square matrix `A`: the free module `R^n` with basis `e_j` and
`ϕ(λ e_j) = σ(λ) Σ_i a_ij e_i`, i.e. `ϕ(v) = A · σ(v)`. For `R = E`, `σ = frobenius E p` and
`A ∈ GL_d(E)` it is the étale φ-module `M_A` over `E`; for `R = O_E` with its Frobenius lift and
`A ∈ GL_d(O_E)` it is `M_A` over `O_E`, and for `R = 𝔼` it is `D_A`. `A` is not required to be
invertible: `M_A` is étale exactly when it is.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark 2.23.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.3.5, p. 38.
Catalogue: nt-con-the-tale-module-m-a-attached-to-a-matrix-a-gl-d-e.
Catalogue: nt-con-tale-module-and-representations-attached-to-a-matrix-a-gl-d. -/
def ofMatrix (A : Matrix n n R) : (n → R) →ₛₗ[σ] (n → R) where
  toFun v := A *ᵥ fun i => σ (v i)
  map_add' v w := by rw [← mulVec_add]; congr 1; ext i; simp only [Pi.add_apply, map_add]
  map_smul' r v := by
    rw [← mulVec_smul]; congr 1; ext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]

/-- The dual of the φ-module `M_A` (`A` invertible): `Hom_R(R^n, R)` with
`ϕ^∨(f) = Σ_j σ(f(e_j)) e_j^* ∘ A⁻¹`, the unique semilinear map with
`ϕ^∨(f)(ϕ(v)) = σ(f(v))`; in the dual basis it is `M_{(A⁻¹)ᵀ}`. It is the duality of the Tannakian
structure on étale φ-modules over a field `E`, and the duality for free étale φ-modules over `O_E`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Remark 2.34, p. 38.
Catalogue: nt-con-tannakian-structure-on-m-t-e-and-tensor-product-and-dualitie. -/
def dualOfMatrix (A : GL n R) : Module.Dual R (n → R) →ₛₗ[σ] Module.Dual R (n → R) where
  toFun f := ∑ j, σ (f (Pi.single j 1)) •
    ((LinearMap.proj j : (n → R) →ₗ[R] R) ∘ₗ (↑A⁻¹ : Matrix n n R).mulVecLin)
  map_add' f g := by simp only [LinearMap.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, mul_smul,
    Finset.smul_sum]

variable {σ} {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c)
  {B : Type*} [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B] (σB : B →ₛₗ[σ] B)
  {M : Type*} [AddCommGroup M] [Module R M] (φ : M →ₛₗ[σ] M)

/-- `V(M) = (B ⊗_R M)^{ϕ=1}`, the fixed points of `ϕ(λ ⊗ x) = σ_B(λ) ⊗ ϕ(x)` on `B ⊗_R M`, a
`Λ`-module. For `R = O_E`, `B = Ô_{E^ur}` and `Λ = ℤ_p` it is the `ℤ_p`-representation `V(M)`; for
`R = E`, `B = E^s`, `Λ = 𝔽_p` it is `V(M)` of a φ-module over `E`; `T_A = V(M_A)`, `V_A = V(D_A)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 36, prose, and (2.25).
Catalogue: nt-con-p-representation-attached-to-an-tale-module. -/
def fixedPoints : Submodule Λ (B ⊗[R] M) where
  carrier := {y | TensorProduct.map σB φ y = y}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
  zero_mem' := map_zero _
  smul_mem' c y hy := by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [← algebraMap_smul R c y, LinearMap.map_smulₛₗ, hΛ, hy]

variable {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G R B]

/-- The action of `G` on `V(M) ⊆ B ⊗_R M`, `g(λ ⊗ x) = g(λ) ⊗ x`; it preserves `V(M)` because
`G` commutes with `σ_B`. For `B = Ô_{E^ur}` this is the `G`-action making `V(M)` a representation.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 36, prose, and (2.25).
Catalogue: nt-con-p-representation-attached-to-an-tale-module. -/
def fixedPointsRep (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b) :
    Representation Λ G (fixedPoints hΛ σB φ) where
  toFun g := (((DistribMulAction.toModuleEnd R B g).rTensor M).restrictScalars Λ).restrict
    fun y hy => by
      have key : ∀ z : B ⊗[R] M, TensorProduct.map σB φ
          ((DistribMulAction.toModuleEnd R B g).rTensor M z) =
          (DistribMulAction.toModuleEnd R B g).rTensor M (TensorProduct.map σB φ z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b m => simp only [DistribMulAction.toModuleEnd_apply, LinearMap.rTensor_tmul,
            DistribSMul.toLinearMap_apply, map_tmul, hG]
        | add z w hz hw => simp only [map_add, hz, hw]
      simp only [fixedPoints, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, LinearMap.restrictScalars_apply] at hy ⊢
      rw [key]; simp only [DistribMulAction.toModuleEnd_apply, hy]
  map_one' := LinearMap.ext fun y => Subtype.ext <| by
    simp only [map_one, Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.coe_restrict_apply,
      LinearMap.restrictScalars_apply, LinearMap.id_apply]
  map_mul' g h := LinearMap.ext fun y => Subtype.ext <| by
    simp only [map_mul, LinearMap.rTensor_mul, LinearMap.coe_restrict_apply, Module.End.mul_apply,
      LinearMap.restrictScalars_apply]

end PhiModule

/-- The Cohen-ring lifts inside an ambient field `L`, over a Cohen ring `O = O_E` of `E`: for each
intermediate field `F` of `E^s/E` a subring `O_F ⊆ L` containing the image of `O_E`, with a
reduction `O_F → F` making `O_F` a Cohen ring of `F` when `F/E` is finite separable, such that
`F ⊆ F'` gives `O_F ⊆ O_F'` compatibly with the reductions, which extend `O_E → E`. For `E^s` a
separable closure these are the rings `O_{𝔼_F}` (unique up to unique isomorphism, Theorem A.45).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.3.2, p. 34, prose and display
(2.21).
Catalogue: nt-con-maximal-unramified-extension. -/
structure UnramifiedCohenLifts (p : ℕ) (O E Es L : Type*) [CommRing O] [Field E] [Field Es]
    [Field L] [Algebra O E] [Algebra E Es] [Algebra O L] where
  /-- `O = O_E` is a Cohen ring of `E`. -/
  isCohenRing_base : IsCohenRing p O E
  /-- The ring `O_F ⊆ L` lifting `F`. -/
  ring : IntermediateField E Es → Subalgebra O L
  /-- The reduction map `O_F → F`. -/
  reduction (F : IntermediateField E Es) : ring F →+* F
  /-- `O_F` is a Cohen ring of `F` when `F/E` is finite separable. -/
  isCohenRing (F : IntermediateField E Es) [FiniteDimensional E F] [Algebra.IsSeparable E F] :
    letI := (reduction F).toAlgebra
    IsCohenRing p (ring F) F
  /-- `F ⊆ F'` gives `O_F ⊆ O_F'`. -/
  monotone : Monotone ring
  /-- The reductions are compatible with the inclusions `O_F ⊆ O_F'`. -/
  reduction_inclusion {F F' : IntermediateField E Es} (h : F ≤ F') (x : ring F) :
    (reduction F' ⟨x, monotone h x.2⟩ : Es) = reduction F x
  /-- The reductions extend `O_E → E`. -/
  reduction_algebraMap (F : IntermediateField E Es) (x : O) :
    (reduction F (algebraMap O (ring F) x) : Es) = algebraMap E Es (algebraMap O E x)

/-- The maximal unramified extension `𝔼^ur = ⋃_{F ∈ S} 𝔼_F ⊆ L`, `S` the finite separable
extensions of `E` inside `E^s`: the subfield of `L` generated by the rings `O_F`, `F ∈ S` (the
union of the fields `𝔼_F = O_F[1/p]`, a directed union).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.3.2, p. 34, prose and display
(2.21).
Catalogue: nt-con-maximal-unramified-extension. -/
def UnramifiedCohenLifts.maxUnramified {p : ℕ} {O E Es L : Type*} [CommRing O] [Field E]
    [Field Es] [Field L] [Algebra O E] [Algebra E Es] [Algebra O L]
    (U : UnramifiedCohenLifts p O E Es L) : Subfield L :=
  Subfield.closure (⋃ (F : IntermediateField E Es) (_ : FiniteDimensional E F)
    (_ : Algebra.IsSeparable E F), (U.ring F : Set L))

namespace Representation

variable {R : Type*} [CommRing R] {σ : R →+* R} {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B]
  {G : Type*} [Monoid G] [DistribMulAction G B] [SMulCommClass G R B] [SMulCommClass G Λ B]
  {T : Type*} [AddCommGroup T] [Module Λ T] (ρ : Representation Λ G T)

/-- `M(T) = (B ⊗_Λ T)^G` for `g(λ ⊗ t) = g(λ) ⊗ ρ(g)(t)`, an `R`-module through `B`. For
`R = O_E`, `B = Ô_{E^ur}`, `Λ = ℤ_p` it is the étale φ-module `M(T)` of a `ℤ_p`-representation `T`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 35, prose, and (2.23)-(2.24).
Catalogue: nt-con-tale-module-attached-to-a-p-representation. -/
def phiModule : Submodule R (B ⊗[Λ] T) where
  carrier := {x | ∀ g : G, ((ofDistribMulAction Λ G B).tprod ρ) g x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' r x hx g := by
    rw [show ∀ y : B ⊗[Λ] T, ((ofDistribMulAction Λ G B).tprod ρ) g (r • y) =
        r • ((ofDistribMulAction Λ G B).tprod ρ) g y from fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul b t => simp only [tprod_apply, smul_tmul', map_tmul, ofDistribMulAction_apply_apply,
          smul_comm g r b]
      | add y z hy hz => simp only [smul_add, map_add, hy, hz], hx g]

/-- The Frobenius `ϕ(λ ⊗ t) = σ_B(λ) ⊗ t` of `M(T)`, a `σ`-semilinear endomorphism. It preserves
`M(T)` because `G` commutes with `σ_B`; `σ_B` is `Λ`-linear because `σ` fixes `Λ`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 35, prose, and (2.23)-(2.24).
Catalogue: nt-con-tale-module-attached-to-a-p-representation. -/
def phiModuleFrobenius (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c)
    (σB : B →ₛₗ[σ] B) (hG : ∀ (g : G) (b : B), σB (g • b) = g • σB b) :
    ρ.phiModule (R := R) B →ₛₗ[σ] ρ.phiModule (R := R) B :=
  let s : B →ₗ[Λ] B :=
    { toFun := σB
      map_add' := σB.map_add
      map_smul' := fun c b => by
        rw [← algebraMap_smul R c b, LinearMap.map_smulₛₗ, hΛ, algebraMap_smul, RingHom.id_apply] }
  have hs : ∀ (r : R) (y : B ⊗[Λ] T), s.rTensor T (r • y) = σ r • s.rTensor T y := fun r y => by
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b t => simp only [smul_tmul', LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.map_smulₛₗ, s]
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
  { toFun := fun x => ⟨s.rTensor T x, by
      obtain ⟨x, hx⟩ := x
      simp only [phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq] at hx ⊢
      intro g
      conv_rhs => rw [← hx g]
      clear hx
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b t => simp only [tprod_apply, LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          map_tmul, ofDistribMulAction_apply_apply, hG, s]
      | add x y hx hy => simp only [map_add, hx, hy]⟩
    map_add' := fun x y => Subtype.ext (map_add _ _ _)
    map_smul' := fun r x => Subtype.ext (hs r x) }

end Representation
