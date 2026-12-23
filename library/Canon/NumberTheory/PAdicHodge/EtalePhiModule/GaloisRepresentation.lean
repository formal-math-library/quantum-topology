import Canon.NumberTheory.PAdicHodge.FieldOfNorms
import Mathlib.RepresentationTheory.Intertwining

open TensorProduct

noncomputable section

namespace BTilde

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [CharP F p]

/-- The ring of integers `Ô` of the `p`-adic completion of a subfield `E ⊆ B̃`: the `p`-adic
closure in `W(F)` of `E ∩ W(F)`. For `E = E_0^ur` it is `Ô_0^ur = Ô_{E^ur}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 80, prose and display
(4.11).
Catalogue: nt-con-maximal-unramified-extension-concrete-instance. -/
def completionIntegers (E : Subfield (BTilde p F)) : Subring (WittVector p F) :=
  (E.toSubring.comap (algebraMap (WittVector p F) (BTilde p F))).adicClosure
    (Ideal.span {(p : WittVector p F)})

/-- The `p`-adic completion `Ê` of a subfield `E ⊆ B̃` inside `B̃`: the fraction field of
`completionIntegers p E`, equal to the closure of `E` for the `p`-adic topology of `B̃`, whose
basic neighbourhoods of `0` are the `p^n W(F)`. For `E = E_0^ur` it is `Ê_0^ur`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 80, prose and display
(4.11).
Catalogue: nt-con-maximal-unramified-extension-concrete-instance. -/
def completion (E : Subfield (BTilde p F)) : Subfield (BTilde p F) :=
  Subfield.closure (algebraMap (WittVector p F) (BTilde p F) '' completionIntegers p E)

end BTilde

/-- `Ê_0^ur`, the `p`-adic completion in `B̃` of `E_0^ur = ⋃_F 𝔼_F ⊆ B̃` (display (4.11)), for
lifts `U` over `O = O_ℰ0` of the finite separable extensions `F` of `E = E_0` inside `E^s`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.3.2, p. 80, prose and display
(4.11).
Catalogue: nt-con-maximal-unramified-extension-concrete-instance. -/
def UnramifiedCohenLifts.completedMaxUnramified {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] {O E Es : Type*} [CommRing O] [Field E] [Field Es] [Algebra O E] [Algebra E Es]
    [Algebra O (BTilde p F)] (U : UnramifiedCohenLifts p O E Es (BTilde p F)) :
    Subfield (BTilde p F) :=
  BTilde.completion p U.maxUnramified

namespace Representation

variable (p : ℕ) [Fact p.Prime] (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
  {R : Type*} [CommRing R] {Λ : Type*} [CommRing Λ] [Algebra Λ R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module Λ B] [IsScalarTower Λ R B]
  [DistribMulAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) Λ B]
  [SMulCommClass (IntermediateField.cyclotomicZpGal p K Kbar) R B]
  {V : Type*} [AddCommGroup V] [Module Λ V] (ρ : Representation Λ Gal(Kbar/K) V)

/-- `D(V) = (B ⊗_Λ V)^{H_K}` for a representation `V` of `G_K = Gal(K̄/K)`, `H_K = Gal(K̄/K^∞)`
acting by `h(λ ⊗ v) = h(λ) ⊗ ρ(h)(v)`: `M(V|_{H_K})`, an `R`-module through `B`. `G_K` acts on `B`
`Λ`-linearly and, through `Γ_K = G_K/H_K`, semilinearly over `R`; only `H_K` need commute with `R`.
For `B = Ô_{E^ur}`, `Λ = ℤ_p`, `R = O_ℰ` it is `D(V)` of a `ℤ_p`-representation; `B = Ê^ur`,
`Λ = ℚ_p`, `R = ℰ`: `p`-adic.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.4.1, p. 81, prose and display
(4.17).
Catalogue: nt-con-the-functor-d-v-for-p-or-p-adic-representations-of-gk. -/
def cyclotomicPhiModule : Submodule R (B ⊗[Λ] V) :=
  phiModule (R := R) B (ρ.comp (IntermediateField.cyclotomicZpGal p K Kbar).subtype)

/-- The Frobenius `ϕ(λ ⊗ v) = σ_B(λ) ⊗ v` of `D(V)`, `σ`-semilinear; `σ_B` commutes with `G_K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.4.1, p. 81, prose and display
(4.17).
Catalogue: nt-con-the-functor-d-v-for-p-or-p-adic-representations-of-gk. -/
def cyclotomicPhiModuleFrobenius {σ : R →+* R}
    (hΛ : ∀ c : Λ, σ (algebraMap Λ R c) = algebraMap Λ R c) (σB : B →ₛₗ[σ] B)
    (hG : ∀ (g : Gal(Kbar/K)) (b : B), σB (g • b) = g • σB b) :
    cyclotomicPhiModule p K Kbar (R := R) B ρ →ₛₗ[σ] cyclotomicPhiModule p K Kbar (R := R) B ρ :=
  phiModuleFrobenius B _ hΛ σB fun g b => hG g b

/-- `D(f) : D(V) → D(V')`, `λ ⊗ v ↦ λ ⊗ f(v)`, for a `G_K`-equivariant `f : V → V'`: the functor
`D` on morphisms. It commutes with the Frobenius of `D(V)` and `D(V')`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.4.1, p. 81, prose and display
(4.17).
Catalogue: nt-con-the-functor-d-v-for-p-or-p-adic-representations-of-gk. -/
def cyclotomicPhiModuleMap {V' : Type*} [AddCommGroup V'] [Module Λ V']
    {ρ' : Representation Λ Gal(Kbar/K) V'} (f : IntertwiningMap ρ ρ') :
    cyclotomicPhiModule p K Kbar (R := R) B ρ →ₗ[R] cyclotomicPhiModule p K Kbar (R := R) B ρ' :=
  (TensorProduct.AlgebraTensorModule.lTensor R B f.toLinearMap).restrict fun x hx => by
    simp only [cyclotomicPhiModule, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx ⊢
    intro g
    conv_rhs => rw [← hx g]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v =>
      simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, tprod_apply, map_tmul,
        ofDistribMulAction_apply_apply, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype]
      rw [← LinearMap.comp_apply (ρ' _), ← f.isIntertwining', LinearMap.comp_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

end Representation

namespace LinearMap

variable {R : Type*} [CommRing R] {σ : R →+* R} {n : Type*} [Fintype n] [DecidableEq n]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The matrix `A = (a_ij)` of a `σ`-semilinear endomorphism `ϕ` of `M` in a basis `(e_j)`,
`ϕ(e_j) = Σ_i a_ij e_i`: giving `ϕ` is equivalent to giving `A`, the inverse sending `A` to
`v ↦ A · σ(v)` in coordinates. For a `(ϕ, Γ)`-module over `ℰ` it gives `A` (`σ` the Frobenius of
`ℰ`) and `B` (`σ` the action of `γ_0` on `ℰ`). If `ϕ` is étale, i.e. `D` has a `ϕ`- and
`Γ`-stable étale `O_ℰ`-lattice, then `A ∈ GL_d(ℰ)` in every `ℰ`-basis, and in a basis of such a
lattice `A, B ∈ GL_d(O_ℰ)`. The converse fails over `ℰ`: `ϕ(e) = p·e` has `A = (p) ∈ GL₁(ℰ)`
and no étale lattice. `A ∈ GL_d(ℰ)` says exactly that the linearisation `ℰ ⊗_{σ,ℰ} D → D` is
bijective.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.4.1, pp. 82-83, prose.
Catalogue: nt-con-matrix-presentation-a-b-of-a-module-in-a-basis. -/
def toMatrixₛₗ (b : Module.Basis n R M) : (M →ₛₗ[σ] M) ≃ Matrix n n R where
  toFun φ := Matrix.of fun i j => b.repr (φ (b j)) i
  invFun A :=
    b.equivFun.symm.toLinearMap.comp ((PhiModule.ofMatrix σ A).comp b.equivFun.toLinearMap)
  left_inv φ := b.ext fun j => by
    have hs : (fun i => σ (b.equivFun (b j) i)) = Pi.single j 1 := by
      ext i; rw [Module.Basis.equivFun_self]
      rcases eq_or_ne j i with rfl | h
      · simp only [↓reduceIte, map_one, Pi.single_eq_same]
      · simp only [h, ↓reduceIte, map_zero, ne_eq, Ne.symm h, not_false_eq_true,
          Pi.single_eq_of_ne]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, PhiModule.ofMatrix, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [hs, Matrix.mulVec_single_one, ← b.equivFun.symm_apply_apply (φ (b j))]
    congr 1
  right_inv A := by
    ext i j
    have hs : (fun i => σ (b.equivFun (b j) i)) = Pi.single j 1 := by
      ext i; rw [Module.Basis.equivFun_self]
      rcases eq_or_ne j i with rfl | h
      · simp only [↓reduceIte, map_one, Pi.single_eq_same]
      · simp only [h, ↓reduceIte, map_zero, ne_eq, Ne.symm h, not_false_eq_true,
          Pi.single_eq_of_ne]
    simp only [Matrix.of_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, PhiModule.ofMatrix,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [hs, Matrix.mulVec_single_one, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rfl

/-- The entries of `toMatrixₛₗ b ϕ`: `a_ij` is the `i`-th coordinate of `ϕ(e_j)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.4.1, pp. 82-83, prose.
Catalogue: nt-con-matrix-presentation-a-b-of-a-module-in-a-basis. -/
@[simp] lemma toMatrixₛₗ_apply (b : Module.Basis n R M) (φ : M →ₛₗ[σ] M) (i j : n) :
    toMatrixₛₗ b φ i j = b.repr (φ (b j)) i := rfl

end LinearMap
