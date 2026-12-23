import Canon.NumberTheory.PAdicHodge.EtalePhiModule.CharP
import Canon.NumberTheory.PAdicHodge.EtalePhiModule.GaloisRepresentation
import Mathlib.CategoryTheory.Localization.Construction

open TensorProduct CategoryTheory

noncomputable section

universe u v

/-- `ℚ_p/ℤ_p` as a `ℤ_p`-module: the quotient of `ℚ_p` by the image of `ℤ_p`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 33, prose (unnumbered).
Catalogue: nt-con-tensor-product-and-duality-functors-on-repzp-g-e. -/
abbrev PadicInt.QpModZp (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

namespace Representation

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
  [Module ℤ_[p] V]

/-- The torsion dual `V^∨ = Hom_{ℤ_p}(V, ℚ_p/ℤ_p)` of a `ℤ_p`-representation, `G` acting by
`(g f)(v) = f(g⁻¹ v)` (`ℚ_p/ℤ_p` carries the trivial action). On objects of finite `ℤ_p`-length it
is the source's duality functor; the dual `Hom_{ℤ_p}(V, ℤ_p)` of finite free objects is `dual`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 33, prose (unnumbered).
Catalogue: nt-con-tensor-product-and-duality-functors-on-repzp-g-e. -/
def padicTorsionDual (ρ : Representation ℤ_[p] G V) :
    Representation ℤ_[p] G (V →ₗ[ℤ_[p]] PadicInt.QpModZp p) :=
  ρ.linHom (trivial ℤ_[p] G (PadicInt.QpModZp p))

end Representation

namespace PhiModule

variable {R : Type u} [CommRing R] {σ : R →+* R} {M : Type u} [AddCommGroup M] [Module R M]
  {φ : M →ₛₗ[σ] M} {N : Type u} [AddCommGroup N] [Module R N]

/-- The dual of an étale φ-module `M` with values in a φ-module `(N, φ_N)`: `Hom_R(M, N)` with
`φ^∨(ℓ)` the unique `R`-linear map with `φ^∨(ℓ) ∘ φ_M = φ_N ∘ ℓ`, i.e. the linearization of
`φ_N ∘ ℓ` composed with the inverse of `σ^*M ≃ M`. For `N = R` it is `PhiModule.dual`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 34, prose (unnumbered).
Catalogue: nt-con-duality-functors-on-tale-modules-over-o-e. -/
def dualWith (hφ : IsEtale φ) (φN : N →ₛₗ[σ] N) : (M →ₗ[R] N) →ₛₗ[σ] (M →ₗ[R] N) where
  toFun l := (hφ N (φN.comp l)).exists.choose
  map_add' l l' := (hφ N (φN.comp (l + l'))).unique
    (hφ N (φN.comp (l + l'))).exists.choose_spec <| by
      rw [LinearMap.add_comp, (hφ N (φN.comp l)).exists.choose_spec,
        (hφ N (φN.comp l')).exists.choose_spec, LinearMap.comp_add]
  map_smul' r l := (hφ N (φN.comp (r • l))).unique
    (hφ N (φN.comp (r • l))).exists.choose_spec <| LinearMap.ext fun m => by
      have h := LinearMap.congr_fun (hφ N (φN.comp l)).exists.choose_spec m
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h ⊢
      rw [h, LinearMap.map_smulₛₗ]

variable {K : Type u} [CommRing K] [Algebra R K]

/-- The Frobenius of `𝔼/O_E`: for an `O_E`-algebra `𝔼` with an endomorphism `σ_𝔼` extending `σ`
(for `𝔼 = O_E[1/p]` the unique extension of the Frobenius lift), the `σ`-semilinear map induced by
`σ_𝔼` on the quotient `𝔼/O_E` by the image of `O_E`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 34, prose (unnumbered).
Catalogue: nt-con-duality-functors-on-tale-modules-over-o-e. -/
def quotientFrobenius (σK : K →+* K) (h : ∀ r : R, σK (algebraMap R K r) = algebraMap R K (σ r)) :
    (K ⧸ LinearMap.range (Algebra.linearMap R K)) →ₛₗ[σ]
      (K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  Submodule.mapQ _ _
    { toFun := σK
      map_add' := σK.map_add
      map_smul' := fun r x => by
        rw [Algebra.smul_def, map_mul, h, ← Algebra.smul_def] }
    fun x hx => by
      obtain ⟨r, rfl⟩ := LinearMap.mem_range.1 hx
      exact LinearMap.mem_range.2 ⟨σ r, (h r).symm⟩

/-- The torsion dual `M^∨ = Hom_{O_E}(M, 𝔼/O_E)` of an étale φ-module over `O_E`, with
`φ^∨(ℓ) ∘ φ_M = φ_{𝔼/O_E} ∘ ℓ`; on objects of finite `O_E`-length it is the source's dual.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 34, prose (unnumbered).
Catalogue: nt-con-duality-functors-on-tale-modules-over-o-e. -/
def torsionDual (hφ : IsEtale φ) (σK : K →+* K)
    (h : ∀ r : R, σK (algebraMap R K r) = algebraMap R K (σ r)) :
    (M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) →ₛₗ[σ]
      (M →ₗ[R] K ⧸ LinearMap.range (Algebra.linearMap R K)) :=
  dualWith hφ (quotientFrobenius σK h)

end PhiModule

namespace Representation

variable (p : ℕ) [Fact p.Prime] {E Es : Type*} [Field E] [Field Es] [Algebra E Es]
  {R : Type*} [CommRing R] [Algebra ℚ_[p] R]
  (B : Type*) [AddCommGroup B] [Module R B] [Module ℚ_[p] B] [IsScalarTower ℚ_[p] R B]
  [DistribMulAction Gal(Es/E) B] [SMulCommClass Gal(Es/E) R B] [SMulCommClass Gal(Es/E) ℚ_[p] B]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Gal(Es/E) V)

/-- `D_E(V) = (Ê_un ⊗_{ℚ_p} V)^{G_E}` for a `ℚ_p`-representation `V` of `G_E = Gal(E_s/E)`, with
`G_E` acting diagonally; an `𝔼`-module through the period ring `B = Ê_un` (`R = 𝔼 = O_E[1/p]`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.3, p. 41, prose;
reprised in Theorem 3.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 37, prose.
Catalogue: nt-con-the-functor-d-e-on-q-p-representations-of-g-e-tale-module-si. -/
def fontaineDPadic : Submodule R (B ⊗[ℚ_[p]] V) :=
  phiModule (R := R) B ρ

/-- The `σ`-semilinear Frobenius of `D_E(V)`, `λ ⊗ v ↦ σ_B(λ) ⊗ v`, for a Frobenius `σ_B` of
`B = Ê_un` commuting with `G_E` (`σ` fixes `ℚ_p`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.3, p. 41, prose;
reprised in Theorem 3.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 37, prose.
Catalogue: nt-con-the-functor-d-e-on-q-p-representations-of-g-e-tale-module-si. -/
def fontaineDPadicFrobenius {σ : R →+* R}
    (hΛ : ∀ c : ℚ_[p], σ (algebraMap ℚ_[p] R c) = algebraMap ℚ_[p] R c) (σB : B →ₛₗ[σ] B)
    (hG : ∀ (g : Gal(Es/E)) (b : B), σB (g • b) = g • σB b) :
    fontaineDPadic p (R := R) B ρ →ₛₗ[σ] fontaineDPadic p (R := R) B ρ :=
  phiModuleFrobenius B _ hΛ σB hG

/-- `D_E(f) : D_E(V) → D_E(V')`, `λ ⊗ v ↦ λ ⊗ f(v)`, for a `G_E`-equivariant `f`: `D_E` on maps.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.3, p. 41, prose;
reprised in Theorem 3.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 37, prose.
Catalogue: nt-con-the-functor-d-e-on-q-p-representations-of-g-e-tale-module-si. -/
def fontaineDPadicMap {V' : Type*} [AddCommGroup V'] [Module ℚ_[p] V']
    {ρ' : Representation ℚ_[p] Gal(Es/E) V'} (f : IntertwiningMap ρ ρ') :
    fontaineDPadic p (R := R) B ρ →ₗ[R] fontaineDPadic p (R := R) B ρ' :=
  (TensorProduct.AlgebraTensorModule.lTensor R B f.toLinearMap).restrict fun x hx => by
    simp only [fontaineDPadic, phiModule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hx ⊢
    intro g
    conv_rhs => rw [← hx g]
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v =>
      simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, tprod_apply, map_tmul,
        ofDistribMulAction_apply_apply]
      rw [← LinearMap.comp_apply (ρ' _), ← f.isIntertwining', LinearMap.comp_apply]
    | add x y hx hy => simp only [map_add, hx, hy]

end Representation

namespace EtalePhiModuleCat

variable (R : Type u) [CommRing R] (σ : R →+* R)

/-- Multiplication by `n` on an étale φ-module, an endomorphism (it commutes with `φ_M`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 42, prose (end of §3.3
discussion following Example 3.3.3).
Catalogue: nt-con-isogeny-category. -/
def nsmulHom {R : Type u} [CommRing R] {σ : R →+* R} (M : EtalePhiModuleCat.{u, v} R σ) (n : ℕ) :
    M ⟶ M :=
  ⟨n • LinearMap.id, LinearMap.ext fun m => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]⟩

/-- `p`-isogenies of étale φ-modules over `O_E`, `p` prime: `f : L → L'` with `g : L' → L` such
that `g ∘ f` and `f ∘ g` are multiplication by the same power `p^n`; they become invertible in
`[1/p]`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 42, prose (end of §3.3
discussion following Example 3.3.3).
Catalogue: nt-con-isogeny-category. -/
def isogeny (p : ℕ) [Fact p.Prime] : MorphismProperty (EtalePhiModuleCat.{u, v} R σ) :=
  fun L L' f => ∃ (g : L' ⟶ L) (n : ℕ), f ≫ g = L.nsmulHom (p ^ n) ∧ g ≫ f = L'.nsmulHom (p ^ n)

/-- The isogeny category of `ΦM^ét_{O_E}`: the localization at the `p`-isogenies, `p` prime (same
objects, `Hom(L, L')[1/p]`);
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 42, prose (end of §3.3
discussion following Example 3.3.3).
Catalogue: nt-con-isogeny-category. -/
abbrev IsogenyCategory (p : ℕ) [Fact p.Prime] : Type _ :=
  (isogeny.{u, v} R σ p).Localization

/-- The functor `ΦM^ét_{O_E} → ` its isogeny category, the identity on objects.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 42, prose (end of §3.3
discussion following Example 3.3.3).
Catalogue: nt-con-isogeny-category. -/
def toIsogenyCategory (p : ℕ) [Fact p.Prime] :
    EtalePhiModuleCat.{u, v} R σ ⥤ IsogenyCategory.{u, v} R σ p :=
  MorphismProperty.Q _

end EtalePhiModuleCat
