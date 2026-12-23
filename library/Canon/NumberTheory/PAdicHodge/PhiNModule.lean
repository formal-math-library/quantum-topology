import Canon.NumberTheory.PAdicHodge.DiscretePhiNModule
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

universe u

open TensorProduct Module
open scoped Isocrystal

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- The category `Mod^{φ,N}_{K₀}` of `(φ, N)`-modules over `K₀ = W(k)[1/p]`, for `k` perfect of
characteristic `p`. An object is an isocrystal `(D, φ)` over `K₀`: a finite-dimensional `K₀`-space
with a bijective `σ`-semilinear `φ`, where `σ = φ(p, k)` is the Frobenius of `K₀`. It also carries a
`K₀`-linear monodromy operator `N` with `N φ = p φ N`. `N` is not assumed nilpotent. A morphism is a
`K₀`-linear map commuting with `φ` and `N`. There is no Galois action: the group is `Gal(K₀/K₀)`,
which is trivial.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, Definition 8.2.5.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.33.
See more: Fontaine, *Représentations p-adiques semi-stables*, §4.2.6.
Catalogue: nt-def-phi-n-module. -/
abbrev PhiNModuleCat : Type (u + 1) :=
  _root_.PhiNModuleCat.{u, u, u} p φ(p, k) (K(p, k) ≃ₐ[K(p, k)] K(p, k))

end WittVector

namespace PhiNModuleCat

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ] {G : Type*}
  [Group G] [MulSemiringAction G L₀] [Subsingleton G]

/-- The tensor product `D ⊗_{K₀} D'` in `Mod^{φ,N}_{K₀}`. Its Frobenius is `φ_D ⊗ φ_{D'}` and its
monodromy is `N_{D ⊗ D'} = N_D ⊗ 1 + 1 ⊗ N_{D'}`. The structure is `PhiNGModule.tensor`;
`φ_D ⊗ φ_{D'}` is bijective, so the result is again an object of the category.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, p. 112-113, equations
(8.2.3)-(8.2.4).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Remark 6.35(1).
Catalogue: nt-con-tensor-product-of-phi-n-modules. -/
def tensor (X Y : PhiNModuleCat.{u, _, _} p σ G) : PhiNModuleCat.{u, _, _} p σ G where
  carrier := X.carrier ⊗[L₀] Y.carrier
  str := X.str.tensor Y.str X.phi_bijective Y.phi_bijective
  phi_bijective := ⟨(X.str.tensor Y.str X.phi_bijective Y.phi_bijective).phi_injective, fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b =>
      refine ⟨Function.surjInv X.phi_bijective.2 a ⊗ₜ Function.surjInv Y.phi_bijective.2 b, ?_⟩
      simp only [PhiNGModule.tensor, TensorProduct.map_tmul, Function.surjInv_eq]
    | add z z' hz hz' =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨y, rfl⟩ := hz'
      exact ⟨x + y, map_add _ x y⟩⟩

/-- The internal Hom `Hom_{K₀}(D, D')` in `Mod^{φ,N}_{K₀}`. Its Frobenius is
`φ(L) = φ_{D'} ∘ L ∘ φ_D⁻¹` and its monodromy is `N(L) = N_{D'} ∘ L - L ∘ N_D`. The structure is
`PhiNGModule.ihom`. This `φ` is bijective, with inverse `L ↦ φ_{D'}⁻¹ ∘ L ∘ φ_D`, so the result is
again an object of the category. For this `N`, the natural map `D^∨ ⊗ D' → Hom(D, D')`
(`dualTensorHom`) commutes with the monodromy operators.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, p. 113, prose.
Catalogue: nt-con-monodromy-operator-on-hom-d-d-and-the-natural-isomorphism-d. -/
def ihom (X Y : PhiNModuleCat.{u, _, _} p σ G) : PhiNModuleCat.{u, _, _} p σ G where
  carrier := X.carrier →ₗ[L₀] Y.carrier
  str := X.str.ihom Y.str X.phi_bijective
  phi_bijective := ⟨(X.str.ihom Y.str X.phi_bijective).phi_injective, fun ζ =>
    ⟨{ toFun := fun d => Y.str.phiInv Y.phi_bijective (ζ (X.str.phi d))
       map_add' := fun d d' => by simp only [map_add]
       map_smul' := fun c d => by
         simp only [map_smulₛₗ, RingHom.id_apply]
         exact congrArg (· • Y.str.phiInv Y.phi_bijective (ζ (X.str.phi d)))
           ((RingEquiv.ofBijective σ
             ⟨σ.injective, RingHomSurjective.is_surjective⟩).symm_apply_apply c) },
     LinearMap.ext fun d => by
       simp only [PhiNGModule.ihom, PhiNGModule.phiInv, LinearMap.coe_mk, AddHom.coe_mk,
         Function.surjInv_eq]⟩⟩

end PhiNModuleCat

namespace FilteredPhiNModule

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ] {G : Type*}
  [Group G] [MulSemiringAction G L₀] {L : Type*} [Field L] [Algebra L₀ L] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
  {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- The `i`-fold Tate twist `D⟨i⟩` of a filtered `(φ, N)`-module `D`, for `i ∈ ℤ`. It has the same
`K₀`-space `D`, the same monodromy `N_{D⟨i⟩} = N_D` and the same Galois action. Its Frobenius is
`φ_{D⟨i⟩} = p^{-i} φ_D` and its filtration is `Fil^r (D⟨i⟩_K) = Fil^{r+i} (D_K)`. This
normalisation (`φ' = p^{-i} φ`, `Fil'^r = Fil^{r+i}`) matches the covariant functors
`D_B(V) = (B ⊗ V)^{G_K}`: `D_st(V(i)) ≅ D_st(V)⟨i⟩` (Fontaine–Ouyang, Exercise 7.6 and §7.2.5).
For the contravariant functors `D*_B`, `D*_B(V(i)) ≅ D*_B(V)⟨-i⟩`. Brinon–Conrad's remark after
Definition 8.3.1 asserts the opposite. It needs `p ≠ 0` in `K₀`. This is not the Galois-side Tate
twist `V(i)`.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, Definition 8.3.1.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.1.3, p. 147-148.
Catalogue: nt-def-tate-twist. -/
def tateTwist (M : FilteredPhiNModule p σ G L hG D) (hp : (p : L₀) ≠ 0) (i : ℤ) :
    FilteredPhiNModule p σ G L hG D where
  phi := ((p : L₀) ^ (-i)) • M.phi
  phi_injective x y h := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply] at h
    exact M.phi_injective (smul_right_injective D (zpow_ne_zero (-i) hp) h)
  monodromy := M.monodromy
  monodromy_phi d := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, M.monodromy_phi, smul_comm]
  act := M.act
  act_one := M.act_one
  act_mul := M.act_mul
  act_phi g d := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, M.act_phi, map_zpow₀,
      map_natCast]
  act_monodromy := M.act_monodromy
  fil r := M.fil (r + i)
  fil_antitone a b h := M.fil_antitone (by omega)
  iSup_fil := ((Equiv.addRight i).iSup_comp (g := M.fil)).trans M.iSup_fil
  iInf_fil := ((Equiv.addRight i).iInf_comp (g := M.fil)).trans M.iInf_fil
  map_mem_fil g r := M.map_mem_fil g (r + i)

end FilteredPhiNModule
