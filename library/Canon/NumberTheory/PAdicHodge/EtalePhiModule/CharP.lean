import Canon.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing
import Canon.NumberTheory.PAdicHodge.EtalePhiModule
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RepresentationTheory.FDRep

open TensorProduct CategoryTheory

noncomputable section

universe u v

namespace Representation

variable {k : Type*} [CommRing k] {E Es : Type*} [Field E] [Field Es] [Algebra E Es]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- A representation of `G_E = Gal(E_s/E)` is continuous in the source's sense: the action factors
through `Gal(E'/E)` for a finite Galois subextension `E'/E` of `E_s/E`, i.e. `Gal(E_s/E')` acts
trivially (`E'` may depend on `V`). For `V` finite (e.g. finite-dimensional over a finite `k`, as
for `𝔽_p`-representations) and `E_s/E` Galois this is continuity for the Krull topology on `G_E`
and `V` discrete. For infinite `V` it is strictly stronger than that continuity (open kernel rather
than open stabilisers): e.g. `k = E`, `V = E_s` with `E_s/E` infinite Galois is continuous but
does not factor through a finite Galois quotient.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.1, p. 27, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.18.
Catalogue: nt-def-category-of-continuous-f-p-representations-of-g-e. -/
def IsContinuousGalois (ρ : Representation k Gal(Es/E) V) : Prop :=
  ∃ F : IntermediateField E Es, FiniteDimensional E F ∧ IsGalois E F ∧
    F.fixingSubgroup ≤ MonoidHom.ker ρ

end Representation

/-- `Rep_{𝔽_p}(G_E)`: continuous finite-dimensional representations of `G_E` over `𝔽_p`,
the full subcategory of `FDRep (ZMod p) Gal(E_s/E)` on the continuous ones.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.1, p. 27, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.18.
Catalogue: nt-def-category-of-continuous-f-p-representations-of-g-e. -/
abbrev ModPGaloisRep (p : ℕ) [Fact p.Prime] (E Es : Type*) [Field E] [Field Es] [Algebra E Es] :=
  ObjectProperty.FullSubcategory fun V : FDRep (ZMod p) Gal(Es/E) =>
    Representation.IsContinuousGalois V.ρ

namespace PhiModule

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- A φ-module `(M, φ)` over `(R, σ)` is étale if its linearization `σ^*M = R ⊗_{σ,R} M → M`,
`c ⊗ m ↦ c φ(m)`, is an isomorphism. Stated through the universal property of `σ^*M` (Yoneda):
every `σ`-semilinear `g : M → N` is `f ∘ φ` for a unique `R`-linear `f : M → N`. For `R = E` a field
and `M` finite-dimensional this says `φ(M)` spans `M`: the matrix of `φ` is invertible.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.14.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.16.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.1, p. 25, prose.
Catalogue: nt-def-tale-module. -/
def IsEtale {M : Type v} [AddCommGroup M] [Module R M] (φ : M →ₛₗ[σ] M) : Prop :=
  ∀ (N : Type (max u v)) [AddCommGroup N] [Module R N] (g : M →ₛₗ[σ] N),
    ∃! f : M →ₗ[R] N, f.comp φ = g

variable {M : Type u} [AddCommGroup M] [Module R M] {φ : M →ₛₗ[σ] M}

/-- The dual `M^∨ = Hom_R(M, R)` of an étale φ-module: `φ^∨(l)` is the unique `R`-linear functional
with `φ^∨(l)(φ(m)) = σ(l(m))`, i.e. the linearization of `σ ∘ l` composed with the inverse of
`σ^*M ≃ M`. In dual bases its matrix is the transpose-inverse of that of `φ` (`dualOfMatrix`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, §3.1, p. 27–28, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.1, p. 26, prose.
Catalogue: nt-con-dual-module-duality-for-tale-modules. -/
def dual (hφ : IsEtale φ) : Module.Dual R M →ₛₗ[σ] Module.Dual R M where
  toFun l := (hφ R (σ.toSemilinearMap.comp l)).exists.choose
  map_add' l l' := (hφ R (σ.toSemilinearMap.comp (l + l'))).unique
    (hφ R (σ.toSemilinearMap.comp (l + l'))).exists.choose_spec <| by
      rw [LinearMap.add_comp, (hφ R (σ.toSemilinearMap.comp l)).exists.choose_spec,
        (hφ R (σ.toSemilinearMap.comp l')).exists.choose_spec, LinearMap.comp_add]
  map_smul' r l := (hφ R (σ.toSemilinearMap.comp (r • l))).unique
    (hφ R (σ.toSemilinearMap.comp (r • l))).exists.choose_spec <| LinearMap.ext fun m => by
      have h := LinearMap.congr_fun (hφ R (σ.toSemilinearMap.comp l)).exists.choose_spec m
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.toSemilinearMap_apply,
        smul_eq_mul] at h ⊢
      rw [h]; exact (map_mul σ r (l m)).symm

end PhiModule

/-- The category `Φ-M_R^ét` of étale φ-modules over `(R, σ)`: a finite `R`-module with an étale
`σ`-semilinear `φ`; morphisms are `R`-linear maps commuting with the `φ`'s. For `R = E`,
`σ = frobenius E p` it is `Φ-M_E^ét`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.14.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.16.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.1, p. 25, prose.
Catalogue: nt-def-tale-module. -/
structure EtalePhiModuleCat (R : Type u) [CommRing R] (σ : R →+* R) where
  /-- The underlying `R`-module `M`. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  [isFinite : Module.Finite R carrier]
  /-- The Frobenius `φ_M`. -/
  phi : carrier →ₛₗ[σ] carrier
  /-- `φ_M` is étale. -/
  isEtale : PhiModule.IsEtale phi

attribute [instance] EtalePhiModuleCat.isAddCommGroup EtalePhiModuleCat.isModule
  EtalePhiModuleCat.isFinite

/-- Morphisms of étale φ-modules: `R`-linear `f` with `f ∘ φ_M = φ_N ∘ f`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.14.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.16.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.1, p. 25, prose.
Catalogue: nt-def-tale-module. -/
instance {R : Type u} [CommRing R] {σ : R →+* R} : Category (EtalePhiModuleCat.{u, v} R σ) where
  Hom M N := {f : M.carrier →ₗ[R] N.carrier // f.comp M.phi = N.phi.comp f}
  id M := ⟨LinearMap.id, LinearMap.ext fun _ => rfl⟩
  comp f g := ⟨g.1.comp f.1, LinearMap.ext fun x => by
    have hf := LinearMap.congr_fun f.2 x
    have hg := LinearMap.congr_fun g.2 (f.1 x)
    simp only [LinearMap.comp_apply] at hf hg ⊢
    rw [hf, hg]⟩
  id_comp f := Subtype.ext (LinearMap.comp_id f.1)
  comp_id f := Subtype.ext (LinearMap.id_comp f.1)
  assoc f g h := Subtype.ext rfl

section Fontaine

variable {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharP E p] [Algebra (ZMod p) E]
  (Es : Type*) [Field Es] [CharP Es p] [Algebra E Es] [Algebra (ZMod p) Es]
  [IsScalarTower (ZMod p) E Es] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {M : Type*} [AddCommGroup M] [Module E M]

/-- `D_E(V_0) = (E_s ⊗_{𝔽_p} V_0)^{G_E}`, `G_E` acting diagonally, an `E`-vector space.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.2, p. 27, (2.15).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.3, p. 28, (2.17)-(2.18).
Catalogue: nt-def-the-functors-d-e-and-v-e. -/
def Representation.fontaineD (ρ : Representation (ZMod p) Gal(Es/E) V) :
    Submodule E (Es ⊗[ZMod p] V) :=
  ρ.phiModule (R := E) Es

/-- The `φ_E`-semilinear Frobenius of `D_E(V_0)`, induced by `φ_{E_s} ⊗ 1`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.2, p. 27, (2.15).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.3, p. 28, (2.17)-(2.18).
Catalogue: nt-def-the-functors-d-e-and-v-e. -/
def Representation.fontaineDFrobenius (ρ : Representation (ZMod p) Gal(Es/E) V) :
    ρ.fontaineD Es →ₛₗ[frobenius E p] ρ.fontaineD Es :=
  ρ.phiModuleFrobenius Es (fun c => by
      rw [← (algebraMap (ZMod p) E).map_frobenius, ZMod.frobenius_zmod, RingHom.id_apply])
    (LinearMap.frobenius E Es p) fun g b => (map_pow g b p).symm

/-- `V_E(M_0) = (E_s ⊗_E M_0)^{φ=1}`, `φ = φ_{E_s} ⊗ φ_{M_0}`, an `𝔽_p`-vector space.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.2, p. 27, (2.15).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.3, p. 28, (2.17)-(2.18).
Catalogue: nt-def-the-functors-d-e-and-v-e. -/
def PhiModule.fontaineV (φ : M →ₛₗ[frobenius E p] M) : Submodule (ZMod p) (Es ⊗[E] M) :=
  PhiModule.fixedPoints (fun c => by
    rw [← (algebraMap (ZMod p) E).map_frobenius, ZMod.frobenius_zmod, RingHom.id_apply])
    (LinearMap.frobenius E Es p) φ

/-- The `G_E`-action on `V_E(M_0)`, `g(b ⊗ m) = g(b) ⊗ m`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 3.1.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.2, p. 27, (2.15).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.2.3, p. 28, (2.17)-(2.18).
Catalogue: nt-def-the-functors-d-e-and-v-e. -/
def PhiModule.fontaineVRep (φ : M →ₛₗ[frobenius E p] M) :
    Representation (ZMod p) Gal(Es/E) (PhiModule.fontaineV Es φ) :=
  PhiModule.fixedPointsRep (fun c => by
    rw [← (algebraMap (ZMod p) E).map_frobenius, ZMod.frobenius_zmod, RingHom.id_apply])
    (LinearMap.frobenius E Es p) φ fun g b => (map_pow g b p).symm

/-- `D*_E(V_0) = D_E(V_0^∨)`, `≃ Hom_{𝔽_p[G_E]}(V_0, E_s)`; its Frobenius is that of `D_E`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Remark 3.1.6.
Catalogue: nt-con-contravariant-functors-d-e-and-v-e. -/
def Representation.fontaineDStar (ρ : Representation (ZMod p) Gal(Es/E) V) :
    Submodule E (Es ⊗[ZMod p] Module.Dual (ZMod p) V) :=
  ρ.dual.fontaineD Es

/-- `V*_E(M_0) = V_E(M_0^∨)`, `≃ Hom_{E,φ}(M_0, E_s)`, with its `G_E`-action.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Remark 3.1.6.
Catalogue: nt-con-contravariant-functors-d-e-and-v-e. -/
def PhiModule.fontaineVStar {M : Type u} [AddCommGroup M] [Module E M]
    {φ : M →ₛₗ[frobenius E p] M} (hφ : PhiModule.IsEtale φ) :
    Submodule (ZMod p) (Es ⊗[E] Module.Dual E M) :=
  PhiModule.fontaineV Es (PhiModule.dual hφ)

end Fontaine
