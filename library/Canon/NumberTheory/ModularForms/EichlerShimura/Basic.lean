import Canon.NumberTheory.ModularForms.EichlerShimura.Period
import Canon.NumberTheory.ModularForms.Fuchsian.Basic
import Canon.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.Periodic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.Algebra.Group.Matrix

open Matrix MeasureTheory TensorProduct groupCohomology
open scoped MatrixGroups UpperHalfPlane
noncomputable section

namespace SymmetricPower
variable {R ι M N : Type} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]
/-- The map `Sym^ι f : Sym^ι M → Sym^ι N`, `x₁ ⋯ x_k ↦ f x₁ ⋯ f x_k`, of a linear `f : M → N`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
def mapLinear (f : M →ₗ[R] N) : Sym[R] ι M →ₗ[R] Sym[R] ι N where
  toFun := AddCon.lift _ ((mk R ι N).toAddMonoidHom.comp
      (PiTensorProduct.map fun _ => f).toAddMonoidHom) <| AddCon.addConGen_le.2 fun x y h => by
    cases h with
    | perm e g =>
      rw [AddCon.ker_rel]
      change mk R ι N (PiTensorProduct.map (fun _ => f) (⨂ₜ[R] i, g i)) =
        mk R ι N (PiTensorProduct.map (fun _ => f) (⨂ₜ[R] i, g (e i)))
      rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
      exact (tprod_equiv e fun i => f (g i)).symm
  map_add' := map_add _
  map_smul' r x := AddCon.induction_on x fun t =>
    congrArg (mk R ι N) ((PiTensorProduct.map fun _ => f).map_smul r t)
end SymmetricPower

/-- The `ι`-th symmetric power `Sym^ι ρ` of a representation `ρ` of `G` on `M`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
def Representation.symmetricPowerIndexed {R G : Type} [CommSemiring R] [Monoid G] {M : Type}
    [AddCommMonoid M] [Module R M] (ρ : Representation R G M) (ι : Type) :
    Representation R G (Sym[R] ι M) where
  toFun g := SymmetricPower.mapLinear (ρ g)
  map_one' := LinearMap.ext fun x => AddCon.induction_on x fun t =>
    congrArg (SymmetricPower.mk R ι M)
      (by rw [map_one]; exact LinearMap.congr_fun PiTensorProduct.map_id t)
  map_mul' g h := LinearMap.ext fun x => AddCon.induction_on x fun t =>
    congrArg (SymmetricPower.mk R ι M)
      (by rw [map_mul]; exact LinearMap.congr_fun (PiTensorProduct.map_mul _ _) t)

/-- The complexified `k`-th symmetric power `U_k ⊗ ℂ = ℂ ⊗_ℝ Sym^k(ℝ²)`. -/
local notation "𝕍" k => ℂ ⊗[ℝ] Sym[ℝ]^k (Fin 2 → ℝ)

namespace UpperHalfPlane
/-- The local parameter `q = e^{2πi z'}` at the cusp `σ ∞`, `z' = σ⁻¹ z`
(the stabiliser is `σ (1 ℤ; 0 1) σ⁻¹`).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.6).
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
def cuspParameter (σ : SL(2, ℝ)) (z : ℍ) : ℂ :=
  Function.Periodic.qParam 1 ((σ⁻¹ • z : ℍ) : ℂ)

/-- The `k`-th power `(z e₁ + e₂)^k ∈ Sym^k(ℝ²) ⊗ ℂ` of `(z, 1) ∈ ω_z ⊂ U ⊗ ℂ`:
`Σᵢ C(k, i) zⁱ e₁ⁱ e₂^{k-i}`, spanning the image of `ω^k → U_k ⊗ ℂ` induced by (2.5).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
def hodgeVector (k : ℕ) (z : ℂ) : 𝕍 k :=
  ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℂ) * z ^ i) ⊗ₜ[ℝ]
    SymmetricPower.tprod ℝ fun j : Fin k => if (j : ℕ) < i then ![1, 0] else ![0, 1]

/-- Complex conjugation `conj ⊗ id` on `U_k ⊗ ℂ = ℂ ⊗_ℝ U_k`, an `ℝ`-linear involution.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, (2.9), unnumb.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
def conjCoeff (k : ℕ) : (𝕍 k) →ₗ[ℝ] 𝕍 k :=
  TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id
end UpperHalfPlane

namespace Subgroup
/-- A torsion-free lattice in `SL(2, ℝ)` (Deligne's `Γ` of (2.4)): a discrete subgroup with no
elements of finite order but `1` (so `-1 ∉ Γ`) having a fundamental domain of finite volume in `ℍ`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.4).
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
structure IsTorsionFreeLattice (Γ : Subgroup SL(2, ℝ)) : Prop where
  /-- `Γ` is discrete in `SL(2, ℝ)`. -/
  discreteTopology : DiscreteTopology Γ
  /-- `Γ` has no nontrivial elements of finite order. -/
  eq_one_of_isOfFinOrder : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1
  /-- The action of `Γ` on `ℍ` has a fundamental domain. -/
  hasFundamentalDomain : HasFundamentalDomain Γ ℍ
  /-- Its hyperbolic volume (the covolume of `Γ`) is finite. -/
  covolume_ne_top : covolume Γ ℍ ≠ ⊤

/-- The modular curve `X/Γ`: the quotient of `ℍ` by `Γ`, with the quotient topology.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.4).
Catalogue: nt-def-fuchsian-group-of-finite-covolume-and-its-modular-curve. -/
abbrev ModularCurve (Γ : Subgroup SL(2, ℝ)) : Type :=
  MulAction.orbitRel.Quotient Γ ℍ

/-- The cusps (points at infinity) of `X/Γ`: the `Γ`-orbits of the points of `ℙ¹(ℝ)` fixed by a
parabolic element of `Γ`, i.e. Mathlib's `CuspOrbits` of the image of `Γ` in `GL(2, ℝ)`.
Deligne's description by conjugacy classes of maximal unipotent subgroups is a characterisation.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.6).
Catalogue: nt-con-cusps-of-a-fuchsian-group-and-the-local-q-parameter. -/
abbrev Cusps (Γ : Subgroup SL(2, ℝ)) : Type :=
  CuspOrbits (Γ.map (SpecialLinearGroup.mapGL ℝ))

/-- The local system `U` on `X/Γ` (2.5), as the `Γ`-equivariant local system `ℝ²` on `X`:
`γ ∈ Γ` acts on column vectors by matrix multiplication. Over `ℂ` it contains the Hodge line
`ω_z = ℂ (z, 1)` (`UpperHalfPlane.hodgeFiltration`), with `γ (z, 1) = (cz + d) (γ z, 1)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, (2.4)-(2.5).
Catalogue: nt-con-local-system-of-an-elliptic-modular-curve. -/
def localSystem (Γ : Subgroup SL(2, ℝ)) : Representation ℝ Γ (Fin 2 → ℝ) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (SpecialLinearGroup.toLin'.comp Γ.subtype)

/-- The global sections `H⁰(X̄/Γ, ω^{⊗n})` of the canonical extension of `ω^{⊗n}` to the cusps:
`Γ`-invariant holomorphic sections `f(z) (dz)^{n/2}` whose expression `f ∣[n] σ` in the
coordinate of each cusp `σ ∞` is bounded as `Im z → ∞` (Mathlib's `ModularForm`).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, (2.6), unnumb.
Catalogue: nt-con-canonical-extension-of-the-hodge-bundle-to-the-cusps. -/
abbrev hodgeSections (Γ : Subgroup SL(2, ℝ)) (n : ℤ) : Type :=
  ModularForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) n

/-- The space `S_{k+2}(Γ)` of parabolic forms of weight `k + 2`: sections of the extended
`ω^{⊗(k+2)}` vanishing at every cusp (Mathlib's `CuspForm`).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), Définition 2.8.
Catalogue: nt-def-space-of-cusp-forms-of-a-given-weight-for-a-fuchsian-group. -/
abbrev cuspForms (Γ : Subgroup SL(2, ℝ)) (k : ℤ) : Type :=
  CuspForm (Γ.map (SpecialLinearGroup.mapGL ℝ)) (k + 2)

/-- The local system `U_k = Sym^k U` on `X/Γ`, as a representation of `Γ`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
def symLocalSystem (Γ : Subgroup SL(2, ℝ)) (k : ℕ) : Representation ℝ Γ (Sym[ℝ]^k (Fin 2 → ℝ)) :=
  Γ.localSystem.symmetricPowerIndexed (Fin k)

/-- The complexification `U_k ⊗ ℂ`, as a representation of `Γ` on `ℂ ⊗_ℝ Sym^k(ℝ²)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-symmetric-power-of-the-standard-local-system-on-a-modular-cu. -/
def complexSymLocalSystem (Γ : Subgroup SL(2, ℝ)) (k : ℕ) : Representation ℂ Γ (𝕍 k) :=
  (Module.End.baseChangeHom ℝ ℂ _).toMonoidHom.comp (Γ.symLocalSystem k)

variable (Γ : Subgroup SL(2, ℝ)) (k : ℕ)

/-- The map `L`: a cusp form `f` of weight `k + 2` goes to the `U_k`-valued holomorphic
differential `f(z) (z e₁ + e₂)^k dz` on `X/Γ`, recorded by its coefficient of `dz`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-eichler-shimura-map-holomorphic-part. -/
def eichlerShimuraL : Γ.cuspForms k →ₗ[ℂ] ℍ → 𝕍 k where
  toFun f z := f z • UpperHalfPlane.hodgeVector k z
  map_add' f g := funext fun z => by simp only [_root_.add_apply, add_smul, Pi.add_apply]
  map_smul' c f := funext fun z => by
    simp only [_root_.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Pi.smul_apply]

/-- The de Rham map `δ : H⁰(X/Γ, Ω¹(U_k)) → H¹(X/Γ, U_k ⊗ ℂ) = H¹(Γ, U_k ⊗ ℂ)`, as its graph:
`δ ω = x` iff, for a primitive `F : ℍ → U_k ⊗ ℂ` of `ω dz` (holomorphic, `dF = ω dz`), `x` is the
class of the cocycle `γ ↦ F(γ z) - γ F(z)` (the connecting map of the de Rham resolution).
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), §2, (2.9).
Catalogue: nt-con-period-map-comparison-map-to-de-rham-cohomology. -/
def periodMapRel (ω : ℍ → 𝕍 k) (x : H1 (Rep.of (Γ.complexSymLocalSystem k))) : Prop :=
  ∃ (F : ℍ → 𝕍 k) (c : cocycles₁ (Rep.of (Γ.complexSymLocalSystem k))),
    (∀ (φ : Module.Dual ℂ (𝕍 k)) (z : ℍ),
      HasDerivAt (fun w : ℂ => φ (F (UpperHalfPlane.ofComplex w))) (φ (ω z)) z) ∧
    (∀ (γ : Γ) (z : ℍ), c γ = F (γ • z) - Γ.complexSymLocalSystem k γ (F z)) ∧ H1π _ c = x

/-- The conjugate-linear map `σ = conj ∘ δ` from the conjugate of `H⁰(X/Γ, Ω¹(U_k))` to
`H¹(X/Γ, U_k ⊗ ℂ)`, as its graph: the class of `γ ↦ conj (F(γ z) - γ F(z))`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, (2.9), unnumb.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
def conjPeriodMapRel (ω : ℍ → 𝕍 k) (x : H1 (Rep.of (Γ.complexSymLocalSystem k))) : Prop :=
  ∃ (F : ℍ → 𝕍 k) (c : cocycles₁ (Rep.of (Γ.complexSymLocalSystem k))),
    (∀ (φ : Module.Dual ℂ (𝕍 k)) (z : ℍ),
      HasDerivAt (fun w : ℂ => φ (F (UpperHalfPlane.ofComplex w))) (φ (ω z)) z) ∧
    (∀ (γ : Γ) (z : ℍ), c γ = UpperHalfPlane.conjCoeff k
      (F (γ • z) - Γ.complexSymLocalSystem k γ (F z))) ∧ H1π _ c = x

/-- The Eichler–Shimura map `sh = δ ⊕ σ : S_{k+2}(Γ) ⊕ S̄_{k+2}(Γ) → H¹(X/Γ, U_k ⊗ ℂ)`, as its
graph: `sh (f, ḡ) = δ (L f) + σ (L g)`.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Bourbaki 355), §2, (2.9), unnumb.
Catalogue: nt-con-eichler-shimura-map-combined-holomorphic-and-antiholomorphic. -/
def eichlerShimuraRel (f g : Γ.cuspForms k) (x : H1 (Rep.of (Γ.complexSymLocalSystem k))) :
    Prop :=
  ∃ y z, Γ.periodMapRel k (Γ.eichlerShimuraL k f) y ∧
    Γ.conjPeriodMapRel k (Γ.eichlerShimuraL k g) z ∧ x = y + z
end Subgroup
