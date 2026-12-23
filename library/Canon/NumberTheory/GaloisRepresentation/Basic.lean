import Canon.FieldTheory.Galois.Infinite
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Topology.Algebra.Module.ModuleTopology

open CategoryTheory
open scoped TensorProduct

universe u v

noncomputable section

namespace Representation

section Continuity

variable {k : Type u} {G : Type v} {V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V]
  [Module k V]

/-- A representation `ρ` of a topological monoid `G` on a topological `k`-module `V` is
*continuous* if the action map `G × V → V`, `(g, v) ↦ ρ g v`, is (jointly) continuous. This is
stronger than Mathlib's `ContRepresentation`, which asks only that each `ρ g` be continuous.
See more: fontaine-ouyang, p. 1, prose (immediately after Definition 1.1).
Catalogue: nt-def-continuous-representation. -/
def IsJointlyContinuous [TopologicalSpace G] [TopologicalSpace V]
    (ρ : Representation k G V) : Prop :=
  Continuous fun p : G × V => ρ p.1 p.2

/-- A representation `ρ` of a topological monoid `G` on a module `V` over a topological ring `k` is
a *continuous `k`-linear representation* if it is continuous when `V` carries the topology induced
from `k`, Mathlib's `moduleTopology k V` (for `V ≅ kʰ` finite free, the product topology of `kʰ`,
independent of the basis).
See more: fontaine-ouyang, p. 1, prose (immediately after Definition 1.1).
Catalogue: nt-def-continuous-e-linear-representation. -/
def IsContinuousLinear [TopologicalSpace k] [TopologicalSpace G] (ρ : Representation k G V) :
    Prop :=
  letI := moduleTopology k V
  ρ.IsJointlyContinuous

end Continuity

section Powers

variable {k : Type u} {G : Type v} {V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
  [Module k V]

/-- The `r`-th exterior power `⋀^r_k V` of a representation `ρ`, with `g` acting by `⋀^r (ρ g)`,
i.e. `g • (v₁ ∧ ⋯ ∧ v_r) = ρ g v₁ ∧ ⋯ ∧ ρ g v_r`. For `r = 0` it is `k` with the trivial action.
See more: fontaine-ouyang, §1.1.3, unnumbered (third item).

Monoid version of `Representation.exteriorPower` in
`Canon.RepresentationTheory.FiniteGroup.Constructions`, which is stated for a group `G` and
takes its arguments in the other order, `(n) (ρ)`.
Catalogue: nt-con-exterior-power-representation. -/
def monoidExteriorPower (ρ : Representation k G V) (r : ℕ) :
    Representation k G (⋀[k]^r V) where
  toFun g := _root_.exteriorPower.map r (ρ g)
  map_one' := by rw [map_one]; exact _root_.exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact _root_.exteriorPower.map_comp (ρ h) (ρ g)

end Powers

section Coind

variable {E C M G : Type*} [CommRing E] [CommRing C] [Algebra E C] [AddCommGroup M] [Module C M]
  [Module E M] [Group G] {H : Subgroup G} {ρC : Representation E H C} {ρM : Representation E H M}

/-- The pointwise action `(f · m)(x) = f(x) • m(x)` of `B = Ind_H^G C` on `Ind_H^G M`, for `M` a
`C`-module whose `H`-action is semilinear over the `H`-action on `C`,
`ρM h (c • m) = ρC h c • ρM h m`. Here `Ind_H^G` is Mathlib's `coindV H.subtype` (the `f : G → _`
with `f (h * x) = h • f x`); the hypothesis `hρ` is what makes `f · m` again `H`-equivariant.
See more: fontaine-semistables, §1.6.4, within proof of Proposition 1.6.3.
Catalogue: nt-con-induced-representation. -/
def coindSMul (hρ : ∀ (h : H) (c : C) (m : M), ρM h (c • m) = ρC h c • ρM h m)
    (f : coindV H.subtype ρC) (m : coindV H.subtype ρM) : coindV H.subtype ρM :=
  ⟨fun x => (f : G → C) x • (m : G → M) x, fun h x => by
    show (f : G → C) (H.subtype h * x) • (m : G → M) (H.subtype h * x) =
      ρM h ((f : G → C) x • (m : G → M) x)
    rw [(mem_coindV _ _ _).1 f.2 h x, (mem_coindV _ _ _).1 m.2 h x, hρ]⟩

end Coind

end Representation

namespace SymmetricPower

variable {R ι : Type u} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The linear map `Sym_R^ι M → Sym_R^ι N` induced by a linear map `f : M → N`, sending
`⨂ₛ i, m i` to `⨂ₛ i, f (m i)`: the map `⨂ f` of tensor powers passed to the quotients.
See more: fontaine-ouyang, §1.1.3, unnumbered (second item).
See more: webb-finite-group-rep-theory, p. 64, prose.
Catalogue: nt-con-symmetric-power-representation. -/
def map (f : M →ₗ[R] N) : Sym[R] ι M →ₗ[R] Sym[R] ι N where
  __ := AddCon.lift _ ((mk R ι N).toAddMonoidHom.comp
      (PiTensorProduct.map fun _ => f).toAddMonoidHom) <| (AddCon.addConGen_le).2 <| by
    rintro _ _ ⟨e, m⟩
    show mk R ι N _ = mk R ι N _
    simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod]
    exact (tprod_equiv (R := R) e (fun i => f (m i))).symm
  map_smul' c x := AddCon.induction_on x fun x =>
    (mk R ι N).map_smul c ((PiTensorProduct.map fun _ => f) x) ▸
      congrArg (mk R ι N) ((PiTensorProduct.map fun _ => f).map_smul c x)

end SymmetricPower

namespace Representation

variable {k : Type} {G : Type v} {V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
  [Module k V]

/-- The `r`-th symmetric power `Sym^r_k V = V^{⊗ r} / ⟨permutations⟩` of a representation `ρ`
(Mathlib's `SymmetricPower k (Fin r) V`), with `g` acting by `Sym^r (ρ g)`, i.e.
`g • (v₁ ⋯ v_r) = (ρ g v₁) ⋯ (ρ g v_r)`. For `r = 0` it is `k` with the trivial action.
See more: fontaine-ouyang, §1.1.3, unnumbered (second item).
See more: webb-finite-group-rep-theory, p. 64, prose.
Catalogue: nt-con-symmetric-power-representation. -/
def symmetricPower (ρ : Representation k G V) (r : ℕ) :
    Representation k G (Sym[k]^r V) where
  toFun g := SymmetricPower.map (ρ g)
  map_one' := LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top k (Fin r) V) fun m => by
    show SymmetricPower.mk k (Fin r) V _ = SymmetricPower.mk k (Fin r) V _
    simp only [map_one, PiTensorProduct.map_one, LinearMap.toAddMonoidHom_coe, Module.End.one_apply]
  map_mul' g h := LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top k (Fin r) V) fun m => by
    show SymmetricPower.mk k (Fin r) V _ = SymmetricPower.map (ρ g) (SymmetricPower.mk k _ V _)
    simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod]
    show _ = SymmetricPower.mk k (Fin r) V _
    simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod, map_mul,
      Module.End.mul_apply]

variable {k : Type u} {G : Type v} {V : Type*} [CommRing k] [Group G] [AddCommGroup V]
  [Module k V]

/-- The kernel `Ker(ρ mod I)` of the action of `G` on `V / I V` induced by `ρ`: the `g` with
`ρ g v - v ∈ I V` for every `v`. For `I = (ℓ^n)` this is the group `H_n = Ker(ρ_n)`.
See more: Fontaine–Ouyang, p. 3, prose.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
def reductionKer (ρ : Representation k G V) (I : Ideal k) : Subgroup G :=
  MonoidHom.ker (ρ.quotient (I • ⊤) fun g => Submodule.smul_top_le_comap_smul_top I (ρ g))

end Representation

/-- The category of *`ℓ`-adic representations* of a topological group `G`: finite-dimensional
`ℚ_ℓ`-vector spaces with a linear action of `G`, continuous for the `ℓ`-adic topology of `V`
(the full subcategory of `FDRep ℚ_[ℓ] G` on the continuous ones). For `G = Gal(K^s/K)` these are
the `ℓ`-adic Galois representations. `V = 0` is one.
See more: fontaine-ouyang, Definition 1.4.
Catalogue: nt-def-adic-representation. -/
abbrev LAdicRep (ℓ : ℕ) [Fact ℓ.Prime] (G : Type v) [Group G] [TopologicalSpace G] : Type _ :=
  ObjectProperty.FullSubcategory fun V : FDRep ℚ_[ℓ] G => Representation.IsContinuousLinear V.ρ

/-- The category of *`ℤ_ℓ`-representations* of a topological group `G`: free `ℤ_ℓ`-modules of
finite type with a linear action of `G`, continuous for the `ℓ`-adic topology of `T` (the full
subcategory of `FDRep ℤ_[ℓ] G` on the free, continuous ones).
See more: fontaine-ouyang, Definition 1.7.
Catalogue: nt-def-representation. -/
abbrev PadicIntRep (ℓ : ℕ) [Fact ℓ.Prime] (G : Type v) [Group G] [TopologicalSpace G] : Type _ :=
  ObjectProperty.FullSubcategory fun T : FDRep ℤ_[ℓ] G =>
    Module.Free ℤ_[ℓ] T ∧ Representation.IsContinuousLinear T.ρ

namespace PadicIntRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks]

/-- The `n`-th field `K_n = (K^s)^{H_n}` of the tower of a `ℤ_ℓ`-representation `T` of
`G_K = Gal(K^s/K)`, `H_n = Ker(G_K → Aut(T / ℓ^n T))`; `K_0 = K`.
See more: fontaine-ouyang, p. 3, prose.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
def fixedFieldTower (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) (n : ℕ) :
    IntermediateField K Ks :=
  IntermediateField.fixedField
    (Representation.reductionKer T.obj.ρ (Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}))

/-- The top `K_∞ = (K^s)^{Ker ρ}` of the tower of a `ℤ_ℓ`-representation `T` of `G_K`, the fixed
field of the kernel of the action (the source shows `K_∞ = ⋃ K_n`).
See more: fontaine-ouyang, p. 3, prose.
Catalogue: nt-con-fixed-field-tower-associated-to-a-representation. -/
def fixedFieldTowerLimit (T : PadicIntRep ℓ (Field.absoluteGaloisGroupOf K Ks)) :
    IntermediateField K Ks :=
  IntermediateField.fixedField (MonoidHom.ker T.obj.ρ)

end PadicIntRep

end
