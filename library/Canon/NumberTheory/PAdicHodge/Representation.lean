import Canon.NumberTheory.LocalField.HenselianTrait
import Canon.NumberTheory.PAdicHodge.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

open IsLocalRing

universe u

namespace ValuationField

variable {K : Type*} [Field K] (F : ValuationField K) (p : ℕ)

/-- A *`p`-adic field*: a field `K` of characteristic `0`, complete for a fixed discrete valuation
`v` (a local field in the sense of Fontaine–Ouyang, `ValuationField.IsLocalField`), whose perfect
residue field `k = 𝒪_K/𝔪_K` has characteristic `p`; here `k` is the residue field of the
valuation subring of `v`.
For `p` not a prime there is no `p`-adic field.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 1.3.1.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.16.
Catalogue: nt-def-p-adic-field. -/
structure IsPAdicField : Prop extends ValuationField.IsLocalField F where
  /-- `K` has characteristic `0`. -/
  charZero : CharZero K
  /-- The residue field `k` has characteristic `p`. -/
  charP_residueField : CharP (ResidueField F.v.expNeg.valuationSubring) p

end ValuationField

namespace Field

variable (p : ℕ) [Fact p.Prime] (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks]

/-- The *`p`-adic cyclotomic character* `χ : G_K → ℤ_p^×` of a field `K`: `g(ζ) = ζ^{χ(g) mod p^n}`
for every `p^n`-th root of unity `ζ ∈ K^s`, continuous for the Krull topology; Mathlib's
`cyclotomicCharacter K^s p` at `g` seen as a ring automorphism of `K^s`. The sources take
`p ≠ char K`; for `p = char K`, `χ` is the trivial character.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, §1.1, unnumbered (prose
following Question 1.1.3).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.1, unnumbered, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 4, prose.
Original citation: Poonen, Rational Points on Varieties, §7.5.4.
See more: Sharifi, Group and Galois Cohomology, Terminology 2.3.14; Remark 2.5.22.
See more: Fontaine, Représentations p-adiques semi-stables, §5.4.1.
Catalogue: nt-def-p-adic-cyclotomic-character. -/
noncomputable def galoisCyclotomicCharacter : absoluteGaloisGroupOf K Ks →ₜ* ℤ_[p]ˣ where
  toMonoidHom :=
    (cyclotomicCharacter Ks p).comp (MulSemiringAction.toRingAut (absoluteGaloisGroupOf K Ks) Ks)
  continuous_toFun := cyclotomicCharacter.continuous p K Ks

end Field

/-- The category `Rep_{ℤ_p}(Γ)` of *continuous representations of `Γ` on finitely generated
`ℤ_p`-modules*: `ℤ_p[Γ]`-modules `Λ`, finitely generated over `ℤ_p` (torsion allowed), with
`Γ × Λ → Λ` continuous for the canonical (`p`-adic) topology of `Λ`; morphisms are the
`Γ`-equivariant `ℤ_p`-linear maps (a full subcategory of `Rep ℤ_[p] Γ`). The source takes `Γ`
profinite; the definition needs only a topological group. `Λ = 0` is an object.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 1.2.1.
Catalogue: nt-def-continuous-galois-representation-on-a-finitely-generated-z-p. -/
abbrev FGPadicIntRep (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ] [TopologicalSpace Γ] :=
  CategoryTheory.ObjectProperty.FullSubcategory fun V : Rep.{u} ℤ_[p] Γ =>
    Module.Finite ℤ_[p] V ∧
      letI := moduleTopology ℤ_[p] V
      Continuous fun x : Γ × V => V.ρ x.1 x.2

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The *twist* of a representation `ρ` of `G` on `V` by a character `ψ : G → k^×`: the module `V`
with `g` acting by `ψ(g) ρ(g)`, i.e. `k(ψ) ⊗_k V` with the diagonal action, through `k ⊗_k V = V`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 11, prose (§2
introduction).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.1, unnumbered.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.1, eq. (1.4).
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module. -/
def twist (ρ : Representation k G V) (ψ : G →* kˣ) : Representation k G V where
  toFun g := (ψ g : k) • ρ g
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' g h := by
    ext v
    simp only [map_mul, Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
      mul_smul, smul_comm (ψ g : k) (ψ h : k)]

variable (p : ℕ) [Fact p.Prime] {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks] [Algebra ℤ_[p] k]

/-- The *Tate twist* `M(r)`, `r ∈ ℤ`, of a `ℤ_p`-linear (or `ℚ_p`-linear, or `B`-linear for a
`ℤ_p`-algebra `B`) representation `M` of `G_K`: `M` with `g · m = χ(g)^r g(m)`, `χ` the `p`-adic
cyclotomic character. This is `ℤ_p(r) ⊗_{ℤ_p} M` with the diagonal action once a basis of
`ℤ_p(1) = lim μ_{p^n}(K^s)` (a compatible system of primitive `p^n`-th roots of unity) is
chosen. The definition twists `ρ` directly by `χ^r` (mapped into `k`): this is the source's
basis-fixed identification, not its canonical carrier `ℤ_p(r) ⊗ M`. It is the source's
object only for `p ≠ char K`; for `p = char K`, `χ = 1` and `M(r) = M`, while the source's
`ℤ_p(1) = lim μ_{p^n}(K^s)` is `0`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 11, prose (§2
introduction).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.1, unnumbered.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.1, eq. (1.4).
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module. -/
noncomputable def padicTateTwist (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V)
    (r : ℤ) :
    Representation k (Field.absoluteGaloisGroupOf K Ks) V :=
  ρ.twist ((Units.map (algebraMap ℤ_[p] k).toMonoidHom).comp
    ((zpowGroupHom r).comp (Field.galoisCyclotomicCharacter p K Ks).toMonoidHom))

end Representation

namespace Field

variable (p : ℕ) [Fact p.Prime] (K Ks : Type*) [Field K] [Field Ks] [Algebra K Ks]
  [IsSepClosure K Ks]

/-- The *Tate twist* `ℤ_p(r)`, `r ∈ ℤ`: the free rank-one `ℤ_p`-module on which `G_K` acts by
`χ^r`, `χ` the `p`-adic cyclotomic character; the source's `ℤ_p(1)^{⊗ r}` (`r ≥ 0`) and its dual
(`r < 0`), identified with `ℤ_p` by a basis of `ℤ_p(1)`: the source's basis-fixed identification,
not its canonical carrier `lim μ_{p^n}(K^s)`. It is the source's object only for `p ≠ char K`; for
`p = char K` it is `ℤ_p` with the trivial action, while the source's `ℤ_p(1)` is `0`. It is the
twist of the trivial representation `ℤ_p`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 11, prose (§2
introduction).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.1, unnumbered.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.1, eq. (1.4).
Catalogue: nt-con-tate-twists-z-p-r-and-m-r-of-a-p-adic-galois-module. -/
noncomputable def tateTwistPadicInt (r : ℤ) :
    Representation ℤ_[p] (absoluteGaloisGroupOf K Ks) ℤ_[p] :=
  (Representation.trivial ℤ_[p] (absoluteGaloisGroupOf K Ks) ℤ_[p]).padicTateTwist p r

end Field

namespace Representation

variable (O : Type*) {K Ks k V : Type*} [CommRing O] [HenselianLocalRing O] [Field K] [Field Ks]
  [Algebra O K] [Algebra K Ks] [Algebra O Ks] [IsScalarTower O K Ks] [IsSepClosure K Ks]
  [CommRing k] [AddCommGroup V] [Module k V]

/-- A representation `ρ` of `G_K` is *infinitely ramified* (relative to a henselian local ring `𝒪`
with fraction field `K`, for the source `𝒪 = 𝒪_K` of a `p`-adic field `K`) if `ρ(I_K)` is
infinite, `I_K = HenselianLocalRing.inertiaGroup 𝒪 K K^s ⊆ G_K` the inertia group: the `g` acting
trivially on the residue field of the (local) normalisation `𝒪' = integralClosure 𝒪 K^s`, i.e.
`g(x) - x ∈ 𝔪_{𝒪'}` for all `x ∈ 𝒪'`. For `𝒪 = K` a field, `I_K` is trivial.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Exercise 1.4.2(3).
Catalogue: nt-def-infinitely-ramified-representation. -/
def IsInfinitelyRamified [IsFractionRing O K]
    (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) : Prop :=
  (ρ '' (HenselianLocalRing.inertiaGroup O K Ks : Set (Field.absoluteGaloisGroupOf K Ks))).Infinite

end Representation
