import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing
import Canon.NumberTheory.PAdicHodge.HodgeTate
import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Topology.Algebra.Valued.ValuationTopology

universe u

open WittVector TensorProduct Topology

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime]

/-- Brinon–Conrad's `ξ = [p̃] - p ∈ W(R)`, `[p̃]` the Teichmüller lift of `p̃ ∈ R`; in Witt
coordinates `(p̃, -1, …)`. When `p̃⁽⁰⁾ = p` (`p̃ = (p, p^{1/p}, …)`), `θ(ξ) = 0`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, statement of Proposition
4.4.3, p. 58.
Catalogue: nt-con-the-elements-p-r-and-w-r. -/
def fontaineXiSub {O : Type u} [CommRing O] [Fact ¬IsUnit (p : O)] (pt : PreTilt O p) :
    WittVector p (PreTilt O p) :=
  teichmuller p pt - p

/-- The weak topology of `W(A)` for a valuation `v` of `A`: the product topology of the `v`-adic
topology on `W(A) = ∏_{n ≥ 0} A`, through the Witt coordinates; the inverse limit of the product
topologies of the `W_n(A) = Aⁿ`. For `A = Frac R`, `v = v_R` it is the weak topology of `Ã`, for
`A = R` that of `Ã⁺ = W(R)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 13.5.4.
Catalogue: nt-def-weak-topology. -/
@[instance_reducible]
def weakTopology {A : Type*} [Ring A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) : TopologicalSpace (WittVector p A) :=
  productTopology p v.subgroups_basis.topology

variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- `U_{N,a} = ⋃_{j > -N} (p^{-j} W(a^{p^j}) + p^N W(R)) ⊆ W(R)[1/p]`: the elements
`p^{-j} w + p^N y` with `j > -N`, `y ∈ W(R)` and `w ∈ W(R)` with every coordinate in `φ^j(a)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Exercise 4.5.3(1)-(2).
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
def invPBasicNhd (N : ℕ) (a : Ideal R) : Set (Localization.Away (p : WittVector p R)) :=
  {x | ∃ j : ℤ, -(N : ℤ) < j ∧ ∃ w : WittVector p R,
    (∀ n, w.coeff n ∈ a.map ((_root_.frobeniusEquiv R p : RingAut R) ^ j)) ∧ ∃ y : WittVector p R,
      x = ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : WittVector p R))
          (p : WittVector p R)).unit ^ (-j) : (Localization.Away (p : WittVector p R))ˣ) *
          algebraMap _ _ w + algebraMap _ _ ((p : WittVector p R) ^ N * y)}

/-- The topology of `W(R)[1/p]` for a topology `τ` of `R` (the source's `v_R`-adic one): generated
by the translates `x + U_{N,a}`, `a` an open ideal of `R`, so that the `U_{N,a}` form a base of
neighbourhoods of `0`; the source's topological ring structure, for which `G_K` acts continuously.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Exercise 4.5.3(1)-(2).
Catalogue: nt-con-the-topological-ring-structure-on-w-r-1-p. -/
@[instance_reducible]
def invPRingTopology (τ : TopologicalSpace R) :
    TopologicalSpace (Localization.Away (p : WittVector p R)) :=
  TopologicalSpace.generateFrom {s | ∃ (x : Localization.Away (p : WittVector p R)) (N : ℕ)
    (a : Ideal R), IsOpen[τ] (a : Set R) ∧ s = (x + ·) '' invPBasicNhd p N a}

end WittVector

/-- Fontaine's period `t = log [ε] = Σ_{n ≥ 1} (-1)^{n+1} ([ε] - 1)ⁿ/n ∈ B_dR⁺` for a generator
`ε = (1, ε⁽¹⁾, …)` of `ℤ_p(1)` (`ε⁽⁰⁾ = 1`, `ε⁽¹⁾ ≠ 1`); `g(t) = χ(g) t`, and `ℤ_p t ≅ ℤ_p(1)`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 61-62, prose
(construction preceding Proposition 4.4.8).
See more: Fontaine, Le corps des périodes p-adiques, 1.5.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.3, unnumbered.
Catalogue: nt-con-the-period-t-p-adic-analogue-of-2-i. -/
def BDeRhamPlus.periodT (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O]
    [Algebra ℚ (Localization.Away (p : WittVector p (PreTilt O p)))]
    (ε : PreTilt.tateTwistUnits O p)
    (_hε : PreTilt.untilt ((frobeniusEquiv (PreTilt O p) p).symm
      ((ε : (PreTilt O p)ˣ) : PreTilt O p)) ≠ 1) : BDeRhamPlus O p :=
  BDeRhamPlus.logTeichmuller O p ε

namespace Representation

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V)

/-- The filtration `Fil^i D_dR(V) = (Fil^i B_dR ⊗_{ℚ_p} V)^{G_K}` of `D_dR(V) = (B_dR ⊗ V)^{G_K}`
induced by a filtration `Fil^i B` of `B` by `B^G`-subspaces: the invariants lying in the image of
`Fil^i B ⊗ V`. Exhaustive and separated when that of `B` is (the source's (i)–(iii) on `B_dR`).
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 46-47, prose.
Catalogue: nt-con-the-functor-d-dr-associated-to-a-hypothetical-period-ring-b. -/
def periodModuleFil (F : ℤ → Submodule (FixedPoints.subalgebra E B G) B) (i : ℤ) :
    Submodule (FixedPoints.subalgebra E B G) (periodModule B ρ) :=
  Submodule.comap (periodModule B ρ).subtype
    (LinearMap.range (AlgebraTensorModule.map (F i).subtype (LinearMap.id : V →ₗ[E] V)))

/-- `V` is de Rham: `V` is `B_dR`-admissible, `α(V) : B_dR ⊗_K D_dR(V) → B_dR ⊗_{ℚ_p} V` is
bijective, `D_dR(V) = (B_dR ⊗_{ℚ_p} V)^{G_K}`, `K = B_dR^{G_K}`; here `B` stands for `B_dR`. As
`B_dR` is `(ℚ_p, G_K)`-regular this is `dim_K D_dR(V) = dim_{ℚ_p} V`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 68, prose (Remark
preceding Theorem 5.2.1).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.27.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
Catalogue: nt-def-de-rham-representation. -/
def IsDeRham [FiniteDimensional E V] : Prop :=
  IsPeriodAdmissible B ρ

/-- The natural `B^G`-linear map `∧^r D_B(V) → D_B(∧^r V)`, `d₁ ∧ ⋯ ∧ d_r ↦ d₁ ⋯ d_r` (product in
`B ⊗_E ΛV`), for any `V`, `G` acting on `∧^r V` by `∧^r ρ`; bijective when `V` is `B`-admissible.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 71, prose.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
structure WedgeComparison (r : ℕ) where
  /-- The map `∧^r D_B(V) → D_B(∧^r V)`. -/
  toLinearMap : ⋀[FixedPoints.subalgebra E B G]^r (periodModule B ρ) →ₗ[
    FixedPoints.subalgebra E B G] periodModule B (exteriorPower r ρ)
  /-- `d₁ ∧ ⋯ ∧ d_r ↦ d₁ ⋯ d_r` in `B ⊗_E ΛV`. -/
  map_ιMulti : ∀ d : Fin r → periodModule B ρ,
    ((⋀[E]^r V).subtype.lTensor B
      (toLinearMap (_root_.exteriorPower.ιMulti (FixedPoints.subalgebra E B G) r d)) :
        B ⊗[E] ExteriorAlgebra E V) =
      (List.ofFn fun i => (ExteriorAlgebra.ι E (M := V)).lTensor B (d i)).prod

/-- The natural `B^G`-linear map `Sym^r D_B(V) → D_B(Sym^r V)`, `d₁ ⋯ d_r ↦ d₁ ⋯ d_r` (product in
`B ⊗_E Sym V`), for any `V`; `Sym^r W = (range ι)^r ⊆ Sym W`, and `ρr` is pinned to `Sym^r ρ`, the
restriction of `g ↦ Sym ρ(g)` (`Representation.substSymmetric`); bijective when `V` is
`B`-admissible.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, p. 71, prose.
Catalogue: nt-con-natural-comparison-maps-for-exterior-and-symmetric-powers-of. -/
structure SymComparison (r : ℕ) (ρr : Representation E G
    ↥(LinearMap.range (SymmetricAlgebra.ι E V) ^ r : Submodule E (SymmetricAlgebra E V))) where
  /-- `ρr` is `Sym^r ρ`: `g` acts on `Sym^r V ⊆ Sym V` as `Sym ρ(g)`. -/
  rep_eq : ∀ g x, (ρr g x : SymmetricAlgebra E V) = substSymmetric ρ g x
  /-- The map `Sym^r D_B(V) → D_B(Sym^r V)`. -/
  toLinearMap : ↥(LinearMap.range (SymmetricAlgebra.ι (FixedPoints.subalgebra E B G)
      (periodModule B ρ)) ^ r : Submodule (FixedPoints.subalgebra E B G)
        (SymmetricAlgebra (FixedPoints.subalgebra E B G) (periodModule B ρ))) →ₗ[
    FixedPoints.subalgebra E B G] periodModule B ρr
  /-- `d₁ ⋯ d_r ↦ d₁ ⋯ d_r` in `B ⊗_E Sym V`. -/
  map_prod : ∀ (d : Fin r → periodModule B ρ) (hd),
    ((LinearMap.range (SymmetricAlgebra.ι E V) ^ r : Submodule E _).subtype.lTensor B
      (toLinearMap ⟨(List.ofFn fun i => SymmetricAlgebra.ι _ _ (d i)).prod, hd⟩) :
        B ⊗[E] SymmetricAlgebra E V) =
      (List.ofFn fun i => (SymmetricAlgebra.ι E V).lTensor B (d i)).prod

end Representation
