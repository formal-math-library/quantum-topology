import Canon.NumberTheory.PAdicHodge.FilteredModule
import Canon.NumberTheory.PAdicHodge.FilteredModule.Category
import Canon.RingTheory.WittVector.PTypical
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.FiniteLength

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped Isocrystal

noncomputable section

universe u v

/-- The category `MF_O`: an object is a finite `O`-module `D` with a submodule `D⁰` and `O`-linear
maps `φ_{-1} : D → D` and `φ_0 : D⁰ → D` such that `φ_{-1}|_{D⁰} = ℓ · φ_0` and
`Im φ_{-1} + Im φ_0 = D`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.5, unnumbered, pp. 69-70.
Catalogue: nt-def-fontaine-laffaille-module-2. -/
structure FontaineLaffailleCat (ℓ : ℕ) (O : Type u) [CommRing O] where
  /-- The underlying `O`-module `D`. -/
  carrier : Type u
  /-- The additive group of `D`. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `O`-module structure of `D`. -/
  [isModule : Module O carrier]
  /-- `D` has finite cardinality. -/
  [isFinite : Finite carrier]
  /-- The distinguished submodule `D⁰`. -/
  fil : Submodule O carrier
  /-- `φ_{-1} : D → D`. -/
  phiNegOne : carrier →ₗ[O] carrier
  /-- `φ_0 : D⁰ → D`. -/
  phiZero : fil →ₗ[O] carrier
  /-- `φ_{-1}|_{D⁰} = ℓ · φ_0`. -/
  phiNegOne_apply (x : fil) : phiNegOne x = (ℓ : O) • phiZero x
  /-- `Im φ_{-1} + Im φ_0 = D`. -/
  range_sup_range : LinearMap.range phiNegOne ⊔ LinearMap.range phiZero = ⊤

namespace FontaineLaffailleCat

variable {ℓ : ℕ} {O : Type u} [CommRing O]

/-- An object of `MF_O` coerces to its underlying `O`-module.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.5, unnumbered, pp. 69-70.
Catalogue: nt-def-fontaine-laffaille-module-2. -/
instance : CoeSort (FontaineLaffailleCat ℓ O) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule isFinite

/-- A morphism of `MF_O`: an `O`-linear map `f : D₁ → D₂` with `f(D₁⁰) ⊆ D₂⁰`,
`f ∘ φ_{-1} = φ_{-1} ∘ f` and `f ∘ φ_0 = φ_0 ∘ f` on `D₁⁰`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.5, unnumbered, pp. 69-70.
Catalogue: nt-def-fontaine-laffaille-module-2. -/
@[ext] structure Hom (D₁ D₂ : FontaineLaffailleCat ℓ O) where
  /-- The underlying `O`-linear map. -/
  hom : D₁ →ₗ[O] D₂
  /-- `f(D₁⁰) ⊆ D₂⁰`. -/
  map_fil (x : D₁) (hx : x ∈ D₁.fil) : hom x ∈ D₂.fil
  /-- `f ∘ φ_{-1} = φ_{-1} ∘ f`. -/
  phiNegOne_comm (x : D₁) : hom (D₁.phiNegOne x) = D₂.phiNegOne (hom x)
  /-- `f ∘ φ_0 = φ_0 ∘ f` on `D₁⁰`. -/
  phiZero_comm (x : D₁.fil) : hom (D₁.phiZero x) = D₂.phiZero ⟨hom x, map_fil x x.2⟩

/-- The category `MF_O`, with composition of the underlying `O`-linear maps.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.5, unnumbered, pp. 69-70.
Catalogue: nt-def-fontaine-laffaille-module-2. -/
instance : Category (FontaineLaffailleCat ℓ O) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ hx => hx, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x hx => g.map_fil _ (f.map_fil x hx),
    fun x => (congrArg g.hom (f.phiNegOne_comm x)).trans (g.phiNegOne_comm _),
    fun x => (congrArg g.hom (f.phiZero_comm x)).trans (g.phiZero_comm _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `E` is the Fontaine–Laffaille dual `D* = Hom(D, ℚ_ℓ/ℤ_ℓ)` of `D` via `b : E × D → ℚ/ℤ`.
The pairing is `O`-balanced and `E → Hom(D, ℚ/ℤ)` is bijective. Moreover
`E⁰ = (D⁰)^⊥ = Hom(D/D⁰, ℚ/ℤ)`, `φ*_{-1}(f)(φ_{-1}x + φ_0 y) = f(ℓx + y)`, and
`φ*_0(f)(φ_{-1}x + φ_0 y) = f(x)` for `f ∈ E⁰`, `x ∈ D` and `y ∈ D⁰`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §2.5, unnumbered, p. 70.
Catalogue: nt-con-fontaine-laffaille-duality. -/
def IsDual (D E : FontaineLaffailleCat ℓ O) (b : E →+ D →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    Prop :=
  (∀ (a : O) (f : E) (x : D), b (a • f) x = b f (a • x)) ∧ Function.Bijective b ∧
    (∀ f : E, f ∈ E.fil ↔ ∀ x ∈ D.fil, b f x = 0) ∧
    (∀ (f : E) (x : D) (y : D.fil),
      b (E.phiNegOne f) (D.phiNegOne x + D.phiZero y) = b f ((ℓ : O) • x + y)) ∧
    ∀ (f : E.fil) (x : D) (y : D.fil), b (E.phiZero f) (D.phiNegOne x + D.phiZero y) = b f x

end FontaineLaffailleCat

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

/-- A Fontaine–Laffaille module over `W(k)`, `k` a perfect field of characteristic `p`: a
`W(k)`-module `M` of finite length with a decreasing `ℤ`-filtration, `Fil⁰ M = M` and
`Fil^i M = 0` for `i ≫ 0`, and `σ`-semilinear maps `φ^i : Fil^i M → M` (`σ` the Witt Frobenius).
They satisfy `φ^i|_{Fil^{i+1}} = p · φ^{i+1}` and `Σ_i φ^i(Fil^i M) = M`. The hypotheses
`[CharP k p] [PerfectRing k p]` are binders of the declaration: the fields do not use them, so
as section variables they would be dropped.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 12.4.9 (p. 195).
Catalogue: nt-def-fontaine-laffaille-module. -/
structure FontaineLaffailleModule [CharP k p] [PerfectRing k p] (M : Type v) [AddCommGroup M]
    [Module (WittVector p k) M] where
  /-- `M` has finite length over `W(k)`. -/
  isFiniteLength : IsFiniteLength (WittVector p k) M
  /-- `Fil^i M`. -/
  fil : ℤ → Submodule (WittVector p k) M
  /-- Decreasing: `Fil^j M ⊆ Fil^i M` for `i ≤ j`. -/
  antitone : Antitone fil
  /-- `Fil⁰ M = M`. -/
  fil_zero : fil 0 = ⊤
  /-- Finite and separated: `Fil^i M = 0` for some `i`. -/
  exists_fil_eq_bot : ∃ i, fil i = ⊥
  /-- The `σ`-semilinear `φ^i : Fil^i M → M`. -/
  phi (i : ℤ) : fil i →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M
  /-- `φ^i|_{Fil^{i+1} M} = p · φ^{i+1}`. -/
  phi_restrict (i : ℤ) (x : M) (hx : x ∈ fil (i + 1)) :
    phi i ⟨x, antitone (show i ≤ i + 1 by omega) hx⟩ = (p : WittVector p k) • phi (i + 1) ⟨x, hx⟩
  /-- `Σ_i φ^i(Fil^i M) = M`. -/
  iSup_range : ⨆ i, (phi i).toAddMonoidHom.range = ⊤

variable {p k}

/-- A Fontaine–Laffaille module `M` over `W(k)`, `k` a perfect field of characteristic `p`, is
connected if `φ⁰ : M = Fil⁰ M → M` is nilpotent.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 12.4.9 (p. 195).
Catalogue: nt-def-fontaine-laffaille-module. -/
def FontaineLaffailleModule.IsConnected [CharP k p] [PerfectRing k p] {M : Type v}
    [AddCommGroup M] [Module (WittVector p k) M] (F : FontaineLaffailleModule p k M) : Prop :=
  ∃ n : ℕ, ∀ x : M,
    (fun y : M => F.phi 0 ⟨y, by rw [F.fil_zero]; exact Submodule.mem_top⟩)^[n] x = 0

variable [CharP k p] [PerfectRing k p]

namespace FilteredPhiModuleCat

/-- `L ⊆ D` is a strongly divisible lattice. Here `D` is a filtered `φ`-module over `K₀` and
`Fil^i D` is read on `K₀ ⊗_{K₀} D` through `1 ⊗ x`. The conditions are
`φ(L ∩ Fil^i D) ⊆ p^i L` for `i ≥ 0`, `Σ_{i ≥ 0} p^{-i} φ(L ∩ Fil^i D) = L`, and that `L` is a
`W(k)`-lattice. The sum is contained in `L` by the first condition, so only `⊆` is stated.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 12.4.7 (p. 194).
Catalogue: nt-def-strongly-divisible-lattice. -/
def IsStronglyDivisibleLattice (D : FilteredPhiModuleCat p k K(p, k)) [Module (WittVector p k) D]
    [IsScalarTower (WittVector p k) K(p, k) D] (L : Submodule (WittVector p k) D) : Prop :=
  (∀ i : ℕ, ∀ x ∈ L, (1 : K(p, k)) ⊗ₜ[K(p, k)] x ∈ D.fil i →
      ((p : K(p, k)) ^ i)⁻¹ • Φ(p, k) x ∈ L) ∧
    (∀ y ∈ L, ∃ (n : ℕ) (x : ℕ → D), (∀ i, x i ∈ L ∧ (1 : K(p, k)) ⊗ₜ[K(p, k)] x i ∈ D.fil i) ∧
      y = ∑ i ∈ Finset.range n, ((p : K(p, k)) ^ i)⁻¹ • Φ(p, k) (x i)) ∧
    L.IsLattice K(p, k)

/-- A strongly divisible lattice `L` is connected if `φ_D : L → L` is topologically nilpotent
with respect to `p`: for each `m`, `φ^n(L) ⊆ p^m L` for some `n`.
See more: Brinon–Conrad, CMI summer school notes on p-adic Hodge theory, Definition 12.4.7 (p. 194).
Catalogue: nt-def-strongly-divisible-lattice. -/
def IsConnectedLattice (D : FilteredPhiModuleCat p k K(p, k)) [Module (WittVector p k) D]
    (L : Submodule (WittVector p k) D) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ x ∈ L, ((p : K(p, k)) ^ m)⁻¹ • (fun y : D => Φ(p, k) y)^[n] x ∈ L

end FilteredPhiModuleCat

end WittVector
