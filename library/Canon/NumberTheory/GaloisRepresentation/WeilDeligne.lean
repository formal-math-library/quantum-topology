import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.NumberTheory.GaloisRepresentation.Monodromy
import Canon.NumberTheory.GaloisRepresentation.WeilDeligne.WeilNumber
import Canon.NumberTheory.PAdicHodge.Basic
import Canon.NumberTheory.PAdicHodge.ComparisonConjecture
import Canon.NumberTheory.PAdicHodge.Sen.Operator
import Mathlib.RepresentationTheory.Semisimple

open Polynomial TensorProduct

universe u v

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] {G : Type*} [Group G] [TopologicalSpace G]
  (π : G →* Gal(Ω/k)) (E : Type u) [Field E]

/-- A representation `ρ` of `W_K` is continuous for the discrete topology on `E`: `Ker ρ ∩ I_K`
is open in `I_K`, i.e. `ρ` is trivial on `U ∩ I_K` for a neighbourhood `U` of `1` in `G_K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.3, unnumbered.
Catalogue: nt-def-weil-group-representation. -/
def Representation.IsWeilContinuous {E : Type u} [Field E] {V : Type*} [AddCommGroup V]
    [Module E V] (ρ : Representation E π.weilGroup V) : Prop :=
  ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ g : π.weilGroup, (g : G) ∈ U → π g = 1 → ρ g = 1

/-- An `E`-linear representation `(D, N)` of the Weil–Deligne group `WD_K`: a continuous
finite-dimensional representation `ρ` of `W_K` on `D` and a `W_K`-map `N : D → D(-1)`, i.e.
`N ρ(g) = q^{ν(g)} ρ(g) N`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.3, unnumbered.
Catalogue: nt-def-weil-deligne-representation-3. -/
structure WeilDeligneRep (V : Type v) [AddCommGroup V] [Module E V] where
  /-- The representation of `W_K` on `D`. -/
  ρ : Representation E π.weilGroup V
  finiteDimensional : FiniteDimensional E V
  isWeilContinuous : ρ.IsWeilContinuous π
  /-- The monodromy operator. -/
  N : Module.End E V
  N_comp (g : π.weilGroup) :
    N ∘ₗ ρ g = ((Fintype.card k : E) ^ Multiplicative.toAdd (π.weilDegree g)) • (ρ g ∘ₗ N)

variable {π E}

/-- A representation `ρ` of `W_K` is pure of weight `w`: for every lift `ϕ ∈ W_K` of the
geometric Frobenius (`ν(ϕ) = 1`), every root in `Ē` of the characteristic polynomial of `ρ(ϕ)`
is a Weil number of weight `w` relative to `q = |k|` in the sense of Definition 1.15: a multiple by
a power of `q` is an algebraic integer, and all absolute values are `q ^ (w / 2)`. Definition 1.33
repeats only the absolute values when it explains the term.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.33.
Catalogue: nt-def-pure-representation-of-a-given-weight. -/
def Representation.IsWeilPureOfWeight [CharZero E] {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (ρ : Representation E π.weilGroup V) (w : ℤ) : Prop :=
  ∀ ϕ : π.weilGroup, π.weilDegree ϕ = Multiplicative.ofAdd 1 →
    ∀ α ∈ (ρ ϕ).charpoly.aroots (AlgebraicClosure E),
      ComplementaryLemmas.FontaineOuyang.IsWeilNumber (Fintype.card k) w α

namespace WeilDeligneRep

variable [CharZero E] {V : Type v} [AddCommGroup V] [Module E V]

/-- `(D, N)` is elementary and pure of weight `w + r`: it is isomorphic to
`V₀ ⊕ V₀(-1) ⊕ ⋯ ⊕ V₀(-r)` (component `i` is `V₀(-i)`, where `g` acts by `q^{iν(g)} σ(g)`) with
`N(v₀, …, v_r) = (v₁, …, v_r, 0)`, for `V₀` continuous, semisimple and pure of weight `w`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.34.
Catalogue: nt-def-elementary-and-pure-representation-of-the-weil-deligne-group. -/
def IsElementaryPure (D : WeilDeligneRep π E V) (w : ℤ) (r : ℕ) : Prop :=
  ∃ (V₀ : Type v) (_ : AddCommGroup V₀) (_ : Module E V₀) (_ : FiniteDimensional E V₀)
    (σ : Representation E π.weilGroup V₀), σ.IsWeilContinuous π ∧ σ.IsWeilPureOfWeight w ∧
    σ.IsSemisimpleRepresentation ∧ ∃ e : V ≃ₗ[E] (Fin (r + 1) → V₀),
      (∀ g v i, e (D.ρ g v) i =
        ((Fintype.card k : E) ^ ((i : ℤ) * Multiplicative.toAdd (π.weilDegree g))) • σ g (e v i)) ∧
      ∀ v (i : Fin (r + 1)), e (D.N v) i = if h : (i : ℕ) + 1 < r + 1 then e v ⟨i + 1, h⟩ else 0

/-- `(D, N)` is geometric and pure of weight `m`: it is isomorphic to a finite (possibly empty)
direct sum of pairs `P j`, each elementary pure (`IsElementaryPure w r`) with `w + r = m`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.35.
Catalogue: nt-def-geometric-representation-of-the-weil-deligne-group-pure-of-a. -/
def IsGeometricPure (D : WeilDeligneRep π E V) (m : ℤ) : Prop :=
  ∃ (n : ℕ) (W : Fin n → Type v) (_ : ∀ j, AddCommGroup (W j)) (_ : ∀ j, Module E (W j))
    (P : ∀ j, WeilDeligneRep π E (W j)),
    (∀ j, ∃ (w : ℤ) (r : ℕ), w + r = m ∧ (P j).IsElementaryPure w r) ∧
    ∃ e : V ≃ₗ[E] (∀ j, W j), (∀ g v j, e (D.ρ g v) j = (P j).ρ g (e v j)) ∧
      ∀ v j, e (D.N v) j = (P j).N (e v j)

end WeilDeligneRep

variable (π E) in
/-- An object of `Rep^w_E(WD_K)`: a WD representation with an increasing filtration `(W_m)` by
sub-WD-representations (stable under `W_K` and `N`), `W_m = D` for `m ≫ 0`, `W_m = 0` for `m ≪ 0`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
structure WeightedWeilDeligneRep (V : Type v) [AddCommGroup V] [Module E V]
    extends WeilDeligneRep π E V where
  /-- The weight filtration. -/
  W : ℤ → Submodule E V
  monotone_W : Monotone W
  ρ_mem (m : ℤ) (g : π.weilGroup) {x : V} : x ∈ W m → ρ g x ∈ W m
  N_mem (m : ℤ) {x : V} : x ∈ W m → N x ∈ W m
  exists_eq_top : ∃ m, W m = ⊤
  exists_eq_bot : ∃ m, W m = ⊥

namespace WeightedWeilDeligneRep

variable {V V' : Type v} [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']

/-- A morphism of `Rep^w_E(WD_K)`: an `E`-linear map commuting with `W_K` and `N` and sending
`W_m` into `W_m`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-weighted-representation-of-the-weil-deligne-group. -/
structure Hom (D : WeightedWeilDeligneRep π E V) (D' : WeightedWeilDeligneRep π E V') where
  /-- The underlying linear map. -/
  f : V →ₗ[E] V'
  comm_ρ (g : π.weilGroup) : f ∘ₗ D.ρ g = D'.ρ g ∘ₗ f
  comm_N : f ∘ₗ D.N = D'.N ∘ₗ f
  map_W (m : ℤ) : (D.W m).map f ≤ D'.W m

/-- `D ∈ Rep^w_{E,geo}(WD_K)`: for every `m`, `gr_m D = W_m D / W_{m-1} D` is geometric and
pure of weight `m`; `gr_m D` is given as a WD representation `G_m` with a surjective
`p : W_m D → G_m` of kernel `W_{m-1} D`, commuting with `W_K` and `N`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-geometric-weighted-representation-of-the-weil-deligne-group. -/
def IsGeometric [CharZero E] (D : WeightedWeilDeligneRep π E V) : Prop :=
  ∀ m : ℤ, ∃ (Vm : Type v) (_ : AddCommGroup Vm) (_ : Module E Vm)
    (Gm : WeilDeligneRep π E Vm) (p : D.W m →ₗ[E] Vm), Function.Surjective p ∧
    LinearMap.ker p = (D.W (m - 1)).comap (D.W m).subtype ∧
    (∀ g (x : D.W m), p ⟨D.ρ g x, D.ρ_mem m g x.2⟩ = Gm.ρ g (p x)) ∧
    (∀ x : D.W m, p ⟨D.N x, D.N_mem m x.2⟩ = Gm.N (p x)) ∧ Gm.IsGeometricPure m

end WeightedWeilDeligneRep

/-- `D = (r, N)` is a WD representation `D_ℓ(ρ)` of the ℓ-adic representation `ρ` of `G_K`, on the
same space (Deligne, Grothendieck's monodromy theorem): for a lift `ϕ ∈ W_K` of the geometric
Frobenius (`ν(ϕ) = 1`) and a continuous homomorphism `t₀ : I_K → ℚ_ℓ` through which every
continuous homomorphism `I_K → ℚ_ℓ` factors (`t₀ = t_ℓ`, the ℓ-adic tame character, up to
`ℚ_ℓ^×`), `ρ(ϕⁿσ) = r(ϕⁿσ) exp(t₀(σ) N)` for `n ∈ ℤ`, `σ ∈ I_K`. Here `I_K = ker π ⊆ W_K` and
`exp` is the finite sum `∑_{i < dim V} (t₀(σ) N)ⁱ/i!`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-pure-geometric-adic-representation-of-g-k-of-weight-m.
Catalogue: nt-def-geometric-galois-representation-2. -/
def Representation.IsWeilDeligneOf {ℓ : ℕ} [Fact ℓ.Prime] {V : Type v} [AddCommGroup V]
    [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] G V) (D : WeilDeligneRep π ℚ_[ℓ] V) : Prop :=
  ∃ (ϕ : π.weilGroup) (t₀ : π.ker.subgroupOf π.weilGroup → ℚ_[ℓ]),
    π.weilDegree ϕ = Multiplicative.ofAdd 1 ∧ Continuous t₀ ∧ (∀ σ τ, t₀ (σ * τ) = t₀ σ + t₀ τ) ∧
    (∀ χ : π.ker.subgroupOf π.weilGroup → ℚ_[ℓ], Continuous χ →
      (∀ σ τ, χ (σ * τ) = χ σ + χ τ) → ∃ c : ℚ_[ℓ], ∀ σ, χ σ = c * t₀ σ) ∧
    ∀ (n : ℤ) (σ : π.ker.subgroupOf π.weilGroup), ρ ↑(ϕ ^ n * σ.1) = D.ρ (ϕ ^ n * σ.1) *
      ∑ i ∈ Finset.range (Module.finrank ℚ_[ℓ] V), (t₀ σ ^ i / (i.factorial : ℚ_[ℓ])) • D.N ^ i

/-- An ℓ-adic representation `ρ` of `G_K`, `ℓ ≠ p` (`hℓ`), is pure geometric of weight `m`
(`ρ ∈ Rep^m_{ℚ_ℓ,geo}`): `ρ` is continuous and its WD representation `D_ℓ(ρ) = (r, N)`
(`IsWeilDeligneOf`, characterised by `ρ(ϕⁿσ) = r(ϕⁿσ) exp(t_ℓ(σ) N)`) is geometric and pure of
weight `m`. `D_ℓ(ρ)` exists, and every such `D` is asked to be geometric and pure, so that `N` is
the one `ρ` determines even where `t_ℓ` carries no information.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-pure-geometric-adic-representation-of-g-k-of-weight-m. -/
def Representation.IsPureGeometricLAdic {ℓ : ℕ} [Fact ℓ.Prime] (_hℓ : (ℓ : k) ≠ 0) {V : Type v}
    [AddCommGroup V] [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] G V) (m : ℤ) : Prop :=
  (∀ x : V, @Continuous G V _ (moduleTopology ℚ_[ℓ] V) fun g => ρ g x) ∧
    (∃ D : WeilDeligneRep π ℚ_[ℓ] V, ρ.IsWeilDeligneOf D) ∧
    ∀ D : WeilDeligneRep π ℚ_[ℓ] V, ρ.IsWeilDeligneOf D → D.IsGeometricPure m

/-- A geometric ℓ-adic representation `ρ` of `G_K`, `ℓ ≠ p` (`hℓ`): `ρ` is continuous and its WD
representation `D_ℓ(ρ)` (`IsWeilDeligneOf`) is geometric, i.e. isomorphic, compatibly with `W_K`
and `N`, to a finite direct sum of WD representations `P_j`, each geometric and pure of some
weight `m_j`. `D_ℓ(ρ)` exists, and every such `D` is asked to be geometric.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-def-geometric-galois-representation-2. -/
def Representation.IsGeometricLAdic {ℓ : ℕ} [Fact ℓ.Prime] (_hℓ : (ℓ : k) ≠ 0) {V : Type v}
    [AddCommGroup V] [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] G V) : Prop :=
  (∀ x : V, @Continuous G V _ (moduleTopology ℚ_[ℓ] V) fun g => ρ g x) ∧
    (∃ D : WeilDeligneRep π ℚ_[ℓ] V, ρ.IsWeilDeligneOf D) ∧
    ∀ D : WeilDeligneRep π ℚ_[ℓ] V, ρ.IsWeilDeligneOf D →
      ∃ (n : ℕ) (W : Fin n → Type v) (_ : ∀ j, AddCommGroup (W j)) (_ : ∀ j, Module ℚ_[ℓ] (W j))
        (P : ∀ j, WeilDeligneRep π ℚ_[ℓ] (W j)), (∀ j, ∃ m : ℤ, (P j).IsGeometricPure m) ∧
        ∃ e : V ≃ₗ[ℚ_[ℓ]] (∀ j, W j), (∀ g v j, e (D.ρ g v) j = (P j).ρ g (e v j)) ∧
          ∀ v j, e (D.N v) j = (P j).N (e v j)

/-- An ℓ-adic representation `ρ` of `G_ℚ = Gal(K^s/ℚ)` on a finite-dimensional `V` is geometric
(Fontaine–Mazur): it is continuous, unramified (`ρ(I_p) = 1`) at all but finitely many primes
`p`, and de Rham at `ℓ`: its restriction to `G_{ℚ_ℓ}` along `ι : K^s ↪ ℚ_ℓ^s` is
`B_dR`-admissible (`PAdicHodge.IsAdmissible`), `B_dR` with its `G_{ℚ_ℓ}`-action by `ℚ_ℓ`-algebra
maps (`PeriodData.actDRAlgHom`) being those of the period data `P` at `p = ℓ` (`K₀ = K = ℚ_ℓ`,
`K̄ = ℚ_ℓ^s`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.34.
Catalogue: nt-def-geometric-galois-representation. -/
def Representation.IsFontaineMazurGeometric {Ks : Type*} [Field Ks] [Algebra ℚ Ks]
    [IsSepClosure ℚ Ks] {ℓ : ℕ} [Fact ℓ.Prime] {Kℓs : Type} [NormedField Kℓs] [Algebra ℚ_[ℓ] Kℓs]
    [IsSepClosure ℚ_[ℓ] Kℓs] [Algebra ℚ Kℓs] [IsScalarTower ℚ ℚ_[ℓ] Kℓs] (ι : Ks →ₐ[ℚ] Kℓs)
    {Bcris BdR : Type*} [CommRing Bcris] [Field BdR] [Algebra ℚ_[ℓ] Bcris] [Algebra ℚ_[ℓ] BdR]
    [Algebra Bcris BdR] [Algebra Kℓs BdR] [IsScalarTower ℚ_[ℓ] Bcris BdR]
    (P : PAdicHodge.PeriodData ℓ ℚ_[ℓ] ℚ_[ℓ] Kℓs (Field.absoluteGaloisGroupOf ℚ_[ℓ] Kℓs) Bcris BdR)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (Field.absoluteGaloisGroupOf ℚ Ks) V) : Prop :=
  (∀ x : V, @Continuous _ V _ (moduleTopology ℚ_[ℓ] V) fun g => ρ g x) ∧
    {p : ℕ | p.Prime ∧ ∃ A : ValuationSubring Ks, ¬IsUnit (p : A) ∧
      ∃ σ ∈ A.inertiaSubgroup ℚ, ρ σ ≠ 1}.Finite ∧
    PAdicHodge.IsAdmissible ℓ (P.actDRAlgHom ℓ) (ρ.comp (Field.localToGlobalGalois ℚ_[ℓ] ι))

/-- An `E`-linear WD representation `D` and an `F`-linear one `D'`, `E` and `F` of characteristic
`0`, are compatible: for every field `Ω'` with embeddings `E ↪ Ω'`, `F ↪ Ω'`,
`Ω' ⊗_E D ≅ Ω' ⊗_F D'` as `Ω'`-linear WD representations.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.3, unnumbered.
Catalogue: nt-def-compatible-system-of-galois-representations. -/
def WeilDeligneRep.IsCompatible [CharZero E] {F : Type u} [Field F] [CharZero F]
    {V V' : Type v} [AddCommGroup V]
    [Module E V] [AddCommGroup V'] [Module F V'] (D : WeilDeligneRep π E V)
    (D' : WeilDeligneRep π F V') : Prop :=
  ∀ (Ω' : Type u) [Field Ω'] [Algebra E Ω'] [Algebra F Ω'], ∃ e : Ω' ⊗[E] V ≃ₗ[Ω'] Ω' ⊗[F] V',
    (∀ g, e.toLinearMap ∘ₗ (D.ρ g).baseChange Ω' = (D'.ρ g).baseChange Ω' ∘ₗ e.toLinearMap) ∧
    e.toLinearMap ∘ₗ D.N.baseChange Ω' = D'.N.baseChange Ω' ∘ₗ e.toLinearMap
