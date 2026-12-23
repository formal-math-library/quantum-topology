import Canon.RepresentationTheory.Endoscopy.SpectralTransfer
import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Parity
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section

open scoped Kronecker Matrix MatrixGroups

universe u

/-- The semisimple conjugacy class in `GL(N, ℂ)` with eigenvalues `s` (with multiplicity).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 238.
Catalogue: nt-def-satake-parameter-family-c-psi-attached-to-a-discrete-paramet. -/
def Matrix.GeneralLinearGroup.semisimpleClass (N : ℕ) (s : Multiset ℂˣ) : Set (GL (Fin N) ℂ) :=
  {g | Module.End.IsSemisimple (Matrix.toLin' (g : Matrix (Fin N) (Fin N) ℂ)) ∧
    (g : Matrix (Fin N) (Fin N) ℂ).charpoly =
      (s.map fun a : ℂˣ => Polynomial.X - Polynomial.C (a : ℂ)).prod}

/-- The blocks `μ` of Arthur's parameters: unitary cuspidal automorphic representations of
`GL(m, 𝔸_F)` (locally tempered ones of `GL(m, k)`, square-integrable mod centre) up to
isomorphism, of rank `m ≥ 1`, with the rank-preserving involution `μ ↦ μ^∨ = μ^θ`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-def-self-dual-arthur-parameters-g-for-g-gl-n. -/
structure ArthurGLData where
  /-- The isomorphism classes `μ`. -/
  Block : Type u
  /-- `μ` is a representation of `GL(rank μ)`. -/
  rank : Block → ℕ
  rank_pos : ∀ μ, 0 < rank μ
  /-- The contragredient `μ^∨`. -/
  dual : Block → Block
  dual_dual : ∀ μ, dual (dual μ) = μ
  rank_dual : ∀ μ, rank (dual μ) = rank μ

namespace ArthurGLData

variable (D : ArthurGLData.{u})

/-- `Ψ(GL(N))`: formal sums `ℓ_1ψ_1 ⊞ ⋯ ⊞ ℓ_rψ_r`, `ψ_i = μ_i ⊠ ν_i` distinct, `Σ ℓ_i N_i = N`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-def-self-dual-arthur-parameters-g-for-g-gl-n. -/
def Param (N : ℕ) : Type u :=
  {ψ : Multiset (D.Block × ℕ+) // (ψ.map fun x => D.rank x.1 * x.2).sum = N}

/-- `Ψ̃ = Ψ(G̃)`: the `ψ ∈ Ψ(GL(N))` with `ψ^θ = ψ`, `(μ ⊠ ν)^θ = μ^∨ ⊠ ν`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-def-self-dual-arthur-parameters-g-for-g-gl-n. -/
def selfDualParams (N : ℕ) : Set (D.Param N) := {ψ | ψ.1.map (Prod.map D.dual id) = ψ.1}

/-- `Ψ̃_2`: the `ψ ∈ Ψ̃` with `J` empty (every `ψ_i` self-dual) and every `ℓ_i = 1`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 242.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
Catalogue: nt-def-the-subset-2-of-elliptic-type-formal-sums. -/
def squareIntegrableParams (N : ℕ) : Set (D.Param N) :=
  {ψ | ψ.1.Nodup ∧ ∀ x ∈ ψ.1, D.dual x.1 = x.1}

/-- `Ψ̃_prim` (for a local datum `D`, the local set): `r = ℓ_1 = n_1 = 1`, i.e. `ψ = μ ⊠ ν_1 = μ`
is a single self-dual block.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243.
Catalogue: nt-def-local-arthur-parameters-for-gl-n. -/
def primitiveParams (N : ℕ) : Set (D.Param N) := {ψ | ∃ μ, ψ.1 = {(μ, 1)} ∧ D.dual μ = μ}

/-- The eigenvalues of `c_v(μ ⊠ ν_n) = c_v(μ) ⊗ diag(q_v^{(n-1)/2}, …, q_v^{-(n-1)/2})`, given
those of the Satake parameter `c_v(μ)` (a class in `GL(rank μ, ℂ)`: `rank μ` eigenvalues) and `q_v`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 238.
Catalogue: nt-def-satake-parameter-family-c-psi-attached-to-a-discrete-paramet. -/
def satakeEigenvalues (c : ∀ μ : D.Block, {s : Multiset ℂˣ // Multiset.card s = D.rank μ})
    (q : ℕ+) (x : D.Block × ℕ+) : Multiset ℂˣ :=
  (c x.1).1.bind fun a => (Multiset.range x.2).map fun j : ℕ => a *
    Units.mk0 (Real.sqrt ((q : ℕ) : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast q.pos))) ^
        ((x.2 : ℤ) - 1 - 2 * (j : ℤ))

/-- `c(ψ) = {c_v(ψ) : v ∉ S}`, `c_v(ψ)` the direct sum of the `c_v(ψ_i)`, each `ℓ_i` times; the
Satake parameter `c_v(μ)` has `rank μ` eigenvalues.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 239.
Catalogue: nt-con-satake-frobenius-conjugacy-class-data-of-an-arthur-parameter. -/
def satakeFamily {V : Type*}
    (c : ∀ μ : D.Block, V → {s : Multiset ℂˣ // Multiset.card s = D.rank μ}) (q : V → ℕ+)
    (S : Set V) {N : ℕ}
    (ψ : D.Param N) (v : {v // v ∉ S}) : Set (GL (Fin N) ℂ) :=
  Matrix.GeneralLinearGroup.semisimpleClass N (ψ.1.bind (D.satakeEigenvalues (c · v) (q v.1)))

/-- The type of `Ĝ_{ψ_i}`, `ψ_i = μ_i ⊠ ν_{n_i}`: `ε(μ_i) (-1)^{n_i - 1}`, `-1` symplectic, `1`
orthogonal (`ε(μ) = -1` iff `Ĝ_i` is symplectic; `Ĥ_i` is symplectic iff `n_i` is even).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 242-243.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
Catalogue: nt-con-the-classical-group-i-attached-to-a-component-i-and-its-symp. -/
def componentSign (ε : D.Block → ℤˣ) (x : D.Block × ℕ+) : ℤˣ := ε x.1 * (-1) ^ ((x.2 : ℕ) + 1)

/-- `ψ = ψ_s ⊞ ψ_o`: the sums of the symplectic- and of the orthogonal-type components.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 242-243.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
Catalogue: nt-con-the-classical-group-i-attached-to-a-component-i-and-its-symp. -/
def symplecticOrthogonalParts (ε : D.Block → ℤˣ) (ψ : Multiset (D.Block × ℕ+)) :
    Multiset (D.Block × ℕ+) × Multiset (D.Block × ℕ+) :=
  (ψ.filter fun x => D.componentSign ε x = -1, ψ.filter fun x => D.componentSign ε x = 1)

end ArthurGLData

namespace ArthurParameter

/-- The `SL(2, ℂ)`-invariant form of `ν_n` (antidiagonal, signs `(-1)^i`): alternating for `n`
even, symmetric for `n` odd.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 242-243.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
Catalogue: nt-con-the-classical-group-i-attached-to-a-component-i-and-its-symp. -/
def sl2Form (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (i : ℕ) + j + 1 = n then (-1) ^ (i : ℕ) else 0

/-- The connected classical group `{g | gᵀBg = B, det g = 1}` of a nondegenerate `±`-symmetric
`B`; `Ĝ_{ψ_i}` is that of `B_i ⊗ₖ sl2Form n_i`, `B_i` the form of `Ĝ_i ⊂ GL(m_i, ℂ)`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 242-243.
See more: arthur-intro-trace-formula, §30, p. 242, unnumbered.
Catalogue: nt-con-the-classical-group-i-attached-to-a-component-i-and-its-symp. -/
def classicalGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) :
    Subgroup (GL ι ℂ) where
  carrier := {g | (g : Matrix ι ι ℂ)ᵀ * B * g = B ∧ Matrix.GeneralLinearGroup.det g = 1}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, map_one, and_self]
  mul_mem' {g h} hg hh := by
    refine ⟨?_, by rw [map_mul, hg.2, hh.2, one_mul]⟩
    have e : ((g * h : GL ι ℂ) : Matrix ι ι ℂ)ᵀ * B * ((g * h : GL ι ℂ) : Matrix ι ι ℂ) =
        (h : Matrix ι ι ℂ)ᵀ * ((g : Matrix ι ι ℂ)ᵀ * B * (g : Matrix ι ι ℂ)) *
          (h : Matrix ι ι ℂ) := by
      simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hg.1, hh.1]
  inv_mem' {g} hg := by
    refine ⟨?_, by rw [map_inv, hg.2, inv_one]⟩
    set a : Matrix ι ι ℂ := (g : Matrix ι ι ℂ)
    set b : Matrix ι ι ℂ := ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)
    have hab : a * b = 1 := Units.mul_inv g
    have e : bᵀ * (aᵀ * B * a) * b = (a * b)ᵀ * B * (a * b) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    change bᵀ * B * b = B
    conv_lhs => rw [← hg.1]
    rw [e, hab, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

variable {N : ℕ} {Γ : Type*} [Group Γ]

/-- `Aut_{G̃}(G)`: the automorphisms of `ᴸG` (image `L ⊆ ᴸGL(N) = GL(N, ℂ) × Γ`) induced by the
elements of `GL(N, ℂ)` normalising `L`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 241.
Catalogue: nt-def-automorphisms-of-an-l-group-induced-by-the-ambient-gl-n-c. -/
def lGroupAut (L : Subgroup (GL (Fin N) ℂ × Γ)) : Subgroup (MulAut L) :=
  (L.normalizerMonoidHom.comp ((MonoidHom.inl (GL (Fin N) ℂ) Γ).range.subgroupOf _).subtype).range

/-- `Out_{G̃}(G) = Aut_{G̃}(G)/Int(Ĝ)`, `Ĝ = L ∩ GL(N, ℂ)`, a group: the quotient by the normal
closure of `Int(Ĝ)` (which is `Int(Ĝ)` itself, `Int(Ĝ)` being normal in `Aut_{G̃}(G)`).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 241.
Catalogue: nt-def-automorphisms-of-an-l-group-induced-by-the-ambient-gl-n-c. -/
abbrev LGroupOut (L : Subgroup (GL (Fin N) ℂ × Γ)) : Type _ :=
  ↥(lGroupAut L) ⧸ Subgroup.normalClosure ((L.normalizerMonoidHom.comp
    ((L ⊓ (MonoidHom.inl (GL (Fin N) ℂ) Γ).range).subgroupOf _).subtype).range.subgroupOf
      (lGroupAut L) : Set ↥(lGroupAut L))

/-- `ψ ∈ Ψ(G)`: `ψ̃ : L_ψ × SL(2, ℂ) → ᴸGL(N)` factors through `ξ : ᴸG → ᴸGL(N)` up to
`GL(N, ℂ)`-conjugacy, `ξ ∘ ψ_G = Int(g) ∘ ψ̃` (`G` any, not necessarily elliptic, datum).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 244.
See more: arthur-intro-trace-formula, §30, p. 244, unnumbered.
See more: arthur-intro-trace-formula, §30, p. 244, unnumbered.
Catalogue: nt-def-local-g-s-s-s-for-g-a-general-not-necessarily-elliptic-endos. -/
def FactorsThrough {LG L : Type*} [Group LG] [Group L] (ξ : LG →* GL (Fin N) ℂ × Γ)
    (ψ : L →* GL (Fin N) ℂ × Γ) : Prop :=
  ∃ (ψG : L →* LG) (g : GL (Fin N) ℂ), ∀ x, ξ (ψG x) = (g, 1) * ψ x * (g, 1)⁻¹

variable {LG L : Type*} [Group LG] [Group L] {W : Type*} [Group W] {n : ℕ}
  {Ghat : Subgroup (GL (Fin n) ℂ)} {ρG : W →* MulAut Ghat}

/-- `S_ψ = Cent(Ĝ, ψ_G(L_ψ × SL(2, ℂ)))` (30.11), for `ψ_G : L_ψ × SL(2, ℂ) → ᴸG = Ĝ ⋊ W`,
`Ĝ ≤ GL(n, ℂ)`: `Endoscopy`'s `S_φ` for `φ = ψ_G`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, eqs. (30.11)-(30.13), pp. 241-242.
See more: arthur-intro-trace-formula, §30, eq. (30.12), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.13), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.11), unnumbered.
Catalogue: nt-def-component-group-of-an-arthur-parameter. -/
def centralizerGroup (ψ : L × SL(2, ℂ) →* Ghat ⋊[ρG] W) : Subgroup Ghat :=
  Endoscopy.parameterCentralizer ψ

/-- `S̄_ψ = S_ψ / S_ψ° Z(Ĝ)^Γ` (30.12), `S_ψ°` for the complex topology of `Ĝ ≤ GL(n, ℂ)`, a group
(quotient by the normal closure of `S_ψ° ∪ Z(Ĝ)^Γ`): `Endoscopy`'s `S̄_φ` for `φ = ψ_G`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, eqs. (30.11)-(30.13), pp. 241-242.
See more: arthur-intro-trace-formula, §30, eq. (30.12), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.13), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.11), unnumbered.
Catalogue: nt-def-component-group-of-an-arthur-parameter. -/
abbrev ComponentGroup (ψ : L × SL(2, ℂ) →* Ghat ⋊[ρG] W) : Type _ :=
  Endoscopy.ParameterComponentGroup ψ

/-- `s_ψ = ψ_G(1, -1)` (30.13), the image of the central element `-1` of `SL(2, ℂ)`.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, eqs. (30.11)-(30.13), pp. 241-242.
See more: arthur-intro-trace-formula, §30, eq. (30.12), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.13), unnumbered.
See more: arthur-intro-trace-formula, §30, eq. (30.11), unnumbered.
Catalogue: nt-def-component-group-of-an-arthur-parameter. -/
def canonicalElement (ψ : L × SL(2, ℂ) →* LG) : LG := ψ (1, -1)

/-- The canonical extension to `G̃⁺ = G ⋊ ⟨θ⟩` of the quotient `π = ρ / R` of a representation `ρ`,
normalised on `ρ`: the operator `Θ` of `θ` on `ρ`, with `Θ ρ(g) = ρ(θ g) Θ`, `Θ² = 1` and
`Θ(R) ⊆ R`, fixes a nonzero Whittaker functional of `ρ` for the `θ`-stable `(U, χ)`. For `π_ψ`,
`ψ = μ ⊠ ν`, `ρ` is the induced representation (30.5) and `R` its largest proper subrepresentation;
`π_ψ` itself need not have a Whittaker functional. `R` is `0` if it is not given (`π = ρ`). Linear
forms on `ρ` are taken without a topology, so over `ℝ` and `ℂ` no continuity is asked of them.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 244.
See more: arthur-intro-trace-formula, §30, p. 244, unnumbered.
Catalogue: nt-con-the-local-twisted-character-f-f-g. -/
structure TwistedExtension {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (θ : G ≃* G)
    (ρ : Representation ℂ G V) (U : Subgroup G) (χ : U →* ℂˣ) (R : Subrepresentation ρ := ⊥) where
  /-- The Whittaker subgroup is `θ`-stable: `θ(U) = U`. -/
  map_whittakerSubgroup : U.map θ.toMonoidHom = U
  /-- The Whittaker character is `θ`-invariant: `χ(θ u) = χ(u)`. -/
  whittakerCharacter_θ : ∀ (u : U) (hu : θ u ∈ U), χ ⟨θ u, hu⟩ = χ u
  /-- `Θ = ρ(θ)`, the operator by which `θ` acts in the extension of `ρ` to `G̃⁺`. -/
  Θ : V ≃ₗ[ℂ] V
  /-- `Θ ρ(g) = ρ(θ g) Θ`. -/
  map_rep : ∀ g v, Θ (ρ g v) = ρ (θ g) (Θ v)
  /-- `Θ² = 1`. -/
  sq : ∀ v, Θ (Θ v) = v
  /-- `Θ` preserves `R`, and so acts on `π = ρ / R`. -/
  map_mem : ∀ v ∈ R, Θ v ∈ R := by
    rintro _ rfl
    exact map_zero _
  /-- The `(U, χ)`-Whittaker functional `λ` of `ρ` that normalises `Θ`. -/
  whittaker : Module.Dual ℂ V
  /-- `λ ≠ 0`. -/
  whittaker_ne_zero : whittaker ≠ 0
  /-- `λ(ρ(u) v) = χ(u) λ(v)` for `u ∈ U`. -/
  whittaker_map : ∀ (u : U) v, whittaker (ρ u v) = (χ u : ℂ) * whittaker v
  /-- The normalisation `λ ∘ Θ = λ`. -/
  whittaker_Θ : ∀ v, whittaker (Θ v) = whittaker v

end ArthurParameter

namespace ComplementaryLemmas

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {θ : G ≃* G}
  {ρ : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ} {R : Subrepresentation ρ}

/-- The quotient `ρ / R` of a representation by a subrepresentation. -/
def subrepQuotient (R : Subrepresentation ρ) : Representation ℂ G (V ⧸ R.toSubmodule) :=
  ρ.quotient R.toSubmodule R.apply_mem_toSubmodule

/-- `π(θ)`, the operator by which `θ` acts in the canonical extension of `π = ρ / R` to `G̃⁺`. -/
def extensionOperator (E : ArthurParameter.TwistedExtension θ ρ U χ R) :
    V ⧸ R.toSubmodule →ₗ[ℂ] V ⧸ R.toSubmodule :=
  R.toSubmodule.mapQ R.toSubmodule E.Θ.toLinearMap E.map_mem

end ComplementaryLemmas

namespace ArthurParameter

open ComplementaryLemmas in
/-- `f̃_{G̃}(ψ) = tr π_ψ(f̃)`, `π_ψ(f̃) = π_ψ(f) ∘ π_ψ(θ)` for the canonical extension `E` of `π_ψ`,
traced on a finite-dimensional `W` containing its range; `π_ψ(f) = ∫ f(g) π_ψ(g) dμ(g)` is the Hecke
action `H` of `f ∈ C_c^∞(G)` integrated from `π_ψ` against the Haar measure `μ`: `π_ψ(1_K) = μ(K)`
on `K`-fixed vectors, and `π_ψ(g) π_ψ(f) = π_ψ(f(g⁻¹ ·))`. For non-archimedean `k` only: `G = G(k)`
is totally disconnected (on a connected noncompact `G` such as `GL(N, ℂ)`, `C_c^∞(G) = 0` and the
character would be `0`).
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 244.
See more: arthur-intro-trace-formula, §30, p. 244, unnumbered.
Catalogue: nt-con-the-local-twisted-character-f-f-g. -/
def twistedCharacter {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G]
    [MeasurableSpace G] {μ : MeasureTheory.Measure G} [μ.IsHaarMeasure] [AddCommGroup V]
    [Module ℂ V] {θ : G ≃* G} {ρ : Representation ℂ G V} {U : Subgroup G} {χ : U →* ℂˣ}
    {R : Subrepresentation ρ} (E : TwistedExtension θ ρ U χ R)
    (H : HeckeRepresentation μ (V ⧸ R.toSubmodule))
    (_hH : (∀ (K : Subgroup G) (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
        (v : V ⧸ R.toSubmodule), (∀ k ∈ K, subrepQuotient R k v = v) →
          H.act (K.heckeIndicator hc ho) v = (μ.real K : ℂ) • v) ∧
      ∀ (g : G) (f : smoothCompactSupport G), subrepQuotient R g ∘ₗ H.act f =
        H.act ⟨fun x => f.1 (g⁻¹ * x), f.2.1.comp_continuous (continuous_const_mul g⁻¹),
          f.2.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩)
    (f : smoothCompactSupport G) (W : Submodule ℂ (V ⧸ R.toSubmodule)) [FiniteDimensional ℂ W]
    (hW : ∀ v, H.act f (extensionOperator E v) ∈ W) : ℂ :=
  LinearMap.trace ℂ W ((H.act f ∘ₗ extensionOperator E).restrict fun v _ => hW v)

end ArthurParameter
