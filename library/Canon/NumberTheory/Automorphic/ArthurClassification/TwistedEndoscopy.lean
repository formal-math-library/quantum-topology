import Canon.NumberTheory.Automorphic.ArthurClassification
import Canon.NumberTheory.Automorphic.CuspidalSpectrum
import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Canon.NumberTheory.Automorphic.Ramanujan
import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum
import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Instances.Matrix

noncomputable section

open Matrix

universe u

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (N : ℕ) (R : Type*) [CommRing R]

/-- `x ↦ ᵗx⁻¹`, an automorphism of `GL(n, R)`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
def transposeInv : GL n R ≃* GL n R where
  toFun g := ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  invFun g := ⟨(↑g⁻¹ : Matrix n n R)ᵀ, (g : Matrix n n R)ᵀ,
    by rw [← transpose_mul, Units.mul_inv, transpose_one],
    by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  left_inv g := by ext : 1; simp only [coe_units_inv, Units.inv_mk, transpose_transpose]
  right_inv g := by ext : 1; simp only [coe_units_inv, Units.inv_mk, transpose_transpose]
  map_mul' g h := by
    ext : 1; simp only [_root_.mul_inv_rev, Units.val_mul, coe_units_inv, transpose_mul]

/-- `θ(x) = J ᵗx⁻¹ J⁻¹`, `J_{i, N+1-i} = 1`: `ᵗx⁻¹` reindexed along `i ↦ N + 1 - i`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
def standardOuterAutomorphism : GL (Fin N) R ≃* GL (Fin N) R :=
  (transposeInv R).trans (Units.mapEquiv (reindexAlgEquiv R R Fin.revPerm).toRingEquiv.toMulEquiv)

/-- The entries of `θ(x)`: `θ(x)_{ij} = (x⁻¹)_{N-1-j, N-1-i}` (0-indexed), i.e. `J ᵗx⁻¹ J⁻¹`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
@[simp]
theorem standardOuterAutomorphism_apply (x : GL (Fin N) R) (i j : Fin N) :
    (standardOuterAutomorphism N R x : Matrix (Fin N) (Fin N) R) i j =
      (↑x⁻¹ : Matrix (Fin N) (Fin N) R) (Fin.rev j) (Fin.rev i) :=
  rfl

/-- `θ'(x) = J' ᵗx⁻¹ J'⁻¹`, `J' = diag((-1)^i) J` antidiagonal with alternating signs.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
def standardOuterAutomorphism' : GL (Fin N) R ≃* GL (Fin N) R :=
  (standardOuterAutomorphism N R).trans (MulAut.conj (⟨diagonal fun i => (-1) ^ (i : ℕ),
    diagonal fun i => (-1) ^ (i : ℕ),
    by rw [diagonal_mul_diagonal]
       simp only [← mul_pow, mul_neg, mul_one, neg_neg, one_pow, diagonal_one],
    by rw [diagonal_mul_diagonal]
       simp only [← mul_pow, mul_neg, mul_one, neg_neg, one_pow, diagonal_one]⟩ : GL (Fin N) R))

/-- The action of `ℤ/2 = ℤˣ` on `GL(N)` through `θ`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
def outerAction : ℤˣ →* MulAut (GL (Fin N) R) where
  toFun u := if u = 1 then 1 else standardOuterAutomorphism N R
  map_one' := if_pos rfl
  map_mul' a b := by
    have h : standardOuterAutomorphism N R * standardOuterAutomorphism N R = 1 :=
      MulEquiv.ext fun x => Units.ext <| Matrix.ext fun i j => by
        simp only [MulAut.mul_apply, MulAut.one_apply, standardOuterAutomorphism_apply,
          ← map_inv (standardOuterAutomorphism N R), inv_inv, Fin.rev_rev]
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp only [mul_one, mul_neg, neg_neg, one_mul, ↓reduceIte, hn, h]

/-- `G̃⁺ = GL(N) ⋊ (ℤ/2ℤ)`, with identity component `G̃⁰ = GL(N)`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
abbrev TwistedGroup : Type _ := GL (Fin N) R ⋊[outerAction N R] ℤˣ

/-- `G̃ = GL(N) ⋊ θ`, the non-identity component of `G̃⁺`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 234.
Catalogue: nt-con-standard-outer-automorphism-of-gl-n. -/
def twistedComponent : Set (TwistedGroup N R) := {x | x.right = -1}

/-- `Cent(s ⋊ θ̂, GL(N, ℂ)) = {g | s θ̂(g) s⁻¹ = g}`.
See more: arthur-intro-trace-formula, §30, unnumbered, pp. 234-235.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 234-235.
Catalogue: nt-def-twisted-endoscopic-datum. -/
def twistedCentralizer (s : GL (Fin N) ℂ) : Subgroup (GL (Fin N) ℂ) :=
  ((MulAut.conj s).toMonoidHom.comp (standardOuterAutomorphism N ℂ).toMonoidHom).eqLocus
    (MonoidHom.id _)

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup

/-- A twisted endoscopic datum for `G̃ = GL(N) ⋊ θ`: semisimple `s ⋊ θ̂` and an admissible
`ᴸG = L ≤ Cent(s ⋊ θ̂)`. Admissibility (continuity of `ξ : ᴸG → ᴸG̃⁰`) is the field `admissible`:
`1 × U ≤ L` for an open subgroup `U ≤ Γ`. As `L ⊇ Ĝ × 1` with kernel `Ĝ`, `L` is a homomorphism
`Γ → π₀(Cent(s ⋊ θ̂))` into a finite group, whose continuity is exactly this.
See more: arthur-intro-trace-formula, §30, unnumbered, pp. 234-235.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 234-235.
Catalogue: nt-def-twisted-endoscopic-datum. -/
structure TwistedEndoscopicDatum (N : ℕ) (Γ : Type u) [Group Γ] [TopologicalSpace Γ] where
  /-- The element `s`, of `s ⋊ θ̂ ∈ ᴸG̃⁰ ⋊ θ̂`. -/
  s : GL (Fin N) ℂ
  /-- `s ⋊ θ̂` is semisimple: `(s ⋊ θ̂)² = s θ̂(s)` is. -/
  isSemisimple : Module.End.IsSemisimple
    (toLin' (↑(s * standardOuterAutomorphism N ℂ s) : Matrix (Fin N) (Fin N) ℂ))
  /-- The image `L` of `ᴸG` in `ᴸG̃⁰ = GL(N, ℂ) × Γ`. -/
  L : Subgroup (GL (Fin N) ℂ × Γ)
  /-- `ᴸG ≤ Cent(s ⋊ θ̂) × Γ`: the `GL(N, ℂ)`-coordinates of `L` lie in the twisted centraliser. -/
  le_centralizer : ∀ x ∈ L, x.1 ∈ twistedCentralizer N s
  /-- `L` is an `L`-subgroup: it maps onto `Γ`. -/
  surjective : ∀ σ : Γ, ∃ x ∈ L, x.2 = σ
  /-- Admissibility: `L ⊇ 1 × U` for an open subgroup `U ≤ Γ`. -/
  admissible : ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ u ∈ U, ((1 : GL (Fin N) ℂ), u) ∈ L
  /-- `Ĝ = L ∩ GL(N, ℂ)` is the connected centraliser `Cent(s ⋊ θ̂, GL(N, ℂ))°`. -/
  dual_eq : ∀ g, (g, (1 : Γ)) ∈ L ↔
    g ∈ (Subgroup.connectedComponentOfOne (twistedCentralizer N s)).map
      (twistedCentralizer N s).subtype

namespace TwistedEndoscopicDatum

variable {N : ℕ} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Ellipticity: `Z(Ĝ)^Γ`, the elements of `Ĝ` central in `L`, is finite.
See more: arthur-intro-trace-formula, §30, unnumbered, pp. 234-235.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 234-235.
Catalogue: nt-def-twisted-endoscopic-datum. -/
def IsElliptic (D : TwistedEndoscopicDatum N Γ) : Prop :=
  {z : GL (Fin N) ℂ | (z, 1) ∈ D.L ∧ ∀ x ∈ D.L, x.1 * z = z * x.1}.Finite

/-- `D ≅ D'`: `g L g⁻¹ = L'` and `g s θ̂(g)⁻¹ ∈ Z(GL(N, ℂ)) Z(Ĝ') s'`.
See more: arthur-intro-trace-formula, §30, unnumbered, pp. 234-235.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 234-235.
Catalogue: nt-def-twisted-endoscopic-datum. -/
def Iso (D D' : TwistedEndoscopicDatum N Γ) : Prop :=
  ∃ g : GL (Fin N) ℂ, D.L.map (MulAut.conj (g, (1 : Γ))).toMonoidHom = D'.L ∧
    ∃ z ∈ Subgroup.center (GL (Fin N) ℂ), ∃ t, (t, (1 : Γ)) ∈ D'.L ∧
      (∀ y, (y, (1 : Γ)) ∈ D'.L → y * t = t * y) ∧
        g * D.s * (standardOuterAutomorphism N ℂ g)⁻¹ = z * t * D'.s

/-- Primitive: elliptic with `N_s = 0` or `N_o = 0`, i.e. `s θ̂(s) = ±1` (`B = sJ` symmetric or
alternating, `Ĝ = SO(N, ℂ)` or `Sp(N, ℂ)`).
See more: arthur-intro-trace-formula, §30, unnumbered, p. 236.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 236.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g. -/
def IsPrimitive (D : TwistedEndoscopicDatum N Γ) : Prop :=
  D.IsElliptic ∧ (D.s * standardOuterAutomorphism N ℂ D.s = 1 ∨
    D.s * standardOuterAutomorphism N ℂ D.s = -1)

variable (N Γ) in
/-- `E_ell(G̃)`, isomorphism classes of elliptic data (over `F_v`: `Γ = Γ_{F_v}`).
See more: arthur-intro-trace-formula, §30, unnumbered, pp. 234-235.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, pp. 234-235.
See more: arthur-intro-trace-formula, §30, p. 243, unnumbered.
Catalogue: nt-def-twisted-endoscopic-datum,
nt-def-local-twisted-endoscopic-data-eprim-g-eell-g-over-a-completi. -/
def EllipticClasses : Type u :=
  Quot fun D D' : {D : TwistedEndoscopicDatum N Γ // D.IsElliptic} => D.1.Iso D'.1

variable (N Γ) in
/-- `E_prim(G̃) ⊆ E_ell(G̃)`, the classes of primitive data (over `F_v`: `Γ = Γ_{F_v}`).
See more: arthur-intro-trace-formula, §30, unnumbered, p. 236.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 236.
See more: arthur-intro-trace-formula, §30, p. 243, unnumbered.
Catalogue: nt-def-primitive-elliptic-twisted-endoscopic-data-e-prim-g,
nt-def-local-twisted-endoscopic-data-eprim-g-eell-g-over-a-completi. -/
def primitiveClasses : Set (EllipticClasses N Γ) :=
  {c | ∃ D : {D : TwistedEndoscopicDatum N Γ // D.IsElliptic},
    D.1.IsPrimitive ∧ Quot.mk _ D = c}

end TwistedEndoscopicDatum

/-- `r : Γ → GL(n, R)` is self-contragredient: `ᵗr⁻¹ ≅ r`, `g r(σ) g⁻¹ = ᵗr(σ)⁻¹`.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 236.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 236.
Catalogue: nt-def-self-dual-representation. -/
def MonoidHom.IsSelfContragredient {Γ n R : Type*} [Group Γ] [Fintype n] [DecidableEq n]
    [CommRing R] (r : Γ →* GL n R) : Prop :=
  ∃ g : GL n R, ∀ σ, g * r σ * g⁻¹ = transposeInv R (r σ)

namespace ArthurParameter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)

/-- `Ad : Ĝ → GL(ĝ)` for `Ĝ = classicalGroup B`, `ĝ = {X | ᵗX B = -B X}`; `τ_ψ = Ad ∘ φ` for
`φ(s, g, h) = s ψ_G(g × h)` on `S_ψ × L_ψ × SL(2, ℂ)`.
See more: arthur-intro-trace-formula, §30, Remark 5 after Theorem 30.2, eq. (30.16), pp. 247-248.
See more: clay-harmonic-analysis-trace-formula, §30, Remark 5 after Theorem 30.2, (30.16).
Catalogue: nt-con-the-orthogonal-representation-and-the-sign-character. -/
def adjointRep : Representation ℂ (classicalGroup B) (skewAdjointMatricesSubmodule B) where
  toFun g := ((LinearMap.mulLeft ℂ ((g : GL ι ℂ) : Matrix ι ι ℂ)).comp
      (LinearMap.mulRight ℂ (↑(g : GL ι ℂ)⁻¹ : Matrix ι ι ℂ))).restrict fun X hX => by
    set a := ((g : GL ι ℂ) : Matrix ι ι ℂ)
    set b := (↑(g : GL ι ℂ)⁻¹ : Matrix ι ι ℂ)
    have hg : aᵀ * B * a = B := g.2.1
    have hab : a * b = 1 := Units.mul_inv _
    have h1 : aᵀ * B = B * b := by
      rw [← Matrix.mul_one (aᵀ * B), ← hab, ← Matrix.mul_assoc, hg]
    have h2 : bᵀ * B = B * a := by
      conv_lhs => rw [← hg]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hab, transpose_one,
        Matrix.one_mul]
    rw [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX ⊢
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    calc (a * (X * b))ᵀ * B = bᵀ * (Xᵀ * (aᵀ * B)) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = bᵀ * B * (-X) * b := by
        rw [h1, ← Matrix.mul_assoc Xᵀ, hX]; simp only [Matrix.mul_assoc]
      _ = B * -(a * (X * b)) := by rw [h2]; simp only [mul_neg, neg_mul, Matrix.mul_assoc]
  map_one' := LinearMap.ext fun X => Subtype.ext (by
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one, inv_one,
      LinearMap.mulRight_one, LinearMap.comp_id, LinearMap.coe_restrict_apply, LinearMap.id_coe,
      id_eq, Module.End.one_apply])
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, LinearMap.mulLeft_mul, _root_.mul_inv_rev,
      coe_units_inv, LinearMap.mulRight_mul, LinearMap.coe_restrict_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulRight_apply, Matrix.mul_assoc, LinearMap.mulLeft_apply,
      Module.End.mul_apply])

open Classical in
/-- `ε_ψ(s) = ∏_{α ∈ A} det λ_α(s)` for `τ_ψ = ⊕ λ_α ⊗ μ_α ⊗ ν_α`, `A` the `α` with `τ_α` self-dual,
`dim ν_α = n α` even and root number `ε(1/2, μ_α) = ε α = -1`.
See more: arthur-intro-trace-formula, §30, Remark 5 after Theorem 30.2, eq. (30.16), pp. 247-248.
See more: clay-harmonic-analysis-trace-formula, §30, Remark 5 after Theorem 30.2, (30.16).
Catalogue: nt-con-the-orthogonal-representation-and-the-sign-character. -/
def signCharacter {S κ : Type*} [Group S] [Fintype κ] {d : κ → ℕ}
    (lam : ∀ α, S →* GL (Fin (d α)) ℂ) (selfDual : κ → Prop) (n : κ → ℕ) (ε : κ → ℂ) : S →* ℂˣ :=
  ∏ α ∈ Finset.univ.filter fun α => selfDual α ∧ Even (n α) ∧ ε α = -1, det.comp (lam α)

end ArthurParameter

open Classical in
/-- `I_{t,disc}(f̃) = Σ_M |W(M)|⁻¹ Σ_{s ∈ W(M)_reg} |det(s - 1)_{a_M}|⁻¹
tr(M_P(s,0) I_{P,t}(0, f̃))`, `W(M)_reg = {s | det(s - 1) ≠ 0}`; `w M s` is `s` on the
finite-dimensional `a_M = a_M^G̃`, `mP`, `iP` the operators on the finite-dimensional `t`-part.
See more: arthur-intro-trace-formula, equation (30.3), §30, unnumbered, p. 237.
See more: clay-harmonic-analysis-trace-formula, §30, equation (30.3).
Catalogue: nt-con-twisted-trace-formula-2. -/
def TraceFormula.twistedDiscretePart {ι : Type*} [Fintype ι] {W a V : ι → Type*}
    [∀ M, Fintype (W M)] [∀ M, AddCommGroup (a M)] [∀ M, Module ℝ (a M)]
    [∀ M, FiniteDimensional ℝ (a M)] [∀ M, AddCommGroup (V M)] [∀ M, Module ℂ (V M)]
    [∀ M, FiniteDimensional ℂ (V M)] (w : ∀ M, W M → a M →ₗ[ℝ] a M)
    (mP : ∀ M, W M → V M →ₗ[ℂ] V M) (iP : ∀ M, V M →ₗ[ℂ] V M) : ℂ :=
  ∑ M, (Fintype.card (W M) : ℂ)⁻¹ *
    ∑ s ∈ Finset.univ.filter fun s => LinearMap.det (w M s - 1) ≠ 0,
      ((|LinearMap.det (w M s - 1)|⁻¹ : ℝ) : ℂ) * LinearMap.trace ℂ (V M) (mP M s ∘ₗ iP M)

/-- `L_{F_v} = W_{F_v} × SU(2)` for nonarchimedean `F_v` (`L_{F_v} = W_{F_v}` archimedean).
See more: arthur-intro-trace-formula, §30, p. 243, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243-244.
See more: clay-harmonic-analysis-trace-formula, footnote §, p. 679.
Catalogue: nt-def-local-langlands-group. -/
abbrev IsNonarchimedeanLocalField.LanglandsGroup (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (Ks : Type*) [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] : Type _ :=
  WeilGroup K Ks × specialUnitaryGroup (Fin 2) ℂ

section GlobalLanglandsGroup

open MeasureTheory IsDedekindDomain NumberField IsNonarchimedeanLocalField ValuativeRel Quaternion
open scoped AdeleRing

namespace ComplementaryLemmas

/-- `π` is a cuspidal automorphic representation of `GL(n)` over `F` (`A = 𝔸_F`): an irreducible
unitary representation of `GL_n(A)` that a linear map `T` embeds isometrically into the cuspidal
spectrum `L²_cusp(Z(A) GL_n(F) \ GL_n(A), ω)` of some unitary central character `ω`. The translates
agree outside null sets.
See more: clay-harmonic-analysis-trace-formula, p. 660, eq. (2).
Catalogue: nt-con-langlands-group. -/
def IsUnitaryCuspidal (F : Type u) {A : Type u} [Field F] [CommRing A] [Algebra F A]
    [TopologicalSpace A] {n : ℕ} (π : HilbertUnitaryRep (GL (Fin n) A)) : Prop :=
  letI : MeasurableSpace (GL (Fin n) A) := borel _
  haveI : BorelSpace (GL (Fin n) A) := ⟨rfl⟩
  π.IsIrreducible ∧ ∃ (ω : Aˣ →* Circle) (hω : Continuous ω) (μ : _) (hμ : _) (μN : _) (hμN : _)
    (ν : Measure (GL (Fin n) A)) (_ : ν.IsHaarMeasure)
    (T : π.H →ₗ[ℂ] AutomorphicForm.glCuspidal F A n ω hω μ hμ μN hμN ν),
    (∀ x, eLpNorm (fun q => (T x : GL (Fin n) A → ℂ) q.out) 2 μ = ‖x‖ₑ) ∧
      ∀ g x, (T ((π.ρ g : π.H →L[ℂ] π.H) x) : GL (Fin n) A → ℂ) =ᵐ[ν]
        fun y => (T x : GL (Fin n) A → ℂ) (y * g)

/-- `t` is the Satake parameter of `π` at the finite place `v`: restricted to `GL_n(F_v)`, `π`
contains (by `T`) the unramified representation `ρ` with Satake parameter `t`. Here `h ∈ GL_n(F_v)`
acts as the `g ∈ GL_n(𝔸_F)` that is `h` at `v` and `1` at every other place.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 240.
Catalogue: nt-con-langlands-group. -/
def HasSatakeParameterAt {F : Type u} [Field F] [NumberField F] {n : ℕ}
    (π : HilbertUnitaryRep (GL (Fin n) 𝔸[F])) (v : HeightOneSpectrum (𝓞 F)) (t : Multiset ℂˣ) :
    Prop :=
  ∃ (s : ℂˣ) (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ (GL (Fin n) (v.adicCompletion F)) V) (T : V →ₗ[ℂ] π.H),
    (s : ℂ) = (√(v.asIdeal.absNorm) : ℝ) ∧ IsSatakeParameter Valued.v s ρ t ∧ T ≠ 0 ∧
    ∀ (g : GL (Fin n) 𝔸[F]) (h : GL (Fin n) (v.adicCompletion F)),
      (∀ i j, (g i j).1 = (1 : Matrix (Fin n) (Fin n) _) i j ∧ (g i j).2 v = h i j ∧
        ∀ w ≠ v, (g i j).2 w = (1 : Matrix (Fin n) (Fin n) _) i j) →
      ∀ x, T (ρ h x) = (π.ρ g : π.H →L[ℂ] π.H) (T x)

section Local

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- `φ : L_K → U(n)` is unramified with Frobenius eigenvalues `t`: it is trivial on `I_K × SU(2)`,
and has eigenvalues `t` at every `(σ, k)` with `σ` over the arithmetic Frobenius.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 240.
Catalogue: nt-con-langlands-group. -/
def IsUnramifiedParameter {n : ℕ} (φ : LanglandsGroup K Ks →* unitaryGroup (Fin n) ℂ)
    (t : Multiset ℂˣ) : Prop :=
  ∀ (σ : weilGroup K Ks) (k : specialUnitaryGroup (Fin 2) ℂ),
    ((∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks, (σ : Ks ≃ₐ[K] Ks) x = x) → φ (σ, k) = 1) ∧
    ((∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
        (σ : Ks ≃ₐ[K] Ks) x = frobeniusMaxUnramified K Ks x) →
      (φ (σ, k) : Matrix (Fin n) (Fin n) ℂ).charpoly =
        (t.map fun a : ℂˣ => Polynomial.X - Polynomial.C (a : ℂ)).prod)

end Local

open Classical in
/-- The Weil group of `F_w` at an infinite place `w`, which is also its Langlands group `L_{F_w}`:
`W_ℝ` if `w` is real, `W_ℂ = ℂˣ ⊆ W_ℝ` if `w` is complex.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 243-244.
Catalogue: nt-con-langlands-group. -/
def infiniteWeilGroup {F : Type*} [Field F] (w : InfinitePlace F) : Subgroup ℍ[ℝ]ˣ :=
  if w.IsReal then Real.weilGroup
  else (Real.weilGroup.subtype.comp Real.weilGroupOfComplex).range

/-- The representation of `G` on `ℂⁿ` through `φ : G → U(n)`.
See more: clay-harmonic-analysis-trace-formula, p. 660, prose.
Catalogue: nt-con-langlands-group. -/
abbrev unitaryRepresentation {G : Type*} [Group G] {n : ℕ} (φ : G →* unitaryGroup (Fin n) ℂ) :
    Representation ℂ G (Fin n → ℂ) :=
  (Units.coeHom _).comp (UnitaryGroup.embeddingGL.comp φ)

variable {F : Type u} [Field F] [NumberField F]

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

/-- `φ : L_F → U(n)` and `π` correspond: at almost all finite places `v`, the restriction of `φ` to
`L_{F_v}` (along `ι v`) is unramified and its Frobenius eigenvalues are the Satake parameter of `π`.
See more: clay-harmonic-analysis-trace-formula, p. 660, prose.
Catalogue: nt-con-langlands-group. -/
def LanglandsCorresponds
    [∀ v : HeightOneSpectrum (𝓞 F), IsNonarchimedeanLocalField (v.adicCompletion F)]
    {L : Type*} [Group L] (ι : ∀ v : HeightOneSpectrum (𝓞 F),
      LanglandsGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F)) →* L) {n : ℕ}
    (φ : L →* unitaryGroup (Fin n) ℂ) (π : HilbertUnitaryRep (GL (Fin n) 𝔸[F])) : Prop :=
  ∀ᶠ v in Filter.cofinite, ∃ t, HasSatakeParameterAt π v t ∧
    IsUnramifiedParameter _ _ (φ.comp (ι v)) t

end ComplementaryLemmas

open ComplementaryLemmas

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

/-- The hypothetical Langlands group `L_F` of a number field `F`: an extension `L_F ↠ W_F` of the
Weil group, with embeddings `L_{F_v} → L_F` (up to conjugacy) covering `W_{F_v} → W_F`. For all
`n ≥ 1`, its irreducible `n`-dimensional unitary representations correspond one to one to the
cuspidal automorphic representations of `GL(n)`.

What is not asked. The source expects the kernel of the map to the Weil group to be compact and
connected. That is not required here, so it must not be inferred from this definition; a group as
the source expects satisfies the definition.
See more: arthur-intro-trace-formula, §30, unnumbered, p. 240.
See more: clay-harmonic-analysis-trace-formula, p. 660, prose.
See more: clay-harmonic-analysis-trace-formula, §30, unnumbered, p. 240.
Catalogue: nt-con-langlands-group. -/
structure GlobalLanglandsGroup (F : Type u) [Field F] [NumberField F]
    [∀ v : HeightOneSpectrum (𝓞 F), IsNonarchimedeanLocalField (v.adicCompletion F)]
    (W : Type*) [Group W] [TopologicalSpace W]
    (toW : ∀ v : HeightOneSpectrum (𝓞 F),
      WeilGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F)) →* W)
    (infToW : ∀ w : InfinitePlace F, infiniteWeilGroup w →* W) where
  /-- The group `L_F`. -/
  L : Type u
  /-- The group structure of `L_F`. -/
  [group : Group L]
  /-- The topology of `L_F`. -/
  [topologicalSpace : TopologicalSpace L]
  /-- `L_F` is a topological group. -/
  [isTopologicalGroup : IsTopologicalGroup L]
  /-- `L_F → W_F`. -/
  toWeil : L →* W
  /-- `L_F → W_F` is onto: `L_F` is an extension of `W_F`. -/
  surjective_toWeil : Function.Surjective toWeil
  /-- `L_F → W_F` is continuous. -/
  continuous_toWeil : Continuous toWeil
  /-- `L_{F_v} → L_F` for finite `v`, representing its conjugacy class. -/
  embedding : ∀ v : HeightOneSpectrum (𝓞 F),
    LanglandsGroup (v.adicCompletion F) (SeparableClosure (v.adicCompletion F)) →* L
  /-- Each `L_{F_v} → L_F` is an embedding (injective). -/
  injective_embedding : ∀ v, Function.Injective (embedding v)
  /-- Each `L_{F_v} → L_F` is continuous. -/
  continuous_embedding : ∀ v, Continuous (embedding v)
  /-- `L_{F_v} → L_F → W_F` is `W_F`-conjugate to `L_{F_v} → W_{F_v} → W_F`. -/
  covers : ∀ v, ∃ y : W, ∀ x, toWeil (embedding v x) = y * toW v x.1 * y⁻¹
  /-- `L_{F_w} = W_{F_w} → L_F` for infinite `w`, representing its conjugacy class. -/
  infEmbedding : ∀ w : InfinitePlace F, infiniteWeilGroup w →* L
  /-- Each `L_{F_w} → L_F` is an embedding (injective). -/
  injective_infEmbedding : ∀ w, Function.Injective (infEmbedding w)
  /-- Each `L_{F_w} → L_F` is continuous. -/
  continuous_infEmbedding : ∀ w, Continuous (infEmbedding w)
  /-- `L_{F_w} → L_F → W_F` is `W_F`-conjugate to `W_{F_w} → W_F`. -/
  infCovers : ∀ w, ∃ y : W, ∀ x, toWeil (infEmbedding w x) = y * infToW w x * y⁻¹
  /-- An irreducible `n`-dimensional unitary representation of `L_F` corresponds to a cuspidal
  automorphic representation of `GL(n)`. -/
  exists_cuspidal : ∀ {n : ℕ} (φ : L →* unitaryGroup (Fin n) ℂ), Continuous φ →
    (unitaryRepresentation φ).IsIrreducible →
      ∃ π : HilbertUnitaryRep (GL (Fin n) 𝔸[F]), IsUnitaryCuspidal F π ∧
        LanglandsCorresponds embedding φ π
  /-- A cuspidal automorphic representation of `GL(n)`, `n ≥ 1`, corresponds to an irreducible
  `n`-dimensional unitary representation of `L_F`. -/
  exists_parameter : ∀ {n : ℕ} (π : HilbertUnitaryRep (GL (Fin n) 𝔸[F])), 0 < n →
    IsUnitaryCuspidal F π → ∃ φ : L →* unitaryGroup (Fin n) ℂ, Continuous φ ∧
      (unitaryRepresentation φ).IsIrreducible ∧ LanglandsCorresponds embedding φ π
  /-- The representation of `L_F` that corresponds to `π` is unique up to equivalence. -/
  parameter_unique : ∀ {n : ℕ} (π : HilbertUnitaryRep (GL (Fin n) 𝔸[F]))
    (φ φ' : L →* unitaryGroup (Fin n) ℂ), IsUnitaryCuspidal F π → Continuous φ → Continuous φ' →
      (unitaryRepresentation φ).IsIrreducible → (unitaryRepresentation φ').IsIrreducible →
        LanglandsCorresponds embedding φ π → LanglandsCorresponds embedding φ' π →
          ∃ u : unitaryGroup (Fin n) ℂ, ∀ x, φ' x = u * φ x * u⁻¹

attribute [instance] GlobalLanglandsGroup.group GlobalLanglandsGroup.topologicalSpace
  GlobalLanglandsGroup.isTopologicalGroup

end GlobalLanglandsGroup
