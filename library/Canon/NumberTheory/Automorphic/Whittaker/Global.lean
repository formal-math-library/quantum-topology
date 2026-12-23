import Canon.NumberTheory.Automorphic.GlobalField.CongruenceSubgroup
import Canon.LinearAlgebra.TensorProduct.Restricted
import Canon.NumberTheory.Automorphic.AutomorphicForm.HeckeFinite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

open MeasureTheory Filter Matrix.GeneralLinearGroup RestrictedProduct
open scoped RestrictedProduct

noncomputable section

namespace AutomorphicForm.GLTwo

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  {ι : Type*} (p : ι → V)

/-- The function `g ↦ ∏_i φ_i(g_{p i})` on `G_A` (Mathlib's `∏ᶠ`: the product when it is finite).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-con-the-factorizable-global-whittaker-function-v-built-from-norm. -/
def factorizedFunction (φ : ∀ i, GL (Fin 2) (K (p i)) → ℂ) : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ :=
  fun g : GL (Fin 2) (Πʳ v, [K v, O v]) => ∏ᶠ i, φ i (map (evalRingHom K (p i)) g)

variable {p} (W : ∀ i, Submodule ℂ (GL (Fin 2) (K (p i)) → ℂ)) (φ0 : ∀ i, W i)

/-- `φ` is factorizable: `φ(g) = ∏_v φ_v(g_v)` with `φ_v ∈ W(π_v, ψ_v)`, `φ_v = φ_v^0` for almost
all `v`, and for each `g` only finitely many `φ_v(g_v) ≠ 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), equation (11.1.2), p. 182.
Catalogue: nt-def-factorizable-whittaker-function. -/
def IsFactorizableWhittaker (φ : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) : Prop :=
  ∃ x : RestrictedTensorProduct.Tuple φ0, (∀ g : GL (Fin 2) (Πʳ v, [K v, O v]),
    Function.HasFiniteMulSupport fun i =>
    (x.1 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g)) ∧
    φ = factorizedFunction K O p fun i => x.1 i

/-- The global Whittaker space `W(π, ψ)`: the span of the factorizable functions.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), equation (11.1.2), p. 182.
Catalogue: nt-def-factorizable-whittaker-function. -/
def whittakerSpace : Submodule ℂ (GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) :=
  Submodule.span ℂ {φ | IsFactorizableWhittaker K O W φ0 φ}

/-- The linear map `⊗_{φ_v^0} W(π_v, ψ_v) → {G_A → ℂ}`, `⊗φ_v ↦ (g ↦ ∏_v φ_v(g_v))`, for `φ^0`
with `φ_v^0(g_v) = 1` for almost all `v` at each `g`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 161.
Catalogue: nt-con-the-factorizable-global-whittaker-function-v-built-from-norm. -/
def whittakerProductMap (h : ∀ g : GL (Fin 2) (Πʳ v, [K v, O v]), ∀ᶠ i in cofinite,
      (φ0 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g) = 1) :
    RestrictedTensorProduct ℂ (fun i => W i) φ0 →ₗ[ℂ] (GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) :=
  have hfin : ∀ (x : RestrictedTensorProduct.Tuple φ0) (g : GL (Fin 2) (Πʳ v, [K v, O v])),
      Function.HasFiniteMulSupport fun i =>
        (x.1 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g) := fun x g =>
    (eventually_cofinite.1 (x.2.and (h g))).subset fun i hi hx =>
      hi (by beta_reduce; rw [hx.1]; exact hx.2)
  RestrictedTensorProduct.lift
    { toFun := fun x g => ∏ᶠ i, (x.1 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g)
      map_relation' := fun x y z μ a b hxyz hμ => funext fun g => by
        have e : ∀ w : RestrictedTensorProduct.Tuple φ0, (∀ i ≠ μ, x.1 i = w.1 i) →
            ∏ᶠ (i) (_ : i ≠ μ), (x.1 i : GL (Fin 2) (K (p i)) → ℂ) (map (evalRingHom K (p i)) g) =
              ∏ᶠ (i) (_ : i ≠ μ), (w.1 i : GL (Fin 2) (K (p i)) → ℂ)
                (map (evalRingHom K (p i)) g) := fun w hw =>
          finprod_congr fun i => finprod_congr fun hi => by rw [hw i hi]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_finprod_cond_ne μ (hfin x g), ← mul_finprod_cond_ne μ (hfin y g),
          ← mul_finprod_cond_ne μ (hfin z g), ← e y fun i hi => (hxyz i hi).1,
          ← e z fun i hi => (hxyz i hi).2, hμ]
        simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring }

/-- `W(π, ψ)` for `π = ⊗_{v ∉ S} π_v`: functions on `Ĝ_S` spanned by `g ↦ ∏_{v ∉ S} φ_v(g_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, p. 192.
Catalogue: nt-def-the-space-w-of-functions-on-s-attached-to-v-s-v. -/
def whittakerSpaceAway (S : Set V) (W : ∀ v : {v // v ∉ S}, Submodule ℂ (GL (Fin 2) (K v) → ℂ))
    (φ0 : ∀ v, W v) : Submodule ℂ (glSupportedIn (ι := Fin 2) K O Sᶜ → ℂ) :=
  (whittakerSpace K O W φ0).map (LinearMap.funLeft ℂ ℂ Subtype.val)

/-- The `ψ`-Fourier coefficient `φ_1(g) = ⨍_{F\A} φ(n(x) g) ψ(-x) dx` of `φ`, `n(x) = (1 x; 0 1)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, proof of Proposition 11.1.1, p. 181.
Catalogue: nt-def-whittaker-fourier-coefficient-of-an-automorphic-form. -/
def whittakerCoeff {A : Type*} [CommRing A] (F : Type*) [Field F] [Algebra F A] [MeasurableSpace A]
    (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) (ψ : AddChar A ℂ)
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  ⨍ x, φ (upperRightHom (Quotient.out x) * g) * ψ (-Quotient.out x) ∂dx

/-- The global L-function `L(s, π) = ∏_v L(s, π_v)` of local factors `L v s`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, p. 179.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
def globalLFunction (L : V → ℂ → ℂ) (s : ℂ) : ℂ := ∏' v, L v s

variable [DecidableEq V]

/-- The restriction `ψ_v(x) = ψ(x at v, 0 elsewhere)` of a character `ψ` of `A` to `F_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, p. 179.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
def localAddChar (ψ : AddChar (Πʳ v, [K v, O v]) ℂ) (v : V) : AddChar (K v) ℂ where
  toFun x := ψ (RestrictedProduct.single (ι := V) (G := K) O v x)
  map_zero_eq_one' := by rw [RestrictedProduct.single_zero, ψ.map_zero_eq_one]
  map_add_eq_mul' x y := by
    rw [← ψ.map_add_eq_mul]; exact congrArg ψ (Subtype.ext (Pi.single_add v x y))

/-- The global epsilon factor `ε(s, π) = ∏_v ε(s, π_v, ψ_v)` of local factors `εloc v ψ_v s`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, p. 179.
Catalogue: nt-def-l-function-of-an-automorphic-representation-of-gl-2. -/
def globalEpsilonFactor (εloc : ∀ v, AddChar (K v) ℂ → ℂ → ℂ) (ψ : AddChar (Πʳ v, [K v, O v]) ℂ)
    (s : ℂ) : ℂ :=
  ∏ᶠ v, εloc v (localAddChar K O ψ v) s

variable {A : Type*} [CommRing A] (absI : Aˣ →* NNReal) [MeasurableSpace Aˣ] (da : Measure Aˣ)

/-- The global zeta integral `Ψ(g, s, φ) = ∫_I φ((a 0; 0 1) g) |a|^{s - 1/2} d×a`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, pp. 182–183.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
def zetaIntegral (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (s : ℂ) : ℂ :=
  ∫ a, φ (diagLeftUnit a * g) * ((absI a : ℝ) : ℂ) ^ (s - 1 / 2) ∂da

/-- The twisted zeta integral `Ψ̃(g, s, φ) = ∫_I φ((a 0; 0 1) g) η⁻¹(a) |a|^{s - 1/2} d×a`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered, pp. 182–183.
Catalogue: nt-con-global-zeta-integral-jacquet-langlands-integral-representati. -/
def twistedZetaIntegral (η : Aˣ →* ℂˣ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (s : ℂ) : ℂ :=
  ∫ a, φ (diagLeftUnit a * g) * (η a⁻¹ : ℂ) * ((absI a : ℝ) : ℂ) ^ (s - 1 / 2) ∂da

/-- `ε_v` is idempotent for almost all `v` in a subtype of places (`v ∉ S`), so that
`H_S = ⊗_{v ∉ S} H_v` is an algebra.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (data for Lemma 11.4),
p. 191.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
instance factIdempotentSubtype {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] (εH : ∀ v, H v)
    [h : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εH v))] (q : V → Prop) :
    Fact (∀ᶠ v : Subtype q in cofinite, IsIdempotentElem (εH v)) :=
  ⟨Subtype.val_injective.tendsto_cofinite.eventually h.out⟩

variable (F : Type*) [Field F] [Algebra F (Πʳ v, [K v, O v])] [∀ v, TopologicalSpace (K v)]
  [∀ v, IsLocalRing (O v)] (E : V → Type*) [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  (H : V → Type*) [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] (εH : ∀ v, H v)
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (εH v))] [∀ v, TopologicalSpace (H v)]
  (P : ∀ v, H v → Prop) (B : ∀ v, Submodule ℂ (H v)) (Sa : Set V)
  (z : ∀ v, (K v)ˣ → H v →ₗ[ℂ] H v)
  (PS : ∀ v, (H v →ₙₐ[ℂ] Module.End ℂ (E v)) → ((K v)ˣ →* ℂˣ) → ((K v)ˣ →* ℂˣ) → Prop)
  (absv : ∀ v, AbsoluteValue (K v) ℝ) (ϖ : ∀ v, (K v)ˣ)

/-- The data `(D, S, ψ, ε, ε̂, (a_α), (â_α), π, η)` of the generalized theta series with
conditions (1)–(7). `π = ⊗_{v ∉ S} π_v` is an irreducible admissible representation of
`H_S = ⊗_{v ∉ S} H_v` (local Hecke algebras `(H_v, ε_v)`, elementary idempotents `P`, function
parts `B`, archimedean places `Sa`), built from local `π_v` on `E_v` with distinguished vectors;
`diag(u, u)` acts on `H_v` by `z_v(u)`; `π_v = π(µ, ν)` is `PS v π_v µ ν`; `|ϖ_v| = absv v ϖ_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (data for Lemma 11.4),
p. 191.
Catalogue: nt-con-generalized-data-d-s-a-for-the-generalized-theta-series-cons. -/
structure GeneralizedThetaData where
  /-- The divisor `D`. -/ D : V →₀ ℕ
  /-- The finite set `S`. -/ S : Finset V
  /-- `S` contains the divisors of `D`. -/ support_subset : D.support ⊆ S
  /-- `S` consists of non-archimedean places. -/ disjoint_arch : Disjoint (S : Set V) Sa
  /-- The character `ψ`. -/ ψ : AddChar (Πʳ v, [K v, O v]) ℂ
  /-- `ψ` is a non-trivial (unitary, continuous) character of `F\A`. -/
  ψ_spec : ψ ≠ 1 ∧ Continuous ψ ∧ (∀ x, ‖ψ x‖ = 1) ∧ ∀ α : F, ψ (algebraMap F _ α) = 1
  /-- `ε`. -/ ε : productGamma0 K O D S →* ℂˣ
  /-- `ε̂`. -/ εhat : productGamma0 K O D S →* ℂˣ
  /-- `ε`, `ε̂` are characters of `K_S^D/K̂_S^D`. -/
  ε_spec : ∀ h : productGamma0 K O D S, h.1 ∈ productGamma1 K O D S → ε h = 1 ∧ εhat h = 1
  /-- `α ↦ a_α`. -/ a : Fˣ → ℂ
  /-- `α ↦ â_α`. -/ ahat : Fˣ → ℂ
  /-- `a`, `â` are bounded. -/ bdd : ∃ M, ∀ α, ‖a α‖ ≤ M ∧ ‖ahat α‖ ≤ M
  /-- `π = ⊗_{v ∉ S} π_v`: `π_v` a representation of `H_v` on `E_v` with vectors `e_v`, and
  `π_v(ε_v) e_v = e_v`, `e_v ≠ 0`, `π_v(ε_v)` of rank one for almost all `v`. -/
  π : GlobalHeckeAlgebra.LocalRepData (H := fun v : {v // v ∉ S} => H v) (fun v => εH v)
    fun v => E v
  /-- `π` is an irreducible representation of `H_S = ⊗_{v ∉ S} H_v`. -/
  irreducible : Nontrivial (RestrictedTensorProduct ℂ (fun v : {v // v ∉ S} => E v) π.vec) ∧
    ∀ U : Submodule ℂ (RestrictedTensorProduct ℂ (fun v : {v // v ∉ S} => E v) π.vec),
      (∀ f, ∀ x ∈ U, π.tensorRep f x ∈ U) → U = ⊥ ∨ U = ⊤
  /-- `π` is admissible. -/
  admissible : GlobalHeckeAlgebra.IsAdmissible (fun v : {v // v ∉ S} => P v) (fun v => B v)
    {v | v.1 ∈ Sa} π.tensorRep
  /-- The quasi-character `η` of `F^×\I`. -/ η : QuasiCharacter (Πʳ v, [K v, O v]) F
  /-- (1) `ε̂(diag(b, c)) = ε(diag(c, b))`. -/
  swap : ∀ (h h' : productGamma0 K O D S) (b c : Πʳ v, [K v, O v]),
    (h.1 : Matrix (Fin 2) (Fin 2) _) = .diagonal ![b, c] →
    (h'.1 : Matrix (Fin 2) (Fin 2) _) = .diagonal ![c, b] → εhat h = ε h'
  /-- (2) `a_{αβ} = ε(diag(β_S, 1)) a_α`, `â_{αβ} = ε̂(diag(β_S, 1)) â_α` for `β ∈ F^×` that is a
  unit at every place of `S`. -/
  mul : ∀ (α β : Fˣ) (h : productGamma0 K O D S),
    Units.map (algebraMap F _).toMonoidHom β ∈ unitsCongruenceSubgroup K O 0 S →
    (h.1 : Matrix (Fin 2) (Fin 2) _) = .diagonal
      ![(unitsRestrict K O S (Units.map (algebraMap F _).toMonoidHom β) : Πʳ v, [K v, O v]), 1] →
    a (α * β) = ε h * a α ∧ ahat (α * β) = εhat h * ahat α
  /-- (3) `a_α = â_α = 0` unless `ψ_v` is trivial on `α O_v` for every `v ∈ S`. -/
  conductor : ∀ α : Fˣ, (a α ≠ 0 ∨ ahat α ≠ 0) → ∀ v ∈ S, ∀ x ∈ O v,
    localAddChar K O ψ v ((algebraMap F (Πʳ v, [K v, O v]) α) v * x) = 1
  /-- (4) `ε(diag(u, u)) = η_v(u)` for `v ∈ S`, `u ∈ O_v^×` (the idèle `t` trivial off `v`). -/
  central_mem : ∀ v ∈ S, ∀ t ∈ unitsSupportedIn K O {v}, (t : Πʳ v, [K v, O v]) v ∈ O v →
    ((t⁻¹ : (Πʳ v, [K v, O v])ˣ) : Πʳ v, [K v, O v]) v ∈ O v → ∀ h : productGamma0 K O D S,
    (h.1 : Matrix (Fin 2) (Fin 2) _) = Matrix.scalar (Fin 2) (t : Πʳ v, [K v, O v]) →
    (ε h : ℂ) = η.1 t
  /-- (5) `π_v(diag(u, u)) = η_v(u)` for `v ∉ S`, `u ∈ F_v^×` (the idèle `t` trivial off `v`):
  `π_v(z_v(u) f) = η_v(u) π_v(f)` for `f ∈ H_v`. -/
  central : ∀ (v : {v // v ∉ S}) (t : (Πʳ v, [K v, O v])ˣ), t ∈ unitsSupportedIn K O {v.1} →
    ∀ u : (K v)ˣ, (u : K v) = (t : Πʳ v, [K v, O v]) v → ∀ f : H v,
      π.rep v (z v u f) = (η.1 t : ℂ) • π.rep v f
  /-- `ϖ_v` generates the maximal ideal of `O_v` for finite `v ∉ S`. -/
  uniformizer : ∀ v, v ∉ S → v ∉ Sa → ∃ h : (ϖ v : K v) ∈ O v,
    IsLocalRing.maximalIdeal (O v) = Ideal.span {⟨(ϖ v : K v), h⟩}
  /-- `|ϖ_v| = q_v⁻¹`, `q_v = |O_v/𝔭_v|`, for finite `v ∉ S` (`absv v` is normalised). -/
  absv_uniformizer : ∀ v, v ∉ S → v ∉ Sa →
    absv v (ϖ v) = (Nat.card (IsLocalRing.ResidueField (O v)) : ℝ)⁻¹
  /-- (6) `|ϖ_v|^r ≤ |µ_v(ϖ_v)|, |ν_v(ϖ_v)| ≤ |ϖ_v|^{-r}` whenever `π_v = π(µ_v, ν_v)`. -/
  bound : ∃ r : ℝ, ∀ v : {v // v ∉ S}, v.1 ∉ Sa → ∀ μ ν, PS v (π.rep v) μ ν → ∀ χ ∈ [μ, ν],
    absv v (ϖ v) ^ r ≤ ‖(χ (ϖ v) : ℂ)‖ ∧ ‖(χ (ϖ v) : ℂ)‖ ≤ absv v (ϖ v) ^ (-r)
  /-- (7) `π_v` is infinite-dimensional for `v ∉ S`. -/
  infinite_dim : ∀ v : {v // v ∉ S}, ¬ FiniteDimensional ℂ (E v)

end AutomorphicForm.GLTwo
