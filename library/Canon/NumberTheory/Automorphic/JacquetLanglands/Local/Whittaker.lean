import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
import Canon.NumberTheory.LocalField.Unramified
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section

open MeasureTheory ValuativeRel Matrix

namespace IsNonarchimedeanLocalField.GLTwo

/-- `W(ψ)`: the `W : GL(2, F) → ℂ` with `W((1 x; 0 1) g) = ψ(x) W(g)` for all `x ∈ F` and `g`.
See more: jacquet-langlands-gl2, Theorem 2.14(ii).
Catalogue: nt-def-space-of-whittaker-functions-relative-to. -/
def whittakerFunctions (F : Type*) [Field F] (ψ : AddChar F ℂ) :
    Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {W | ∀ x g, W (mirabolicMk F 1 x * g) = ψ x * W g}
  zero_mem' _ _ := (mul_zero _).symm
  add_mem' hW hW' x g := by simp only [Pi.add_apply, hW x g, hW' x g, mul_add]
  smul_mem' c W hW x g := by simp only [Pi.smul_apply, smul_eq_mul, hW x g, mul_left_comm]

/-- `φ ↦ W_φ`, `W_φ(g) = (π(g)φ)(1)`, for any field `F` and any representation `π` of
`GL(2, F)` on a space `U` of functions on `F^×`; for a Kirillov model its range is `W(π, ψ)`.
See more: jacquet-langlands-gl2, p. 31, prose, naming the realization of Theorem 2.14.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: nt-def-whittaker-model. -/
def whittakerMap {F : Type*} [Field F] {U : Submodule ℂ (Fˣ → ℂ)}
    (π : Representation ℂ (GL (Fin 2) F) U) : U →ₗ[ℂ] GL (Fin 2) F → ℂ where
  toFun φ g := (π g φ : Fˣ → ℂ) 1
  map_add' φ φ' := funext fun g => by simp only [map_add, Submodule.coe_add, Pi.add_apply]
  map_smul' c φ := funext fun g => by
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]

/-- Right translation `(h · W)(g) = W(gh)` on the range of `φ ↦ W_φ` (`whittakerMap`), for any
field `F` and any representation `π` of `GL(2, F)` on a space of functions on `F^×`.
See more: jacquet-langlands-gl2, p. 31, prose, naming the realization of Theorem 2.14.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: nt-def-whittaker-model. -/
def whittakerMapRep {F : Type*} [Field F] {U : Submodule ℂ (Fˣ → ℂ)}
    (π : Representation ℂ (GL (Fin 2) F) U) :
    Representation ℂ (GL (Fin 2) F) (LinearMap.range (whittakerMap π)) where
  toFun h := (LinearMap.funLeft ℂ ℂ (· * h)).restrict fun W hW => by
    obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp hW
    refine ⟨π h φ, funext fun g => ?_⟩
    show (π g (π h φ) : Fˣ → ℂ) 1 = (π (g * h) φ : Fˣ → ℂ) 1
    rw [map_mul, Module.End.mul_apply]
  map_one' := LinearMap.ext fun W => Subtype.ext (funext fun g => by
    simp only [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_one, Module.End.one_apply])
  map_mul' h h' := LinearMap.ext fun W => Subtype.ext (funext fun g => by
    simp only [LinearMap.restrict_apply, LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc])

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ : AddChar F ℂ}
  {ρ : Representation ℂ (GL (Fin 2) F) V}

variable {F} in
/-- `φ ↦ W_φ`, `W_φ(g) = (π(g)φ)(1)`, on a Kirillov model of `π`; its range is `W(π, ψ)`.
See more: jacquet-langlands-gl2, p. 31, prose, naming the realization of Theorem 2.14.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: nt-def-whittaker-model. -/
def KirillovModel.whittaker (K : KirillovModel F ψ ρ) : K.space →ₗ[ℂ] GL (Fin 2) F → ℂ :=
  whittakerMap K.rep

variable {F} in
/-- The Whittaker model of `π`: right translation `(ρ(h)W)(g) = W(gh)` on `W(π, ψ)`.
See more: jacquet-langlands-gl2, p. 31, prose, naming the realization of Theorem 2.14.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20).
Catalogue: nt-def-whittaker-model. -/
def KirillovModel.whittakerModel (K : KirillovModel F ψ ρ) :
    Representation ℂ (GL (Fin 2) F) (LinearMap.range K.whittaker) :=
  whittakerMapRep K.rep

/-- `L(s)` is an Euler factor: `L(s) = P(q^{-s})⁻¹`, `P ∈ ℂ[X]`, `P(0) = 1`, `q = |𝓀_F|`.
See more: jacquet-langlands-gl2, p.38, prose.
Catalogue: nt-def-local-euler-factor. -/
def IsEulerFactor (L : ℂ → ℂ) : Prop :=
  ∃ P : Polynomial ℂ, P.coeff 0 = 1 ∧ ∀ s, L s = (P.eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)))⁻¹

open Classical in
/-- A chosen decomposition `φ = φ₁ + π(w)φ₂` with `φ₁, φ₂ ∈ V₀ = V ∩ S(F^×)` (`(0, 0)` if none).
See more: jacquet-langlands-gl2, p.40-42, prose.
Catalogue: nt-con-invariant-pairing-realising-the-contragredient-as-a-twist. -/
def weylSplit {U : Submodule ℂ (Fˣ → ℂ)} (π : Representation ℂ (GL (Fin 2) F) U) (φ : U) :
    U × U :=
  if h : ∃ p : U × U, (p.1 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧
      (p.2 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧ φ = p.1 + π (weylElement F) p.2
  then h.choose else 0

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- `Ψ(g, s, W) = ∫_{F^×} W(diag(a, 1) g) |a|^{s - 1/2} d^×a` at `χ = 1`; `Ψ̃` is `χ = ω⁻¹`.
See more: jacquet-langlands-gl2, Theorem 2.18(ii)-(iii), notation.
Catalogue: nt-not-local-zeta-integral. -/
def zetaIntegral (χ : Fˣ →* ℂˣ) (W : GL (Fin 2) F → ℂ) (g : GL (Fin 2) F) (s : ℂ) : ℂ :=
  ∫ a, W (mirabolicMk F a 0 * g) * ((normalizedAbsValue F a : ℝ) : ℂ) ^ (s - 1 / 2) * χ a
    ∂multiplicativeHaar F

/-- `Ψ̃(g, s, W) = ∫_{F^×} W(diag(a, 1) g) |a|^{s - 1/2} ω⁻¹(a) d^×a`, `ω` central for `π`.
See more: jacquet-langlands-gl2, Theorem 2.18(ii)-(iii), notation.
Catalogue: nt-not-local-zeta-integral. -/
def zetaIntegralTilde (ρ : Representation ℂ (GL (Fin 2) F) V) (W : GL (Fin 2) F → ℂ)
    (g : GL (Fin 2) F) (s : ℂ) : ℂ :=
  zetaIntegral F (centralQuasiCharacter F ρ)⁻¹ W g s

open Classical in
/-- `Φ(g, s, W)` (`χ = 1`; `Φ̃` is `χ = ω⁻¹`, `L = L(s, π̃)`): an entire `Φ` with `Ψ = L Φ` on a
right half-plane (chosen; `0` if none).
See more: jacquet-langlands-gl2, Theorem 2.18(ii)-(iii), notation.
Catalogue: nt-not-local-zeta-integral. -/
def normalizedZetaIntegral (L : ℂ → ℂ) (χ : Fˣ →* ℂˣ) (W : GL (Fin 2) F → ℂ)
    (g : GL (Fin 2) F) : ℂ → ℂ :=
  if h : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → zetaIntegral F χ W g s = L s * Φ s
  then h.choose else 0

/-- `L` is the L-factor of `W(π, ψ) = Wsp`: an Euler factor with `Φ = Ψ / L` entire for every
`g`, `W`, and `Φ(e, s, W) = a^s` (`a > 0`) for some `W`.
See more: jacquet-langlands-gl2, Theorem 2.18(iii).
Catalogue: nt-def-local-l-factor. -/
def IsLFactor (Wsp : Submodule ℂ (GL (Fin 2) F → ℂ)) (L : ℂ → ℂ) : Prop :=
  IsEulerFactor F L ∧ (∀ W ∈ Wsp, ∀ g, ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → zetaIntegral F 1 W g s = L s * Φ s) ∧
    ∃ W ∈ Wsp, ∃ a : ℝ, 0 < a ∧ ∀ s, normalizedZetaIntegral F L 1 W 1 s = (a : ℂ) ^ s

open Classical in
variable {F} in
/-- `L(s, π)`, for `π` given by a Kirillov model (chosen; `1` if none).
See more: jacquet-langlands-gl2, Theorem 2.18(iii).
Catalogue: nt-def-local-l-factor. -/
def KirillovModel.lFactor (K : KirillovModel F ψ ρ) : ℂ → ℂ :=
  if h : ∃ L, IsLFactor F (LinearMap.range K.whittaker) L then h.choose else fun _ => 1

/-- `ε` is the ε-factor for `(W(π, ψ), L(s, π), L(s, π̃), ω)`: `ε(s) = a e^{bs}`, `a ≠ 0`, and
`Φ̃(w g, 1 - s, W) = ε(s) Φ(g, s, W)` for all `g`, `W`, `s`.
See more: jacquet-langlands-gl2, Theorem 2.18(iv).
Catalogue: nt-def-local-epsilon-factor-2. -/
def IsEpsilonFactor (Wsp : Submodule ℂ (GL (Fin 2) F → ℂ)) (L L' : ℂ → ℂ) (ω : Fˣ →* ℂˣ)
    (ε : ℂ → ℂ) : Prop :=
  (∃ a b : ℂ, a ≠ 0 ∧ ∀ s, ε s = a * Complex.exp (b * s)) ∧ ∀ W ∈ Wsp, ∀ g s,
    normalizedZetaIntegral F L' ω⁻¹ W (weylElement F * g) (1 - s) =
      ε s * normalizedZetaIntegral F L 1 W g s

open Classical in
variable {F} in
/-- `ε(s, π, ψ)`, `π` and `π̃` given by Kirillov models for `ψ` (chosen; `1` if none).
See more: jacquet-langlands-gl2, Theorem 2.18(iv).
Catalogue: nt-def-local-epsilon-factor-2. -/
def KirillovModel.epsilonFactor (K : KirillovModel F ψ ρ)
    (K' : KirillovModel F ψ ρ.contragredient) : ℂ → ℂ :=
  if h : ∃ ε, IsEpsilonFactor F (LinearMap.range K.whittaker) K.lFactor K'.lFactor
      (centralQuasiCharacter F ρ) ε then h.choose else fun _ => 1

/-- `⟨φ₁, φ₂⟩ = ∫_{F^×} φ₁(a) φ₂(-a) d^×a` (`vol(U_F) = 1`).
See more: jacquet-langlands-gl2, p.40, prose.
Catalogue: nt-not-bilinear-pairing-1-2-on-numerical-functions-on-f. -/
def reflectedPairing (φ₁ φ₂ : Fˣ → ℂ) : ℂ := ∫ a, φ₁ a * φ₂ (-a) ∂multiplicativeHaar F

/-- `β(φ, φ') = ⟨φ₁, φ₁'⟩ + ⟨φ₁, π'(w)φ₂'⟩ + ⟨π(w)φ₂, φ₁'⟩ + ⟨φ₂, φ₂'⟩` for the chosen
`φ = φ₁ + π(w)φ₂`, `φ' = φ₁' + π'(w)φ₂'` (`weylSplit`); the source's `π'` is `ω⁻¹ ⊗ π`.
See more: jacquet-langlands-gl2, p.40-42, prose.
Catalogue: nt-con-invariant-pairing-realising-the-contragredient-as-a-twist. -/
def weylPairing {U U' : Submodule ℂ (Fˣ → ℂ)} (π : Representation ℂ (GL (Fin 2) F) U)
    (π' : Representation ℂ (GL (Fin 2) F) U') (φ : U) (φ' : U') : ℂ :=
  let p := weylSplit F π φ
  let p' := weylSplit F π' φ'
  reflectedPairing F p.1 p'.1 + reflectedPairing F p.1 (π' (weylElement F) p'.2) +
    reflectedPairing F (π (weylElement F) p.2) p'.1 + reflectedPairing F p.2 p'.2

end IsNonarchimedeanLocalField.GLTwo
