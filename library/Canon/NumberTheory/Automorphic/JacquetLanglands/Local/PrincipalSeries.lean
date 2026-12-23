import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Whittaker
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation

noncomputable section

open MeasureTheory ValuativeRel Matrix

namespace IsNonarchimedeanLocalField.GLTwo

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The upper-triangular matrix `(a₁ x; 0 a₂)` of `P_F`, `a₁, a₂ ∈ F^×`, `x ∈ F`.
See more: jacquet-langlands-gl2, §2, unnumbered, p.36, prose.
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
def borelMk (a₁ a₂ : Fˣ) (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a₁ : F), x; 0, (a₂ : F)] (by
    simp only [det_fin_two_of, mul_zero, sub_zero, ne_eq, mul_eq_zero, Units.ne_zero, or_self,
      not_false_eq_true])

/-- The functions `f` on `GL(2, F)` with `f((a₁ x; 0 a₂) g) = χ(a₁, a₂) f(g)` for all
`a₁, a₂, x, g`.
See more: jacquet-langlands-gl2, §2, unnumbered, p.36, prose.
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
def borelEquivariant (χ : Fˣ → Fˣ → ℂ) : Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {f | ∀ a₁ a₂ x g, f (borelMk F a₁ a₂ x * g) = χ a₁ a₂ * f g}
  zero_mem' _ _ _ _ := (mul_zero _).symm
  add_mem' hf hg a₁ a₂ x g := by simp only [Pi.add_apply, hf a₁ a₂ x g, hg a₁ a₂ x g, mul_add]
  smul_mem' c _ hf a₁ a₂ x g := by
    simp only [Pi.smul_apply, smul_eq_mul, hf a₁ a₂ x g, mul_left_comm]

/-- Right translation `(ρ(h)f)(g) = f(gh)` on a space of functions on `GL(2, F)` stable under it.
See more: jacquet-langlands-gl2, §2, unnumbered, p.36, prose.
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
def rightRegular (W : Submodule ℂ (GL (Fin 2) F → ℂ))
    (hW : ∀ h, ∀ f ∈ W, (fun g => f (g * h)) ∈ W) : Representation ℂ (GL (Fin 2) F) W where
  toFun h := (LinearMap.funLeft ℂ ℂ (· * h)).restrict fun f hf => hW h f hf
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    simp only [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_one, Module.End.one_apply])
  map_mul' h h' := LinearMap.ext fun f => Subtype.ext (funext fun g =>
    show f.1 (g * (h * h')) = f.1 (g * h * h') by rw [mul_assoc])

/-- `B(μ₁, μ₂)`: `φ((a₁ x; 0 a₂) g) = μ₁(a₁) μ₂(a₂) |a₁/a₂|^{1/2} φ(g)`, and `φ(gu) = φ(g)` for `u`
in some open subgroup.
See more: jacquet-langlands-gl2, §2, unnumbered, p.36, prose.
See more: jacquet-langlands-gl2, §3, unnumbered (opening of the section, formula (3.1)).
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
def principalSeries (μ₁ μ₂ : Fˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  borelEquivariant F (fun a₁ a₂ => (μ₁ a₁ : ℂ) * μ₂ a₂ *
    ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ)) ⊓
  { carrier := {φ | ∃ U : Subgroup (GL (Fin 2) F), IsOpen (U : Set (GL (Fin 2) F)) ∧
      ∀ g, ∀ u ∈ U, φ (g * u) = φ g}
    zero_mem' := ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩
    add_mem' := fun ⟨U, hU, hf⟩ ⟨U', hU', hf'⟩ => ⟨U ⊓ U', hU.inter hU', fun g u hu => by
      simp only [Pi.add_apply, hf g u hu.1, hf' g u hu.2]⟩
    smul_mem' := fun c _ ⟨U, hU, hf⟩ => ⟨U, hU, fun g u hu => by
      simp only [Pi.smul_apply, hf g u hu]⟩ }

/-- `ρ(μ₁, μ₂)`: right translation on `B(μ₁, μ₂)`.
See more: jacquet-langlands-gl2, §2, unnumbered, p.36, prose.
See more: jacquet-langlands-gl2, §3, unnumbered (opening of the section, formula (3.1)).
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
def principalSeriesRep (μ₁ μ₂ : Fˣ →* ℂˣ) :
    Representation ℂ (GL (Fin 2) F) (principalSeries F μ₁ μ₂) :=
  rightRegular F _ fun h φ ⟨hb, U, hU, hφ⟩ => ⟨fun a₁ a₂ x g => by
    simp only [mul_assoc, hb a₁ a₂ x (g * h)], U.comap (MulAut.conj h⁻¹).toMonoidHom,
    show IsOpen ((fun g => h⁻¹ * g * h⁻¹⁻¹) ⁻¹' (U : Set (GL (Fin 2) F))) from
      hU.preimage (by fun_prop), fun g u hu => by
    have e : g * u * h = g * h * (h⁻¹ * u * h⁻¹⁻¹) := by group
    show φ (g * u * h) = φ (g * h)
    rw [e]; exact hφ _ _ hu⟩

/-- The space `F`: continuous `f` on `GL(2, F)` with `f((a₁ x; 0 a₂) g) = |a₁/a₂| f(g)`.
See more: jacquet-langlands-gl2, p. 46, prose.
Catalogue: nt-con-the-g-f-module-f-of-continuous-functions-transforming-by-a1. -/
def modulusFunctions : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  borelEquivariant F (fun a₁ a₂ => ((normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F) : ℝ) : ℂ)) ⊓
  { carrier := {f | Continuous f}
    zero_mem' := continuous_const
    add_mem' := Continuous.add
    smul_mem' := fun c _ hf => hf.const_smul c }

/-- `G_F` acting on the space `F` by right translation.
See more: jacquet-langlands-gl2, p. 46, prose.
Catalogue: nt-con-the-g-f-module-f-of-continuous-functions-transforming-by-a1. -/
def modulusFunctionsRep : Representation ℂ (GL (Fin 2) F) (modulusFunctions F) :=
  rightRegular F _ fun h _ ⟨hb, hc⟩ =>
    ⟨fun a₁ a₂ x g => by simp only [mul_assoc, hb a₁ a₂ x (g * h)], hc.comp (by fun_prop)⟩

/-- `μ₁μ₂⁻¹ = α_F` or `μ₁μ₂⁻¹ = α_F⁻¹`, `α_F(a) = |a|`: where `ρ(μ₁, μ₂)` is reducible.
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
def IsExceptionalPair (μ₁ μ₂ : Fˣ →* ℂˣ) : Prop :=
  (∀ a : Fˣ, (μ₁ a : ℂ) = ((normalizedAbsValue F (a : F) : ℝ) : ℂ) * μ₂ a) ∨
    ∀ a : Fˣ, ((normalizedAbsValue F (a : F) : ℝ) : ℂ) * μ₁ a = μ₂ a

/-- `ρ'` is a constituent of `ρ(μ₁, μ₂)`: irreducible, and a quotient of a subrepresentation.
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
def IsConstituent (μ₁ μ₂ : Fˣ →* ℂˣ) (ρ' : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  ρ'.IsIrreducible ∧ ∃ (W : Subrepresentation (principalSeriesRep F μ₁ μ₂))
    (f : Representation.IntertwiningMap W.toRepresentation ρ'), Function.Surjective f

/-- `ρ'` is a `π(μ₁, μ₂)`: equivalent to `ρ(μ₁, μ₂)` off `μ₁μ₂⁻¹ = α^{±1}`, and there a
finite-dimensional constituent of `ρ(μ₁, μ₂)`.
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
def IsPiRep (μ₁ μ₂ : Fˣ →* ℂˣ) (ρ' : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  (¬ IsExceptionalPair F μ₁ μ₂ → Nonempty ((principalSeriesRep F μ₁ μ₂).Equiv ρ')) ∧
    (IsExceptionalPair F μ₁ μ₂ → IsConstituent F μ₁ μ₂ ρ' ∧ FiniteDimensional ℂ V)

/-- `ρ'` is a `σ(μ₁, μ₂)`: `μ₁μ₂⁻¹ = α^{±1}` and `ρ'` is an infinite-dimensional constituent of
`ρ(μ₁, μ₂)`.
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
def IsSpecialRep (μ₁ μ₂ : Fˣ →* ℂˣ) (ρ' : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  IsExceptionalPair F μ₁ μ₂ ∧ IsConstituent F μ₁ μ₂ ρ' ∧ ¬ FiniteDimensional ℂ V

/-- A special representation of `GL(2, F)`: a `σ(μ₁, μ₂)` for some `μ₁, μ₂`.
See more: jacquet-langlands-gl2, p. 52, prose.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
def IsSpecial (ρ' : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  ∃ μ₁ μ₂ : Fˣ →* ℂˣ, IsSpecialRep F μ₁ μ₂ ρ'

/-- `H₀`: the `f ∈ H_F` that are bi-invariant under `GL(2, 𝒪_F)`; Canon's
`Subgroup.sphericalHeckeAlgebra` at `K = GL(2, 𝒪_F)` (compactly supported, fixed by right
translation by an open subgroup, hence locally constant: an element of `H_F`).
See more: jacquet-langlands-gl2, p. 59, prose.
Catalogue: nt-def-spherical-hecke-algebra-3. -/
abbrev sphericalHeckeAlgebra : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  (integers F).sphericalHeckeAlgebra ℂ

/-- `W₀` in a space `Wsp` of functions on `GL(2, F)`: a chosen `W ∈ Wsp` with `W(gk) = W(g)` for
`k ∈ GL(2, 𝒪_F)` and `W(1) = 1` (`0` if none).
See more: jacquet-langlands-gl2, Lemma 3.11, unnumbered.
Catalogue: nt-def-spherical-whittaker-function. -/
def sphericalWhittaker (Wsp : Submodule ℂ (GL (Fin 2) F → ℂ)) : GL (Fin 2) F → ℂ :=
  open Classical in
  if h : ∃ W ∈ Wsp, (∀ g, ∀ k ∈ integers F, W (g * k) = W g) ∧ W 1 = 1 then h.choose else 0

variable {F} in
/-- `W₀ ∈ W(π, ψ)`, for `π` given by a Kirillov model.
See more: jacquet-langlands-gl2, Lemma 3.11, unnumbered.
Catalogue: nt-def-spherical-whittaker-function. -/
def KirillovModel.sphericalWhittaker {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (K : KirillovModel F ψ ρ) : GL (Fin 2) F → ℂ :=
  GLTwo.sphericalWhittaker F (LinearMap.range K.whittaker)

section Measure

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

variable {F} in
/-- `⟨φ₁, φ₂⟩ = ∫_{GL(2, 𝒪_F)} φ₁(k) φ₂(k) dk`, `φ₁ ∈ B(μ₁, μ₂)`, `φ₂ ∈ B(μ₁⁻¹, μ₂⁻¹)`.
See more: jacquet-langlands-gl2, p. 47, prose.
Catalogue: nt-def-invariant-pairing-exhibiting-a-principal-series-as-the-contr. -/
def principalSeriesPairing {μ₁ μ₂ : Fˣ →* ℂˣ} (φ₁ : principalSeries F μ₁ μ₂)
    (φ₂ : principalSeries F μ₁⁻¹ μ₂⁻¹) : ℂ :=
  ∫ k in (integers F : Set (GL (Fin 2) F)), φ₁.1 k * φ₂.1 k ∂haar F

variable {F} in
/-- `λ(f)`, `π(f)x = λ(f)x` for `f ∈ H₀` (`0` if `x = 0` or `x` is not an eigenvector of `π(f)`).
See more: jacquet-langlands-gl2, p. 59, prose.
Catalogue: nt-con-spherical-character-of-the-hecke-algebra. -/
def sphericalCharacter (π : HeckeRep F V) (x : V) (f : sphericalHeckeAlgebra F) : ℂ :=
  open Classical in
  if h : x ≠ 0 ∧ ∃ c : ℂ, π.act ⟨f, f.2.1.2.elim fun U ⟨hU, hf⟩ =>
      ⟨(IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(g * ·) '' (U : Set (GL (Fin 2) F)),
        (Homeomorph.mulLeft g).isOpenMap _ hU, ⟨1, one_mem U, mul_one g⟩,
        by rintro _ ⟨u, hu, rfl⟩; exact hf g u hu⟩, f.2.1.1⟩⟩ x = c • x then h.2.choose else 0

end Measure

end IsNonarchimedeanLocalField.GLTwo
