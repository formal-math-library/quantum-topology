import Canon.Lemmas.ComplementaryLemmas.Weil.Covariance
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Canon.NumberTheory.Automorphic.JacquetLanglands.Measure

noncomputable section

open ComplementaryLemmas MeasureTheory Matrix TensorProduct

namespace WeilRep

section Group

variable {F K : Type*} [Field F] [Ring K] (ν : K →* F)

/-- `B_+ = {(a x; 0 1) : a ∈ ν(K^×), x ∈ F}`: the `g ∈ G_+` with bottom row `(0, 1)`, i.e.
`G_+ ⊓ B_F` with `B_F` the mirabolic subgroup of `Kirillov`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-borel-subgroup-3. -/
def mirabolicPlus : Subgroup (GL (Fin 2) F) :=
  gPlus ν ⊓ IsNonarchimedeanLocalField.GLTwo.mirabolic F

/-- The entry `a = det b ∈ F_+` of `b = (a x; 0 1) ∈ B_+`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-borel-subgroup-3. -/
def mirabolicPlusDet : mirabolicPlus ν →* (Units.map ν).range :=
  (GeneralLinearGroup.det.comp (mirabolicPlus ν).subtype).codRestrict _
    fun b => (Subgroup.mem_inf.mp b.2).1

/-- The operators `ξ(b)` on `φ : F_+ → U`: `(ξ(b)φ)(α) = ψ(αx) φ(αa)` for `b = (a x; 0 1) ∈ B_+`,
i.e. `ξ(diag(a, 1))φ(α) = φ(αa)`, `ξ((1 x; 0 1))φ(α) = ψ(αx) φ(α)` (the laws of a representation
are proved in the sanity module).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-the-representation-of-b-on-u-valued-functions-on-k. -/
def mirabolicPlusAction (ψ : AddChar F Circle) (U : Type*) [AddCommGroup U] [Module ℂ U]
    (b : mirabolicPlus ν) : Module.End ℂ ((Units.map ν).range → U) where
  toFun φ α := (ψ (((α : Fˣ) : F) * ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ) •
    φ (α * mirabolicPlusDet ν b)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c _ := funext fun _ => smul_comm _ c _

/-- `diag(a, 1) ∈ G_+` for `a ∈ F_+`.
See more: jacquet-langlands-gl2, equation (1.5.2), unnumbered definition (p. 6).
Catalogue: nt-def-the-function-on-k. -/
def diagPlus (a : (Units.map ν).range) : gPlus ν :=
  ⟨GeneralLinearGroup.mkOfDetNeZero !![((a : Fˣ) : F), 0; 0, 1] (by simp [det_fin_two_of]),
    Subgroup.mem_comap.mpr (by convert a.2; ext; simp [GeneralLinearGroup.val_det_apply])⟩

end Group

section Schwartz

variable {F K : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] (ν : K →* F) {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- Evaluation `Φ ↦ Φ(x)` on `S(K, U) = S(K) ⊗ U`, `φ ⊗ u ↦ φ(x) u`.
See more: jacquet-langlands-gl2, equation (1.5.1), unnumbered definition (p. 6).
Catalogue: nt-def-the-function-w-attached-to-in-s-k. -/
def evalAt (x : K) : schwartzBruhat K ⊗[ℂ] U →ₗ[ℂ] U :=
  (TensorProduct.lid ℂ U).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (φ := fun _ : K => ℂ) x ∘ₗ (schwartzBruhat K).subtype)
      LinearMap.id

/-- `W_Φ(g) = r_Ω(g)Φ(1)` for `Φ ∈ S(K, Ω)`, a `U`-valued function on `G_+`, linear in `Φ`.
See more: jacquet-langlands-gl2, equation (1.5.1), unnumbered definition (p. 6).
Catalogue: nt-def-the-function-w-attached-to-in-s-k. -/
def whittaker (hν : IsCompact (normOne ν : Set Kˣ))
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (hr : Weil.IsCovariant ν r) (Ω : Representation ℂ Kˣ U) :
    equivariantSchwartz ν Ω →ₗ[ℂ] gPlus ν → U :=
  LinearMap.pi fun g => evalAt 1 ∘ₗ (equivariantSchwartz ν Ω).subtype ∘ₗ extendedWeil ν hν r hr Ω g

/-- `φ_Φ(a) = W_Φ(diag(a, 1))` for `Φ ∈ S(K, Ω)`, a `U`-valued function on `F_+ = ν(K^×)`.
See more: jacquet-langlands-gl2, equation (1.5.2), unnumbered definition (p. 6).
Catalogue: nt-def-the-function-on-k. -/
def kirillovFunction (hν : IsCompact (normOne ν : Set Kˣ))
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (hr : Weil.IsCovariant ν r) (Ω : Representation ℂ Kˣ U) :
    equivariantSchwartz ν Ω →ₗ[ℂ] (Units.map ν).range → U :=
  LinearMap.funLeft ℂ U (diagPlus ν) ∘ₗ whittaker ν hν r hr Ω

/-- `V = {φ_Φ : Φ ∈ S(K, Ω)}`, the model of `r_Ω` by functions on `ν(K^×)`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-kirillov-model-2. -/
def kirillovSpace (hν : IsCompact (normOne ν : Set Kˣ))
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (hr : Weil.IsCovariant ν r) (Ω : Representation ℂ Kˣ U) :
    Submodule ℂ ((Units.map ν).range → U) :=
  LinearMap.range (kirillovFunction ν hν r hr Ω)

/-- The one-dimensional representation `h ↦ ω(h)` of `K^×` on `ℂ`.
See more: jacquet-langlands-gl2, §4, unnumbered (opening the paragraph preceding Theorem 4.6) (p. 71).
Catalogue: nt-con-the-representation-of-g-attached-to-a-quasi-character-of-a-q. -/
def charRep (ω : Kˣ →* ℂˣ) : Representation ℂ Kˣ ℂ :=
  ((Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp
    ((Units.coeHom ℂ).comp ω)

/-- `φ_Φ(a) = ω(h) |h|_K^{1/2} Φ(h)` for `a = ν(h) ∈ F_+` (`h` chosen; immaterial on `S(K, ω)`).
See more: 4.6 (p. 72).
Catalogue: nt-con-the-space-v-of-functions-on-f-k-attached-to-s-k. -/
def normKirillovFunction (ω : Kˣ →* ℂˣ) : schwartzBruhat K ⊗[ℂ] ℂ →ₗ[ℂ] (Units.map ν).range → ℂ :=
  LinearMap.pi fun a =>
    let h := (MonoidHom.mem_range.mp a.2).choose
    (((ω h : ℂˣ) : ℂ) * ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ)) • evalAt (h : K)

/-- `V_+ = {φ_Φ : Φ ∈ S(K, ω)}`, a space of functions on `F_+ = ν(K^×)`.
See more: 4.6 (p. 72).
Catalogue: nt-con-the-space-v-of-functions-on-f-k-attached-to-s-k. -/
def normKirillovSpace (ω : Kˣ →* ℂˣ) : Submodule ℂ ((Units.map ν).range → ℂ) :=
  (equivariantSchwartz ν (charRep ω)).map (normKirillovFunction ν ω)

/-- `S₀(K, Ω) = {Φ ∈ S(K, Ω) : Φ(0) = 0}`.
See more: jacquet-langlands-gl2, p. 64, prose.
Catalogue: nt-def-the-codimension-one-subspace-s0-k-of-functions-vanishing-at. -/
def vanishingSchwartz (Ω : Representation ℂ Kˣ U) : Submodule ℂ (schwartzBruhat K ⊗[ℂ] U) :=
  equivariantSchwartz ν Ω ⊓ LinearMap.ker (evalAt 0)

end Schwartz

section Character

open ComplementaryLemmas.Weil

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [MeasurableSpace K]

/-- `r` is the **Weil representation** of `SL(2, F)` on `S(K)` attached to `ψ`, for the involution
`x ↦ x^ι` of `K` with trace `τ` and norm `ν`:
`r(diag(a, a⁻¹))Φ(x) = ω(a) |a|_K^{1/2} Φ(ax)`, `r((1 z; 0 1))Φ(x) = ψ(zν(x)) Φ(x)` and
`r((0 1; -1 0))Φ(x) = γ Φ'(x^ι)`, with a character `ω` of `F^×` and a constant `γ`. The last two
formulas determine `r`, hence also `ω` and `γ`.
See more: jacquet-langlands-gl2, Proposition 1.3 (p. 3). -/
structure _root_.ComplementaryLemmas.Weil.IsWeilRepresentation (ι : Algebra.StandardInvolution F K)
    (ψ : AddChar F Circle)
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)) : Prop where
  torus_apply : ∃ ω : Fˣ →* ℂˣ, ∀ (a : Fˣ) (Φ : schwartzBruhat K) (x : K),
    (r (torus a) Φ : K → ℂ) x =
      ω a * sqrtModule K (Units.map (algebraMap F K) a) * (Φ : K → ℂ) (algebraMap F K a * x)
  upper_apply (z : F) (Φ : schwartzBruhat K) (x : K) :
    (r (upper z) Φ : K → ℂ) x = ψ (z * ι.norm x) * (Φ : K → ℂ) x
  weyl_apply : ∃ γ : ℂ, ∀ (Φ : schwartzBruhat K) (x : K), (r (weyl F) Φ : K → ℂ) x =
    γ * fourierTransform ψ ι.trace (selfDualMeasure ψ ι.trace) Φ (ι.conj x)

variable [BorelSpace K] [SecondCountableTopology K] {ι : Algebra.StandardInvolution F K}
  {ψ : AddChar F Circle}
  {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)}

/-- The Weil representation satisfies the rule of Lemma 1.4. -/
theorem _root_.ComplementaryLemmas.Weil.IsWeilRepresentation.isCovariant
    (hr : IsWeilRepresentation ι ψ r) : IsCovariant ι.norm r := by
  obtain ⟨ω, hω⟩ := hr.torus_apply
  obtain ⟨γ, hγ⟩ := hr.weyl_apply
  exact isCovariant_of_apply hω hr.upper_apply hγ

/-- `π(ω, ψ) = r_ω`: the representation of `G_+` on `S(K, ω)`, the functions with
`Φ(xh) = ω(h)⁻¹Φ(x)` for `h ∈ K′`, that extends the Weil representation `r` attached to `ψ`. In the
source `K` is a separable quadratic extension of `F`; here `K′` is compact.
See more: jacquet-langlands-gl2, §4, unnumbered (opening the paragraph preceding Theorem 4.6) (p. 71).
Catalogue: nt-con-the-representation-of-g-attached-to-a-quasi-character-of-a-q. -/
def weilOfChar (hν : IsCompact (normOne ι.norm : Set Kˣ)) (hr : IsWeilRepresentation ι ψ r)
    (ω : Kˣ →* ℂˣ) : Representation ℂ (gPlus ι.norm) (equivariantSchwartz ι.norm (charRep ω)) :=
  extendedWeil ι.norm hν r hr.isCovariant (charRep ω)

end Character

section Integrals

variable {F K U : Type*} [Field F] [Ring K] [TopologicalSpace K] [NormedAddCommGroup U]
  [NormedSpace ℂ U]

/-- The Mellin transform `φ̂(μ) = ∫_{ν(K^×)} φ(α) μ(α) d^×α` against a measure `d^×α` on `F_+`.
See more: jacquet-langlands-gl2, equation (1.5.5)-(1.5.6) (p. 7).
Catalogue: nt-def-mellin-transform. -/
def mellinTransform [MeasurableSpace Fˣ] {ν : K →* F} (dα : Measure (Units.map ν).range)
    (μ : Fˣ →* ℂˣ) (φ : (Units.map ν).range → U) : U :=
  ∫ α, ((μ α : ℂˣ) : ℂ) • φ α ∂dα

/-- `Z(Ω, Φ) = ∫_{K^×} Ω(h) Φ(h) d^×h`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-local-zeta-integral. -/
def localZeta [MeasurableSpace Kˣ] (dh : Measure Kˣ) (Ω : Representation ℂ Kˣ U)
    (Φ : schwartzBruhat K ⊗[ℂ] U) : U :=
  ∫ h, Ω h (evalAt (h : K) Φ) ∂dh

/-- `Z(Ω⁻¹, Φ) = ∫_{K^×} Ω(h)⁻¹ Φ(h) d^×h`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-def-local-zeta-integral. -/
def localZetaInv [MeasurableSpace Kˣ] (dh : Measure Kˣ) (Ω : Representation ℂ Kˣ U)
    (Φ : schwartzBruhat K ⊗[ℂ] U) : U :=
  ∫ h, Ω h⁻¹ (evalAt (h : K) Φ) ∂dh

end Integrals

/-- `Ω` is unitary: `U` has a positive definite hermitian form (conjugate-linear in the first
variable) invariant under `K^×`.
See more: jacquet-langlands-gl2, p. 62, prose.
Catalogue: nt-def-unitary-representation-4. -/
def IsUnitary {K U : Type*} [Ring K] [AddCommGroup U] [Module ℂ U]
    (Ω : Representation ℂ Kˣ U) : Prop :=
  ∃ B : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ, (∀ v w, starRingEnd ℂ (B v w) = B w v) ∧
    (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ ∀ h v w, B (Ω h v) (Ω h w) = B v w

end WeilRep
