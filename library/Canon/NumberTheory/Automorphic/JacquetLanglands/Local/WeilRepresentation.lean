import Canon.Lemmas.ComplementaryLemmas.Weil.CompactUnits
import Canon.Lemmas.ComplementaryLemmas.Weil.Similitudes
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.NumberTheory.Automorphic.SchwartzBruhat
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

noncomputable section

open ComplementaryLemmas MeasureTheory Matrix TensorProduct

namespace WeilRep

section Characters

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `ψ_K = ψ_F ∘ τ`: the additive character of `K` induced from `ψ_F` through the trace `τ`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-the-character-k-and-the-trace-pairing-identifying-k-with-its. -/
def traceChar (ψ : AddChar F Circle) (τ : K →ₗ[F] F) : AddChar K Circle :=
  ψ.compAddMonoidHom τ.toAddMonoidHom

/-- The trace pairing `⟨x, y⟩ = ψ_K(xy)`, as the map `x ↦ ⟨x, ·⟩` from `K` to its characters
(the source's identification of `K` with its Pontryagin dual).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-the-character-k-and-the-trace-pairing-identifying-k-with-its. -/
def tracePairing (ψ : AddChar F Circle) (τ : K →ₗ[F] F) (x : K) : AddChar K Circle :=
  (traceChar ψ τ).mulShift x

/-- Weil's character of second order `f = ψ_F ∘ ν` on `K`, `ν` the reduced norm.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 1).
Catalogue: nt-def-the-second-order-character-f-associated-to-the-quadratic-for. -/
def secondOrderChar (ψ : AddChar F Circle) (ν : K →* F) (x : K) : Circle :=
  ψ (ν x)

/-- The norm-one group `K′ = {h ∈ K^× : ν(h) = 1}`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 5).
Catalogue: nt-def-the-norm-one-subgroup-k-and-the-subgroup-g-of-gl-2-f. -/
def normOne (ν : K →* F) : Subgroup Kˣ :=
  (Units.map ν).ker

/-- `G_+ = {g ∈ GL(2, F) : det g ∈ ν(K^×)}`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 5).
Catalogue: nt-def-the-norm-one-subgroup-k-and-the-subgroup-g-of-gl-2-f. -/
def gPlus (ν : K →* F) : Subgroup (GL (Fin 2) F) :=
  (Units.map ν).range.comap GeneralLinearGroup.det

/-- The twist `(χ ⊗ Ω)(h) = χ(ν(h)) Ω(h)` of a representation `Ω` of `K^×` by a
quasi-character `χ` of `F^×` (`χ` is read as `χ ∘ ν`).
See more: jacquet-langlands-gl2, §1, unnumbered (p. 7).
Catalogue: nt-not-tensor-product-and-the-module-k-of-k. -/
def normTwist (ν : K →* F) (χ : Fˣ →* ℂˣ) (Ω : Representation ℂ Kˣ U) :
    Representation ℂ Kˣ U where
  toFun h := ((χ (Units.map ν h) : ℂˣ) : ℂ) • Ω h
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' g h := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

/-- The one-dimensional representation `h ↦ χ(ν(h))` of `K^×`, also written `χ`.
See more: jacquet-langlands-gl2, p. 62, prose.
Catalogue: nt-not-a-quasi-character-of-f-regarded-as-a-one-dimensional-represe. -/
def normCharacter (ν : K →* F) (χ : Fˣ →* ℂˣ) : Representation ℂ Kˣ ℂ :=
  normTwist ν χ (Representation.trivial ℂ Kˣ ℂ)

/-- The partial Fourier transform on `S(F ⊕ F)`: `Φ̃(a, b) = ∫_F Φ(a, y) ψ_F(by) dy`, for a
Haar measure `dy` (self-dual for `ψ_F` in the source).
See more: jacquet-langlands-gl2, Proposition 1.6(ii), unnumbered definition (p. 9).
Catalogue: nt-def-partial-fourier-transform-2. -/
def partialFourier [MeasurableSpace F] (ψ : AddChar F Circle) (μ : Measure F)
    (Φ : F × F → ℂ) (p : F × F) : ℂ :=
  ∫ y, ψ (p.2 * y) • Φ (p.1, y) ∂μ

/-- Tate's local zeta integral `Z(ω α_F^s, Φ) = ∫_{F^×} Φ(a) ω(a) |a|_F^s d^×a`, with `|a|_F`
the module of `F` (`|a|²` on `ℂ`) and `d^×a` a Haar measure on `F^×`.
See more: jacquet-langlands-gl2, §5, p.96, unnumbered.
Catalogue: nt-def-tate-local-zeta-integral. -/
def tateZeta [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
    [MeasurableSpace Fˣ] (μ : Measure Fˣ) (ω : Fˣ →* ℂˣ) (s : ℂ) (Φ : F → ℂ) : ℂ :=
  ∫ a, Φ a * ω a * ((distribHaarChar F a : ℝ) : ℂ) ^ s ∂μ

end Characters

section Schwartz

variable {F K : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]

/-- `Φ ↦ Φ ∘ e` on `S(K)`, for an automorphism `e` of the topological group `K`.
See more: jacquet-langlands-gl2, §1, unnumbered (within Lemma 1.4) (p. 5).
Catalogue: nt-def-left-and-right-translation-operators-b-b-on-s-k. -/
def compHomeomorph (e : K ≃ₜ+ K) : Module.End ℂ (schwartzBruhat K) :=
  (LinearMap.funLeft ℂ ℂ e).restrict fun _ hΦ => ComplementaryLemmas.comp_mem_schwartzBruhat e hΦ

/-- The left translations `λ(b)Φ(x) = Φ(b⁻¹x)` on `S(K)`, `b ∈ K^×`.
See more: jacquet-langlands-gl2, §1, unnumbered (within Lemma 1.4) (p. 5).
Catalogue: nt-def-left-and-right-translation-operators-b-b-on-s-k. -/
def leftTranslation : Representation ℂ Kˣ (schwartzBruhat K) where
  toFun b := compHomeomorph (ContinuousAddEquiv.mulLeft b⁻¹)
  map_one' := by
    ext Φ x; show (Φ : K → ℂ) (↑(1 : Kˣ)⁻¹ * x) = (Φ : K → ℂ) x
    simp only [inv_one, Units.val_one, one_mul]
  map_mul' b c := by
    ext Φ x; show (Φ : K → ℂ) (↑(b * c)⁻¹ * x) = (Φ : K → ℂ) (↑c⁻¹ * (↑b⁻¹ * x))
    rw [_root_.mul_inv_rev, Units.val_mul, mul_assoc]

/-- The right translations `ρ(b)Φ(x) = Φ(xb)` on `S(K)`, `b ∈ K^×`.
See more: jacquet-langlands-gl2, §1, unnumbered (within Lemma 1.4) (p. 5).
Catalogue: nt-def-left-and-right-translation-operators-b-b-on-s-k. -/
def rightTranslation : Representation ℂ Kˣ (schwartzBruhat K) where
  toFun b := compHomeomorph (ContinuousAddEquiv.mulRight b)
  map_one' := by
    ext Φ x; show (Φ : K → ℂ) (x * ↑(1 : Kˣ)) = (Φ : K → ℂ) x
    simp only [Units.val_one, mul_one]
  map_mul' b c := by
    ext Φ x; show (Φ : K → ℂ) (x * ↑(b * c)) = (Φ : K → ℂ) (x * b * c)
    rw [Units.val_mul, mul_assoc]

/-- `S(K, U) = S(K) ⊗ U` with the action `r ⊗ 1` of `SL(2, F)`, `r` the Weil representation.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 5).
Catalogue: nt-def-the-space-s-k-u-and-the-weil-representation-tensored-with. -/
def weilTensor (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)) (U : Type*)
    [AddCommGroup U] [Module ℂ U] :
    Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K ⊗[ℂ] U) :=
  r.tprod (Representation.trivial ℂ _ U)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `S(K, Ω)`: the `Φ ∈ S(K) ⊗ U` fixed by `ρ(h) ⊗ Ω(h)`, `h ∈ K′`, i.e. `Φ(xh) = Ω(h)⁻¹Φ(x)`.
Here `S(K)` is the Schwartz–Bruhat space, for archimedean and non-archimedean `F`.
See more: jacquet-langlands-gl2, Proposition 1.5(i), unnumbered definition (p. 5).
Catalogue: nt-def-the-subspace-s-k-of-k-equivariant-schwartz-functions. -/
def equivariantSchwartz (ν : K →* F) (Ω : Representation ℂ Kˣ U) :
    Submodule ℂ (schwartzBruhat K ⊗[ℂ] U) where
  carrier := {Φ | ∀ h ∈ normOne ν, TensorProduct.map (rightTranslation h) (Ω h) Φ = Φ}
  zero_mem' _ _ := map_zero _
  add_mem' hΦ hΨ h hh := by rw [map_add, hΦ h hh, hΨ h hh]
  smul_mem' c _ hΦ h hh := by rw [map_smul, hΦ h hh]

/-- The matrix `diag(det g, 1)⁻¹ g ∈ SL(2, F)`, the `SL(2, F)`-part of `g ∈ GL(2, F)`.
See more: jacquet-langlands-gl2, Proposition 1.5(ii) (p. 5).
Catalogue: nt-con-the-extended-representation-r-of-g-on-s-k. -/
def slPart (g : GL (Fin 2) F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![(((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) F), by
    rw [det_mul, det_fin_two_of, ← GeneralLinearGroup.val_det_apply]
    simp only [mul_one, mul_zero, sub_zero, Units.inv_mul]⟩

/-- The rule `ρ(b) r(g) = r(g′) ρ(b)`, `g′ = diag(a, 1) g diag(a, 1)⁻¹`, for all `b ∈ K^×` with
`a = ν(b)`: the property of the Weil representation `r` of `SL(2, F)` on `S(K)` that lets it extend
to `G_+`.
See more: jacquet-langlands-gl2, Lemma 1.4 (p. 5). -/
def _root_.ComplementaryLemmas.Weil.IsCovariant (ν : K →* F)
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)) : Prop :=
  ∀ (b : Kˣ) (g : SpecialLinearGroup (Fin 2) F),
    rightTranslation b * r g = r (Weil.conjDiag (Units.map ν b) g) * rightTranslation b

variable [LocallyCompactSpace K]

variable (K) in
/-- The character `h ↦ |h|_K^{1/2}` of `K^×`, with `|h|_K` the module of `h`. -/
def _root_.ComplementaryLemmas.Weil.sqrtModule : Kˣ →* ℂˣ :=
  (((Complex.ofRealHom : ℝ →* ℂ).comp (NNReal.toRealHom : NNReal →* ℝ)).comp
    ((NNReal.sqrtHom : NNReal →* NNReal).comp (distribHaarChar K))).toHomUnits

open ComplementaryLemmas.Weil

/-- The operator `|h|_K^{1/2} (ρ(h) ⊗ Ω(h)) (r ⊗ 1)(diag(det g, 1)⁻¹ g)` on `S(K, U)`; for
`det g = ν(h)` it is `r_Ω(g)` on `S(K, Ω)`.
See more: jacquet-langlands-gl2, Proposition 1.5(ii) (p. 5). -/
def _root_.ComplementaryLemmas.Weil.extendedOperator
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (Ω : Representation ℂ Kˣ U) (h : Kˣ) (g : GL (Fin 2) F) :
    Module.End ℂ (schwartzBruhat K ⊗[ℂ] U) :=
  (sqrtModule K h : ℂ) •
    (TensorProduct.map (rightTranslation h) (Ω h) ∘ₗ weilTensor r U (slPart g))

theorem _root_.ComplementaryLemmas.Weil.extendedOperator_eq_pairOperator
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (Ω : Representation ℂ Kˣ U) (h : Kˣ) (g : GL (Fin 2) F) :
    extendedOperator r Ω h g = pairOperator r rightTranslation Ω (sqrtModule K) h g := by
  have hg : slPart g = specialPart g := by
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [slPart, specialPart, vecMul, dotProduct, Fin.sum_univ_two]
  rw [extendedOperator, hg]
  rfl

theorem _root_.ComplementaryLemmas.Weil.sqrtModule_eq_one {ν : K →* F}
    (hν : IsCompact (normOne ν : Set Kˣ)) {h : Kˣ} (hh : h ∈ (Units.map ν).ker) :
    sqrtModule K h = 1 := by
  refine Units.ext ?_
  show ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) = 1
  rw [distribHaarChar_eq_one_of_isCompact hν hh, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one]

/-- **The extended representation** `r_Ω` of `G_+` on `S(K, Ω)`:
`r_Ω(g) = |h|_K^{1/2} (ρ(h) ⊗ Ω(h)) (r ⊗ 1)(diag(a, 1)⁻¹ g)`, `a = det g = ν(h)`, so that
`r_Ω(diag(a, 1))Φ(x) = |h|_K^{1/2} Ω(h) Φ(xh)`. On `S(K, Ω)` the choice of `h` is immaterial, as
`K′` is compact (`K` a separable quadratic extension or a quaternion division algebra) and `r`
satisfies the rule of Lemma 1.4.
See more: jacquet-langlands-gl2, Proposition 1.5(ii) (p. 5).
Catalogue: nt-con-the-extended-representation-r-of-g-on-s-k. -/
def extendedWeil (ν : K →* F) (hν : IsCompact (normOne ν : Set Kˣ))
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)) (hr : IsCovariant ν r)
    (Ω : Representation ℂ Kˣ U) : Representation ℂ (gPlus ν) (equivariantSchwartz ν Ω) where
  toFun g := (extendedOperator r Ω (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp g.2)).choose
    (g : GL (Fin 2) F)).restrict fun Φ hΦ => by
      rw [extendedOperator_eq_pairOperator]
      exact pairOperator_mem hr (fun _ => sqrtModule_eq_one hν)
        (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp g.2)).choose_spec.symm hΦ
  map_one' := by
    refine LinearMap.ext fun Φ => Subtype.ext ?_
    have h := (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp (1 : gPlus ν).2)).choose_spec
    show extendedOperator r Ω _ 1 (Φ : schwartzBruhat K ⊗[ℂ] U) = Φ
    rw [extendedOperator_eq_pairOperator, pairOperator_apply_eq (ν := Units.map ν) (h' := 1) hr
      (fun _ => sqrtModule_eq_one hν) (h.trans (by simp)) 1 Φ.2, pairOperator_one (map_one _),
      map_one, map_one]
    exact LinearMap.congr_fun TensorProduct.map_id _
  map_mul' g g' := by
    refine LinearMap.ext fun Φ => Subtype.ext ?_
    have h := (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp (g * g').2)).choose_spec
    have h₁ := (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp g.2)).choose_spec
    have h₂ := (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp g'.2)).choose_spec
    show extendedOperator r Ω _ (g.1 * g'.1) (Φ : schwartzBruhat K ⊗[ℂ] U) =
      extendedOperator r Ω _ g.1 (extendedOperator r Ω _ g'.1 Φ)
    simp only [extendedOperator_eq_pairOperator]
    rw [← Module.End.mul_apply, ← pairOperator_mul hr _ _ h₂.symm]
    exact pairOperator_apply_eq hr (fun _ => sqrtModule_eq_one hν)
      (by rw [h, map_mul, h₁, h₂]; exact map_mul _ _ _) _ Φ.2

/-- `r_Ω(g)` is the operator `|h|_K^{1/2} (ρ(h) ⊗ Ω(h)) (r ⊗ 1)(diag(det g, 1)⁻¹ g)` for every `h`
with `ν(h) = det g`. -/
theorem _root_.ComplementaryLemmas.Weil.extendedWeil_apply {ν : K →* F}
    (hν : IsCompact (normOne ν : Set Kˣ))
    {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)}
    (hr : IsCovariant ν r) (Ω : Representation ℂ Kˣ U) {g : gPlus ν} {h : Kˣ}
    (hg : GeneralLinearGroup.det (g : GL (Fin 2) F) = Units.map ν h) (Φ : equivariantSchwartz ν Ω) :
    (extendedWeil ν hν r hr Ω g Φ : schwartzBruhat K ⊗[ℂ] U) = extendedOperator r Ω h g Φ := by
  have h₁ := (MonoidHom.mem_range.mp (Subgroup.mem_comap.mp g.2)).choose_spec
  show extendedOperator r Ω _ g.1 (Φ : schwartzBruhat K ⊗[ℂ] U) = _
  simp only [extendedOperator_eq_pairOperator]
  exact pairOperator_apply_eq hr (fun _ => sqrtModule_eq_one hν) (h₁.trans hg) _ Φ.2

end Schwartz

section L2

variable {F K U : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [MeasurableSpace K] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- `S(K) ⊗ U → (K → U)`, `φ ⊗ u ↦ (x ↦ φ(x) u)`: elements of `S(K, U)` as functions.
See more: jacquet-langlands-gl2, Proposition 1.5(v), unnumbered definition (p. 6).
Catalogue: nt-def-the-hilbert-spaces-l-k-u-and-l-k. -/
def evalTensor : schwartzBruhat K ⊗[ℂ] U →ₗ[ℂ] K → U :=
  piScalarRightHom ℂ ℂ U K ∘ₗ TensorProduct.map LinearMap.id (Submodule.subtype _) ∘ₗ
    (TensorProduct.comm ℂ (schwartzBruhat K) U).toLinearMap

/-- `L²(K, Ω)`: the closure in `L²(K, U)` (Mathlib's `Lp U 2 μ`) of the classes of `S(K, Ω)`.
See more: jacquet-langlands-gl2, Proposition 1.5(v), unnumbered definition (p. 6).
Catalogue: nt-def-the-hilbert-spaces-l-k-u-and-l-k. -/
def l2Equivariant (μ : Measure K) (ν : K →* F) (Ω : Representation ℂ Kˣ U) :
    Submodule ℂ (Lp U 2 μ) :=
  Submodule.topologicalClosure
    { carrier := {f | ∃ Φ ∈ equivariantSchwartz ν Ω, (f : K → U) =ᵐ[μ] evalTensor Φ}
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero]; exact Lp.coeFn_zero _ _ _⟩
      add_mem' := fun ⟨Φ, hΦ, hf⟩ ⟨Ψ, hΨ, hg⟩ => ⟨Φ + Ψ, add_mem hΦ hΨ,
        by rw [map_add]; exact (Lp.coeFn_add _ _).trans (hf.add hg)⟩
      smul_mem' := fun c _ ⟨Φ, hΦ, hf⟩ => ⟨c • Φ, Submodule.smul_mem _ c hΦ,
        by rw [map_smul]; exact (Lp.coeFn_smul c _).trans (hf.const_smul c)⟩ }

end L2

end WeilRep
