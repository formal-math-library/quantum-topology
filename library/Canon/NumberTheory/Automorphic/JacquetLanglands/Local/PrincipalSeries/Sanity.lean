import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.PrincipalSeries
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible.Sanity

noncomputable section

open MeasureTheory ValuativeRel Matrix JacquetLanglandsAdmissibleSanity
open scoped Pointwise

namespace IsNonarchimedeanLocalField.GLTwo.PrincipalSeriesSanity

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma sqrtAbs_ne_zero (a : Fˣ) : ((NNReal.sqrt (normalizedAbsValue F (a : F)) : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero, NNReal.coe_eq_zero, NNReal.sqrt_eq_zero, Valuation.zero_iff]
  exact a.ne_zero

/-- `α_F^{1/2}`: the quasi-character `a ↦ |a|^{1/2}`. -/
def sqrtAbs : Fˣ →* ℂˣ where
  toFun a := Units.mk0 _ (sqrtAbs_ne_zero F a)
  map_one' := Units.ext (by
    simp only [Units.val_one, map_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one,
      Units.mk0_one])
  map_mul' a b := Units.ext (by
    simp only [Units.val_mul, map_mul, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul,
      Units.mk0_mul, Units.val_mk0])

lemma sqrtAbs_apply (a : Fˣ) :
    ((sqrtAbs F a : ℂˣ) : ℂ) = ((NNReal.sqrt (normalizedAbsValue F (a : F)) : ℝ) : ℂ) := rfl

lemma sqrt_div_eq (a₁ a₂ : Fˣ) :
    ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ) =
      (sqrtAbs F a₁ : ℂ) / (sqrtAbs F a₂ : ℂ) := by
  rw [sqrtAbs_apply, sqrtAbs_apply, Units.val_div_eq_div_val, map_div₀, NNReal.sqrt_div,
    NNReal.coe_div, Complex.ofReal_div]

lemma abs_eq_sq (a : Fˣ) :
    ((normalizedAbsValue F (a : F) : ℝ) : ℂ) = (sqrtAbs F a : ℂ) * sqrtAbs F a := by
  rw [sqrtAbs_apply, ← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

/-- A function invariant under right translation by an open subgroup is locally constant. -/
lemma isLocallyConstant_of_rightInvariant {f : GL (Fin 2) F → ℂ} {U : Subgroup (GL (Fin 2) F)}
    (hU : IsOpen (U : Set (GL (Fin 2) F))) (hf : ∀ g, ∀ u ∈ U, f (g * u) = f g) :
    IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨x • (U : Set (GL (Fin 2) F)), hU.leftCoset x,
    ⟨1, one_mem U, mul_one x⟩, by rintro _ ⟨u, hu, rfl⟩; exact hf x u hu⟩

/-- The scalar matrices `z ↦ z · 1`, `Fˣ → GL(2, F)`. -/
def scalarGL : Fˣ →* GL (Fin 2) F := Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma borelMk_eq_scalarGL (z : Fˣ) : borelMk F z z 0 = scalarGL F z := by
  refine Units.ext ?_
  show !![(z : F), 0; 0, (z : F)] = algebraMap F (Matrix (Fin 2) (Fin 2) F) z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, algebraMap_matrix_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte, Algebra.algebraMap_self, RingHom.id_apply]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma scalarGL_mul_comm (z : Fˣ) (g : GL (Fin 2) F) : scalarGL F z * g = g * scalarGL F z :=
  Units.ext (Algebra.commutes (z : F) (g : Matrix (Fin 2) (Fin 2) F))

lemma continuous_scalarGL : Continuous (scalarGL F) :=
  Continuous.units_map _ (continuous_algebraMap F _)

/-- The constants lie in `B(α^{-1/2}, α^{1/2})` (the one-dimensional invariant subspace
of Theorem 3.3). Catches `|a₁/a₂|^{-1/2}` for `|a₁/a₂|^{1/2}`, a dropped modulus factor, and
`μ₁, μ₂` attached to the wrong diagonal entries.
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
theorem one_mem_principalSeries :
    (1 : GL (Fin 2) F → ℂ) ∈ principalSeries F (sqrtAbs F)⁻¹ (sqrtAbs F) := by
  refine Submodule.mem_inf.2 ⟨?_, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  show ∀ (a₁ a₂ : Fˣ) (x : F) (g : GL (Fin 2) F), _
  intro a₁ a₂ x g
  have h₁ := (sqrtAbs F a₁).ne_zero
  have h₂ := (sqrtAbs F a₂).ne_zero
  simp only [Pi.one_apply, mul_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, sqrt_div_eq]
  field_simp

/-- Agreement with the §3 reading: every element of `B(μ₁, μ₂)` is locally constant. Catches
condition (ii) dropped. Catalogue: nt-def-principal-series-representation-of-gl-2-f. -/
theorem isLocallyConstant_of_mem_principalSeries {μ₁ μ₂ : Fˣ →* ℂˣ} {φ : GL (Fin 2) F → ℂ}
    (hφ : φ ∈ principalSeries F μ₁ μ₂) : IsLocallyConstant φ := by
  obtain ⟨-, U, hU, hf⟩ := hφ
  exact isLocallyConstant_of_rightInvariant F hU hf

/-- Degenerate case of the wider generality (`μ₁, μ₂` arbitrary homomorphisms): if `μ₁μ₂` is not
trivial on any neighbourhood of `1` in `F^×` (e.g. `μ₁μ₂` discontinuous), then `B(μ₁, μ₂) = 0`,
because the central elements `(z 0; 0 z)` near `1` lie in the open subgroup of (ii) and act by
`μ₁(z)μ₂(z)` through (i). Catches (ii) dropped or weakened (then `B` is never `0`) and a modulus
factor not trivial on the centre.
Catalogue: nt-def-principal-series-representation-of-gl-2-over-a-local-field. -/
theorem principalSeries_eq_bot {μ₁ μ₂ : Fˣ →* ℂˣ}
    (h : ∀ s ∈ nhds (1 : Fˣ), ∃ z ∈ s, μ₁ z * μ₂ z ≠ 1) : principalSeries F μ₁ μ₂ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => ?_
  obtain ⟨hb, U, hU, hf⟩ := hφ
  have hs : scalarGL F ⁻¹' (U : Set (GL (Fin 2) F)) ∈ nhds (1 : Fˣ) :=
    (continuous_scalarGL F).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by rw [map_one]; exact one_mem U))
  obtain ⟨z, hz, hne⟩ := h _ hs
  funext g
  show φ g = 0
  have e := hb z z 0 g
  beta_reduce at e
  rw [borelMk_eq_scalarGL, scalarGL_mul_comm, hf g _ hz, div_self', Units.val_one, map_one,
    NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one, mul_one] at e
  have hne' : (μ₁ z : ℂ) * μ₂ z ≠ 1 := by rwa [← Units.val_mul, Ne, Units.val_eq_one]
  by_contra h0
  exact hne' ((mul_eq_right₀ h0).1 e.symm)

/-- Characterisation (p. 47): `φ₁ φ₂ ∈ F` for `φ₁ ∈ B(μ₁, μ₂)`, `φ₂ ∈ B(μ₁⁻¹, μ₂⁻¹)`. Catches a
character other than `|a₁/a₂|` on `F` (e.g. `|a₁/a₂|⁻¹`), and a wrong modulus on `B`.
Catalogue: nt-con-the-g-f-module-f-of-continuous-functions-transforming-by-a1. -/
theorem mul_mem_modulusFunctions {μ₁ μ₂ : Fˣ →* ℂˣ} {φ₁ φ₂ : GL (Fin 2) F → ℂ}
    (h₁ : φ₁ ∈ principalSeries F μ₁ μ₂) (h₂ : φ₂ ∈ principalSeries F μ₁⁻¹ μ₂⁻¹) :
    φ₁ * φ₂ ∈ modulusFunctions F := by
  refine Submodule.mem_inf.2 ⟨?_, (isLocallyConstant_of_mem_principalSeries F h₁).continuous.mul
    (isLocallyConstant_of_mem_principalSeries F h₂).continuous⟩
  obtain ⟨hb₁, -⟩ := h₁
  obtain ⟨hb₂, -⟩ := h₂
  show ∀ (a₁ a₂ : Fˣ) (x : F) (g : GL (Fin 2) F), _
  intro a₁ a₂ x g
  have u₁ : (μ₁ a₁ : ℂ) * (μ₁ a₁ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (μ₁ a₁).ne_zero
  have u₂ : (μ₂ a₂ : ℂ) * (μ₂ a₂ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (μ₂ a₂).ne_zero
  simp only [Pi.mul_apply, hb₁ a₁ a₂ x g, hb₂ a₁ a₂ x g, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, abs_eq_sq F (a₁ / a₂), sqrtAbs_apply]
  set s := ((NNReal.sqrt (normalizedAbsValue F ((a₁ / a₂ : Fˣ) : F)) : ℝ) : ℂ)
  linear_combination ((μ₂ a₂ : ℂ) * (μ₂ a₂ : ℂ)⁻¹ * s * s * φ₁ g * φ₂ g) * u₁ +
    (s * s * φ₁ g * φ₂ g) * u₂

/-- Test (p. 46): `F` contains `B(α^{1/2}, α^{-1/2})`. Catches a character other than
`|a₁/a₂|` on `F`. Catalogue: nt-con-the-g-f-module-f-of-continuous-functions-transforming-by-a1. -/
theorem principalSeries_le_modulusFunctions :
    principalSeries F (sqrtAbs F) (sqrtAbs F)⁻¹ ≤ modulusFunctions F := fun φ hφ => by
  have h1 : (1 : GL (Fin 2) F → ℂ) ∈ principalSeries F (sqrtAbs F)⁻¹ (sqrtAbs F)⁻¹⁻¹ := by
    refine Submodule.mem_inf.2 ⟨?_, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
    show ∀ (a₁ a₂ : Fˣ) (x : F) (g : GL (Fin 2) F), _
    intro a₁ a₂ x g
    have h₁ := (sqrtAbs F a₁).ne_zero
    have h₂ := (sqrtAbs F a₂).ne_zero
    simp only [Pi.one_apply, mul_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv,
      sqrt_div_eq]
    field_simp
  simpa only [mul_one] using mul_mem_modulusFunctions F hφ h1

/-- The constant `1` in `B(α^{-1/2}, α^{1/2})`. -/
def oneB : principalSeries F (sqrtAbs F)⁻¹ (sqrtAbs F) := ⟨1, one_mem_principalSeries F⟩

lemma principalSeriesRep_oneB (g : GL (Fin 2) F) :
    principalSeriesRep F _ _ g (oneB F) = oneB F := Subtype.ext rfl

/-- The line `ℂ · 1 ⊆ B(α^{-1/2}, α^{1/2})`, a subrepresentation. -/
def constLine : Subrepresentation (principalSeriesRep F (sqrtAbs F)⁻¹ (sqrtAbs F)) where
  toSubmodule := ℂ ∙ oneB F
  apply_mem_toSubmodule g v hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, principalSeriesRep_oneB]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

lemma constLine_apply (w : (constLine F).toSubmodule) (g : GL (Fin 2) F) :
    (w.1 : GL (Fin 2) F → ℂ) g = (w.1 : GL (Fin 2) F → ℂ) 1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 w.2
  rw [← hc]
  simp only [oneB, SetLike.mk_smul_mk, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

/-- Evaluation at the identity, `ℂ · 1 → ℂ`, intertwining `ρ(α^{-1/2}, α^{1/2})` and the trivial
representation. -/
def evalOne : Representation.IntertwiningMap (constLine F).toRepresentation
    (Representation.trivial ℂ (GL (Fin 2) F) ℂ) where
  toFun w := (w.1 : GL (Fin 2) F → ℂ) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' g := LinearMap.ext fun w => by
    show (w.1 : GL (Fin 2) F → ℂ) (1 * g) = (w.1 : GL (Fin 2) F → ℂ) 1
    rw [one_mul, constLine_apply]

/-- The trivial representation is a `π(α^{-1/2}, α^{1/2})`, the finite-dimensional
constituent at `μ₁μ₂⁻¹ = α⁻¹` (`χ = 1` in `χ ∘ det`). Catches `π(μ₁, μ₂)` taken to be the
infinite-dimensional constituent in the reducible case, and a wrong reducibility condition.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
theorem trivial_isPiRep :
    IsPiRep F (sqrtAbs F)⁻¹ (sqrtAbs F) (Representation.trivial ℂ (GL (Fin 2) F) ℂ) := by
  have hE : IsExceptionalPair F (sqrtAbs F)⁻¹ (sqrtAbs F) := Or.inr fun a => by
    rw [abs_eq_sq, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_assoc,
      mul_inv_cancel₀ (sqrtAbs F a).ne_zero, mul_one]
  refine ⟨fun h => (h hE).elim, fun _ => ⟨⟨trivial_complex_isIrreducible, constLine F,
    evalOne F, fun c => ⟨⟨c • oneB F, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩,
      show c * 1 = c from mul_one c⟩⟩, inferInstance⟩⟩

/-- Characterisation, easiest instance: off `μ₁μ₂⁻¹ = α^{±1}`, `ρ(μ₁, μ₂)` is itself a
`π(μ₁, μ₂)`. Catches the two cases of `π(μ₁, μ₂)` interchanged.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
theorem principalSeriesRep_isPiRep {μ₁ μ₂ : Fˣ →* ℂˣ} (h : ¬ IsExceptionalPair F μ₁ μ₂) :
    IsPiRep F μ₁ μ₂ (principalSeriesRep F μ₁ μ₂) :=
  ⟨fun _ => ⟨.refl _⟩, fun h' => (h h').elim⟩

/-- Non-instance: a one-dimensional representation is not a `σ(μ₁, μ₂)`. Catches the
infinite-dimensionality of special representations dropped.
Catalogue: nt-def-special-representation-of-gl-2-f. -/
theorem trivial_not_isSpecialRep (μ₁ μ₂ : Fˣ →* ℂˣ) :
    ¬ IsSpecialRep F μ₁ μ₂ (Representation.trivial ℂ (GL (Fin 2) F) ℂ) :=
  fun h => h.2.2 inferInstance

/-- Non-instance: the trivial representation is not special, although it is a constituent of
`ρ(α^{-1/2}, α^{1/2})` (`trivial_isPiRep`). Catalogue: nt-def-special-representation-of-gl-2-f. -/
theorem trivial_not_isSpecial : ¬ IsSpecial F (Representation.trivial ℂ (GL (Fin 2) F) ℂ) :=
  fun ⟨μ₁, μ₂, h⟩ => trivial_not_isSpecialRep F μ₁ μ₂ h

/-- `H₀ ⊆ H_F`: compact support, and right invariance under an open subgroup gives local
constancy (the membership term `sphericalCharacter` uses). -/
lemma sphericalHeckeAlgebra_le_heckeAlgebra : sphericalHeckeAlgebra F ≤ heckeAlgebra F :=
  fun _ ⟨⟨hc, _, hU, hf⟩, _, _⟩ => ⟨isLocallyConstant_of_rightInvariant F hU hf, hc⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma indK_mul_right {k : GL (Fin 2) F} (hk : k ∈ integers F) (g : GL (Fin 2) F) :
    indK F (g * k) = indK F g := by
  by_cases hg : g ∈ integers F
  · simp only [indK, Set.indicator, SetLike.mem_coe, mul_mem hg hk, ↓reduceIte, Pi.one_apply, hg]
  · have : g * k ∉ integers F := fun h => hg (by
      simpa only [mul_inv_cancel_right] using mul_mem h (inv_mem hk))
    simp only [indK, Set.indicator, SetLike.mem_coe, this, ↓reduceIte, hg]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma indK_mul_left {k : GL (Fin 2) F} (hk : k ∈ integers F) (g : GL (Fin 2) F) :
    indK F (k * g) = indK F g := by
  by_cases hg : g ∈ integers F
  · simp only [indK, Set.indicator, SetLike.mem_coe, mul_mem hk hg, ↓reduceIte, Pi.one_apply, hg]
  · have : k * g ∉ integers F := fun h => hg (by
      simpa only [inv_mul_cancel_left] using mul_mem (inv_mem hk) h)
    simp only [indK, Set.indicator, SetLike.mem_coe, this, ↓reduceIte, hg]

/-- The unit `1_{GL(2, 𝒪_F)}` of `H₀` lies in `H₀`. Catches `H₀` cut down to `0` or
requiring more than bi-invariance. Catalogue: nt-def-spherical-hecke-algebra-3. -/
theorem indK_mem_sphericalHeckeAlgebra : indK F ∈ sphericalHeckeAlgebra F :=
  ⟨⟨(indK_mem_heckeAlgebra F).2, integers F, isOpen_integers F,
    fun g _ hk => indK_mul_right F hk g⟩, fun _ hk g => indK_mul_left F hk g,
    fun _ hk g => indK_mul_right F hk g⟩

/-- Non-member: `g ↦ 1_K(g₀⁻¹ g)`, `g₀ = (a 0; 0 1)` with `|a| < 1`, the indicator of the coset
`g₀ GL(2, 𝒪_F)`, lies in `H_F` and is right- but not left-`GL(2, 𝒪_F)`-invariant
(`g₀⁻¹ (1 1; 0 1) g₀ = (1 a⁻¹; 0 1) ∉ GL(2, 𝒪_F)`), so it is not in `H₀`. Catches left invariance
dropped or replaced by right invariance, and `H₀` taken to be all of `H_F`.
Catalogue: nt-def-spherical-hecke-algebra-3. -/
theorem exists_mem_heckeAlgebra_not_mem_sphericalHeckeAlgebra :
    ∃ f ∈ heckeAlgebra F, (∀ g, ∀ k ∈ integers F, f (g * k) = f g) ∧
      f ∉ sphericalHeckeAlgebra F := by
  obtain ⟨a, ha, ha1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
  set g₀ := borelMk F (Units.mk0 a ha) 1 0
  set k := borelMk F 1 1 1
  set m := borelMk F 1 1 a⁻¹
  have hkm : k * g₀ = g₀ * m := by
    refine Units.ext ?_
    show !![(1 : F), 1; 0, 1] * !![a, 0; 0, 1] = !![a, 0; 0, 1] * !![(1 : F), a⁻¹; 0, 1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [one_mul, mul_zero, add_zero, mul_one, zero_add, zero_mul, ne_eq, ha,
      not_false_eq_true, mul_inv_cancel₀]
  have hk : k ∈ integers F := by
    have hkinv : k⁻¹ = borelMk F 1 1 (-1) := inv_eq_of_mul_eq_one_right (Units.ext (by
      show !![(1 : F), 1; 0, 1] * !![(1 : F), -1; 0, 1] = 1
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp only [mul_one, mul_zero, add_zero, mul_neg, neg_add_cancel, neg_zero, zero_add]))
    refine (mem_integers_iff F k).2 ⟨fun i j => ?_, fun i j => ?_⟩
    · change (!![(1 : F), 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, one_mem, zero_mem]
    · rw [hkinv]
      change (!![(1 : F), -1; 0, 1] : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one, neg_mem_iff, one_mem, zero_mem]
  have hm : m ∉ integers F := fun h => by
    have h01 := (mem_integers_iff F m).1 h |>.1 0 1
    change a⁻¹ ∈ 𝒪[F] at h01
    rw [Valuation.mem_integer_iff, map_inv₀,
      inv_le_one₀ (zero_lt_iff.2 ((valuation F).ne_zero_iff.2 ha))] at h01
    exact not_le.2 ha1 h01
  refine ⟨fun g => indK F (g₀⁻¹ * g), ⟨?_, ?_⟩, fun g k hk => ?_, fun ⟨_, hl, _⟩ => ?_⟩
  · exact (indK_mem_heckeAlgebra F).1.comp_continuous (continuous_const_mul _)
  · exact (indK_mem_heckeAlgebra F).2.comp_homeomorph (Homeomorph.mulLeft g₀⁻¹)
  · show indK F (g₀⁻¹ * (g * k)) = indK F (g₀⁻¹ * g)
    rw [← mul_assoc, indK_mul_right F hk]
  · have e := hl k hk g₀
    have e' : g₀⁻¹ * (k * g₀) = m := by rw [hkm, inv_mul_cancel_left]
    change indK F (g₀⁻¹ * (k * g₀)) = indK F (g₀⁻¹ * g₀) at e
    rw [e', inv_mul_cancel] at e
    simp only [indK, Set.indicator, SetLike.mem_coe, hm, ↓reduceIte, one_mem, Pi.one_apply,
      zero_ne_one] at e

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `W₀` of the line of constants is `1`. Catches the normalisation `W₀(1) = 1` weakened or
changed. Catalogue: nt-def-spherical-whittaker-function. -/
theorem sphericalWhittaker_span_one :
    sphericalWhittaker F (ℂ ∙ (1 : GL (Fin 2) F → ℂ)) = 1 := by
  have hex : ∃ W ∈ ℂ ∙ (1 : GL (Fin 2) F → ℂ),
      (∀ g, ∀ k ∈ integers F, W (g * k) = W g) ∧ W 1 = 1 :=
    ⟨1, Submodule.mem_span_singleton_self _, fun _ _ _ => rfl, rfl⟩
  rw [sphericalWhittaker, dif_pos hex]
  obtain ⟨hmem, -, h1⟩ := hex.choose_spec
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have : c = 1 := by simpa only [← hc, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using h1
  rw [← hc, this, one_smul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Degenerate case: `W₀ = 0` for the zero space. Catches a nonzero fallback.
Catalogue: nt-def-spherical-whittaker-function. -/
theorem sphericalWhittaker_bot : sphericalWhittaker F ⊥ = 0 := by
  rw [sphericalWhittaker, dif_neg]
  rintro ⟨W, hW, -, h1⟩
  rw [(Submodule.mem_bot ℂ).1 hW] at h1
  exact zero_ne_one h1

section Measure

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- `⟨φ₁, φ₂⟩` depends only on `φ₁φ₂` on `GL(2, 𝒪_F)`. Catches an integral over all of
`GL(2, F)`. Catalogue: nt-def-invariant-pairing-exhibiting-a-principal-series-as-the-contr. -/
theorem principalSeriesPairing_congr {μ₁ μ₂ : Fˣ →* ℂˣ} (φ₁ φ₁' : principalSeries F μ₁ μ₂)
    (φ₂ φ₂' : principalSeries F μ₁⁻¹ μ₂⁻¹)
    (h : ∀ k ∈ integers F, φ₁.1 k * φ₂.1 k = φ₁'.1 k * φ₂'.1 k) :
    principalSeriesPairing φ₁ φ₂ = principalSeriesPairing φ₁' φ₂' :=
  setIntegral_congr_fun (isOpen_integers F).measurableSet fun k hk => h k hk

/-- If `φ₁φ₂ = c` on `GL(2, 𝒪_F)` then `⟨φ₁, φ₂⟩ = c` (`vol(GL(2, 𝒪_F)) = 1`). Catches an
unnormalised measure, an integrand other than `φ₁(k)φ₂(k)` (e.g. `φ₁(k)φ₂(k⁻¹)`), and an
integral over `GL(2, F)`.
Catalogue: nt-def-invariant-pairing-exhibiting-a-principal-series-as-the-contr. -/
theorem principalSeriesPairing_eq_const {μ₁ μ₂ : Fˣ →* ℂˣ} (φ₁ : principalSeries F μ₁ μ₂)
    (φ₂ : principalSeries F μ₁⁻¹ μ₂⁻¹) (c : ℂ)
    (h : ∀ k ∈ integers F, φ₁.1 k * φ₂.1 k = c) :
    principalSeriesPairing φ₁ φ₂ = c := by
  rw [principalSeriesPairing,
    setIntegral_congr_fun (isOpen_integers F).measurableSet fun k hk => h k hk, setIntegral_const]
  simp only [Measure.real, haar_integers, ENNReal.toReal_one, one_smul]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Characterisation: if `π(f)x = c x` with `x ≠ 0` then `λ(f) = c`. Catches an eigenvalue read
off the wrong side or inverted. Catalogue: nt-con-spherical-character-of-the-hecke-algebra. -/
theorem sphericalCharacter_eq {π : HeckeRep F V} {x : V} (hx : x ≠ 0)
    (f : sphericalHeckeAlgebra F) {c : ℂ}
    (h : π.act ⟨f, sphericalHeckeAlgebra_le_heckeAlgebra F f.2⟩ x = c • x) :
    sphericalCharacter π x f = c := by
  have hex : x ≠ 0 ∧ ∃ c : ℂ, π.act ⟨f, sphericalHeckeAlgebra_le_heckeAlgebra F f.2⟩ x = c • x :=
    ⟨hx, c, h⟩
  rw [sphericalCharacter, dif_pos hex]
  exact smul_left_injective ℂ hx (hex.2.choose_spec.symm.trans h)

/-- Degenerate case: `λ = 0` at `x = 0`. Catches the guard `x ≠ 0` dropped (then `λ` at `0` is an
arbitrary choice). Catalogue: nt-con-spherical-character-of-the-hecke-algebra. -/
theorem sphericalCharacter_zero (π : HeckeRep F V) (f : sphericalHeckeAlgebra F) :
    sphericalCharacter π 0 f = 0 := by
  rw [sphericalCharacter, dif_neg fun h => h.1 rfl]

/-- For `π₀` on `ℂ` with `π₀(1_K) = 1` (e.g. `π₀(f) = ∫ f dg`), `λ(1_K) = 1` at `x = 1`.
Catches `λ` not read off `π(f)x`. Catalogue: nt-con-spherical-character-of-the-hecke-algebra. -/
theorem sphericalCharacter_indK (π₀ : HeckeRep F ℂ)
    (h₀ : π₀.act ⟨indK F, indK_mem_heckeAlgebra F⟩ = 1) :
    sphericalCharacter π₀ 1 ⟨indK F, indK_mem_sphericalHeckeAlgebra F⟩ = 1 :=
  sphericalCharacter_eq F one_ne_zero _ (by rw [h₀, one_smul, Module.End.one_apply])

end Measure

end IsNonarchimedeanLocalField.GLTwo.PrincipalSeriesSanity
