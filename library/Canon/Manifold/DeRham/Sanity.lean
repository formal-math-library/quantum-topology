import Canon.Manifold.DeRham
import Canon.Gauge.TwistedCohomology.Sanity

/-!
# Tests for `Manifold.deRhamCohomology`

The smooth forms with the exterior derivative make a cochain complex, the exact forms are closed,
and two closed forms of positive degree have the same class exactly when they differ by the
derivative of a smooth form; in degree zero the cohomology is the space of the smooth functions
with zero derivative. The cohomology is the cohomology of the covariant derivative complex of
the trivial connection with real coefficients (`Gauge.Connection.twistedCohomology`). On a
connected manifold the cohomology of degree zero is the real line; the cohomology vanishes above
the dimension of the manifold; on the real line it vanishes in degree one; on the flat torus of
dimension `d` the cohomology of degree one has dimension `d`, so that it does not vanish on
the circle.
-/

namespace Manifold.deRhamCohomology

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The elements of `Ω^q(M)` are the smooth forms of degree `q`. -/
theorem mem_smoothForms_iff {q : ℕ} (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    η ∈ smoothForms I M q ↔ IsSmoothForm I η :=
  Iff.rfl

/-- The linear map `d` is the exterior derivative of forms. -/
theorem extDerivLinear_apply {q : ℕ} (η : smoothForms I M q) :
    extDerivLinear I M q η = extDeriv I η.1 :=
  rfl

/-- The forms with the exterior derivative make a cochain complex: the derivative of a smooth
form is a smooth form, and two consecutive maps compose to zero. -/
theorem extDerivLinear_extDerivLinear {q : ℕ} (η : smoothForms I M q) :
    ∃ h : extDerivLinear I M q η ∈ smoothForms I M (q + 1),
      extDerivLinear I M (q + 1) ⟨_, h⟩ = 0 :=
  ⟨η.2.extDeriv, extDeriv_extDeriv η.2⟩

/-- The exact forms are closed forms: all of them are divided out in the cohomology, which is
the quotient of the kernel of `d` by the image of `d`. -/
theorem exactForms_le_ker {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : η ∈ exactForms I M (q + 1)) :
    ∃ h : η ∈ smoothForms I M (q + 1),
      (⟨η, h⟩ : smoothForms I M (q + 1)) ∈ LinearMap.ker (extDerivLinear I M (q + 1)) := by
  obtain ⟨ζ, rfl⟩ := hη
  exact ⟨ζ.2.extDeriv, LinearMap.mem_ker.mpr (extDeriv_extDeriv ζ.2)⟩

/-- A form of positive degree is exact when it is the derivative of a smooth form. -/
theorem mem_exactForms_succ_iff {q : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    η ∈ exactForms I M (q + 1) ↔
      ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I ζ ∧ extDeriv I ζ = η := by
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ.1, ζ.2, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨ζ, hζ⟩, rfl⟩

/-- In degree zero nothing is divided out. -/
theorem comap_exactForms_zero :
    (exactForms I M 0).comap ((smoothForms I M 0).subtype ∘ₗ
      (LinearMap.ker (extDerivLinear I M 0)).subtype) = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  have h0 : (η : smoothForms I M 0).1 = 0 := (Submodule.mem_bot ℝ).mp hη
  exact (Submodule.mem_bot ℝ).mpr (Subtype.ext (Subtype.ext h0))

/-- The cohomology of degree zero is the space of the closed forms of degree zero. -/
theorem nonempty_zero_equiv_ker :
    Nonempty (deRhamCohomology I M 0 ≃ₗ[ℝ] LinearMap.ker (extDerivLinear I M 0)) :=
  ⟨Submodule.quotEquivOfEqBot _ (comap_exactForms_zero I M)⟩

/-- Two closed forms of degree `q + 1` have the same class in the cohomology exactly when their
difference is the derivative of a smooth form of degree `q`. -/
theorem mk_eq_mk_iff (q : ℕ) (η η' : LinearMap.ker (extDerivLinear I M (q + 1))) :
    (Submodule.Quotient.mk η : deRhamCohomology I M (q + 1)) = Submodule.Quotient.mk η' ↔
      ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ,
        IsSmoothForm I ζ ∧ extDeriv I ζ = η.1.1 - η'.1.1 := by
  rw [Submodule.Quotient.eq]
  exact mem_exactForms_succ_iff I M _

/-- Every class of the cohomology is the class of a closed form. -/
theorem exists_mk_eq (q : ℕ) (c : deRhamCohomology I M q) :
    ∃ η : LinearMap.ker (extDerivLinear I M q), Submodule.Quotient.mk η = c :=
  Submodule.Quotient.mk_surjective _ c

/-- The cohomology of degree `q + 1` vanishes exactly when every closed form of degree `q + 1`
is the derivative of a smooth form of degree `q`. -/
theorem subsingleton_succ_iff (q : ℕ) :
    Subsingleton (deRhamCohomology I M (q + 1)) ↔
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ, IsSmoothForm I η →
        extDeriv I η = 0 →
        ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I ζ ∧ extDeriv I ζ = η := by
  constructor
  · intro h η hη hd
    have hker : (⟨η, hη⟩ : smoothForms I M (q + 1)) ∈ LinearMap.ker (extDerivLinear I M (q + 1)) :=
      LinearMap.mem_ker.mpr hd
    obtain ⟨ζ, hζ, e⟩ := (mk_eq_mk_iff I M q ⟨_, hker⟩ 0).mp (h.elim _ _)
    exact ⟨ζ, hζ, e.trans (sub_zero η)⟩
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨η, rfl⟩ := exists_mk_eq I M (q + 1) a
    obtain ⟨η', rfl⟩ := exists_mk_eq I M (q + 1) b
    refine (mk_eq_mk_iff I M q η η').mpr (h _ (η.1.2.sub η'.1.2) ?_)
    have h1 : extDeriv I η.1.1 = 0 := LinearMap.mem_ker.mp η.2
    have h2 : extDeriv I η'.1.1 = 0 := LinearMap.mem_ker.mp η'.2
    have h3 := extDeriv_add η.1.2 (η'.1.2.const_smul (-1))
    rw [extDeriv_smul, h1, h2, smul_zero, add_zero] at h3
    rw [sub_eq_add_neg, ← neg_one_smul ℝ η'.1.1]
    exact h3

/-! ### The covariant derivative complex of the trivial connection -/

/-- Every real number lies in the span of the Lie algebra of the group of all real numbers. -/
theorem span_lieAlgebra_top :
    Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) = ⊤ :=
  eq_top_iff.mpr fun X _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top X)

/-- The smooth real forms are the smooth forms with values in the Lie algebra of the group of
all real numbers. -/
theorem lieAlgebraForms_top (q : ℕ) :
    Gauge.lieAlgebraForms I M (⊤ : Submonoid ℝ) q = smoothForms I M q := by
  ext η
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun x v => by rw [span_lieAlgebra_top]; trivial⟩

/-- The exact forms are the coboundaries of the covariant derivative complex of the trivial
connection with real coefficients. -/
theorem coboundaries_trivial (q : ℕ) :
    (Gauge.Connection.trivial I M (⊤ : Submonoid ℝ)).coboundaries q = exactForms I M q := by
  cases q with
  | zero => rfl
  | succ q =>
    ext η
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨⟨ζ.1, ζ.2.1⟩, (Gauge.TwistedCohomologySanity.covariantExtDeriv_trivial ζ.1).symm⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨⟨ζ.1, (lieAlgebraForms_top I M q).symm ▸ ζ.2⟩,
        Gauge.TwistedCohomologySanity.covariantExtDeriv_trivial ζ.1⟩

/-- The closed real forms are the closed forms of the covariant derivative complex of the
trivial connection with real coefficients, with the same underlying forms. -/
noncomputable def kerEquiv (q : ℕ) :
    LinearMap.ker (extDerivLinear I M q) ≃ₗ[ℝ]
      LinearMap.ker ((Gauge.Connection.trivial I M (⊤ : Submonoid ℝ)).covariantExtDerivLinear q)
    where
  toFun η := ⟨⟨η.1.1, (lieAlgebraForms_top I M q).symm ▸ η.1.2⟩, LinearMap.mem_ker.mpr
    ((Gauge.TwistedCohomologySanity.covariantExtDeriv_trivial η.1.1).trans
      (LinearMap.mem_ker.mp η.2))⟩
  invFun η := ⟨⟨η.1.1, η.1.2.1⟩, LinearMap.mem_ker.mpr
    ((Gauge.TwistedCohomologySanity.covariantExtDeriv_trivial η.1.1).symm.trans
      (LinearMap.mem_ker.mp η.2))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The de Rham cohomology is the cohomology of the covariant derivative complex of the trivial
connection on the trivial bundle with group the multiplicative group of all real numbers, whose
Lie algebra is the real line: the class of a closed form goes to the class of the same form. -/
noncomputable def equivTwistedCohomology (q : ℕ) :
    deRhamCohomology I M q ≃ₗ[ℝ]
      (Gauge.Connection.trivial I M (⊤ : Submonoid ℝ)).twistedCohomology q :=
  Submodule.Quotient.equiv _ _ (kerEquiv I M q) <| by
    ext η
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact (coboundaries_trivial I M q).symm ▸ hζ
    · intro hη
      exact ⟨(kerEquiv I M q).symm η, (coboundaries_trivial I M q) ▸ hη,
        (kerEquiv I M q).apply_symm_apply η⟩

/-- The equivalence with the cohomology of the trivial connection sends the class of a closed
form to the class of the same form. -/
theorem equivTwistedCohomology_mk (q : ℕ) (η : LinearMap.ker (extDerivLinear I M q)) :
    equivTwistedCohomology I M q (Submodule.Quotient.mk η) =
      Submodule.Quotient.mk (kerEquiv I M q η) :=
  rfl

/-! ### Values -/

/-- On a connected manifold the cohomology of degree zero is the real line: the closed functions
are the constants. -/
theorem nonempty_zero_equiv_real [ConnectedSpace M] :
    Nonempty (deRhamCohomology I M 0 ≃ₗ[ℝ] ℝ) := by
  obtain ⟨e⟩ := Gauge.TwistedCohomologySanity.twistedCohomology_zero_trivial (I := I) (M := M)
    (G := (⊤ : Submonoid ℝ))
  exact ⟨(equivTwistedCohomology I M 0).trans
    (e.trans ((LinearEquiv.ofEq _ _ span_lieAlgebra_top).trans Submodule.topEquiv))⟩

/-- The cohomology vanishes in every degree above the dimension of the manifold. -/
theorem subsingleton_of_finrank_lt [FiniteDimensional ℝ E] {q : ℕ}
    (hq : Module.finrank ℝ E < q) : Subsingleton (deRhamCohomology I M q) :=
  have := Gauge.TwistedCohomologySanity.subsingleton_of_finrank_lt
    (Gauge.Connection.trivial I M (⊤ : Submonoid ℝ)) hq
  (equivTwistedCohomology I M q).injective.subsingleton

end General

/-- The cohomology of degree zero of the real line has dimension one. -/
theorem finrank_zero_real_line :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 0) = 1 := by
  obtain ⟨e⟩ := nonempty_zero_equiv_real 𝓘(ℝ, ℝ) ℝ
  rw [e.finrank_eq, Module.finrank_self]

/-- The cohomology of degree one of the real line vanishes: every one-form `g dt` is the
derivative of a function. -/
theorem subsingleton_one_real_line : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) :=
  have := Gauge.TwistedCohomologySanity.subsingleton_one_trivial_real_line
  (equivTwistedCohomology 𝓘(ℝ, ℝ) ℝ 1).injective.subsingleton

/-- The cohomology of degree two of the real line vanishes. -/
theorem subsingleton_two_real_line : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 2) :=
  subsingleton_of_finrank_lt 𝓘(ℝ, ℝ) ℝ (by simp)

/-- On the flat torus of dimension `d` the cohomology of degree one has dimension `d`, the first
Betti number of the torus. -/
theorem finrank_one_flatTorus (d : ℕ) :
    Module.finrank ℝ (deRhamCohomology (𝓡 d) (FlatTorus d) 1) = d := by
  rw [(equivTwistedCohomology (𝓡 d) (FlatTorus d) 1).finrank_eq,
    Gauge.finrank_twistedCohomology_one_trivial_flatTorus, span_lieAlgebra_top, finrank_top,
    Module.finrank_self, mul_one]

/-- On the circle, the flat torus of dimension one, the cohomology of degree one does not
vanish: the form `dx` is closed and is not the derivative of a function. -/
theorem not_subsingleton_one_circle :
    ¬ Subsingleton (deRhamCohomology (𝓡 1) (FlatTorus 1) 1) := by
  intro h
  have h1 := finrank_one_flatTorus 1
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

end Manifold.deRhamCohomology
