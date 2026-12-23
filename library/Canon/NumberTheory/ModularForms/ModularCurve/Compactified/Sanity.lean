import Canon.NumberTheory.ModularForms.ModularCurve.Compactified

open Matrix OnePoint AlgebraicGeometry CategoryTheory ModularCurve
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

attribute [local instance] ExtendedUpperHalfPlane.mulActionGLRat

noncomputable section

namespace ModularCurve.Sanity

/-- The action of `SL(2, ℤ)` on `ℍ*` is that of its image in `GL(2, ℚ)`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
lemma sl_smul_eq_gl_smul (γ : SL(2, ℤ)) (x : ExtendedUpperHalfPlane) :
    γ • x = mapGL ℚ γ • x := by
  rcases x with z | α
  · show (Sum.inl (mapGL ℝ γ • z) : ExtendedUpperHalfPlane) =
      Sum.inl (GeneralLinearGroup.map (algebraMap ℚ ℝ) (mapGL ℚ γ) • z)
    rw [Matrix.SpecialLinearGroup.map_mapGL]
  · rfl

/-- `∞` is a cusp of `SL(2, ℤ)`.
Catalogue: nt-def-cusp-of-a-modular-curve. -/
lemma isCusp_infty_SL2Z : IsCusp ∞ 𝒮ℒ := isCusp_SL2Z_iff'.2 ⟨1, by simp⟩

/-- Characterisation (Satake topology): as `Im z → ∞`, `z ∈ ℍ` tends to the cusp `∞` in
`ℍ ∪ {cusps of SL(2, ℤ)}`.
Catalogue: nt-def-cusp-of-a-modular-curve. -/
theorem tendsto_cusp_infty :
    Filter.Tendsto (β := ExtendedSpace 𝒮ℒ) Sum.inl (Filter.comap UpperHalfPlane.im Filter.atTop)
      (@nhds (ExtendedSpace 𝒮ℒ) _ (Sum.inr ⟨∞, isCusp_infty_SL2Z⟩)) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
  rintro s (⟨U, -, rfl⟩ | ⟨c, t, -, rfl⟩) hs
  · obtain ⟨z, -, hz⟩ := hs
    exact absurd hz Sum.inl_ne_inr
  · rcases hs with hs | ⟨z, -, hz⟩
    · obtain rfl := Sum.inr_injective hs
      exact Filter.mem_comap.2 ⟨Set.Ioi t, Filter.Ioi_mem_atTop t, fun z hz => Or.inr ⟨z, hz, rfl⟩⟩
    · exact absurd hz Sum.inl_ne_inr

/-- Non-instance: a cusp of `𝒢\ℍ‾` is an added point, never the class of a point of `ℍ`.
Catalogue: nt-def-cusp-of-a-modular-curve. -/
theorem cusp_ne_mk_inl (𝒢 : Subgroup (GL (Fin 2) ℝ)) (c : CuspOrbits 𝒢) (z : ℍ) :
    Compactification.cusp 𝒢 c ≠
      (Quotient.mk _ (Sum.inl z : ExtendedSpace 𝒢) : Compactification 𝒢) := by
  induction c using Quotient.inductionOn with
  | h c =>
    intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    change (Sum.inl (g • z) : ExtendedSpace 𝒢) = Sum.inr c at hg
    exact Sum.inl_ne_inr hg

/-- Degenerate case `𝒢 = ⊥`: the trivial group has no parabolic element, hence no cusps, so every
point of `⊥\ℍ‾` is the class of a point of `ℍ` (nothing is added).
Catalogue: nt-def-cusp-of-a-modular-curve. -/
theorem compactification_bot_mem_range (x : Compactification ⊥) :
    ∃ z : ℍ, x = (Quotient.mk _ (Sum.inl z : ExtendedSpace ⊥) : Compactification ⊥) := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with z | ⟨c, hc⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨g, hg, hpar, -⟩ := hc
      rw [Subgroup.mem_bot] at hg
      subst hg
      exact (hpar.1 ⟨1, by simp⟩).elim

/-- Characterisation (a single cusp): every point of `X̄ = SL(2, ℤ)\ℍ*` not in `X = SL(2, ℤ)\ℍ`
is `∞`.
Catalogue: nt-def-compactified-modular-curve. -/
theorem XOne.eq_infty_of_not_mem (x : XOne)
    (hx : x ∉ Set.range fun z : ℍ =>
      CompactCurve.mk ⊤ (ExtendedUpperHalfPlane.ofUpperHalfPlane z)) :
    x = XOne.infty := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with z | α
    · exact (hx ⟨z, rfl⟩).elim
    · obtain ⟨g, hg⟩ := OnePoint.exists_mem_SL2 ℤ α
      exact Quotient.sound ⟨⟨g, Subgroup.mem_top g⟩, congrArg ExtendedUpperHalfPlane.cusp hg⟩

/-- Non-instance: the cusp `∞` is not a point of `X = SL(2, ℤ)\ℍ`.
Catalogue: nt-def-compactified-modular-curve. -/
theorem XOne.infty_not_mem :
    XOne.infty ∉ Set.range fun z : ℍ =>
      CompactCurve.mk ⊤ (ExtendedUpperHalfPlane.ofUpperHalfPlane z) := by
  rintro ⟨z, hz⟩
  obtain ⟨g, hg⟩ := Quotient.exact hz
  change (Sum.inr ((g : SL(2, ℤ)) • ∞) : ExtendedUpperHalfPlane) = Sum.inl z at hg
  exact Sum.inr_ne_inl hg

/-- `diag(-1, 1)`, read in `GL(2, ℝ)`, is Mathlib's `UpperHalfPlane.J`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
lemma complexConjugationMatrix_map :
    GeneralLinearGroup.map (algebraMap ℚ ℝ) complexConjugationMatrix = UpperHalfPlane.J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexConjugationMatrix, UpperHalfPlane.J]

/-- `diag(-1, 1)² = 1`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
lemma complexConjugationMatrix_mul_self :
    complexConjugationMatrix * complexConjugationMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexConjugationMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Test (the source's formula): complex conjugation sends the class of `τ` to that of `-τ̄`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
theorem complexConjugation_mk (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹) (z : ℍ) :
    ∃ w : ℍ, (w : ℂ) = -conj (z : ℂ) ∧ complexConjugation Γ hΓ
      (CompactCurve.mk Γ (.ofUpperHalfPlane z)) = CompactCurve.mk Γ (.ofUpperHalfPlane w) := by
  refine ⟨UpperHalfPlane.J • z, UpperHalfPlane.coe_J_smul z, ?_⟩
  show CompactCurve.mk Γ
    (Sum.inl (GeneralLinearGroup.map (algebraMap ℚ ℝ) complexConjugationMatrix • z)) = _
  rw [complexConjugationMatrix_map]

/-- Characterisation: complex conjugation on `X_Γ` is an involution.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
theorem complexConjugation_involutive (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹) (x : CompactCurve Γ) :
    complexConjugation Γ hΓ (complexConjugation Γ hΓ x) = x := by
  induction x using Quotient.inductionOn with
  | h x =>
    show CompactCurve.mk Γ (complexConjugationMatrix • complexConjugationMatrix • x) = _
    rw [← mul_smul, complexConjugationMatrix_mul_self, one_smul]

/-- Agreement: `SL(2, ℤ)` is normalised by `diag(-1, 1)`, `(a b; c d) ↦ (a -b; -c d)`, so complex
conjugation is defined on `X(1)`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
theorem complexConjugation_hyp_top : ∀ γ ∈ (⊤ : Subgroup SL(2, ℤ)), ∃ γ' ∈ (⊤ : Subgroup SL(2, ℤ)),
    mapGL ℚ γ' = complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹ := by
  intro γ _
  obtain ⟨γ', hγ'⟩ : ∃ γ' : SL(2, ℤ),
      (γ' : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] :=
    ⟨⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
      have h := γ.det_coe
      rw [det_fin_two] at h
      rw [det_fin_two_of]
      linear_combination h⟩, rfl⟩
  refine ⟨γ', Subgroup.mem_top _, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexConjugationMatrix, Matrix.mul_apply, Fin.sum_univ_two, hγ']

/-- Complex conjugation acts on `H₁(X_Γ(ℂ), ℤ)` as an involution (functoriality of `H₁`).
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
lemma complexConjugationH1_involutive (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹)
    (hc : Continuous (complexConjugation Γ hΓ)) (x : CompactCurve.integralH1 Γ) :
    complexConjugationH1 Γ hΓ hc (complexConjugationH1 Γ hΓ hc x) = x := by
  have h : (TopCat.ofHom ⟨_, hc⟩ ≫ TopCat.ofHom ⟨_, hc⟩ :
      TopCat.of (CompactCurve Γ) ⟶ TopCat.of (CompactCurve Γ)) = 𝟙 _ := by
    ext y
    exact complexConjugation_involutive Γ hΓ y
  have h' := congrArg (fun g => g.hom x) (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).congr_map h)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  exact h'.trans (by erw [CategoryTheory.Functor.map_id]; rfl)

/-- Characterisation (`Λ^±` span `Λ` up to `2`): for `x ∈ Λ = H₁(X_Γ(ℂ), ℤ)`, `x + c_* x ∈ Λ⁺` and
`x - c_* x ∈ Λ⁻`, so `2Λ ⊆ Λ⁺ + Λ⁻`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
theorem eigenlattice_add_sub (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹)
    (hc : Continuous (complexConjugation Γ hΓ)) (x : CompactCurve.integralH1 Γ) :
    x + complexConjugationH1 Γ hΓ hc x ∈ eigenlatticePlus Γ hΓ hc ∧
      x - complexConjugationH1 Γ hΓ hc x ∈ eigenlatticeMinus Γ hΓ hc := by
  simp only [eigenlatticePlus, eigenlatticeMinus, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_add, map_sub,
    complexConjugationH1_involutive]
  constructor <;> abel

/-- Characterisation (`Λ⁺ ∩ Λ⁻` is `2`-torsion): if `c_* x = x` and `c_* x = -x` then `2x = 0`.
Catalogue: nt-def-complex-conjugation-on-a-modular-curve. -/
theorem two_smul_eq_zero_of_mem_eigenlattice (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      complexConjugationMatrix * mapGL ℚ γ * complexConjugationMatrix⁻¹)
    (hc : Continuous (complexConjugation Γ hΓ)) (x : CompactCurve.integralH1 Γ)
    (hp : x ∈ eigenlatticePlus Γ hΓ hc) (hm : x ∈ eigenlatticeMinus Γ hΓ hc) :
    (2 : ℤ) • x = 0 := by
  simp only [eigenlatticePlus, eigenlatticeMinus, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.id_apply] at hp hm
  calc (2 : ℤ) • x
      = (complexConjugationH1 Γ hΓ hc x + x) - (complexConjugationH1 Γ hΓ hc x - x) := by
        rw [two_zsmul]; abel
    _ = 0 := by rw [hm, hp, sub_zero]

/-- `w_1 = (0 -1; 1 0)` is the image of `S ∈ SL(2, ℤ)`.
Catalogue: nt-def-atkin-lehner-involution. -/
lemma atkinLehnerMatrix_one : ModularForm.atkinLehnerMatrix 1 = mapGL ℚ ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularForm.atkinLehnerMatrix, ModularGroup.coe_S]

/-- Agreement: `SL(2, ℤ)` is normalised by `w_1`, so `w_1` is defined on `X(1)`.
Catalogue: nt-def-atkin-lehner-involution. -/
theorem atkinLehner_hyp_one_top : ∀ γ ∈ (⊤ : Subgroup SL(2, ℤ)), ∃ γ' ∈ (⊤ : Subgroup SL(2, ℤ)),
    mapGL ℚ γ' =
      ModularForm.atkinLehnerMatrix 1 * mapGL ℚ γ * (ModularForm.atkinLehnerMatrix 1)⁻¹ :=
  fun γ _ => ⟨ModularGroup.S * γ * ModularGroup.S⁻¹, Subgroup.mem_top _, by
    rw [atkinLehnerMatrix_one, map_mul, map_mul, map_inv]⟩

/-- Degenerate case `N = 1`: `w_1(τ) = -1/τ` is `S ∈ SL(2, ℤ)`, so it acts trivially on `X(1)`.
Catalogue: nt-def-atkin-lehner-involution. -/
theorem atkinLehner_one_top (x : XOne) : atkinLehner 1 ⊤ atkinLehner_hyp_one_top x = x := by
  induction x using Quotient.inductionOn with
  | h x =>
    refine Quotient.sound ⟨⟨ModularGroup.S, Subgroup.mem_top _⟩, ?_⟩
    show ModularGroup.S • x = ModularForm.atkinLehnerMatrix 1 • x
    rw [sl_smul_eq_gl_smul, atkinLehnerMatrix_one]

/-- Test (`w_N(τ) = -1/(Nτ)` on cusps): `w_N` sends the cusp `1` to the cusp `-1/N`.
Catalogue: nt-def-atkin-lehner-involution. -/
theorem atkinLehner_cusp_one (N : ℕ+) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, mapGL ℚ γ' =
      ModularForm.atkinLehnerMatrix N * mapGL ℚ γ * (ModularForm.atkinLehnerMatrix N)⁻¹) :
    atkinLehner N Γ hΓ (CompactCurve.mk Γ (ExtendedUpperHalfPlane.cusp ((1 : ℚ) : OnePoint ℚ))) =
      CompactCurve.mk Γ (ExtendedUpperHalfPlane.cusp ((-1 / ((N : ℕ) : ℚ) : ℚ) : OnePoint ℚ)) := by
  have h : ModularForm.atkinLehnerMatrix N • ((1 : ℚ) : OnePoint ℚ) =
      ((-1 / ((N : ℕ) : ℚ) : ℚ) : OnePoint ℚ) := by
    rw [OnePoint.smul_some_eq_ite]
    simp [ModularForm.atkinLehnerMatrix]
  show CompactCurve.mk Γ
    (ExtendedUpperHalfPlane.cusp (ModularForm.atkinLehnerMatrix N • ((1 : ℚ) : OnePoint ℚ))) = _
  rw [h]

/-- `(Spec ℂ)^an` over `Spec ℂ` is one point (only `ℂ`-morphisms are counted).
Catalogue: nt-con-analytification-y-an-of-a-pro-scheme-and-extension-to-pro-sc. -/
theorem Analytification.card_spec_complex :
    Nat.card (Analytification (Over.mk (𝟙 (Spec (.of ℂ)))) (𝟙 _)) = 1 :=
  Nat.card_eq_one_iff_exists.2
    ⟨⟨𝟙 _, Category.comp_id _⟩, fun x => Subtype.ext (by simpa using x.2)⟩

/-- Degenerate case: the empty scheme has empty analytification.
Catalogue: nt-con-analytification-y-an-of-a-pro-scheme-and-extension-to-pro-sc. -/
theorem Analytification.isEmpty_empty {S : Scheme.{0}} (s : Spec (.of ℂ) ⟶ S) :
    IsEmpty (Analytification (Over.mk (Scheme.emptyTo S)) s) :=
  ⟨fun x => (inferInstance : IsEmpty (∅ : Scheme.{0})).false
    (x.1.base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ))⟩

/-- At the `ℂ`-point `Spec φ` of `Spec R`, a global function `f ∈ R` takes the value `φ f`.
Catalogue: nt-con-analytification-y-an-of-a-pro-scheme-and-extension-to-pro-sc. -/
lemma Analytification.value_spec_map {R : CommRingCat.{0}} (φ : R ⟶ CommRingCat.of ℂ) (e)
    (f : R) :
    Analytification.value (Spec.map φ) (U := ⊤) e ((Scheme.ΓSpecIso R).inv f) = φ f := by
  have h : (Spec.map φ).appLE ⊤ ⊤ e = (Spec.map φ).appTop := (Spec.map φ).appLE_eq_app
  simp only [Analytification.value, h]
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso _).hom) f = φ f
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- The same, for an arbitrary `ℂ`-point `x = Spec (Spec.preimage x)` of `Spec R`.
Catalogue: nt-con-analytification-y-an-of-a-pro-scheme-and-extension-to-pro-sc. -/
lemma Analytification.value_eq_preimage {R : CommRingCat.{0}} (x : Spec (.of ℂ) ⟶ Spec R) (e)
    (f : R) :
    Analytification.value x (U := ⊤) e ((Scheme.ΓSpecIso R).inv f) = Spec.preimage x f := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = x := ⟨_, Spec.map_preimage x⟩
  rw [Analytification.value_spec_map, Spec.preimage_map]

/-- Characterisation (the topology is the analytic one, not indiscrete): `(𝔸¹_ℂ)^an` is Hausdorff;
the coordinate `x ↦ X(x)` is continuous and injective into `ℂ`.
Catalogue: nt-con-analytification-y-an-of-a-pro-scheme-and-extension-to-pro-sc. -/
theorem Analytification.t2Space_affineLine :
    T2Space (Analytification (Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (Polynomial ℂ))))) (𝟙 (Spec (.of ℂ)))) := by
  set ι := CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))
  let X₀ := (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X
  have hx (x : Analytification (Over.mk (Spec.map ι)) (𝟙 (Spec (.of ℂ)))) :
      ι ≫ Spec.preimage x.1 = 𝟙 _ := Spec.map_injective (by simpa using x.2)
  refine T2Space.of_injective_continuous (f := fun x =>
    Analytification.value (U := ⊤) x.1 le_top X₀) ?_ ?_
  · intro x y hxy
    simp only [X₀] at hxy
    erw [Analytification.value_eq_preimage, Analytification.value_eq_preimage] at hxy
    refine Subtype.ext (by
      rw [← Spec.map_preimage x.1, ← Spec.map_preimage y.1]
      congr 1
      ext1
      refine Polynomial.ringHom_ext (fun a => ?_) hxy
      have h₁ := congrArg (fun g => g.hom a) (hx x)
      have h₂ := congrArg (fun g => g.hom a) (hx y)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply,
        ι, CommRingCat.hom_ofHom, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at h₁ h₂
      rw [h₁, h₂])
  · refine continuous_def.2 fun V hV => TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨⊤, X₀, V, hV, Set.ext fun x => ⟨fun h => ⟨le_top, h⟩, fun ⟨_, h⟩ => h⟩⟩

end ModularCurve.Sanity
