import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.LocalProperties.Reduced

universe u

open CategoryTheory AlgebraicGeometry Polynomial Order

namespace NT.Witnesses.AlgebraicGeometry.Variety.RationallyConnected

variable (k : Type u) [Field k]

/-- The affine line `Spec k[t]`. -/
noncomputable abbrev line : Scheme.{u} := Spec (.of k[X])

/-- Its structure morphism to `Spec k`. -/
noncomputable abbrev lineHom : line k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

instance : Nonempty (⊤ : (line k).Opens) := ⟨⟨(⊥ : PrimeSpectrum k[X]), trivial⟩⟩

/-- Global sections of the line. -/
abbrev A : Type u := Γ(line k, ⊤)

/-- `k[t] ≃ Γ(Spec k[t], ⊤)`. -/
noncomputable def ψ : k[X] ≃+* A k :=
  (Scheme.ΓSpecIso (.of k[X])).symm.commRingCatIsoToRingEquiv

theorem topologicalKrullDim_line : topologicalKrullDim (line k) = 1 := by
  change topologicalKrullDim (PrimeSpectrum k[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  rfl

instance : IsPrincipalIdealRing (A k) :=
  IsPrincipalIdealRing.of_surjective (ψ k).toRingHom (ψ k).surjective

instance : IsFractionRing (A k) (line k).functionField :=
  functionField_isFractionRing_of_isAffineOpen (X := line k) ⊤ (isAffineOpen_top _)

/-- The function field `k(t)`. -/
abbrev K : Type u := (line k).functionField

/-- `k → Γ(Spec k[t], ⊤)` through the structure morphism. -/
noncomputable instance algA : Algebra k (A k) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop).hom.toAlgebra

/-- `k → k(t)` as `FanoData` reads it. -/
noncomputable instance algK : Algebra k (K k) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop ≫
    (line k).germToFunctionField ⊤).hom.toAlgebra

instance : IsScalarTower k (A k) (K k) := IsScalarTower.of_algebraMap_eq' rfl

theorem ψ_C (c : k) : ψ k (C c) = algebraMap k (A k) c := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k k[X]))
  have h' : (Scheme.ΓSpecIso (.of k)).inv ≫ (lineHom k).appTop =
      CommRingCat.ofHom (algebraMap k k[X]) ≫ (Scheme.ΓSpecIso (.of k[X])).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change (Scheme.ΓSpecIso (.of k[X])).inv (C c) = _
  rw [RingHom.algebraMap_toAlgebra, h']
  rfl

theorem ψ_symm_algebraMap (c : k) : (ψ k).symm (algebraMap k (A k) c) = C c := by
  rw [← ψ_C, RingEquiv.symm_apply_apply]

/-- `d/dt` on `Γ(Spec k[t], ⊤)`, valued in `k(t)`. -/
noncomputable def δ : Derivation k (A k) (K k) :=
  Derivation.mk'
    { toFun a := algebraMap (A k) (K k) (ψ k (derivative ((ψ k).symm a)))
      map_add' a b := by simp
      map_smul' c a := by
        simp only [Algebra.smul_def, map_mul, ψ_symm_algebraMap, derivative_C_mul, ψ_C,
          RingHom.id_apply, ← IsScalarTower.algebraMap_apply] }
    (fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, derivative_mul, map_add,
        Algebra.smul_def, RingEquiv.apply_symm_apply]
      ring)

theorem δ_apply (a : A k) :
    δ k a = algebraMap (A k) (K k) (ψ k (derivative ((ψ k).symm a))) := rfl

instance : Algebra.FormallyEtale (A k) (K k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (A k))

/-- `Ω_{k(t)/k} → k(t)`, `dg ↦ dg/dt`. -/
noncomputable def Λ₁ : Ω[K k⁄k] →ₗ[K k] K k :=
  ((δ k).liftKaehlerDifferential.liftBaseChange (K k)) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (A k) (K k)).symm.toLinearMap

/-- `d/dt` on `k(t)`. -/
noncomputable def Δ : Derivation k (K k) (K k) :=
  (Λ₁ k).compDer (KaehlerDifferential.D k (K k))

theorem Δ_apply (g : K k) : Δ k g = Λ₁ k (KaehlerDifferential.D k (K k) g) := rfl

theorem Δ_algebraMap (a : A k) : Δ k (algebraMap (A k) (K k) a) = δ k a := by
  rw [Δ_apply, Λ₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

/-- The coordinate `t ∈ k(t)`. -/
noncomputable def t : K k := algebraMap (A k) (K k) (ψ k X)

theorem Δ_t : Δ k (t k) = 1 := by
  rw [t, Δ_algebraMap, δ_apply, RingEquiv.symm_apply_apply, derivative_X, map_one, map_one]

/-- `⋀¹ Ω_{k(t)/k} → k(t)`, `dg ↦ dg/dt`. -/
noncomputable def Λ : ⋀[K k]^1 (Ω[K k⁄k]) →ₗ[K k] K k :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton (K k) (Ω[K k⁄k]) (K k) (0 : Fin 1) (Λ₁ k))

theorem Λ_ιMulti (v : Fin 1 → Ω[K k⁄k]) :
    Λ k (exteriorPower.ιMulti (K k) 1 v) = Λ₁ k (v 0) := by
  rw [Λ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The local ring `𝒪_{X,x}` inside `k(t)`. -/
noncomputable abbrev O (x : line k) : Subring (K k) :=
  (algebraMap ((line k).presheaf.stalk x) (K k)).range

/-- The prime of `Γ(Spec k[t], ⊤)` at `x`. -/
noncomputable abbrev P (x : line k) : Ideal (A k) :=
  ((isAffineOpen_top (line k)).primeIdealOf ⟨x, trivial⟩).asIdeal

noncomputable instance (x : line k) : Algebra (A k) ((line k).presheaf.stalk x) :=
  TopCat.Presheaf.algebra_section_stalk (line k).presheaf (U := ⊤) ⟨x, trivial⟩

instance (x : line k) : IsLocalization.AtPrime ((line k).presheaf.stalk x) (P k x) :=
  (isAffineOpen_top (line k)).isLocalization_stalk ⟨x, trivial⟩

instance (x : line k) : IsScalarTower (A k) ((line k).presheaf.stalk x) (K k) :=
  functionField_isScalarTower (line k) ⊤ ⟨x, trivial⟩

theorem algebraMap_mem_O (x : line k) (a : A k) : algebraMap (A k) (K k) a ∈ O k x :=
  ⟨algebraMap (A k) _ a, (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩

theorem Δ_mem_O (x : line k) (y : (line k).presheaf.stalk x) :
    Δ k (algebraMap _ (K k) y) ∈ O k x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (P k x).primeCompl y
  set u := algebraMap ((line k).presheaf.stalk x) (K k)
    (IsLocalization.mk' ((line k).presheaf.stalk x) a s) with hu_def
  have hu : u * algebraMap (A k) (K k) s = algebraMap (A k) (K k) a := by
    rw [hu_def, IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) s,
      IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) a, ← map_mul,
      IsLocalization.mk'_spec]
  have hs0 : (s : A k) ≠ 0 := fun h ↦ s.2 (h ▸ (P k x).zero_mem)
  have hs : algebraMap (A k) (K k) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A k) (K k))).mpr hs0
  have hunit := IsLocalization.map_units ((line k).presheaf.stalk x) s
  have hinv : (algebraMap (A k) (K k) s)⁻¹ ∈ O k x := by
    refine ⟨↑hunit.unit⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [IsScalarTower.algebraMap_apply (A k) ((line k).presheaf.stalk x) (K k) s, ← map_mul,
      IsUnit.val_inv_mul, map_one]
  have hmem : u ∈ O k x := ⟨_, rfl⟩
  have hleib := (Δ k).leibniz u (algebraMap (A k) (K k) s)
  rw [hu, smul_eq_mul, smul_eq_mul] at hleib
  have : Δ k u = (Δ k (algebraMap (A k) (K k) a) - u * Δ k (algebraMap (A k) (K k) s)) *
      (algebraMap (A k) (K k) s)⁻¹ := by
    rw [hleib]
    field_simp
    ring
  rw [this, Δ_algebraMap, Δ_algebraMap, δ_apply, δ_apply]
  exact (O k x).mul_mem ((O k x).sub_mem (algebraMap_mem_O k x _)
    ((O k x).mul_mem hmem (algebraMap_mem_O k x _))) hinv

theorem P_ne_bot (x : line k) (hx : coheight x = 1) : P k x ≠ ⊥ := by
  intro h
  have h1 := ringKrullDim_stalk_eq_coheight x
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (P k x), h, Ideal.height_bot, hx] at h1
  exact zero_ne_one (WithBot.coe_injective h1)

theorem ord_nonneg_iff (x : line k) (hx : coheight x = 1) {g : K k} (hg : g ≠ 0) :
    0 ≤ Scheme.ord g x ↔ g ∈ O k x := by
  have : IsDiscreteValuationRing ((line k).presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A k) (P_ne_bot k x hx) _
  have : Ring.KrullDimLE 1 ((line k).presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [Scheme.le_ord_iff hx hg]
  change ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
    Ring.ordFrac ((line k).presheaf.stalk x) g ↔ _
  rw [ofAdd_zero, WithZero.coe_one]
  constructor
  · intro h
    by_contra hgO
    rcases ValuationRing.isInteger_or_isInteger ((line k).presheaf.stalk x) g with hi | hi
    · exact hgO hi
    obtain ⟨c, hc⟩ := hi
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact inv_ne_zero hg hc.symm
    by_cases hcu : IsUnit c
    · refine hgO ⟨↑hcu.unit⁻¹, ?_⟩
      rw [← inv_inv g, ← hc]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, IsUnit.val_inv_mul, map_one])
    have h1 : 1 < Ring.ordFrac ((line k).presheaf.stalk x) (algebraMap _ (K k) c) :=
      lt_of_le_of_ne (Ring.ordFrac_ge_one_of_ne_zero hc0)
        (fun he ↦ hcu (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.mpr he.symm))
    rw [hc] at h1
    have h2 := lt_of_lt_of_le h1 (le_mul_of_one_le_left' h)
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h2
    exact lt_irrefl _ h2
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hg (map_zero _)
    exact Ring.ordFrac_ge_one_of_ne_zero hc0

/-- `d/dt` maps the `𝒪_{X,x}`-span of the `c • da`, `a, c ∈ 𝒪_{X,x}`, into `𝒪_{X,x}`. -/
theorem Λ_mem_O_of_mem_closure (x : line k) {η : ⋀[K k]^1 (Ω[K k⁄k])}
    (hη : η ∈ AddSubmonoid.closure {η | ∃ (c : (line k).presheaf.stalk x)
      (a : Fin 1 → (line k).presheaf.stalk x), η = algebraMap _ (K k) c •
        exteriorPower.ιMulti (K k) 1
          (fun i ↦ KaehlerDifferential.D k (K k) (algebraMap _ _ (a i)))}) :
    Λ k η ∈ O k x := by
  induction hη using AddSubmonoid.closure_induction with
  | mem η hη =>
    obtain ⟨c, a, rfl⟩ := hη
    rw [map_smul, Λ_ιMulti, ← Δ_apply, smul_eq_mul]
    exact (O k x).mul_mem ⟨c, rfl⟩ (Δ_mem_O k x (a 0))
  | zero => rw [map_zero]; exact (O k x).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact (O k x).add_mem h₁ h₂

/-- The order condition on the affine line with `ω = dt`, `-K = 0`. -/
theorem dt_spec (x : line k) (hx : coheight x = 1) (g : K k) (hg : g ≠ 0) :
    g • exteriorPower.ιMulti (K k) 1 ![KaehlerDifferential.D k (K k) (t k)] ∈
      AddSubmonoid.closure {η | ∃ (c : (line k).presheaf.stalk x)
        (a : Fin 1 → (line k).presheaf.stalk x), η = algebraMap _ (K k) c •
          exteriorPower.ιMulti (K k) 1
            (fun i ↦ KaehlerDifferential.D k (K k) (algebraMap _ _ (a i)))} ↔
      0 ≤ Scheme.ord g x := by
  rw [ord_nonneg_iff k x hx hg]
  constructor
  · intro h
    have key := Λ_mem_O_of_mem_closure k x h
    rwa [map_smul, Λ_ιMulti, Matrix.cons_val_zero, ← Δ_apply, Δ_t, smul_eq_mul,
      mul_one] at key
  · rintro ⟨c, rfl⟩
    refine AddSubmonoid.subset_closure ⟨c, fun _ ↦ algebraMap (A k) _ (ψ k X), ?_⟩
    congr 2
    funext i
    rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero, ← IsScalarTower.algebraMap_apply]
    rfl

/-- `FanoData` on the affine line `Spec k[t]`: `n = 1`, `ω = dt`, `-K = 0`; `dt` generates
`Ω_{𝒪_{X,x}/k}` at every closed point `x`, and `-K = 0` is ample on the affine `X`. -/
noncomputable def fanoDataLine : FanoData (lineHom k) where
  dim := 1
  dim_eq := by rw [topologicalKrullDim_line]; rfl
  form := exteriorPower.ιMulti (K k) 1 ![KaehlerDifferential.D k (K k) (t k)]
  form_ne_zero h := by
    have h' := congrArg (Λ k) h
    rw [Λ_ιMulti, map_zero, Matrix.cons_val_zero, ← Δ_apply, Δ_t] at h'
    exact one_ne_zero h'
  antiCanonical := 0
  antiCanonical_mem := zero_mem _
  antiCanonical_spec x hx g hg := dt_spec k x hx g hg
  ample x := ⟨1, 0, ⊤, one_pos, zero_mem _, le_rfl,
    by simp only [Scheme.LinearlyEquivalent, smul_zero, sub_zero, zero_mem],
    isAffineOpen_top _, trivial, fun P ↦ by simp⟩

/-- `FanoData` on the affine line `Spec ℚ[t]` over `ℚ`: `n = 1`, `ω = dt`, `-K = 0` (every
parameter concrete). `FanoData` does not ask `X` to be proper (`IsFano` adds smooth and proper),
so `𝔸¹_ℚ` carries it; it is not a Fano variety, and Poonen's Ex. 9.2.20 (`ℙⁿ`, first target
`ℙ¹_ℚ` with `-K = 2[∞]`) is still to be built once `Proj` has the integrality and chart API. -/
noncomputable def fanoDataAffineLineRat :
    FanoData (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) :=
  fanoDataLine ℚ

namespace Chart

variable {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S] {U : S.Opens} [Nonempty U]
  [Algebra k Γ(S, U)] [Algebra k S.functionField] [IsScalarTower k Γ(S, U) S.functionField]

section Derivation

variable (hU : IsAffineOpen U) (ψ : k[X] ≃+* Γ(S, U)) (hψ : ∀ c, ψ (C c) = algebraMap k Γ(S, U) c)

/-- The chart coordinate `t = ψ X ∈ k(S)`. -/
noncomputable def coord : S.functionField := algebraMap Γ(S, U) S.functionField (ψ X)

include hψ

/-- `d/dt` on `Γ(S, U) ≅ k[t]`, valued in `k(S)`. -/
noncomputable def δ : Derivation k Γ(S, U) S.functionField :=
  Derivation.mk'
    { toFun a := algebraMap Γ(S, U) S.functionField (ψ (derivative (ψ.symm a)))
      map_add' a b := by simp
      map_smul' c a := by
        have h : ψ.symm (algebraMap k Γ(S, U) c) = C c := by
          rw [← hψ, RingEquiv.symm_apply_apply]
        simp only [Algebra.smul_def, map_mul, h, derivative_C_mul, hψ, RingHom.id_apply,
          ← IsScalarTower.algebraMap_apply] }
    (fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, derivative_mul, map_add,
        Algebra.smul_def, RingEquiv.apply_symm_apply]
      ring)

theorem δ_apply (a : Γ(S, U)) :
    δ ψ hψ a = algebraMap Γ(S, U) S.functionField (ψ (derivative (ψ.symm a))) := rfl

omit hψ in
include hU in
theorem formallyEtale : Algebra.FormallyEtale Γ(S, U) S.functionField :=
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Γ(S, U))

include hU

/-- `Ω_{k(S)/k} → k(S)`, `dg ↦ dg/dt`. -/
noncomputable def Λ₁ : Ω[S.functionField⁄k] →ₗ[S.functionField] S.functionField :=
  haveI := formallyEtale hU
  ((δ ψ hψ).liftKaehlerDifferential.liftBaseChange S.functionField) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Γ(S, U)
      S.functionField).symm.toLinearMap

/-- `d/dt` on `k(S)`. -/
noncomputable def Δ : Derivation k S.functionField S.functionField :=
  (Λ₁ hU ψ hψ).compDer (KaehlerDifferential.D k S.functionField)

theorem Δ_apply (g : S.functionField) :
    Δ hU ψ hψ g = Λ₁ hU ψ hψ (KaehlerDifferential.D k S.functionField g) := rfl

theorem Δ_algebraMap (a : Γ(S, U)) :
    Δ hU ψ hψ (algebraMap Γ(S, U) S.functionField a) = δ ψ hψ a := by
  have := formallyEtale hU
  rw [Δ_apply, Λ₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]

theorem Δ_coord : Δ hU ψ hψ (coord ψ) = 1 := by
  rw [coord, Δ_algebraMap, δ_apply, RingEquiv.symm_apply_apply, derivative_X, map_one, map_one]

omit hψ [Algebra k Γ(S, U)] [Algebra k S.functionField]
  [IsScalarTower k Γ(S, U) S.functionField] in
theorem coord_ne_zero : coord ψ ≠ 0 := by
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  rw [coord, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective Γ(S, U) S.functionField),
    map_eq_zero_iff _ ψ.injective]
  exact X_ne_zero

/-- `⋀¹ Ω_{k(S)/k} → k(S)`, `dg ↦ dg/dt`. -/
noncomputable def Λ : ⋀[S.functionField]^1 (Ω[S.functionField⁄k]) →ₗ[S.functionField]
    S.functionField :=
  exteriorPower.alternatingMapLinearEquiv
    (AlternatingMap.ofSubsingleton S.functionField (Ω[S.functionField⁄k]) S.functionField
      (0 : Fin 1) (Λ₁ hU ψ hψ))

theorem Λ_ιMulti (v : Fin 1 → Ω[S.functionField⁄k]) :
    Λ hU ψ hψ (exteriorPower.ιMulti S.functionField 1 v) = Λ₁ hU ψ hψ (v 0) := by
  rw [Λ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end Derivation

section Points

variable [IsLocallyNoetherian S]

/-- The local ring `𝒪_{S,x}` inside `k(S)`. -/
noncomputable abbrev O (x : S) : Subring S.functionField :=
  (algebraMap (S.presheaf.stalk x) S.functionField).range

variable (k) in
/-- The lattice `⋀¹ Ω_{𝒪_{S,x}/k}` that `FanoData.antiCanonical_spec` reads (`n = 1`). -/
noncomputable abbrev lattice (x : S) : AddSubmonoid (⋀[S.functionField]^1 (Ω[S.functionField⁄k])) :=
  AddSubmonoid.closure {η | ∃ (c : S.presheaf.stalk x) (a : Fin 1 → S.presheaf.stalk x),
    η = algebraMap _ S.functionField c • exteriorPower.ιMulti S.functionField 1
      (fun i ↦ KaehlerDifferential.D k S.functionField (algebraMap _ _ (a i)))}

theorem ord_one (x : S) : Scheme.ord (1 : S.functionField) x = 0 := by
  have h := Scheme.ord_mul (x := x) (one_ne_zero (α := S.functionField)) one_ne_zero
  rw [one_mul] at h
  omega

theorem ord_neg_one (x : S) : Scheme.ord (-1 : S.functionField) x = 0 := by
  have h := Scheme.ord_mul (x := x) (neg_ne_zero.mpr (one_ne_zero (α := S.functionField)))
    (neg_ne_zero.mpr one_ne_zero)
  rw [neg_one_mul, neg_neg, ord_one] at h
  omega

theorem ord_inv (x : S) {g : S.functionField} (hg : g ≠ 0) :
    Scheme.ord g⁻¹ x = -Scheme.ord g x := by
  have h := Scheme.ord_mul (x := x) hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, ord_one] at h
  omega

variable (hU : IsAffineOpen U)

/-- The prime of `Γ(S, U)` at `x ∈ U`. -/
noncomputable abbrev P (x : U) : Ideal Γ(S, U) := (hU.primeIdealOf x).asIdeal

omit [IsLocallyNoetherian S] in
theorem algebraMap_mem_O (x : U) (a : Γ(S, U)) :
    algebraMap Γ(S, U) S.functionField a ∈ O (x : S) :=
  ⟨algebraMap Γ(S, U) _ a, (IsScalarTower.algebraMap_apply _ _ _ a).symm⟩

variable (ψ : k[X] ≃+* Γ(S, U)) (hψ : ∀ c, ψ (C c) = algebraMap k Γ(S, U) c)

omit [IsLocallyNoetherian S] in
theorem Δ_mem_O (x : U) (y : S.presheaf.stalk x) :
    Δ hU ψ hψ (algebraMap _ S.functionField y) ∈ O (x : S) := by
  have := hU.isLocalization_stalk x
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (P hU x).primeCompl y
  set u := algebraMap (S.presheaf.stalk x) S.functionField
    (IsLocalization.mk' (S.presheaf.stalk x) a s) with hu_def
  have hu : u * algebraMap Γ(S, U) S.functionField s = algebraMap Γ(S, U) S.functionField a := by
    rw [hu_def, IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk x) S.functionField s,
      IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk x) S.functionField a, ← map_mul,
      IsLocalization.mk'_spec]
  have hs0 : (s : Γ(S, U)) ≠ 0 := fun h ↦ s.2 (h ▸ (P hU x).zero_mem)
  have hs : algebraMap Γ(S, U) S.functionField s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(S, U) S.functionField)).mpr hs0
  have hunit := IsLocalization.map_units (S.presheaf.stalk x) s
  have hinv : (algebraMap Γ(S, U) S.functionField s)⁻¹ ∈ O (x : S) := by
    refine ⟨↑hunit.unit⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk x) S.functionField s,
      ← map_mul, IsUnit.val_inv_mul, map_one]
  have hmem : u ∈ O (x : S) := ⟨_, rfl⟩
  have hleib := (Δ hU ψ hψ).leibniz u (algebraMap Γ(S, U) S.functionField s)
  rw [hu, smul_eq_mul, smul_eq_mul] at hleib
  have : Δ hU ψ hψ u = (Δ hU ψ hψ (algebraMap Γ(S, U) S.functionField a) -
      u * Δ hU ψ hψ (algebraMap Γ(S, U) S.functionField s)) *
        (algebraMap Γ(S, U) S.functionField s)⁻¹ := by
    rw [hleib]
    field_simp
    ring
  rw [this, Δ_algebraMap, Δ_algebraMap, δ_apply, δ_apply]
  exact (O (x : S)).mul_mem ((O (x : S)).sub_mem (algebraMap_mem_O x _)
    ((O (x : S)).mul_mem hmem (algebraMap_mem_O x _))) hinv

omit [IsIntegral S] [Algebra k Γ(S, U)] [Algebra k S.functionField]
  [IsScalarTower k Γ(S, U) S.functionField] [IsLocallyNoetherian S] in
theorem P_ne_bot (x : U) (hx : coheight (x : S) = 1) : P hU x ≠ ⊥ := by
  have := hU.isLocalization_stalk x
  intro h
  have h1 := ringKrullDim_stalk_eq_coheight (x : S)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (P hU x), h, Ideal.height_bot, hx] at h1
  exact zero_ne_one (WithBot.coe_injective h1)

include hU in
theorem ord_nonneg_iff [IsPrincipalIdealRing Γ(S, U)] (x : U) (hx : coheight (x : S) = 1)
    {g : S.functionField} (hg : g ≠ 0) : 0 ≤ Scheme.ord g x ↔ g ∈ O (x : S) := by
  have := hU.isLocalization_stalk x
  have : IsDiscreteValuationRing (S.presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Γ(S, U)
      (P_ne_bot hU x hx) _
  have : Ring.KrullDimLE 1 (S.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  rw [Scheme.le_ord_iff hx hg]
  change ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
    Ring.ordFrac (S.presheaf.stalk x) g ↔ _
  rw [ofAdd_zero, WithZero.coe_one]
  constructor
  · intro h
    by_contra hgO
    rcases ValuationRing.isInteger_or_isInteger (S.presheaf.stalk x) g with hi | hi
    · exact hgO hi
    obtain ⟨c, hc⟩ := hi
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact inv_ne_zero hg hc.symm
    by_cases hcu : IsUnit c
    · refine hgO ⟨↑hcu.unit⁻¹, ?_⟩
      rw [← inv_inv g, ← hc]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, IsUnit.val_inv_mul, map_one])
    have h1 : 1 < Ring.ordFrac (S.presheaf.stalk x) (algebraMap _ S.functionField c) :=
      lt_of_le_of_ne (Ring.ordFrac_ge_one_of_ne_zero hc0)
        (fun he ↦ hcu (Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing.mpr he.symm))
    rw [hc] at h1
    have h2 := lt_of_lt_of_le h1 (le_mul_of_one_le_left' h)
    rw [← map_mul, mul_inv_cancel₀ hg, map_one] at h2
    exact lt_irrefl _ h2
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hg (map_zero _)
    exact Ring.ordFrac_ge_one_of_ne_zero hc0

omit [IsLocallyNoetherian S] in
/-- `d/dt` maps the lattice at `x ∈ U` into `𝒪_{S,x}`. -/
theorem Λ_mem_O_of_mem_lattice (x : U) {η : ⋀[S.functionField]^1 (Ω[S.functionField⁄k])}
    (hη : η ∈ lattice k (x : S)) : Λ hU ψ hψ η ∈ O (x : S) := by
  induction hη using AddSubmonoid.closure_induction with
  | mem η hη =>
    obtain ⟨c, a, rfl⟩ := hη
    rw [map_smul, Λ_ιMulti, ← Δ_apply, smul_eq_mul]
    exact (O (x : S)).mul_mem ⟨c, rfl⟩ (Δ_mem_O hU ψ hψ x (a 0))
  | zero => rw [map_zero]; exact (O (x : S)).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact (O (x : S)).add_mem h₁ h₂

omit [IsLocallyNoetherian S] in
include hU hψ in
/-- At `x ∈ U`, `g dt` lies in the lattice iff `g ∈ 𝒪_{S,x}`. -/
theorem smul_mem_lattice_iff (x : U) (g : S.functionField) :
    g • exteriorPower.ιMulti S.functionField 1
        ![KaehlerDifferential.D k S.functionField (coord ψ)] ∈ lattice k (x : S) ↔
      g ∈ O (x : S) := by
  constructor
  · intro h
    have key := Λ_mem_O_of_mem_lattice hU ψ hψ x h
    rwa [map_smul, Λ_ιMulti, Matrix.cons_val_zero, ← Δ_apply, Δ_coord, smul_eq_mul,
      mul_one] at key
  · rintro ⟨c, rfl⟩
    refine AddSubmonoid.subset_closure ⟨c, fun _ ↦ algebraMap Γ(S, U) _ (ψ X), ?_⟩
    congr 2
    funext i
    rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero, ← IsScalarTower.algebraMap_apply]
    rfl

end Points

section Origin

omit [Algebra k Γ(S, U)] [Algebra k S.functionField] [IsScalarTower k Γ(S, U) S.functionField]

variable [IsLocallyNoetherian S] [IsPrincipalIdealRing Γ(S, U)] (hU : IsAffineOpen U)
  (ψ : k[X] ≃+* Γ(S, U))

/-- The ideal `(t)` of `Γ(S, U) ≅ k[t]`. -/
noncomputable def originIdeal : Ideal Γ(S, U) := Ideal.span {ψ X}

omit [IsIntegral S] [IsLocallyNoetherian S] [Nonempty U] in
theorem originIdeal_isMaximal : (originIdeal ψ).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X.map ψ)

/-- The origin `t = 0` of the chart. -/
noncomputable def origin : U :=
  ⟨hU.fromSpec ⟨originIdeal ψ, (originIdeal_isMaximal ψ).isPrime⟩,
    hU.range_fromSpec.le ⟨_, rfl⟩⟩

omit [IsIntegral S] [IsLocallyNoetherian S] [Nonempty U] in
theorem P_origin : P hU (origin hU ψ) = originIdeal ψ := by
  have h : hU.fromSpec (hU.primeIdealOf (origin hU ψ)) =
      hU.fromSpec ⟨originIdeal ψ, (originIdeal_isMaximal ψ).isPrime⟩ :=
    hU.fromSpec_primeIdealOf (origin hU ψ)
  exact congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective h)

omit [IsIntegral S] [IsLocallyNoetherian S] [Nonempty U] in
theorem mem_P_origin : ψ X ∈ P hU (origin hU ψ) := by
  rw [P_origin]; exact Ideal.subset_span rfl

omit [IsIntegral S] [IsLocallyNoetherian S] [Nonempty U] in
/-- A point of `U` whose prime contains `t` is the origin. -/
theorem eq_origin_of_mem (x : U) (hx : ψ X ∈ P hU x) : x = origin hU ψ := by
  have heq : originIdeal ψ = P hU x := (originIdeal_isMaximal ψ).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  apply Subtype.ext
  refine (hU.fromSpec_primeIdealOf x).symm.trans ?_
  change _ = hU.fromSpec _
  congr 1
  exact PrimeSpectrum.ext heq.symm

omit [IsLocallyNoetherian S] in
theorem isDVR_origin :
    IsDiscreteValuationRing (S.presheaf.stalk (origin hU ψ : S)) := by
  have := hU.isLocalization_stalk (origin hU ψ)
  have hne : P hU (origin hU ψ) ≠ ⊥ := by
    rw [P_origin, originIdeal, ne_eq, Ideal.span_singleton_eq_bot, map_eq_zero_iff _ ψ.injective]
    exact X_ne_zero
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Γ(S, U) hne _

omit [IsLocallyNoetherian S] in
/-- The origin is a point of codimension one. -/
theorem coheight_origin : coheight ((origin hU ψ : U) : S) = 1 := by
  have := isDVR_origin hU ψ
  have h1 := ringKrullDim_stalk_eq_coheight (origin hU ψ : S)
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

/-- `t` is a unit away from the origin: `ord_x t = 0` for `x ∈ U`, `x ≠ 0`. -/
theorem ord_coord_of_ne (x : U) (hx : x ≠ origin hU ψ) : Scheme.ord (coord ψ) x = 0 := by
  by_cases hc : coheight (x : S) = 1
  swap
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _
  have := hU.isLocalization_stalk x
  have hX : ψ X ∉ P hU x := fun h ↦ hx (eq_origin_of_mem hU ψ x h)
  have ht0 := coord_ne_zero hU ψ
  have hunit : IsUnit (algebraMap Γ(S, U) (S.presheaf.stalk x) (ψ X)) :=
    IsLocalization.map_units _ (⟨_, hX⟩ : (P hU x).primeCompl)
  have hinv : (coord ψ)⁻¹ ∈ O (x : S) := by
    refine ⟨↑hunit.unit⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
    rw [coord, IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk x) S.functionField,
      ← map_mul, IsUnit.val_inv_mul, map_one]
  have h1 := (ord_nonneg_iff hU x hc ht0).mpr (algebraMap_mem_O x _)
  have h2 := (ord_nonneg_iff hU x hc (inv_ne_zero ht0)).mpr hinv
  rw [ord_inv _ ht0] at h2
  omega

/-- `t` is a uniformiser at the origin: `ord_0 t = 1`. -/
theorem ord_coord_origin : Scheme.ord (coord ψ) (origin hU ψ : S) = 1 := by
  have := hU.isLocalization_stalk (origin hU ψ)
  have := isDVR_origin hU ψ
  have hc := coheight_origin hU ψ
  have : Ring.KrullDimLE 1 (S.presheaf.stalk (origin hU ψ : S)) :=
    krullDimLE_of_coheight_le hc.le
  set φ := algebraMap Γ(S, U) (S.presheaf.stalk (origin hU ψ : S)) (ψ X) with hφ
  have hco : coord ψ = algebraMap _ S.functionField φ :=
    IsScalarTower.algebraMap_apply Γ(S, U) (S.presheaf.stalk (origin hU ψ : S)) _ _
  have hf : algebraMap _ S.functionField φ ≠ 0 := hco ▸ coord_ne_zero hU ψ
  have h0 : φ ≠ 0 := by rintro h; exact hf (by rw [h, map_zero])
  have hspan : Ideal.span {φ} = IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (P hU (origin hU ψ)), P_origin, originIdeal,
      Ideal.map_span, Set.image_singleton]
  have hnz : φ ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero h0
  have hord : Ring.ord (S.presheaf.stalk (origin hU ψ : S)) φ = (1 : ℕ) := by
    have : IsSimpleModule (S.presheaf.stalk (origin hU ψ : S))
        (S.presheaf.stalk (origin hU ψ : S) ⧸
          IsLocalRing.maximalIdeal (S.presheaf.stalk (origin hU ψ : S))) :=
      isSimpleModule_iff_isCoatom.mpr
        (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _))
    unfold Ring.ord
    rw [hspan, Module.length_eq_one]
    rfl
  rw [hco, Scheme.ord_eq_iff hc hf]
  change Ring.ordFrac _ _ = _
  rw [Ring.ordFrac_eq_ord _ h0, Ring.ordMonoidWithZeroHom_eq_coe _ hnz hord]
  rfl

end Origin

end Chart

namespace ProjLine

open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `k[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule k (MvPolynomial (Fin 2) k) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

/-- The variable `Xᵢ` of `k[X₀, X₁]`. -/
noncomputable abbrev x (i : Fin 2) : MvPolynomial (Fin 2) k := MvPolynomial.X i

theorem x_mem (i : Fin 2) : x k i ∈ grading k 1 := MvPolynomial.isHomogeneous_X k i

theorem algebraMap_gradeZero_bijective : Function.Bijective (algebraMap k (grading k 0)) := by
  refine ⟨fun a b h ↦ MvPolynomial.C_injective (Fin 2) k (congrArg Subtype.val h), fun p ↦ ?_⟩
  have hp : (p : MvPolynomial (Fin 2) k) ∈ (1 : Submodule k (MvPolynomial (Fin 2) k)) := by
    rw [← MvPolynomial.homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

theorem adjoin_x : Algebra.adjoin (grading k 0) (Set.range (x k)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' ↦ ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin k (Set.range (x k)) := by
    rw [MvPolynomial.adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap k (grading k 0) c)
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

/-- `k ≅ 𝒜₀`, the constants of `k[X₀, X₁]`. -/
noncomputable def gradeZeroEquiv : k ≃+* grading k 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective k)

variable {k}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)`. -/
noncomputable def chartCoord (i : Fin 2) : Away (grading k) (x k i) :=
  Away.mk (grading k) (x_mem k i) 1 (x k (i + 1)) (by simpa using x_mem k (i + 1))

/-- The constants `k → (k[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartConst (i : Fin 2) : k →+* Away (grading k) (x k i) :=
  (fromZeroRingHom (grading k) _).comp (algebraMap k (grading k 0))

/-- `k[t] → (k[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
noncomputable def chartInv (i : Fin 2) : k[X] →+* Away (grading k) (x k i) :=
  eval₂RingHom (chartConst i) (chartCoord i)

/-- Dehomogenisation `k[X₀, X₁] → k[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) k →+* k[X] :=
  (MvPolynomial.aeval (R := k) fun j : Fin 2 ↦ if j = i then (1 : k[X]) else X).toRingHom

/-- `(k[X₀, X₁]_{X_i})₀ → k[t]`, induced by dehomogenisation. -/
noncomputable def chartFwd (i : Fin 2) : Away (grading k) (x k i) →+* k[X] :=
  (IsLocalization.Away.lift (S := Localization.Away (x k i)) (x k i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading k) (x k i)) (Localization.Away (x k i)))

theorem chartFwd_chartInv (i : Fin 2) (p : k[X]) : chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom, x]

theorem chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (k := k) i) := by
  let T : Subalgebra (grading k 0) (Away (grading k) (x k i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r ↦ by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective k).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (x_mem k i) (Fin 2) (x k) (adjoin_x k)
    (fun _ ↦ 1) (fun j ↦ x_mem k j)
  have hle : (⊤ : Subalgebra (grading k 0) (Away (grading k) (x k i))) ≤ T := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp [x] <;> ring
  intro y
  exact hle (Algebra.mem_top (x := y))

/-- The chart `k[t] ≅ (k[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartEquiv (i : Fin 2) : k[X] ≃+* Away (grading k) (x k i) :=
  RingEquiv.ofBijective _ ⟨Function.LeftInverse.injective (chartFwd_chartInv i),
    chartInv_surjective i⟩

variable (k)

/-- The projective line `ℙ¹_k = Proj k[X₀, X₁]`. -/
noncomputable abbrev P1 : Scheme.{u} := Proj (grading k)

/-- The structure morphism `ℙ¹_k → Spec k`. -/
noncomputable def P1Hom : P1 k ⟶ Spec (.of k) :=
  Proj.toSpecZero (grading k) ≫ Spec.map (gradeZeroEquiv k).toCommRingCatIso.hom

/-- The chart `D₊(X_i)` of `ℙ¹_k`. -/
noncomputable abbrev U (i : Fin 2) : (P1 k).Opens := Proj.basicOpen (grading k) (x k i)

theorem isAffineOpen_U (i : Fin 2) : IsAffineOpen (U k i) :=
  Proj.isAffineOpen_basicOpen _ _ (x_mem k i) one_pos

theorem iSup_U : ⨆ i : Fin 2, U k i = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, x_mem k i⟩) (adjoin_x k)

theorem exists_mem_U (y : P1 k) : ∃ i, y ∈ U k i := by
  have hy : y ∈ ⨆ i : Fin 2, U k i := by rw [iSup_U k]; trivial
  exact TopologicalSpace.Opens.mem_iSup.1 hy

/-- The generic point of `ℙ¹_k`: the zero ideal of `k[X₀, X₁]`. -/
noncomputable def genericPt : P1 k where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : x k 0 ∈ HomogeneousIdeal.irrelevant (grading k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (x_mem k 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact MvPolynomial.X_ne_zero _ this

theorem genericPt_mem (i : Fin 2) : genericPt k ∈ U k i := by
  change x k i ∉ (genericPt k).asHomogeneousIdeal
  intro h
  change x k i ∈ (⊥ : HomogeneousIdeal (grading k)).toIdeal at h
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
  exact MvPolynomial.X_ne_zero _ h

instance (i : Fin 2) : Nonempty (U k i) := ⟨⟨genericPt k, genericPt_mem k i⟩⟩

/-- `Γ(D₊(X_i)) ≅ k[t]`. -/
noncomputable def ψ' (i : Fin 2) : k[X] ≃+* Γ(P1 k, U k i) :=
  (chartEquiv i).trans
    (Proj.basicOpenIsoAway (grading k) (x k i) (x_mem k i) one_pos).commRingCatIsoToRingEquiv

theorem ψ'_apply (i : Fin 2) (p : k[X]) :
    ψ' k i p = Proj.awayToSection (grading k) (x k i) (chartInv i p) := rfl

instance (i : Fin 2) : IsPrincipalIdealRing Γ(P1 k, U k i) :=
  IsPrincipalIdealRing.of_surjective (ψ' k i).toRingHom (ψ' k i).surjective

instance (i : Fin 2) : IsDomain (Away (grading k) (x k i)) :=
  Function.Injective.isDomain (chartEquiv (k := k) i).symm (chartEquiv i).symm.injective

instance : IrreducibleSpace (P1 k) := by
  have h : closure ({genericPt k} : Set (P1 k)) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show (⊥ : HomogeneousIdeal (grading k)) ≤ _ from bot_le)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← h]
  exact isIrreducible_singleton.closure

instance (y : P1 k) : _root_.IsReduced ((P1 k).presheaf.stalk y) := by
  obtain ⟨i, hi⟩ := exists_mem_U k y
  obtain ⟨y, rfl⟩ : ∃ y' : U k i, (y' : P1 k) = y := ⟨⟨y, hi⟩, rfl⟩
  have := (isAffineOpen_U k i).isLocalization_stalk y
  have : _root_.IsReduced Γ(P1 k, U k i) := isReduced_of_injective (ψ' k i).symm
    (ψ' k i).symm.injective
  exact isReduced_localizationPreserves
    ((isAffineOpen_U k i).primeIdealOf y).asIdeal.primeCompl _ this

instance : IsIntegral (P1 k) := by
  have := isReduced_of_isReduced_stalk (P1 k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance : IsLocallyNoetherian (P1 k) :=
  (isLocallyNoetherian_iff_of_iSup_eq_top (S := fun i ↦ ⟨U k i, isAffineOpen_U k i⟩)
    (iSup_U k)).2 fun _ ↦ inferInstance

/-- The `k`-structure of `k(ℙ¹)`, exactly as `FanoData` reads it. -/
noncomputable abbrev algK : Algebra k (P1 k).functionField :=
  letI : Nonempty (⊤ : (P1 k).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (P1Hom k).appTop ≫
    (P1 k).germToFunctionField ⊤).hom.toAlgebra

/-- The `k`-structure of `Γ(D₊(X_i))`, through `k = Γ(Spec k) → Γ(ℙ¹) → Γ(D₊(X_i))`. -/
noncomputable abbrev algU (i : Fin 2) : Algebra k Γ(P1 k, U k i) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (P1Hom k).appTop ≫
    (P1 k).presheaf.map (homOfLE le_top : U k i ⟶ ⊤).op).hom.toAlgebra

attribute [local instance] algK algU

instance (i : Fin 2) : IsScalarTower k Γ(P1 k, U k i) (P1 k).functionField := by
  have : Nonempty (⊤ : (P1 k).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  refine IsScalarTower.of_algebraMap_eq' ?_
  have hres : (P1 k).germToFunctionField ⊤ =
      (P1 k).presheaf.map (homOfLE le_top : U k i ⟶ ⊤).op ≫ (P1 k).germToFunctionField (U k i) :=
    ((P1 k).presheaf.germ_res _ _ _).symm
  simp only [RingHom.algebraMap_toAlgebra, hres]
  rfl

theorem toSpecZero_appTop_res (i : Fin 2) :
    (Proj.toSpecZero (grading k)).appTop ≫
      (P1 k).presheaf.map (homOfLE (le_top : U k i ≤ ⊤)).op =
    (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (fromZeroRingHom (grading k) _) ≫
      Proj.awayToSection (grading k) (x k i) := by
  have h : (U k i).ι ≫ Proj.toSpecZero (grading k) =
      Proj.basicOpenToSpec (grading k) (x k i) ≫
        Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading k) _)) := by
    rw [← Proj.basicOpenIsoSpec_hom (grading k) (x k i) (x_mem k i) one_pos,
      ← Proj.awayι_toSpecZero (grading k) (x k i) (x_mem k i) one_pos,
      ← Proj.basicOpenIsoSpec_inv_ι]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h2 := congrArg (fun g ↦ g.appTop ≫ (U k i).topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h2
  have e : (Proj.basicOpenToSpec (grading k) (x k i)).appTop = _ :=
    Proj.basicOpenToSpec_app_top (grading k) (x k i)
  rw [e] at h2
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality_assoc] at h2
  rw [← h2]
  congr 1

theorem ψ'_C (i : Fin 2) (c : k) : ψ' k i (C c) = algebraMap k Γ(P1 k, U k i) c := by
  have key := toSpecZero_appTop_res k i
  rw [← Iso.inv_comp_eq] at key
  have : (Scheme.ΓSpecIso (.of k)).inv ≫ (P1Hom k).appTop ≫
      (P1 k).presheaf.map (homOfLE le_top : U k i ⟶ ⊤).op =
      CommRingCat.ofHom (chartConst i) ≫ Proj.awayToSection (grading k) (x k i) := by
    rw [P1Hom, Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    try simp only [Category.assoc]
    rw [key]
    rfl
  rw [RingHom.algebraMap_toAlgebra, this, ψ'_apply, chartInv, coe_eval₂RingHom, eval₂_C]
  rfl

/-- The coordinate of the chart `D₊(X_i)`: `t = X₁/X₀` for `i = 0`, `s = X₀/X₁` for `i = 1`. -/
noncomputable abbrev co (i : Fin 2) : (P1 k).functionField := Chart.coord (ψ' k i)

theorem co_eq (i : Fin 2) : co k i = (P1 k).germToFunctionField (U k i)
    (Proj.awayToSection (grading k) (x k i) (chartCoord i)) := by
  rw [co, Chart.coord, ψ'_apply, chartInv, coe_eval₂RingHom, eval₂_X]
  rfl

instance : Nonempty (Proj.basicOpen (grading k) (x k 0 * x k 1)) := by
  rw [Proj.basicOpen_mul]
  exact ⟨⟨genericPt k, genericPt_mem k 0, genericPt_mem k 1⟩⟩

theorem co_eq_awayMap (i : Fin 2) : co k i =
    (P1 k).germToFunctionField (Proj.basicOpen (grading k) (x k 0 * x k 1))
      (Proj.awayToSection (grading k) (x k 0 * x k 1)
        (awayMap (grading k) (x_mem k (i + 1))
          (show x k 0 * x k 1 = x k i * x k (i + 1) by fin_cases i <;> simp [mul_comm])
          (chartCoord i))) := by
  have h := Proj.awayMap_awayToSection (grading k) (f := x k i) (x_mem k (i + 1))
    (show x k 0 * x k 1 = x k i * x k (i + 1) by fin_cases i <;> simp [mul_comm])
  have h2 := congrArg (fun g ↦ (g ≫ (P1 k).germToFunctionField
    (Proj.basicOpen (grading k) (x k 0 * x k 1))).hom (chartCoord i)) h
  simp only [Category.assoc, Scheme.germToFunctionField, TopCat.Presheaf.germ_res] at h2
  rw [co_eq]
  exact h2.symm

/-- `s · t = 1` in `k(ℙ¹)`. -/
theorem co_mul_co : co k 0 * co k 1 = 1 := by
  rw [co_eq_awayMap k 0, co_eq_awayMap k 1, ← map_mul, ← map_mul]
  convert map_one _ using 2
  convert map_one _ using 2
  ext
  simp only [chartCoord, awayMap_mk, val_mul, Away.val_mk, val_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  · exact ⟨1, by simp [x]; ring⟩
  all_goals infer_instance

theorem co_ne_zero (i : Fin 2) : co k i ≠ 0 := Chart.coord_ne_zero (isAffineOpen_U k i) _

/-- A point of `D₊(X_i)` where `X_{i+1}/X_i` does not vanish lies in `D₊(X_{i+1})`. -/
theorem mem_U_succ (i : Fin 2) (y : U k i)
    (hy : ψ' k i X ∉ Chart.P (isAffineOpen_U k i) y) : (y : P1 k) ∈ U k (i + 1) := by
  have := (isAffineOpen_U k i).isLocalization_stalk y
  have hunit : IsUnit (algebraMap Γ(P1 k, U k i) ((P1 k).presheaf.stalk y) (ψ' k i X)) :=
    IsLocalization.map_units _ (⟨_, hy⟩ : (Chart.P (isAffineOpen_U k i) y).primeCompl)
  rw [ψ'_apply, chartInv, coe_eval₂RingHom, eval₂_X] at hunit
  have h2 := hunit.map (Proj.stalkIso' (grading k) (y : P1 k))
  erw [Proj.stalkIso'_germ] at h2
  rw [← isUnit_iff_isUnit_val] at h2
  erw [ProjectiveSpectrum.Proj.awayToSection_apply] at h2
  rw [chartCoord, Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    IsLocalization.AtPrime.isUnit_mk'_iff] at h2
  exact h2

theorem ringKrullDim_stalk_le (y : P1 k) : ringKrullDim ((P1 k).presheaf.stalk y) ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_mem_U k y
  obtain ⟨y, rfl⟩ : ∃ y' : U k i, (y' : P1 k) = y := ⟨⟨y, hi⟩, rfl⟩
  have := (isAffineOpen_U k i).isLocalization_stalk y
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    ((isAffineOpen_U k i).primeIdealOf y).asIdeal]
  refine Ideal.height_le_ringKrullDim_of_isPrime.trans (le_of_eq ?_)
  rw [← ringKrullDim_eq_of_ringEquiv (ψ' k i), Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  rfl

/-- `ℙ¹_k` has dimension one. -/
theorem topologicalKrullDim_P1 : topologicalKrullDim (P1 k) = 1 := by
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := P1 k)), krullDim_eq_iSup_coheight]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · exact (ringKrullDim_stalk_eq_coheight y).symm.trans_le (ringKrullDim_stalk_le k y)
  · refine le_iSup_of_le ((Chart.origin (isAffineOpen_U k 0) (ψ' k 0) : U k 0) : P1 k) ?_
    exact_mod_cast (Chart.coheight_origin (isAffineOpen_U k 0) (ψ' k 0)).ge

instance : Algebra.FiniteType (grading k 0) (MvPolynomial (Fin 2) k) :=
  by classical exact ⟨⟨Finset.univ.image (x k), by simp [adjoin_x]⟩⟩

/-- `ℙ¹_k → Spec k` is proper. -/
theorem isProper_P1Hom : IsProper (P1Hom k) := by
  unfold P1Hom
  infer_instance

/-- The origin of the chart `D₊(X_i)`: `0 = [1 : 0]` for `i = 0`, `∞ = [0 : 1]` for `i = 1`. -/
noncomputable abbrev pt (i : Fin 2) : P1 k :=
  (Chart.origin (isAffineOpen_U k i) (ψ' k i) : U k i)

theorem pt_mem (i : Fin 2) : pt k i ∈ U k i := (Chart.origin (isAffineOpen_U k i) (ψ' k i)).2

theorem coheight_pt (i : Fin 2) : coheight (pt k i) = 1 :=
  Chart.coheight_origin (isAffineOpen_U k i) (ψ' k i)

theorem co_mul_co_succ (i : Fin 2) : co k i * co k (i + 1) = 1 := by
  fin_cases i
  · exact co_mul_co k
  · change co k 1 * co k 0 = 1
    rw [mul_comm]; exact co_mul_co k

/-- `0 ∉ D₊(X₁)` and `∞ ∉ D₊(X₀)`: the other chart's coordinate would make `X_{i+1}/X_i` a unit. -/
theorem pt_not_mem (i : Fin 2) : pt k i ∉ U k (i + 1) := by
  intro h
  set y : U k i := Chart.origin (isAffineOpen_U k i) (ψ' k i)
  have := (isAffineOpen_U k i).isLocalization_stalk y
  obtain ⟨c, hc⟩ := Chart.algebraMap_mem_O (⟨pt k i, h⟩ : U k (i + 1)) (ψ' k (i + 1) X)
  have hco : co k i = algebraMap ((P1 k).presheaf.stalk (y : P1 k)) _
      (algebraMap Γ(P1 k, U k i) _ (ψ' k i X)) :=
    IsScalarTower.algebraMap_apply Γ(P1 k, U k i) ((P1 k).presheaf.stalk (y : P1 k)) _ _
  have hmul : algebraMap ((P1 k).presheaf.stalk (y : P1 k)) (P1 k).functionField
      (algebraMap Γ(P1 k, U k i) _ (ψ' k i X) * c) = 1 := by
    rw [map_mul, ← hco]
    convert co_mul_co_succ k i using 2
    exact hc
  have hu : IsUnit (algebraMap Γ(P1 k, U k i) ((P1 k).presheaf.stalk (y : P1 k)) (ψ' k i X)) :=
    IsUnit.of_mul_eq_one c
      (IsFractionRing.injective _ (P1 k).functionField (hmul.trans (map_one _).symm))
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mp hu
    (Chart.mem_P_origin (isAffineOpen_U k i) (ψ' k i))

/-- The only point outside `D₊(X_{i+1})` is the origin of `D₊(X_i)`. -/
theorem eq_pt_of_not_mem (i : Fin 2) (y : P1 k) (hy : y ∉ U k (i + 1)) : y = pt k i := by
  obtain ⟨j, hj⟩ := exists_mem_U k y
  have hji : j = i := by
    fin_cases i <;> fin_cases j <;> simp_all
  subst hji
  have hP : ψ' k j X ∈ Chart.P (isAffineOpen_U k j) ⟨y, hj⟩ := by
    by_contra hc
    exact hy (mem_U_succ k j ⟨y, hj⟩ hc)
  exact congrArg Subtype.val (Chart.eq_origin_of_mem (isAffineOpen_U k j) (ψ' k j) ⟨y, hj⟩ hP)

theorem pt_ne (i : Fin 2) : pt k i ≠ pt k (i + 1) := fun h ↦
  pt_not_mem k i (h ▸ pt_mem k (i + 1))

theorem ord_co_pt (i : Fin 2) : Scheme.ord (co k i) (pt k i) = 1 :=
  Chart.ord_coord_origin (isAffineOpen_U k i) (ψ' k i)

theorem ord_co_succ_pt (i : Fin 2) : Scheme.ord (co k (i + 1)) (pt k i) = -1 := by
  rw [eq_inv_of_mul_eq_one_right (co_mul_co_succ k i), Chart.ord_inv _ (co_ne_zero k i),
    ord_co_pt]

theorem ord_co_of_ne (i : Fin 2) (y : P1 k) (h1 : y ≠ pt k i) (h2 : y ≠ pt k (i + 1)) :
    Scheme.ord (co k i) y = 0 := by
  have hy : y ∈ U k i := by
    by_contra hc
    refine h2 (eq_pt_of_not_mem k (i + 1) y ?_)
    have : i + 1 + 1 = i := by fin_cases i <;> rfl
    rwa [this]
  exact Chart.ord_coord_of_ne (isAffineOpen_U k i) (ψ' k i) ⟨y, hy⟩
    (fun h ↦ h1 (congrArg Subtype.val h))

/-- The cycle `2 [pt i]`. -/
noncomputable def twoPt (i : Fin 2) : AlgebraicCycle (P1 k) ℤ :=
  letI := Classical.decEq (P1 k)
  Function.locallyFinsuppWithin.single (pt k i) 2

open scoped Classical in
theorem twoPt_apply (i : Fin 2) (y : P1 k) : twoPt k i y = if y = pt k i then 2 else 0 := by
  classical
  unfold twoPt
  rw [Function.locallyFinsuppWithin.single_apply]

theorem twoPt_mem (i : Fin 2) : twoPt k i ∈ (P1 k).divisors := fun y hy ↦ by
  rw [twoPt_apply] at hy
  split_ifs at hy with h
  · exact h ▸ coheight_pt k i
  · exact absurd rfl hy

theorem twoPt_nonneg (i : Fin 2) : 0 ≤ twoPt k i := fun y ↦ by
  rw [twoPt_apply]; split_ifs <;> simp

/-- `D₊(X_i)` is the complement of the support of `2 [pt (i+1)]`. -/
theorem mem_U_iff (i : Fin 2) (y : P1 k) :
    y ∈ U k i ↔ ∀ z, z ⤳ y → twoPt k (i + 1) z = 0 := by
  have hii : i + 1 + 1 = i := by fin_cases i <;> rfl
  constructor
  · intro hy z hz
    have hzU : z ∈ U k i := hz.mem_open (U k i).isOpen hy
    rw [twoPt_apply, if_neg]
    rintro rfl
    exact pt_not_mem k (i + 1) (by rwa [hii])
  · intro h
    by_contra hy
    have hy' := eq_pt_of_not_mem k (i + 1) y (by rwa [hii])
    have := h y specializes_rfl
    rw [twoPt_apply, if_pos hy'] at this
    exact two_ne_zero this

/-- `2[0] - 2[∞] = div(t²)`. -/
theorem twoPt_sub_twoPt : twoPt k 0 - twoPt k 1 ∈ (P1 k).principalDivisors := by
  refine AddSubgroup.subset_closure ⟨co k 0 * co k 0, mul_ne_zero (co_ne_zero k 0)
    (co_ne_zero k 0), fun y ↦ ?_⟩
  rw [Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply, twoPt_apply, twoPt_apply,
    Scheme.ord_mul (co_ne_zero k 0) (co_ne_zero k 0)]
  have h01 : pt k 0 ≠ pt k 1 := pt_ne k 0
  by_cases h0 : y = pt k 0
  · subst h0
    rw [if_pos rfl, if_neg h01, ord_co_pt]; rfl
  by_cases h1 : y = pt k 1
  · subst h1
    rw [if_neg (Ne.symm h01), if_pos rfl]
    have := ord_co_succ_pt k 1
    change Scheme.ord (co k 0) (pt k 1) = -1 at this
    rw [this]; rfl
  rw [if_neg h0, if_neg h1, ord_co_of_ne k 0 y h0 h1]; rfl

/-- At `x ∈ D₊(X₀)`, `g dt` is regular iff `g` is; at `∞`, `dt = -t² ds` and `ord_∞ t = -1`. -/
theorem dt_spec (y : P1 k) (hy : coheight y = 1) (g : (P1 k).functionField) (hg : g ≠ 0) :
    g • exteriorPower.ιMulti (P1 k).functionField 1
        ![KaehlerDifferential.D k (P1 k).functionField (co k 0)] ∈ Chart.lattice k y ↔
      twoPt k 1 y ≤ Scheme.ord g y := by
  by_cases hy0 : y ∈ U k 0
  · have hne : y ≠ pt k 1 := fun h ↦ pt_not_mem k 1 (h ▸ hy0)
    rw [twoPt_apply, if_neg hne, Chart.ord_nonneg_iff (isAffineOpen_U k 0) ⟨y, hy0⟩ hy hg]
    exact Chart.smul_mem_lattice_iff (isAffineOpen_U k 0) (ψ' k 0) (ψ'_C k 0) ⟨y, hy0⟩ g
  have hy1 : y = pt k 1 := eq_pt_of_not_mem k 1 y hy0
  subst hy1
  set t := co k 0
  set s := co k 1
  have hts : t * s = 1 := co_mul_co k
  have ht0 : t ≠ 0 := co_ne_zero k 0
  have hD : KaehlerDifferential.D k (P1 k).functionField t =
      (-(t * t)) • KaehlerDifferential.D k (P1 k).functionField s := by
    have h := (KaehlerDifferential.D k (P1 k).functionField).leibniz t s
    rw [hts, Derivation.map_one_eq_zero] at h
    have h' : s • KaehlerDifferential.D k (P1 k).functionField t =
        -(t • KaehlerDifferential.D k (P1 k).functionField s) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
    calc KaehlerDifferential.D k (P1 k).functionField t
        = (t * s) • KaehlerDifferential.D k (P1 k).functionField t := by rw [hts, one_smul]
      _ = t • (s • KaehlerDifferential.D k (P1 k).functionField t) := mul_smul _ _ _
      _ = _ := by rw [h', smul_neg, smul_smul, neg_smul]
  have hι : exteriorPower.ιMulti (P1 k).functionField 1
      ![KaehlerDifferential.D k (P1 k).functionField t] =
      (-(t * t)) • exteriorPower.ιMulti (P1 k).functionField 1
        ![KaehlerDifferential.D k (P1 k).functionField s] := by
    have := (exteriorPower.ιMulti (P1 k).functionField 1).toMultilinearMap.map_smul_univ
      (fun _ ↦ -(t * t)) ![KaehlerDifferential.D k (P1 k).functionField s]
    rw [Fin.prod_univ_one] at this
    have hv : ![(-(t * t)) • KaehlerDifferential.D k (P1 k).functionField s] =
        fun j : Fin 1 ↦ (fun _ ↦ -(t * t)) j •
          ![KaehlerDifferential.D k (P1 k).functionField s] j := by
      funext j; fin_cases j; rfl
    rw [hD, hv]
    exact this
  have hc : g * -(t * t) ≠ 0 := mul_ne_zero hg (neg_ne_zero.mpr (mul_ne_zero ht0 ht0))
  rw [hι, smul_smul, Chart.smul_mem_lattice_iff (isAffineOpen_U k 1) (ψ' k 1) (ψ'_C k 1)
      (Chart.origin (isAffineOpen_U k 1) (ψ' k 1)),
    ← Chart.ord_nonneg_iff (isAffineOpen_U k 1) (Chart.origin (isAffineOpen_U k 1) (ψ' k 1)) hy hc,
    twoPt_apply, if_pos rfl,
    neg_eq_neg_one_mul, Scheme.ord_mul hg (by simpa using mul_ne_zero ht0 ht0),
    Scheme.ord_mul (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero ht0 ht0),
    Scheme.ord_mul ht0 ht0, Chart.ord_neg_one]
  have := ord_co_succ_pt k 1
  change Scheme.ord t (pt k 1) = -1 at this
  rw [this]
  have e : Scheme.ord g (pt k 1) =
      Scheme.ord g ((Chart.origin (isAffineOpen_U k 1) (ψ' k 1) : U k 1) : P1 k) := rfl
  omega

/-- **`ℙ¹_k` is Fano** (Poonen, Example 9.2.20 with `n = 1`): `n = 1`, `ω = dt` (`t = X₁/X₀`),
`-K = -div(dt) = 2[∞]`, and `-K` is ample: `D₊(X₀) = ℙ¹ ∖ Supp(2[∞])` and
`D₊(X₁) = ℙ¹ ∖ Supp(2[0])` are affine, with `2[0] ∼ 2[∞]` (`2[0] - 2[∞] = div t²`). -/
noncomputable def fanoDataP1 : FanoData (P1Hom k) where
  dim := 1
  dim_eq := by rw [topologicalKrullDim_P1]; rfl
  form := exteriorPower.ιMulti (P1 k).functionField 1
    ![KaehlerDifferential.D k (P1 k).functionField (co k 0)]
  form_ne_zero h := by
    have h' := congrArg (Chart.Λ (isAffineOpen_U k 0) (ψ' k 0) (ψ'_C k 0)) h
    rw [Chart.Λ_ιMulti, map_zero, Matrix.cons_val_zero, ← Chart.Δ_apply, Chart.Δ_coord] at h'
    exact one_ne_zero h'
  antiCanonical := twoPt k 1
  antiCanonical_mem := twoPt_mem k 1
  antiCanonical_spec y hy g hg := dt_spec k y hy g hg
  ample y := by
    by_cases hy : y ∈ U k 0
    · refine ⟨1, twoPt k 1, U k 0, one_pos, twoPt_mem k 1, twoPt_nonneg k 1, ?_,
        isAffineOpen_U k 0, hy, fun P ↦ mem_U_iff k 0 P⟩
      unfold Scheme.LinearlyEquivalent
      rw [one_smul, sub_self]
      exact zero_mem _
    · have hy1 : y ∈ U k 1 := eq_pt_of_not_mem k 1 y hy ▸ pt_mem k 1
      refine ⟨1, twoPt k 0, U k 1, one_pos, twoPt_mem k 0, twoPt_nonneg k 0, ?_,
        isAffineOpen_U k 1, hy1, fun P ↦ mem_U_iff k 1 P⟩
      unfold Scheme.LinearlyEquivalent
      rw [one_smul]
      exact twoPt_sub_twoPt k

/-- The anticanonical divisor of `fanoDataP1` is `2[∞] ≠ 0`. -/
theorem fanoDataP1_minusK_infty : (fanoDataP1 k).antiCanonical (pt k 1) = 2 := by
  change twoPt k 1 (pt k 1) = 2
  rw [twoPt_apply, if_pos rfl]

end ProjLine

/-- `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` is Fano (Poonen, Rational points on varieties, Example 9.2.20, with
`n = 1`; pdf p. 278): `FanoData` with `n = 1`, `ω = dt` (`t = X₁/X₀`), anticanonical divisor
`-K = -div(dt) = 2[∞]` (`ProjLine.fanoDataP1_minusK_infty`), ample since `2[0] ∼ 2[∞]`
(`2[0] - 2[∞] = div t²`) and `D₊(X₀) = ℙ¹ ∖ {∞}`, `D₊(X₁) = ℙ¹ ∖ {0}` are affine. The structure
map is proper (`ProjLine.isProper_P1Hom`). -/
noncomputable def fanoDataP1Rat : FanoData (ProjLine.P1Hom ℚ) := ProjLine.fanoDataP1 ℚ

end NT.Witnesses.AlgebraicGeometry.Variety.RationallyConnected
