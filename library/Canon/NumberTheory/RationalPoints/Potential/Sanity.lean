import Canon.NumberTheory.RationalPoints.Potential
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.Flat

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A fibre product with an empty first factor is empty. -/
instance isEmpty_pullback_of_isEmpty_left {Y Z W : Scheme.{u}} [IsEmpty Y] (g : Y ⟶ Z)
    (h : W ⟶ Z) : IsEmpty ↥(pullback g h) :=
  ⟨fun x ↦ IsEmpty.false (pullback.fst g h x)⟩

namespace Scheme

/-- Degenerate case: the empty `k`-scheme has potentially dense rational points (the empty subset
of the empty space is dense). -/
theorem emptyTo_hasPotentiallyDenseRationalPoints (k : Type u) [Field k] :
    HasPotentiallyDenseRationalPoints (Scheme.emptyTo (Spec (.of k))) := by
  refine ⟨k, inferInstance, inferInstance, inferInstance, ?_⟩
  have h : baseChangeRationalPoints (Scheme.emptyTo (Spec (.of k))) k = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ isEmptyElim x
  rw [h]
  exact dense_univ

/-- For a finite purely inseparable extension `L / k`, `Spec L` has potentially dense rational
points over `k`: its base change to `L` is a single `L`-point. -/
theorem spec_hasPotentiallyDenseRationalPoints_of_isPurelyInseparable (k L : Type u) [Field k]
    [Field L] [Algebra k L] [FiniteDimensional k L] [IsPurelyInseparable k L] :
    HasPotentiallyDenseRationalPoints (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  have hinj : ∀ (K' : Type u) [Field K'], Function.Injective
      (fun g : Spec (.of K') ⟶ Spec (.of L) ↦
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    intro K' _ g₁ g₂ h
    obtain ⟨ψ₁, rfl⟩ := Spec.map_surjective g₁
    obtain ⟨ψ₂, rfl⟩ := Spec.map_surjective g₂
    have h₂ : Spec.map (CommRingCat.ofHom (algebraMap k L) ≫ ψ₁) =
        Spec.map (CommRingCat.ofHom (algebraMap k L) ≫ ψ₂) := by
      simpa only [Spec.map_comp] using h
    have h' : ψ₁.hom.comp (algebraMap k L) = ψ₂.hom.comp (algebraMap k L) :=
      congr($(Spec.map_inj.mp h₂).hom)
    rw [CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap k L K' h')]
  have hd : Surjective (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :=
    ((tfae_universallyInjective (Spec.map (CommRingCat.ofHom (algebraMap k L)))).out 1 3).mp hinj
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_⟩
  suffices h : baseChangeRationalPoints (Spec.map (CommRingCat.ofHom (algebraMap k L))) L =
      Set.univ by
    rw [h]
    exact dense_univ
  refine Set.eq_univ_of_forall fun x ↦ ?_
  show ∃ s : Spec (.of L) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))),
    s ≫ pullback.snd _ _ = 𝟙 _ ∧ x ∈ Set.range s
  exact ⟨pullback.diagonal _, pullback.diagonal_snd _, hd.surj x⟩

end Scheme

namespace RegularProperModel

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)}

/-- Composition of morphisms of models. -/
def Hom.comp {𝒳 𝒴 𝒵 : RegularProperModel R K f} (g : Hom 𝒳 𝒴) (φ : Hom 𝒴 𝒵) : Hom 𝒳 𝒵 where
  hom := g.hom ≫ φ.hom
  hom_comp_toBase := by simp only [Category.assoc, φ.hom_comp_toBase, g.hom_comp_toBase]
  genericFiber_comm := by
    simp only [← g.genericFiber_comm, ← φ.genericFiber_comm, ← Category.assoc]
    rw [pullback.map_comp]
    simp only [Category.comp_id]

/-- A regular proper model receiving a morphism of models from a minimal one is itself minimal. -/
theorem isMinimal_of_hom {𝒳 𝒴 : RegularProperModel R K f} (h𝒳 : 𝒳.IsMinimal) (φ : Hom 𝒳 𝒴) :
    𝒴.IsMinimal :=
  fun 𝒵 ↦ ⟨(h𝒳 𝒵).some.comp φ⟩

/-- Uniqueness: two minimal regular proper models have morphisms of models to each other. -/
theorem IsMinimal.nonempty_hom_and_hom {𝒳 𝒴 : RegularProperModel R K f} (h𝒳 : 𝒳.IsMinimal)
    (h𝒴 : 𝒴.IsMinimal) : Nonempty (Hom 𝒳 𝒴) ∧ Nonempty (Hom 𝒴 𝒳) :=
  ⟨h𝒴 𝒳, h𝒳 𝒴⟩

variable (R K) in
/-- The empty `R`-scheme as a regular proper model of the empty `K`-scheme. -/
noncomputable def emptyModel : RegularProperModel R K (Scheme.emptyTo (Spec (.of K))) where
  scheme := ∅
  toBase := Scheme.emptyTo _
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk x := isEmptyElim x
  genericFiberIso := asIso (isInitialOfIsEmpty.to ∅)
  genericFiberIso_hom_comp := isInitialOfIsEmpty.hom_ext _ _

/-- Degenerate case: over a domain `R` with fraction field `K`, the empty scheme is the minimal
regular proper model of the empty `K`-scheme, because a flat `R`-scheme with empty generic fibre
is empty. -/
theorem emptyModel_isMinimal [IsDomain R] [IsFractionRing R K] : (emptyModel R K).IsMinimal := by
  intro 𝒴
  have : IsEmpty 𝒴.scheme := by
    refine ⟨fun y ↦ ?_⟩
    have := 𝒴.flat
    have hle : Spec.map (CommRingCat.ofHom (algebraMap R K)) (IsLocalRing.closedPoint K) ⤳
        𝒴.toBase y := by
      refine (PrimeSpectrum.le_iff_specializes _ _).mp
        ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp fun r hr ↦ ?_)
      change algebraMap R K r ∈ IsLocalRing.maximalIdeal K at hr
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at hr
      rw [(IsFractionRing.injective R K) (hr.trans (map_zero _).symm)]
      exact zero_mem _
    obtain ⟨y', -, hy'⟩ := Flat.generalizingMap 𝒴.toBase hle
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y' _ hy'
    exact IsEmpty.false (𝒴.genericFiberIso.hom z)
  exact ⟨⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _, isInitialOfIsEmpty.hom_ext _ _⟩⟩

/-- The stalks of `Spec R` at every point are regular local rings when `R` is regular. -/
theorem isRegularLocalRing_stalk_spec (S : Type u) [CommRing S] [IsRegularRing S]
    (x : Spec (.of S)) : IsRegularLocalRing ((Spec (.of S)).presheaf.stalk x) := by
  let p : PrimeSpectrum S := x
  have : p.asIdeal.IsPrime := p.isPrime
  let _ : Algebra S ((Spec (.of S)).presheaf.stalk x) := StructureSheaf.stalkAlgebra S x
  have : IsLocalization.AtPrime ((Spec (.of S)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk S x
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      ((Spec (.of S)).presheaf.stalk x)).toRingEquiv

/-- Over a regular ring `S` with a ring map `S → F` to a field, the affine scheme
`Spec S`, proper and flat over itself by the identity, is a regular proper model of the
`F`-scheme `Spec F`: its generic fibre `Spec S ×_S Spec F` is `Spec F`. -/
noncomputable def specModel (S : Type u) [CommRing S] [IsRegularRing S] (F : Type u) [Field F]
    [Algebra S F] : RegularProperModel S F (𝟙 (Spec (.of F))) where
  scheme := Spec (.of S)
  toBase := 𝟙 _
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk x := isRegularLocalRing_stalk_spec S x
  genericFiberIso := asIso (pullback.snd (𝟙 (Spec (.of S)))
    (Spec.map (CommRingCat.ofHom (algebraMap S F))))
  genericFiberIso_hom_comp := by simp only [asIso_hom, Category.comp_id]

/-- Degenerate case (A4 v2: a point, with identity structure map; not a model of a curve): the
regular proper model `Spec ℤ₂` of `Spec ℚ₂` over the complete discrete valuation ring `ℤ₂`. Its two
stalks are the field `ℚ₂` and the DVR `ℤ₂`, and its generic fibre is
`Spec ℤ₂ ×_{ℤ₂} Spec ℚ₂ = Spec ℚ₂`. -/
noncomputable def padicSpecModel :
    RegularProperModel ℤ_[2] ℚ_[2] (𝟙 (Spec (.of ℚ_[2]))) :=
  specModel ℤ_[2] ℚ_[2]

/-- Degenerate case (A4 v2: an identity morphism): the identity morphism of models
`Spec ℤ₂ ⟶ Spec ℤ₂` of the regular proper model `padicSpecModel` of `Spec ℚ₂`. -/
noncomputable def padicSpecModelHomId : Hom padicSpecModel padicSpecModel where
  hom := 𝟙 _
  hom_comp_toBase := Category.id_comp _
  genericFiber_comm := by simp only [pullback.map_id, Category.id_comp]

/-- The morphism `Spec K ⟶ Spec K` induced by `algebraMap K K` is the identity. -/
theorem spec_map_algebraMap_self (K : Type u) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The morphism `Spec K ⟶ Spec K` induced by `algebraMap K K` is an isomorphism. -/
instance isIso_spec_map_algebraMap_self (K : Type u) [Field K] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
  rw [spec_map_algebraMap_self]
  infer_instance

/-- Over `R = K`, a proper `K`-scheme `f : X ⟶ Spec K` all of whose local rings are
regular is a regular proper model of itself (flatness over a field is automatic); its generic
fibre `X ×_K Spec K` is identified with `X` by the first projection. -/
noncomputable def selfModel (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    RegularProperModel K K f where
  scheme := X
  toBase := f
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk := hreg
  genericFiberIso := asIso (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K K))))
  genericFiberIso_hom_comp := by
    rw [asIso_hom, pullback.condition, spec_map_algebraMap_self, Category.comp_id]

/-- Morphisms of models respect the generic fibre: every morphism of models of the self-model
`selfModel K f` to itself is the identity of `X`, since its base change to `K` must commute with
the identification `X ×_K Spec K ≅ X`. -/
theorem selfModel_hom_eq_id (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (hreg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (φ : Hom (selfModel K f hreg) (selfModel K f hreg)) : φ.hom = 𝟙 X := by
  refine (cancel_epi (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K K))))).mp ?_
  exact ((pullback.lift_fst _ _ _).symm.trans φ.genericFiber_comm).trans
    (Category.comp_id _).symm

/-- `Spec L ⟶ Spec K` is proper for a finite field extension `L / K`. -/
instance isProper_spec_map_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : IsProper (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

/-- A `K`-morphism of the total space need not be a morphism of models: for a finite field
extension `L / K` and a non-trivial `K`-automorphism `σ` of `L`, `Spec σ` is a morphism of
`K`-schemes `Spec L ⟶ Spec L`, but no morphism of models of `Spec L` over `K` (its self-model)
has it as underlying morphism. -/
theorem spec_map_algEquiv_ne_hom (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1) :
    Spec.map (CommRingCat.ofHom (σ : L →+* L)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
      ∀ φ : Hom (selfModel K (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (isRegularLocalRing_stalk_spec L))
        (selfModel K (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (isRegularLocalRing_stalk_spec L)),
        φ.hom ≠ Spec.map (CommRingCat.ofHom (σ : L →+* L)) := by
  refine ⟨?_, fun φ h ↦ hσ ?_⟩
  · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun x ↦ σ.commutes x
  · have h' : Spec.map (𝟙 (CommRingCat.of L)) = Spec.map (CommRingCat.ofHom (σ : L →+* L)) := by
      rw [Spec.map_id]
      exact (selfModel_hom_eq_id K _ _ φ).symm.trans h
    exact AlgEquiv.ext fun x ↦ (congr($(Spec.map_inj.mp h').hom x)).symm

/-- Complex conjugation: `Spec conj : Spec ℂ ⟶ Spec ℂ` is an `ℝ`-morphism, but not a morphism of
models of `Spec ℂ` over `ℝ` (it does not commute with the identification of the generic fibre). -/
theorem spec_map_conj_ne_hom :
    Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ∧
      ∀ φ : Hom (selfModel ℝ (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
          (isRegularLocalRing_stalk_spec ℂ))
        (selfModel ℝ (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
          (isRegularLocalRing_stalk_spec ℂ)),
        φ.hom ≠ Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) :=
  spec_map_algEquiv_ne_hom ℝ ℂ Complex.conjAe fun h ↦ by
    have h1 : Complex.conjAe Complex.I = Complex.I := congr($(h) Complex.I)
    rw [Complex.conjAe_coe, Complex.conj_I, neg_eq_iff_add_eq_zero, ← two_mul] at h1
    exact two_ne_zero ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)

end RegularProperModel

noncomputable section ProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveLineZ2

open MvPolynomial HomogeneousLocalization

/-- The graded coordinate ring `ℤ₂[X₀, X₁]` of `ℙ¹_{ℤ₂}`. -/
abbrev P1Ring : Type := MvPolynomial (Fin 2) ℤ_[2]

/-- The degree grading of `ℤ₂[X₀, X₁]`. -/
abbrev P1Grading : ℕ → Submodule ℤ_[2] P1Ring := homogeneousSubmodule (Fin 2) ℤ_[2]

/-- The coordinates `X₀, X₁` have degree `1`. -/
theorem X_mem_grading (i : Fin 2) : (X i : P1Ring) ∈ P1Grading 1 :=
  isHomogeneous_X ℤ_[2] i

/-- The degree-`0` part of `ℤ₂[X₀, X₁]` is `ℤ₂`. -/
theorem algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap ℤ_[2] (P1Grading 0)) := by
  refine ⟨fun a b h ↦ C_injective (Fin 2) ℤ_[2] congr(($h : P1Ring)), fun x ↦ ?_⟩
  have hx : (x : P1Ring) ∈ (1 : Submodule ℤ_[2] P1Ring) := by
    rw [← homogeneousSubmodule_zero]; exact x.2
  obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx
  exact ⟨a, Subtype.ext ha⟩

/-- The map `ℤ₂ → ℤ₂[X₀, X₁]_(Xᵢ)` to the degree-`0` localisation. -/
abbrev chartBase (i : Fin 2) : ℤ_[2] →+* Away P1Grading (X i : P1Ring) :=
  (algebraMap (P1Grading 0) _).comp (algebraMap ℤ_[2] (P1Grading 0))

/-- `chartBase` sends `a` to the constant fraction `a / 1`. -/
theorem val_chartBase (i : Fin 2) (a : ℤ_[2]) :
    ((algebraMap (P1Grading 0) (Away P1Grading (X i : P1Ring)))
      (algebraMap ℤ_[2] (P1Grading 0) a)).val =
      algebraMap P1Ring (Localization.Away (X i : P1Ring)) (C a) := by
  rw [← Localization.mk_one_eq_algebraMap]
  rfl

/-- The chart map `ℤ₂[t] → ℤ₂[X₀, X₁]_(Xᵢ)`, `t ↦ Xⱼ / Xᵢ`. -/
def chartMap (i j : Fin 2) : Polynomial ℤ_[2] →+* Away P1Grading (X i : P1Ring) :=
  Polynomial.eval₂RingHom (chartBase i)
    (Away.mk P1Grading (X_mem_grading i) 1 (X j) (by
      simpa only [smul_eq_mul, mul_one, mem_homogeneousSubmodule] using X_mem_grading j))

/-- Dehomogenisation `ℤ₂[X₀, X₁] → ℤ₂[t]`, `Xᵢ ↦ 1`, the other coordinate `↦ t`. -/
def dehom (i : Fin 2) : P1Ring →+* Polynomial ℤ_[2] :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

/-- Dehomogenisation on the degree-`0` localisation, `Xⱼ / Xᵢ ↦ t`. -/
def chartInv (i : Fin 2) : Away P1Grading (X i : P1Ring) →+* Polynomial ℤ_[2] :=
  (Localization.awayLift (dehom i) (X i) (by
    simp only [dehom, eval₂Hom_X', ↓reduceIte, isUnit_one])).comp
    (algebraMap _ (Localization.Away (X i : P1Ring)))

/-- Dehomogenisation is a left inverse of the chart map. -/
theorem chartInv_comp_chartMap (i j : Fin 2) (hij : i ≠ j) :
    (chartInv i).comp (chartMap i j) = RingHom.id _ := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · simp only [RingHom.comp_apply, chartMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      chartInv, HomogeneousLocalization.algebraMap_apply]
    rw [val_chartBase, Localization.awayLift, IsLocalization.Away.lift_eq]
    simp only [dehom, eval₂Hom_C, RingHomCompTriple.comp_apply]
  · have h := Localization.awayLift_mk (dehom i) (X i) (X j) 1 (by
      simp only [dehom, eval₂Hom_X', ↓reduceIte, mul_one]) 1
    simp only [one_pow, mul_one] at h
    simp only [RingHom.comp_apply, chartMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      chartInv, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    rw [h]
    simp only [dehom, eval₂Hom_X', hij.symm, ↓reduceIte, RingHom.id_apply]

/-- `ℤ₂[X₀, X₁]` is generated over its degree-`0` part by `X₀, X₁`. -/
theorem adjoin_X_eq_top :
    Algebra.adjoin (P1Grading 0) (Set.range (X : Fin 2 → P1Ring)) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (algebraMap ℤ_[2] (P1Grading 0) a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)

/-- The chart map is surjective: `ℤ₂[X₀, X₁]_(Xᵢ)` is generated by `Xⱼ / Xᵢ`. -/
theorem chartMap_surjective (i j : Fin 2) (hij : i ≠ j) : Function.Surjective (chartMap i j) := by
  intro z
  have hz : z ∈ Algebra.adjoin (P1Grading 0) _ :=
    (Away.adjoin_mk_prod_pow_eq_top (X_mem_grading i) (Fin 2) X adjoin_X_eq_top
      (fun _ ↦ 1) X_mem_grading).symm ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, hai, -, rfl⟩ := hx
    refine ⟨Polynomial.X ^ ai j, val_injective _ ?_⟩
    simp only [chartMap, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, val_pow,
      Away.val_mk, Localization.mk_pow]
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [SubmonoidClass.coe_pow, Fin.prod_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, zero_ne_one, one_ne_zero, not_false_eq_true, OneMemClass.coe_one,
      one_mul, pow_one] at hij ⊢ <;> ring
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := algebraMap_gradeZero_bijective.2 r
    exact ⟨Polynomial.C a, by
      simp only [chartMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.coe_comp,
        Function.comp_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, map_mul _ _ _⟩

/-- The affine chart `D₊(Xᵢ)` of `ℙ¹_{ℤ₂}` has coordinate ring `ℤ₂[t]`. -/
def chartEquiv (i j : Fin 2) (hij : i ≠ j) :
    Polynomial ℤ_[2] ≃+* Away P1Grading (X i : P1Ring) :=
  RingEquiv.ofBijective (chartMap i j)
    ⟨Function.LeftInverse.injective (g := chartInv i)
      fun p ↦ congr($(chartInv_comp_chartMap i j hij) p), chartMap_surjective i j hij⟩

/-- The coordinate rings of the affine charts of `ℙ¹_{ℤ₂}` are regular. -/
instance isRegularRing_chart (i : Fin 2) : IsRegularRing (Away P1Grading (X i : P1Ring)) := by
  fin_cases i
  · exact IsRegularRing.of_ringEquiv (chartEquiv 0 1 (by decide))
  · exact IsRegularRing.of_ringEquiv (chartEquiv 1 0 (by decide))

/-- The projective line `ℙ¹_{ℤ₂} = Proj ℤ₂[X₀, X₁]`. -/
abbrev P1 : Scheme := Proj P1Grading

/-- The irrelevant ideal of `ℤ₂[X₀, X₁]` lies in the ideal `(X₀, X₁)`. -/
theorem irrelevant_le_span_X :
    (HomogeneousIdeal.irrelevant P1Grading).toIdeal ≤
      Ideal.span (Set.range (X : Fin 2 → P1Ring)) := by
  intro p hp
  have h0 : coeff 0 p = 0 := by
    have : homogeneousComponent 0 p = 0 := by
      rw [← decomposition.decompose'_apply]
      exact hp
    rwa [homogeneousComponent_zero, C_eq_zero] at this
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro m hm
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp (show m ≠ 0 by rintro rfl; exact (mem_support_iff.mp hm) h0)
  exact ⟨k, Set.mem_univ _, hk⟩

/-- The standard affine cover of `ℙ¹_{ℤ₂}` by the charts `D₊(X₀), D₊(X₁)`. -/
def P1Cover : P1.AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan P1Grading (fun i : Fin 2 ↦ (X i : P1Ring)) X_mem_grading
    (fun _ ↦ Nat.one_pos) irrelevant_le_span_X

/-- Every local ring of `ℙ¹_{ℤ₂}` is regular (it is a local ring of a chart `ℤ₂[t]`). -/
theorem isRegularLocalRing_stalk_P1 (x : P1) : IsRegularLocalRing (P1.presheaf.stalk x) := by
  obtain ⟨i, y, rfl⟩ : ∃ i y, P1Cover.f i y = x := ⟨_, P1Cover.covers x⟩
  have : IsRegularLocalRing ((Spec (P1Cover.X i)).presheaf.stalk y) :=
    @RegularProperModel.isRegularLocalRing_stalk_spec (Away P1Grading (X (i : Fin 2) : P1Ring)) _
      (isRegularRing_chart i) y
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((P1Cover.f i).stalkMap y)).symm.commRingCatIsoToRingEquiv

/-- `ℤ₂ → (degree-`0` part of `ℤ₂[X₀, X₁]`)` is an isomorphism. -/
instance isIso_algebraMap_gradeZero : IsIso (CommRingCat.ofHom (algebraMap ℤ_[2] (P1Grading 0))) :=
  (RingEquiv.ofBijective _ algebraMap_gradeZero_bijective).toCommRingCatIso.isIso_hom

/-- `ℤ₂[X₀, X₁]` is of finite type over its degree-`0` part. -/
instance finiteType_gradeZero : Algebra.FiniteType (P1Grading 0) P1Ring :=
  ⟨Subalgebra.fg_def.mpr ⟨Set.range X, Set.finite_range X, adjoin_X_eq_top⟩⟩

/-- The structure morphism `ℙ¹_{ℤ₂} ⟶ Spec ℤ₂`. -/
def P1ToBase : P1 ⟶ Spec (.of ℤ_[2]) :=
  Proj.toSpecZero P1Grading ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] (P1Grading 0)))

/-- `ℙ¹_{ℤ₂}` is proper over `ℤ₂`. -/
instance isProper_P1ToBase : IsProper P1ToBase := by
  unfold P1ToBase
  infer_instance

/-- Each chart `ℤ₂[t]` is flat over `ℤ₂`. -/
theorem chartBase_flat (i : Fin 2) : (chartBase i).Flat := by
  have key (i j : Fin 2) (hij : i ≠ j) : (chartBase i).Flat := by
    have : chartBase i = (chartEquiv i j hij : Polynomial ℤ_[2] →+* _).comp
        (algebraMap ℤ_[2] (Polynomial ℤ_[2])) := by
      ext a
      simp only [RingHom.coe_comp, Function.comp_apply, chartEquiv, chartMap,
        Polynomial.algebraMap_eq, RingHom.coe_coe, RingEquiv.coe_ofBijective,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [this]
    exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.Flat.of_bijective (chartEquiv i j hij).bijective)
  fin_cases i
  exacts [key 0 1 (by decide), key 1 0 (by decide)]

/-- `ℙ¹_{ℤ₂}` is flat over `ℤ₂` (each chart `ℤ₂[t]` is). -/
instance flat_P1ToBase : Flat P1ToBase := by
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat) P1Cover.openCover fun i ↦ ?_
  change Flat (Proj.awayι _ _ _ _ ≫ Proj.toSpecZero _ ≫ _)
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (chartBase_flat i)

end ProjectiveLineZ2

/-- **The projective line over `ℤ₂` as a regular proper model.** `𝒳 = ℙ¹_{ℤ₂} = Proj ℤ₂[X₀, X₁]`
is proper and flat over the complete discrete valuation ring `ℤ₂`, and its local rings are
regular (they are local rings of the charts `ℤ₂[t]`, a regular ring); it is a regular proper
model of its generic fibre `𝒳 ×_{ℤ₂} Spec ℚ₂ = ℙ¹_{ℚ₂}`, a nice `ℚ₂`-curve of genus `0`, with the
identity identification (Poonen §3.5.15: a flat proper `R`-scheme, regular, with generic
fibre `X`). Catalogue: nt-def-minimal-regular-model. -/
noncomputable def projectiveLineModel :
    RegularProperModel ℤ_[2] ℚ_[2]
      (pullback.snd ProjectiveLineZ2.P1ToBase
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] ℚ_[2])))) where
  scheme := ProjectiveLineZ2.P1
  toBase := ProjectiveLineZ2.P1ToBase
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk := ProjectiveLineZ2.isRegularLocalRing_stalk_P1
  genericFiberIso := Iso.refl _
  genericFiberIso_hom_comp := Category.id_comp _

end ProjectiveLine

end AlgebraicGeometry

namespace AlgebraicGeometry

noncomputable section SwapModel

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveLineZ2.CoordSwap

open MvPolynomial HomogeneousLocalization

/-- The coordinate swap `X₀ ↔ X₁` of `ℤ₂[X₀, X₁]`, a graded ring automorphism. -/
def swapHom : P1Grading →+*ᵍ P1Grading where
  toRingHom := (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  map_mem hx := IsHomogeneous.rename_isHomogeneous hx

/-- The swap is an involution. -/
theorem swapHom_swapHom (p : P1Ring) : swapHom (swapHom p) = p := by
  change rename _ (rename _ p) = p
  rw [rename_rename]
  convert rename_id_apply p using 2
  ext k
  simp

/-- Membership in the irrelevant ideal of `ℤ₂[X₀, X₁]` is vanishing constant term. -/
theorem mem_irrelevant_iff_coeff_zero (p : P1Ring) :
    p ∈ (HomogeneousIdeal.irrelevant P1Grading).toIdeal ↔ coeff 0 p = 0 := by
  change (decomposition.decompose' p 0 : P1Ring) = 0 ↔ _
  rw [decomposition.decompose'_apply, homogeneousComponent_zero, C_eq_zero]

/-- The swap preserves the irrelevant ideal. -/
theorem irrelevant_le_map_swapHom :
    HomogeneousIdeal.irrelevant P1Grading ≤
      (HomogeneousIdeal.irrelevant P1Grading).map swapHom := by
  intro p hp
  rw [← swapHom_swapHom p]
  refine Ideal.mem_map_of_mem _ ((mem_irrelevant_iff_coeff_zero _).mpr ?_)
  change coeff 0 (rename _ p) = 0
  rw [← constantCoeff_eq, constantCoeff_rename, constantCoeff_eq]
  exact (mem_irrelevant_iff_coeff_zero p).mp hp

/-- The automorphism `[x : y] ↦ [y : x]` of `ℙ¹_{ℤ₂}`. -/
def P1Swap : P1 ⟶ P1 := Proj.map swapHom irrelevant_le_map_swapHom

/-- The swap of `ℙ¹_{ℤ₂}` is an involution. -/
@[reassoc]
theorem P1Swap_comp_P1Swap : P1Swap ≫ P1Swap = 𝟙 P1 := by
  rw [P1Swap, ← Proj.map_comp, ← Proj.map_id]
  congr 1
  exact GradedRingHom.ext swapHom_swapHom

/-- The swap fixes the constants of the degree-`0` localisations. -/
theorem away_map_swapHom_fromZeroRingHom (t : P1Ring) (c : P1Grading 0) :
    Away.map swapHom t (fromZeroRingHom P1Grading _ c) = fromZeroRingHom P1Grading _ c := by
  obtain ⟨a, rfl⟩ := algebraMap_gradeZero_bijective.2 c
  apply val_injective
  change Localization.mk (swapHom (algebraMap ℤ_[2] P1Ring a)) ⟨swapHom 1, _⟩ =
    Localization.mk (algebraMap ℤ_[2] P1Ring a) ⟨1, _⟩
  congr 1
  · exact rename_C _ a
  · exact Subtype.ext (map_one swapHom)

/-- On the chart `D₊(σ t)` the swap of `ℙ¹_{ℤ₂}` is a morphism over `ℤ₂`. -/
theorem awayι_P1Swap_comp_P1ToBase {n : ℕ} (hn : 0 < n) (t : P1Ring) (ht : t ∈ P1Grading n) :
    Proj.awayι P1Grading (swapHom t) (swapHom.map_mem ht) hn ≫ P1Swap ≫ P1ToBase =
      Proj.awayι P1Grading (swapHom t) (swapHom.map_mem ht) hn ≫ P1ToBase := by
  rw [P1Swap, P1ToBase, Proj.awayι_comp_map_assoc swapHom irrelevant_le_map_swapHom hn t ht,
    Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact RingHom.ext fun a ↦ away_map_swapHom_fromZeroRingHom t _

/-- The swap of `ℙ¹_{ℤ₂}` is a morphism over `ℤ₂`. -/
theorem P1Swap_comp_P1ToBase : P1Swap ≫ P1ToBase = P1ToBase :=
  (Proj.mapAffineOpenCover swapHom irrelevant_le_map_swapHom).openCover.hom_ext _ _
    fun s ↦ awayι_P1Swap_comp_P1ToBase s.1.2 s.2.1 s.2.2

/-- The morphism `Spec ℚ₂ ⟶ Spec ℤ₂`. -/
abbrev genericPoint : Spec (.of ℚ_[2]) ⟶ Spec (.of ℤ_[2]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] ℚ_[2]))

/-- The base change of the swap to the generic fibre `ℙ¹_{ℚ₂}`. -/
def swapFiber : pullback P1ToBase genericPoint ⟶ pullback P1ToBase genericPoint :=
  pullback.map _ _ _ _ P1Swap (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, P1Swap_comp_P1ToBase]) (by rw [Category.comp_id, Category.id_comp])

/-- The swap of `ℙ¹_{ℚ₂}` is an involution. -/
theorem swapFiber_comp_swapFiber : swapFiber ≫ swapFiber = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, swapFiber, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      P1Swap_comp_P1Swap, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, swapFiber, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
      Category.comp_id, Category.id_comp]

/-- The swap of `ℙ¹_{ℚ₂}` as an automorphism (it is an involution). -/
def swapFiberIso : pullback P1ToBase genericPoint ≅ pullback P1ToBase genericPoint where
  hom := swapFiber
  inv := swapFiber
  hom_inv_id := swapFiber_comp_swapFiber
  inv_hom_id := swapFiber_comp_swapFiber

/-- `X₁ ∉ (X₀)`. -/
theorem X_one_not_mem_span_X_zero : (X 1 : P1Ring) ∉ Ideal.span {(X 0 : P1Ring)} := by
  rw [← Set.image_singleton, mem_ideal_span_X_image]
  intro h
  obtain ⟨k, hk, hk'⟩ := h (Finsupp.single 1 1) (by simp [support_X])
  rw [Set.mem_singleton_iff] at hk
  subst hk
  exact hk' (by simp)

/-- The point `[0 : 1]` of `ℙ¹_{ℤ₂}`: the relevant homogeneous prime `(X₀)`. -/
def pointZeroOne : P1 :=
  show ProjectiveSpectrum P1Grading from
  { asHomogeneousIdeal := ⟨Ideal.span {(X 0 : P1Ring)}, Ideal.homogeneous_span _ _ (by
      rintro _ rfl; exact ⟨1, X_mem_grading 0⟩)⟩
    isPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
    not_irrelevant_le := fun h ↦ X_one_not_mem_span_X_zero
      (h ((mem_irrelevant_iff_coeff_zero _).mpr (by simp [coeff_X]))) }

/-- The swap of `ℙ¹_{ℤ₂}` is not the identity: it moves `[0 : 1] ∉ D₊(X₀)` into
`D₊(X₀)`. -/
theorem P1Swap_ne_id : P1Swap ≠ 𝟙 P1 := by
  intro h
  have h1 : pointZeroOne ∈ P1Swap ⁻¹ᵁ Proj.basicOpen P1Grading (X 0) := by
    rw [P1Swap, Proj.map_preimage_basicOpen]
    change swapHom (X 0) ∉ Ideal.span {(X 0 : P1Ring)}
    convert X_one_not_mem_span_X_zero
    change rename _ (X 0) = X 1
    rw [rename_X, Equiv.swap_apply_left]
  rw [h] at h1
  exact h1 (Ideal.subset_span rfl)

end ProjectiveLineZ2.CoordSwap

open ProjectiveLineZ2 ProjectiveLineZ2.CoordSwap in
/-- `ℙ¹_{ℤ₂}` as a regular proper model of `ℙ¹_{ℚ₂}` whose generic fibre is identified with
`ℙ¹_{ℚ₂}` through the swap `[x : y] ↦ [y : x]`.
Catalogue: nt-def-minimal-regular-model. -/
def swappedProjectiveLineModel :
    RegularProperModel ℤ_[2] ℚ_[2] (pullback.snd P1ToBase genericPoint) where
  scheme := P1
  toBase := P1ToBase
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk := isRegularLocalRing_stalk_P1
  genericFiberIso := swapFiberIso
  genericFiberIso_hom_comp := by
    change swapFiber ≫ pullback.snd _ _ = _
    rw [swapFiber, pullback.lift_snd, Category.comp_id]

open ProjectiveLineZ2.CoordSwap in
/-- **A non-identity morphism of models**: the swap `[x : y] ↦ [y : x]` of `ℙ¹_{ℤ₂}` is a
morphism (indeed an isomorphism) of regular proper models of `ℙ¹_{ℚ₂}` from
`swappedProjectiveLineModel` to `projectiveLineModel`: a `ℤ₂`-morphism whose base change to `ℚ₂`
carries the first identification of the generic fibre to the second; it is not the identity of
`ℙ¹_{ℤ₂}` (`swapModelHom_prepWitness_hom_ne_id`).
Catalogue: nt-def-minimal-regular-model. -/
def swapModelHom_prepWitness :
    RegularProperModel.Hom swappedProjectiveLineModel projectiveLineModel where
  hom := P1Swap
  hom_comp_toBase := P1Swap_comp_P1ToBase
  genericFiber_comm := Category.comp_id _

/-- The morphism of models `swapModelHom_prepWitness` is not the identity of `ℙ¹_{ℤ₂}`, so the
inhabitant of `RegularProperModel.Hom` is not an identity morphism.
Catalogue: nt-def-minimal-regular-model. -/
theorem swapModelHom_prepWitness_hom_ne_id :
    swapModelHom_prepWitness.hom ≠ 𝟙 ProjectiveLineZ2.P1 :=
  ProjectiveLineZ2.CoordSwap.P1Swap_ne_id

end SwapModel

end AlgebraicGeometry

