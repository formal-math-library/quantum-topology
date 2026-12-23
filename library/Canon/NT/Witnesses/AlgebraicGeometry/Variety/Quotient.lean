import Canon.AlgebraicGeometry.Variety.Quotient
import Canon.AlgebraicGeometry.Variety.Quotient.Sanity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Complex.Module

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace NT.Witnesses.AlgebraicGeometry.Variety.Quotient

section AffineLine

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k']

/-- The structure morphism `𝔸¹_{k'} = Spec k'[X] ⟶ Spec k'`. -/
noncomputable def affineLine : Spec (.of k'[X]) ⟶ Spec (.of k') :=
  Spec.map (CommRingCat.ofHom (algebraMap k' k'[X]))

variable {k k'}

/-- The coefficientwise maps of `k'[X]` compose as the automorphisms of `k'` do. -/
theorem ofHom_mapRingHom_comp (σ τ : k' ≃ₐ[k] k') :
    CommRingCat.ofHom (mapRingHom σ.toAlgHom.toRingHom) ≫
        CommRingCat.ofHom (mapRingHom τ.toAlgHom.toRingHom) =
      CommRingCat.ofHom (mapRingHom (τ * σ).toAlgHom.toRingHom) := by
  rw [← CommRingCat.ofHom_comp, mapRingHom_comp]; rfl

theorem ofHom_mapRingHom_one :
    CommRingCat.ofHom (mapRingHom (1 : k' ≃ₐ[k] k').toAlgHom.toRingHom) =
      𝟙 (CommRingCat.of k'[X]) := by
  show CommRingCat.ofHom (mapRingHom (RingHom.id k')) = _
  rw [mapRingHom_id]; rfl

/-- `Spec` of the coefficientwise action of `σ⁻¹` on `k'[X]`, an automorphism of `𝔸¹_{k'}`. -/
noncomputable def affineLineConj (σ : k' ≃ₐ[k] k') : Spec (.of k'[X]) ≅ Spec (.of k'[X]) where
  hom := Spec.map (CommRingCat.ofHom (mapRingHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom))
  inv := Spec.map (CommRingCat.ofHom (mapRingHom σ.toAlgHom.toRingHom))
  hom_inv_id := by
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, inv_mul_cancel, ofHom_mapRingHom_one,
      Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, mul_inv_cancel, ofHom_mapRingHom_one,
      Spec.map_id]

variable [FiniteDimensional k k'] [IsGalois k k']

/-- The canonical descent datum on `𝔸¹_{k'} = (𝔸¹_k)_{k'}`: `φ_σ = Spec(σ⁻¹)` on coefficients. -/
noncomputable def affineLineDescentDatum : GaloisDescentDatum k (affineLine k') where
  φ := affineLineConj
  hom_comp σ := by
    simp only [affineLineConj, affineLine]
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1; ext x
    simp
  mul σ τ := Iso.ext <| by
    simp only [affineLineConj, Iso.trans_hom]
    rw [← Spec.map_comp, ofHom_mapRingHom_comp, mul_inv_rev]

end AffineLine

/-- `ℂ / ℝ` is Galois (`ℂ` is an algebraic closure of `ℝ`). -/
instance isGalois_real_complex : IsGalois ℝ ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The canonical Galois descent datum on the affine line `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ` relative to
`ℂ / ℝ`: complex conjugation acts on `ℂ[X]` coefficientwise, `φ_σ = Spec(σ⁻¹)`.
 -/
noncomputable def inhabitant_GaloisDescentDatum : GaloisDescentDatum ℝ (affineLine ℂ) :=
  affineLineDescentDatum

/-- For complex conjugation, `φ_conj` is not the identity of `𝔸¹_ℂ` (the datum is not
degenerate): it lies over `Spec(conj) ≠ id`. -/
theorem inhabitant_GaloisDescentDatum_φ_conj_ne :
    inhabitant_GaloisDescentDatum.φ Complex.conjAe ≠ Iso.refl _ := by
  intro h
  have h1 := congrArg Iso.hom h
  simp only [inhabitant_GaloisDescentDatum, affineLineDescentDatum, affineLineConj,
    Iso.refl_hom] at h1
  rw [← Spec.map_id, Spec.map_inj] at h1
  have h2 := congrArg (fun φ ↦ coeff (φ.hom (C Complex.I)) 0) h1
  simp at h2
  have h3 : Complex.conjAe.symm Complex.I = -Complex.I := by
    rw [AlgEquiv.symm_apply_eq]; simp [Complex.conjAe_coe]
  rw [h3, neg_eq_iff_add_eq_zero, ← two_mul] at h2
  simp at h2

section StructureSheaf

variable {X Y Z : Scheme.{u}}

/-- The structure sheaf `𝒪_X` as an `𝒪_X`-module. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The preimage functor on opens of a morphism of schemes is final (it sends `⊤` to `⊤`). -/
theorem final_opensMap (h : X ⟶ Y) : (TopologicalSpace.Opens.map h.base).Final :=
  Functor.final_of_exists_of_isFiltered _ (fun _ ↦ ⟨⊤, ⟨homOfLE le_top⟩⟩)
    (fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩)

/-- The canonical morphism `𝒪_Y ⟶ h_*𝒪_X`, `h^#` on sections. -/
noncomputable def unitToPushforward (h : X ⟶ Y) :
    structureModule Y ⟶ (Scheme.Modules.pushforward h).obj (structureModule X) :=
  SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom

/-- The canonical morphism `h^*𝒪_Y ⟶ 𝒪_X`, adjoint to `h^#`. -/
noncomputable def pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullback h).obj (structureModule Y) ⟶ structureModule X :=
  ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm (unitToPushforward h)

theorem homEquiv_pullbackUnit (h : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (pullbackUnit h) =
      unitToPushforward h :=
  Equiv.apply_symm_apply _ _

instance isIso_pullbackUnit (h : X ⟶ Y) : IsIso (pullbackUnit h) := by
  have := final_opensMap h
  have : (SheafOfModules.pushforward h.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isRightAdjoint
  exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal h.toRingCatSheafHom

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with the identification of pullbacks along equal maps. -/
theorem pullbackCongr_pullbackUnit {h h' : X ⟶ Y} (e : h = h') :
    (Scheme.Modules.pullbackCongr e).hom.app (structureModule Y) ≫ pullbackUnit h' =
      pullbackUnit h := by
  subst e
  simp [Scheme.Modules.pullbackCongr]

theorem unitToPushforward_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    unitToPushforward b ≫ (Scheme.Modules.pushforward b).map (unitToPushforward a) ≫
        (Scheme.Modules.pushforwardComp a b).hom.app (structureModule X) =
      unitToPushforward (a ≫ b) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  rfl

/-- `h^*𝒪_Y ⟶ 𝒪_X` is compatible with the composition of pullbacks. -/
theorem pullbackComp_pullbackUnit (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp a b).inv.app (structureModule Z) ≫
        (Scheme.Modules.pullback a).map (pullbackUnit b) ≫ pullbackUnit a =
      pullbackUnit (a ≫ b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ b)).homEquiv _ _).injective
  rw [homEquiv_pullbackUnit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    ← unit_conjugateEquiv ((Scheme.Modules.pullbackPushforwardAdjunction b).comp
      (Scheme.Modules.pullbackPushforwardAdjunction a)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
    ← (Scheme.Modules.pushforwardComp a b).hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  simp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, homEquiv_pullbackUnit,
    Adjunction.homEquiv_naturality_right, homEquiv_pullbackUnit, Category.assoc,
    unitToPushforward_comp]

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
  [IsGalois k k'] {f : X ⟶ Spec (.of k')}

/-- Over any descent datum `D` on `X`, the structure sheaf `𝒪_X` carries the canonical descent
datum `ψ_σ : σ^*𝒪_X ≅ 𝒪_X`. -/
noncomputable def structureModuleDatum (D : GaloisDescentDatum k f) :
    GaloisDescentDatum.ModuleDatum D (structureModule X) where
  ψ σ := asIso (pullbackUnit (D.φ σ).inv)
  cocycle σ τ := by
    simp only [asIso_hom]
    rw [pullbackComp_pullbackUnit, pullbackCongr_pullbackUnit]

end StructureSheaf

/-- The canonical descent datum on the structure sheaf `𝒪` of `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ` relative to
`ℂ / ℝ`, over the datum `inhabitant_GaloisDescentDatum`: `ψ_σ : σ^*𝒪 ≅ 𝒪` canonical.
 -/
noncomputable def inhabitant_GaloisDescentDatum_ModuleDatum :
    GaloisDescentDatum.ModuleDatum inhabitant_GaloisDescentDatum
      (structureModule (Spec (.of ℂ[X]))) :=
  structureModuleDatum _

section Squaring

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
  [IsGalois k k']

/-- The squaring map `𝔸¹_{k'} ⟶ 𝔸¹_{k'}`, `t ↦ t²`: `Spec` of `p ↦ p(X²)`. -/
noncomputable def affineLineSq (k' : Type u) [Field k'] : Spec (.of k'[X]) ⟶ Spec (.of k'[X]) :=
  Spec.map (CommRingCat.ofHom (compRingHom (X ^ 2)))

/-- The squaring map of `𝔸¹_{k'}` is the base change of that of `𝔸¹_k`, so it commutes with
the canonical descent datum. -/
noncomputable def affineLineSqHom :
    (affineLineDescentDatum (k := k) (k' := k')).Hom affineLineDescentDatum where
  hom := affineLineSq k'
  w := by
    simp only [affineLineSq, affineLine]
    rw [← Spec.map_comp]; congr 1; ext x; simp
  comm σ := by
    simp only [affineLineDescentDatum, affineLineConj, affineLineSq]
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [Polynomial.map_comp]

end Squaring

/-- The squaring map `t ↦ t²` of `𝔸¹_ℂ = (𝔸¹_ℝ)_ℂ`, a morphism of the canonical descent datum
`inhabitant_GaloisDescentDatum` relative to `ℂ / ℝ` to itself.
 -/
noncomputable def inhabitant_GaloisDescentDatum_Hom :
    inhabitant_GaloisDescentDatum.Hom inhabitant_GaloisDescentDatum :=
  affineLineSqHom

/-- The squaring morphism is not the identity (the instance is not degenerate). -/
theorem inhabitant_GaloisDescentDatum_Hom_ne_id :
    inhabitant_GaloisDescentDatum_Hom.hom ≠ 𝟙 _ := by
  intro h
  simp only [inhabitant_GaloisDescentDatum_Hom, affineLineSqHom, affineLineSq] at h
  rw [← Spec.map_id, Spec.map_inj] at h
  have h1 := congrArg (fun φ ↦ natDegree (φ.hom (X : ℂ[X]))) h
  simp at h1

/-- Over an algebraically closed field `k`, the algebraic closure `kᵃ` is `k`. -/
noncomputable def algebraicClosureEquiv (k : Type u) [Field k] [IsAlgClosed k] :
    AlgebraicClosure k ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (AlgebraicClosure k))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- The rational function field `k(t)` over an algebraically closed field `k` is regular:
`k(t) = k⟮t⟯` and `kᵃ ⊗_k k(t) = k(t)` is a domain. -/
theorem isRegularExtension_ratFunc (k : Type u) [Field k] [IsAlgClosed k] :
    Algebra.IsRegularExtension k (RatFunc k) where
  fg_top := ⟨{RatFunc.X}, by rw [Finset.coe_singleton, RatFunc.adjoin_X]⟩
  isDomain_tensor := MulEquiv.isDomain (RatFunc k)
    ((Algebra.TensorProduct.congr (algebraicClosureEquiv k) AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k (RatFunc k))).toMulEquiv

/-- `ℂ(t) / ℂ`, the function field of the projective line `ℙ¹_ℂ`, is a regular extension.
 -/
theorem inhabitant_IsRegularExtension : Algebra.IsRegularExtension ℂ (RatFunc ℂ) :=
  isRegularExtension_ratFunc ℂ

section GaloisQuotient

/-- The structure morphism `Spec ℂ ⟶ Spec ℝ`. -/
noncomputable abbrev specComplexReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- `Spec ℂ ⟶ Spec ℝ` as a morphism of `ℝ`-schemes. -/
noncomputable def galoisQuotientMap :
    Over.mk specComplexReal ⟶ Over.mk (𝟙 (Spec (.of ℝ))) :=
  Over.homMk specComplexReal (Category.comp_id _)

variable (R : Type) [CommRing R] in
theorem ΓSpecIso_inv_surjective (s : Γ(Spec (.of R), ⊤)) :
    ∃ r : R, (Scheme.ΓSpecIso (.of R)).inv.hom r = s :=
  ⟨(Scheme.ΓSpecIso (.of R)).hom.hom s, CommRingCat.hom_inv_apply _ s⟩

variable (R : Type) [CommRing R] in
theorem ΓSpecIso_inv_injective : Function.Injective (Scheme.ΓSpecIso (.of R)).inv.hom :=
  fun a b h ↦ by
    simpa using congrArg (Scheme.ΓSpecIso (.of R)).hom.hom h

/-- An open of a one-point space is `⊥` or `⊤`. -/
theorem opens_eq_bot_or_top {T : Type*} [TopologicalSpace T] [Unique T]
    (U : TopologicalSpace.Opens T) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (default : T) ∈ U
  · exact .inr (eq_top_iff.mpr fun x _ ↦ Unique.eq_default x ▸ h)
  · exact .inl (eq_bot_iff.mpr fun x hx ↦ h (Unique.eq_default x ▸ hx))

/-- The Galois group `Gal(ℂ/ℝ)` acting on `Spec ℂ` by `σ ↦ Spec(σ⁻¹)` has quotient
`Spec ℂ ⟶ Spec ℝ`: the invariants of `ℂ` under complex conjugation are `ℝ`. -/
theorem isGroupQuotient_specComplex :
    IsGroupQuotient (specAction ℝ ℂ) galoisQuotientMap where
  comp_eq σ := Over.OverMorphism.ext (Over.w (specAction ℝ ℂ σ).hom)
  isFinite := by
    change IsFinite specComplexReal
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  isQuotientMap := by
    have e : ⇑galoisQuotientMap.left.base =
        ⇑(Homeomorph.homeomorphOfUnique (Spec (.of ℂ)) (Spec (.of ℝ))) :=
      _root_.funext fun _ ↦ Subsingleton.elim (α := Spec (.of ℝ)) _ _
    rw [e]
    exact (Homeomorph.homeomorphOfUnique (Spec (.of ℂ)) (Spec (.of ℝ))).isQuotientMap
  fiber_iff _ _ := ⟨fun _ ↦ ⟨1, Subsingleton.elim (α := Spec (.of ℂ)) _ _⟩,
    fun _ ↦ Subsingleton.elim (α := Spec (.of ℝ)) _ _⟩
  app_injective U _ := by
    obtain rfl | rfl := opens_eq_bot_or_top U
    · exact Function.injective_of_subsingleton _
    · intro a b hab
      change specComplexReal.appTop.hom a = specComplexReal.appTop.hom b at hab
      obtain ⟨a, rfl⟩ := ΓSpecIso_inv_surjective ℝ a
      obtain ⟨b, rfl⟩ := ΓSpecIso_inv_surjective ℝ b
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv,
        AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv] at hab
      have := ΓSpecIso_inv_injective ℂ hab
      simp only [CommRingCat.hom_ofHom] at this
      rw [(algebraMap ℝ ℂ).injective this]
  mem_range U _ s hs := by
    obtain rfl | rfl := opens_eq_bot_or_top U
    · exact ⟨0, Subsingleton.elim (α := Γ(Spec (.of ℂ), ⊥)) _ _⟩
    · obtain ⟨c, rfl⟩ := ΓSpecIso_inv_surjective ℂ s
      have h := hs Complex.conjAe
      change ((specAction ℝ ℂ Complex.conjAe).hom.left.appLE ⊤
        ((specAction ℝ ℂ Complex.conjAe).hom.left ⁻¹ᵁ ⊤) le_rfl).hom _ = _ at h
      rw [Scheme.Hom.appLE_eq_app] at h
      change (Spec.map (CommRingCat.ofHom
        (Complex.conjAe⁻¹ : ℂ ≃ₐ[ℝ] ℂ).toAlgHom.toRingHom)).appTop.hom _ = _ at h
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv] at h
      have hc := ΓSpecIso_inv_injective ℂ h
      simp only [CommRingCat.hom_ofHom] at hc
      have hc' : (starRingEnd ℂ) c = c := by
        have h2 : Complex.conjAe.symm c = c := hc
        rw [AlgEquiv.symm_apply_eq] at h2
        simpa [Complex.conjAe_coe] using h2.symm
      refine ⟨(Scheme.ΓSpecIso (.of ℝ)).inv.hom c.re, ?_⟩
      change specComplexReal.appTop.hom _ = _
      rw [AlgebraicGeometry.Spec_map_appTop_ΓSpecIso_inv]
      congr 1
      exact Complex.conj_eq_iff_re.mp hc'

end GaloisQuotient

/-- The Galois quotient `Spec ℂ ⟶ Spec ℝ = Spec ℂ / Gal(ℂ/ℝ)` of `ℝ`-schemes, by the action of
`Gal(ℂ/ℝ)` (of order `2`, acting freely by `Spec` of complex conjugation).
 -/
theorem inhabitant_IsGroupQuotient : IsGroupQuotient (specAction ℝ ℂ) galoisQuotientMap :=
  isGroupQuotient_specComplex

end NT.Witnesses.AlgebraicGeometry.Variety.Quotient

