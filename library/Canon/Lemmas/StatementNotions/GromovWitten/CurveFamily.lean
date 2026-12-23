import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Acyclic
import Canon.Lemmas.ClassicalLanglands.Coherent.PerfectCech
import Canon.Lemmas.ClassicalLanglands.Mukai.Seesaw
import Canon.Lemmas.StatementNotions.GromovWitten.TopHomology

/-!
# Line bundles without sections on families of curves

Let `M` be an invertible module on a flat proper family over a Noetherian ring whose closed fibres
have dimension at most one and carry no section of `M`. Then `M` has no section, its first
cohomology is finitely generated and projective, and it commutes with base change.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.HasCurveFibresWithoutSections`: the condition on the fibres.

## Main results

* `HasCurveFibresWithoutSections.eq_zero`: the family has no section.
* `HasCurveFibresWithoutSections.finite_projective`: its first cohomology is locally free.
* `HasCurveFibresWithoutSections.nonempty_baseChange_equiv`: **base change**.
* `HasCurveFibresWithoutSections.rankAtStalk_eq`: the rank is the dimension on the fibres.
-/

universe w₁ w₂ u

open CategoryTheory TopologicalSpace Opposite Limits ModuleCat TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) [IsProper f] [Flat f]
  [IsNoetherianRing A] {M : X.Modules}

/-- The closed fibres have dimension at most one and carry no section of the module. -/
def HasCurveFibresWithoutSections (M : X.Modules) : Prop :=
  ∀ m : Ideal A, m.IsMaximal → ∃ (X' : Scheme.{u}) (g : X' ⟶ X)
    (f' : X' ⟶ Spec (CommRingCat.of (A ⧸ m))),
    IsPullback g f' f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))) ∧
      topologicalKrullDim X' ≤ 1 ∧ ∀ s : Γ((pullback g).obj M, ⊤), s = 0

variable {f}

/-- The Čech complex of an affine cover has a model by finitely generated projective modules in
the degrees `0` and `1`, whose differential has a retraction. -/
theorem exists_degree_one_model (hM : M.IsInvertible) (h : HasCurveFibresWithoutSections f M) :
    ∃ (n : ℕ) (U : Fin n → X.Opens), ⨆ i, U i = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (ψ : P ⟶ cechModuleComplex f U M),
        P.IsStrictlyGE 0 ∧ P.IsStrictlyLE 1 ∧
        (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧ QuasiIso ψ ∧
        ∃ r : P.X 1 →ₗ[A] P.X 0, r ∘ₗ (P.d 0 1).hom = LinearMap.id := by
  have : X.IsSeparated := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := hM.isQuasicoherent
  obtain ⟨c, U, haff, hU⟩ := X.exists_finite_affine_cover
  have hflat := flat_cechModuleComplex f (hM.isFlatOverSpec f) haff
  obtain ⟨K, q, _, _, hK, _⟩ := CochainComplex.exists_finite_projective_quasiIso
    (Fintype.card (Fin c)) (cechModuleComplex f U M) hflat
    (finite_homology_cechModuleComplex f hM.coherent hU haff)
  have hex (m : Ideal A) (hm : m.IsMaximal) (i : ℤ) (hi : i ≠ 1) : HomologicalComplex.ExactAt
      (((extendScalars.{u, u, u} (Ideal.Quotient.mk m)).mapHomologicalComplex _).obj
        (cechModuleComplex f U M)) i := by
    obtain ⟨X', g, f', hsq, hdim, hsec⟩ := h m hm
    let := Ideal.Quotient.field m
    have : IsNoetherianRing (A ⧸ m) := inferInstance
    have : IsNoetherianRing (CommRingCat.of (A ⧸ m)) := this
    have : IsAffineHom g := MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine _)
    have : IsProper f' := MorphismProperty.of_isPullback hsq inferInstance
    have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f'
    have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
    have : IsNoetherian X' := {}
    have := isSeparated_of_spec f'
    have := (hM.pullback g).isQuasicoherent
    have hU' : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
    refine HomologicalComplex.ExactAt.of_iso ?_ (extendScalarsCechIso f hsq M haff).symm
    rcases lt_trichotomy i 0 with hi0 | rfl | hi0
    · exact exactAt_cechModuleComplex_of_neg f' _ hi0
    · exact exactAt_cechModuleComplex_zero f' _ hU' ⟨fun s t ↦ (hsec s).trans (hsec t).symm⟩
    · exact exactAt_cechModuleComplex_of_topologicalKrullDim_le f' _ hU'
        (fun i ↦ (haff i).preimage g) (d := 1) hdim (by omega)
  obtain ⟨P, ψ, hP0, hP1, hP, _⟩ := CochainComplex.exists_finite_projective_quasiIso_of_exactAt q
    (Fintype.card (Fin c)) 0 1 hK hflat fun m hm i hi ↦ hex m hm i (by omega)
  refine ⟨c, U, hU, haff, P, ψ, hP0, hP1, hP, inferInstance, ?_⟩
  have := (hP 0).1
  have := (hP 0).2
  have := (hP 1).2
  refine StatementNotions.exists_retraction_of_forall_mem_smul_top (P.d 0 1).hom fun m hm z hz ↦ ?_
  have : P.IsStrictlyLE (Fintype.card (Fin c) + 1 : ℤ) := P.isStrictlyLE_of_le 1 _ (by omega)
  have : (cechModuleComplex f U M).IsStrictlyLE (Fintype.card (Fin c) + 1 : ℤ) :=
    (cechModuleComplex f U M).isStrictlyLE_of_le (Fintype.card (Fin c) : ℤ) _ (by omega)
  have := CochainComplex.quasiIso_map_extendScalars (Ideal.Quotient.mk m) ψ
    (Fintype.card (Fin c) + 1) (fun i ↦ have := (hP i).2; inferInstance) hflat
  have hz' := CochainComplex.mem_range_sup_smul_of_exactAt_extendScalars (neg_add_cancel 1)
    (zero_add 1) ((exactAt_iff_of_quasiIsoAt (((extendScalars.{u, u, u}
      (Ideal.Quotient.mk m)).mapHomologicalComplex _).map ψ) 0).2 (hex m hm 0 zero_ne_one)) hz
  rwa [(P.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src (P.d (-1) 0) 0, hom_zero,
    LinearMap.range_zero, bot_sup_eq] at hz'

/-- A line bundle without sections on the closed fibres of a family of curves has none. -/
theorem HasCurveFibresWithoutSections.eq_zero (h : HasCurveFibresWithoutSections f M)
    (hM : M.IsInvertible) (s : Γ(M, ⊤)) : s = 0 := by
  obtain ⟨n, U, hU, haff, P, ψ, _, _, hP, _, r, hr⟩ := exists_degree_one_model hM h
  have hP0 : P.ExactAt 0 := by
    rw [P.exactAt_iff' (-1) 0 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨0, (map_zero _).trans ?_⟩
    exact ((LinearMap.congr_fun hr x).symm.trans ((congrArg r hx).trans (map_zero r))).symm
  have hC := (exactAt_iff_of_quasiIsoAt ψ 0).1 hP0
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hC
  obtain ⟨e, -, -⟩ := exists_equiv_cechModuleComplex_cocycles f U M hU
  have := ModuleCat.subsingleton_of_isZero
    ((cechModuleComplex f U M).isZero_of_isStrictlyGE 0 (-1) (by norm_num))
  obtain ⟨x, hx⟩ := e.surjective s
  obtain ⟨w, hw⟩ := hC x.1 (LinearMap.mem_ker.1 x.2)
  rw [← hx, show x = 0 from Subtype.ext (hw.symm.trans
    ((congrArg _ (Subsingleton.elim (α := (cechModuleComplex f U M).X (-1)) w 0)).trans
      (map_zero _))), map_zero]

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- The first cohomology of a line bundle without sections on the closed fibres of a family of
curves is finitely generated and projective. -/
theorem HasCurveFibresWithoutSections.finite_projective (h : HasCurveFibresWithoutSections f M)
    (hM : M.IsInvertible) : Module.Finite A (cohomologyModule f M 1) ∧
      Module.Projective A (cohomologyModule f M 1) := by
  obtain ⟨n, U, hU, haff, P, ψ, _, _, hP, _, r, hr⟩ := exists_degree_one_model hM h
  have : X.IsSeparated := isSeparated_of_spec f
  have := hM.isQuasicoherent
  have := (hP 1).1
  have := (hP 1).2
  obtain ⟨p, hp, hpk⟩ := P.exists_top_homology (zero_add 1) one_add_one_eq_two
    ((P.isZero_of_isStrictlyLE 1 2 (by omega)).eq_of_tgt _ _)
  let e : P.homology 1 ≅ cohomologyModule f M 1 :=
    asIso (HomologicalComplex.homologyMap ψ 1) ≪≫
      cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1
  have := StatementNotions.projective_quotient_range_of_retraction hr
  have : Module.Finite A (P.homology 1) := Module.Finite.of_surjective p hp
  have : Module.Projective A (P.homology 1) := Module.Projective.of_equiv
    ((Submodule.quotEquivOfEq _ _ hpk.symm).trans (p.quotKerEquivOfSurjective hp))
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Projective.of_equiv e.toLinearEquiv⟩

/-- **The first cohomology commutes with base change.** -/
theorem HasCurveFibresWithoutSections.nonempty_baseChange_equiv
    (h : HasCurveFibresWithoutSections f M) (hM : M.IsInvertible) {A' : Type u} [CommRing A']
    (σ : A →+* A') {X' : Scheme.{u}} {g : X' ⟶ X} {f' : X' ⟶ Spec (CommRingCat.of A')}
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom σ)))
    [HasDerivedCategory.{w₁} X'.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A')] :
    letI := σ.toAlgebra
    Nonempty (A' ⊗[A] cohomologyModule f M 1 ≃ₗ[A']
      cohomologyModule f' ((pullback g).obj M) 1) := by
  obtain ⟨n, U, hU, haff, P, ψ, _, _, hP, _, -⟩ := exists_degree_one_model hM h
  have : X.IsSeparated := isSeparated_of_spec f
  have := hM.isQuasicoherent
  let e : P.homology 1 ≅ cohomologyModule f M 1 :=
    asIso (HomologicalComplex.homologyMap ψ 1) ≪≫
      cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1
  have : IsAffineHom g := MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine _)
  have : IsSeparated f' := MorphismProperty.of_isPullback hsq inferInstance
  have := isSeparated_of_spec f'
  have := (hM.pullback g).isQuasicoherent
  have hU' : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  have : P.IsStrictlyLE (Fintype.card (Fin n) + 1 : ℤ) := P.isStrictlyLE_of_le 1 _ (by omega)
  have : (cechModuleComplex f U M).IsStrictlyLE (Fintype.card (Fin n) + 1 : ℤ) :=
    (cechModuleComplex f U M).isStrictlyLE_of_le (Fintype.card (Fin n) : ℤ) _ (by omega)
  have := CochainComplex.quasiIso_map_extendScalars σ ψ (Fintype.card (Fin n) + 1)
    (fun i ↦ have := (hP i).2; inferInstance) (flat_cechModuleComplex f (hM.isFlatOverSpec f) haff)
  let e' := asIso (HomologicalComplex.homologyMap
      (((extendScalars.{u, u, u} σ).mapHomologicalComplex _).map ψ) 1) ≪≫
    HomologicalComplex.homologyMapIso (extendScalarsCechIso f hsq M haff) 1 ≪≫
    cohomologyIsoOfIso f' (derivedSectionsObjCechIso f' ((pullback g).obj M) hU'
      fun i ↦ (haff i).preimage g) 1
  obtain ⟨e₁⟩ := P.nonempty_homology_extendScalars_equiv σ (zero_add 1) one_add_one_eq_two
    (P.isZero_of_isStrictlyLE 1 2 (by omega))
  let := σ.toAlgebra
  exact ⟨(e.toLinearEquiv.symm.baseChange A A' _ _).trans (e₁.symm.trans e'.toLinearEquiv)⟩

/-- The rank of the first cohomology at a point with values in a field is the dimension of the
first cohomology of the fibre. -/
theorem HasCurveFibresWithoutSections.rankAtStalk_eq (h : HasCurveFibresWithoutSections f M)
    (hM : M.IsInvertible) {k : Type u} [Field k] (σ : A →+* k) {X' : Scheme.{u}} {g : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of k)}
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom σ)))
    [HasDerivedCategory.{w₁} X'.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} k)] :
    Module.rankAtStalk (cohomologyModule f M 1) (PrimeSpectrum.comap σ ⊥) =
      Module.finrank k (cohomologyModule f' ((pullback g).obj M) 1) := by
  obtain ⟨_, _⟩ := h.finite_projective hM
  let := σ.toAlgebra
  obtain ⟨e⟩ := h.nonempty_baseChange_equiv hM σ hsq
  have hrank := Module.rankAtStalk_baseChange (R := A) (M := cohomologyModule f M 1) (S := k) ⊥
  rw [Module.rankAtStalk_eq_finrank_of_free] at hrank
  rw [← e.finrank_eq]
  exact hrank.symm

end AlgebraicGeometry.Scheme.Modules

end
