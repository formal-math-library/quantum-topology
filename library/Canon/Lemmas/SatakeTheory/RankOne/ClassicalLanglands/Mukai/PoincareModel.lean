import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ModelFibre
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Mukai.ClosedFibreSection
import Canon.Lemmas.ClassicalLanglands.Mukai.Seesaw
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PointFibre
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# A perfect model of the cohomology of the Poincaré bundle

For a family `b : Spec R ⟶ B`, `R` of finite type over an algebraically closed field, the Čech
complex of the induced bundle on `A × Spec R` has a model by finite projective modules in the
degrees `0, …, g`. Its reductions are exact at the points that do not go to the origin; at a
point that does, its reduction has one class in degree zero, and this class lifts to no thickening
of the point on which `b` is not constant.

## Main results

* `AlgebraicGeometry.exists_retraction_of_isMaximal`: closed points are rational.
* `AlgebraicGeometry.exists_perfect_model_of_abelianVariety`: the model.
* `AlgebraicGeometry.exists_generator_of_trivial_point`: the class in degree zero.
* `AlgebraicGeometry.exists_notMem_mul_mem_of_cocycle_mod`: it is infinitesimally isolated.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits ModuleCat
open scoped ChangeOfRings TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A maximal ideal of an algebra of finite type over an algebraically closed field is the kernel
of a retraction to the field. -/
theorem exists_retraction_of_isMaximal {R : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ R}
    (hφ : φ.hom.FiniteType) (m : Ideal R) [m.IsMaximal] :
    ∃ ψ : R ⟶ CommRingCat.of k, φ ≫ ψ = 𝟙 _ ∧ RingHom.ker ψ.hom = m := by
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  let e := RingEquiv.ofBijective (algebraMap k (R ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp (Ideal.Quotient.mk m)), ?_, ?_⟩
  · exact CommRingCat.hom_ext (RingHom.ext fun a ↦ e.symm_apply_apply a)
  · ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

omit [IsAlgClosed k] in
/-- A scheme over `k` with constant functions keeps them if the base is replaced by an isomorphic
one. -/
lemma bijective_baseToSections_comp_iso {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
    {K : CommRingCat.{u}} (e : Spec (CommRingCat.of k) ≅ Spec K)
    (hf : Function.Bijective f.appTop) :
    Function.Bijective (baseToSections (f ≫ e.hom) ⊤) := by
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hf
  have : IsIso (baseToSections (f ≫ e.hom) ⊤) := by
    rw [baseToSections, Scheme.Hom.comp_appTop]
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) (𝟙 _), op_id, X.presheaf.map_id]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

omit [IsAlgClosed k] in
/-- A module isomorphic to the sections of a trivial bundle on a scheme with constant functions
has a generator. -/
lemma exists_generator_of_iso_unit {K : CommRingCat.{u}} {X : Scheme.{u}} [Nonempty X]
    {f : X ⟶ Spec K} (hf : Function.Bijective (baseToSections f ⊤)) {M : X.Modules}
    (τ : M ≅ SheafOfModules.unit X.ringCatSheaf) {Z : Type*} [AddCommGroup Z] [Module K Z]
    (e : Z ≃+ Γ(M, ⊤)) (he : ∀ (a : K) x, e (a • x) = baseToSections f ⊤ a • e x) :
    ∃ z₁ : Z, z₁ ≠ 0 ∧ ∀ z, ∃ c : K, z = c • z₁ := by
  refine ⟨e.symm (τ.inv.app ⊤ (1 : Γ(X, ⊤))), fun h0 ↦ ?_, fun z ↦ ?_⟩
  · have h1 := congrArg e h0
    rw [e.apply_symm_apply, map_zero] at h1
    have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    refine one_ne_zero (α := Γ(X, ⊤)) ?_
    exact (congr(Modules.Hom.app $(τ.inv_hom_id) ⊤ (1 : Γ(X, ⊤)))).symm.trans
      ((congrArg (τ.hom.app ⊤) h1).trans (map_zero (τ.hom.app ⊤).hom))
  · obtain ⟨c, hc⟩ := hf.2 (τ.hom.app ⊤ (e z))
    refine ⟨c, e.injective ?_⟩
    rw [he, e.apply_symm_apply]
    refine (congr(Modules.Hom.app $(τ.hom_inv_id) ⊤ (e z))).symm.trans ?_
    change τ.inv.app ⊤ (τ.hom.app ⊤ (e z)) = _
    rw [← hc, ← Hom.app_smul]
    exact congrArg _ (_root_.mul_one _).symm

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]
  {B : Over (Spec (CommRingCat.of k))} [GrpObj B] (P : RigidifiedLineBundle η[A] B)
  {R : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ R} (b : Over.mk (Spec.map φ) ⟶ B)
  {κ : Type} [LinearOrder κ] [Fintype κ] {U : κ → (A ⊗ Over.mk (Spec.map φ)).left.Opens}

omit [IsAlgClosed k] [GrpObj B] [IsAbelianVariety A] in
/-- The family induced by `b` is flat over the base. -/
lemma isFlatOverSpec_pullback_bundle :
    IsFlatOverSpec (snd A (Over.mk (Spec.map φ))).left (P.pullback b).bundle.1 := by
  have : Flat (snd A (Over.mk (Spec.map φ))).left :=
    inferInstanceAs (Flat (pullback.snd A.hom (Spec.map φ)))
  exact (P.pullback b).bundle.2.isFlatOverSpec _

omit [GrpObj B] in
/-- The Čech complex of a family over an algebra of finite type has a model by finite projective
modules in the degrees up to the dimension of `A`. -/
theorem exists_perfect_model_of_abelianVariety (hφ : φ.hom.FiniteType) {g : ℕ}
    (hg : topologicalKrullDim A.left = g) (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ)
      (q : K ⟶ cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U (P.pullback b).bundle.1),
      K.IsStrictlyGE 0 ∧ K.IsStrictlyLE g ∧
        (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧ QuasiIso q := by
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  let f := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have hM := (P.pullback b).bundle.2
  have := hM.isQuasicoherent
  have hflat := flat_cechModuleComplex f (isFlatOverSpec_pullback_bundle P b) haff
  obtain ⟨K, q, _, _, hK, _⟩ := CochainComplex.exists_finite_projective_quasiIso
    (Fintype.card κ) (cechModuleComplex f U (P.pullback b).bundle.1) hflat
    (finite_homology_cechModuleComplex f hM.coherent hU haff)
  refine CochainComplex.exists_finite_projective_quasiIso_of_exactAt q (Fintype.card κ) 0 g hK
    hflat fun m hm i hi ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat, by omega⟩
  obtain ⟨ψ, hψ, rfl⟩ := exists_retraction_of_isMaximal hφ m
  refine exactAt_extendScalars_cechModuleComplex_point P b ψ hψ hU haff fun α ↦ ?_
  have : A.left.IsSeparated := isSeparated_of_spec A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := {}
  have := (isInvertible_pointBundle (P := P) (retractionPoint ψ hψ ≫ b)).isQuasicoherent
  obtain ⟨n, rfl⟩ : ∃ n', n' + 1 = n := ⟨n - 1, by omega⟩
  exact openCohomology_top_eq_zero_of_topologicalKrullDim_le _ hg.le (by omega) α

section Model

variable (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
  {K : CochainComplex (ModuleCat.{u} R) ℤ}
  (q : K ⟶ cechModuleComplex (snd A (Over.mk (Spec.map φ))).left U (P.pullback b).bundle.1)
  [QuasiIso q] (n : ℕ) [K.IsStrictlyLE n] [K.IsStrictlyGE 0] (hK : ∀ i, Module.Flat R (K.X i))
  {ψ : R ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _)

omit [IsAlgClosed k] [GrpObj B] in
include hU haff q n hK hψ in
/-- The reduction of a model is exact at a rational point with bundle without cohomology. -/
theorem mem_range_sup_smul_of_forall_openCohomology_eq_zero
    (h : ∀ (i : ℕ) (α : openCohomology (⊤ : A.left.Opens)
      (pointBundle P (retractionPoint ψ hψ ≫ b)) i), α = 0)
    {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l) (z : K.X j)
    (hz : K.d j l z ∈ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X l))) :
    z ∈ LinearMap.range (K.d i j).hom ⊔ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X j)) := by
  rcases lt_or_ge j 0 with hj | hj
  · have := ModuleCat.subsingleton_of_isZero (K.isZero_of_isStrictlyGE 0 j hj)
    rw [Subsingleton.elim z 0]
    exact zero_mem _
  obtain ⟨j, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat, by omega⟩
  refine CochainComplex.mem_range_sup_smul_of_exactAt_extendScalars hij hjl ?_ hz
  let f := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have := (P.pullback b).bundle.2.isQuasicoherent
  let N : ℤ := max n (Fintype.card κ)
  have : K.IsStrictlyLE N := K.isStrictlyLE_of_le n N (le_max_left _ _)
  have : (cechModuleComplex f U (P.pullback b).bundle.1).IsStrictlyLE N :=
    CochainComplex.isStrictlyLE_of_le _ (Fintype.card κ) N (le_max_right _ _)
  have := CochainComplex.quasiIso_map_extendScalars (Ideal.Quotient.mk (RingHom.ker ψ.hom)) q N hK
    (flat_cechModuleComplex f (isFlatOverSpec_pullback_bundle P b) haff)
  exact (exactAt_iff_of_quasiIsoAt (((extendScalars.{u, u, u}
    (Ideal.Quotient.mk (RingHom.ker ψ.hom))).mapHomologicalComplex _).map q) (j : ℤ)).2
      (exactAt_extendScalars_cechModuleComplex_point P b ψ hψ hU haff (h j))

omit [GrpObj B] in
include hU haff q n hK hψ in
/-- At a rational point with trivial bundle the reduction of a model has one class in degree
zero. -/
theorem exists_generator_of_trivial_point
    (h : Nonempty (pointBundle P (retractionPoint ψ hψ ≫ b) ≅
      SheafOfModules.unit A.left.ringCatSheaf)) :
    ∃ x₀ : K.X 0, x₀ ∉ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 0)) ∧
      K.d 0 1 x₀ ∈ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 1)) ∧
      ∀ x : K.X 0, K.d 0 1 x ∈ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 1)) →
        ∃ a : R, x - a • x₀ ∈ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 0)) := by
  obtain ⟨θ⟩ := h
  let f := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have := (P.pullback b).bundle.2.isQuasicoherent
  have := IsAbelianVariety.isIntegral A
  obtain ⟨e, hsq⟩ := exists_isPullback_retractionPoint (A := A) (φ := φ) ψ hψ
  obtain ⟨_, _, hbc⟩ := exists_equiv_cocycles_extendScalars f
    (isFlatOverSpec_pullback_bundle P b) haff q n hK hU
  obtain ⟨e', he', -⟩ := hbc _ _ _ hsq
  have hconst := bijective_baseToSections_comp_iso (f := A.hom) e
    (IsAbelianVariety.bijective_appTop A)
  let τ := pointBundleIso P b ψ hψ ≪≫ θ
  obtain ⟨z₁, hne, hgen⟩ := exists_generator_of_iso_unit hconst τ e' he'
  exact CochainComplex.exists_lift_generator (I := RingHom.ker ψ.hom) z₁ hne hgen

include hU haff q n hK hψ in
omit [GrpObj B] in
/-- A cocycle of degree zero of a model over a local base that does not vanish at the closed
point makes the family trivial, if its bundle there is trivial. -/
theorem nonempty_bundle_iso_unit_of_cocycle [IsLocalRing R]
    (h : Nonempty (pointBundle P (retractionPoint ψ hψ ≫ b) ≅
      SheafOfModules.unit A.left.ringCatSheaf))
    {x : K.X 0} (hdx : K.d 0 1 x = 0)
    (hx : x ∉ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 0))) :
    Nonempty ((P.pullback b).bundle.1 ≅
      SheafOfModules.unit (A ⊗ Over.mk (Spec.map φ)).left.ringCatSheaf) := by
  obtain ⟨θ⟩ := h
  let f := (snd A (Over.mk (Spec.map φ))).left
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have := isSeparated_of_spec f
  have := (P.pullback b).bundle.2.isQuasicoherent
  obtain ⟨e, hsq⟩ := exists_isPullback_retractionPoint (A := A) (φ := φ) ψ hψ
  obtain ⟨eK, -, hbc⟩ := exists_equiv_cocycles_extendScalars f
    (isFlatOverSpec_pullback_bundle P b) haff q n hK hU
  obtain ⟨e', -, hee'⟩ := hbc _ _ _ hsq
  have hconst := bijective_baseToSections_comp_iso (f := A.hom) e
    (IsAbelianVariety.bijective_appTop A)
  have hsurj : Function.Surjective ψ.hom := fun a ↦ ⟨φ a, congr($(hψ) a)⟩
  have hmax : (RingHom.ker ψ.hom).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ.hom hsurj
  refine nonempty_iso_unit_of_pullbackSection_ne_zero
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax) Ideal.Quotient.mk_surjective
    hsq hconst (P.pullback b).bundle.2 (pointBundleIso P b ψ hψ ≪≫ θ)
    (eK ⟨x, LinearMap.mem_ker.2 hdx⟩) fun h0 ↦ hx ?_
  have hx' := hee' ⟨x, LinearMap.mem_ker.2 hdx⟩ (LinearMap.mem_ker.2
    ((ExtendScalars.map_tmul _ _ _ _).trans ((congrArg _ hdx).trans (TensorProduct.tmul_zero _ _))))
  refine (one_tmul_eq_zero_iff_mem_smul_top _ _).1 ?_
  exact congrArg Subtype.val (e'.injective ((hx'.trans h0).trans (map_zero e').symm))

include hU haff q n hK hψ in
omit [GrpObj B] in
/-- A cocycle of degree zero of a model modulo an ideal, not vanishing at a rational point with
trivial bundle, makes the family trivial over a local algebra at the point in which the ideal
vanishes. -/
theorem nonempty_bundle_iso_unit_of_cocycle_mod {R' : CommRingCat.{u}} [IsLocalRing R']
    (ρ : R ⟶ R') (ψ' : R' ⟶ CommRingCat.of k) (hρψ : ρ ≫ ψ' = ψ)
    (h : Nonempty (pointBundle P (retractionPoint ψ hψ ≫ b) ≅
      SheafOfModules.unit A.left.ringCatSheaf))
    {J : Ideal R} (hJ : J ≤ RingHom.ker ρ.hom) {x : K.X 0}
    (hx : x ∉ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 0)))
    (hdx : K.d 0 1 x ∈ J • (⊤ : Submodule R (K.X 1))) :
    Nonempty ((P.pullback ((Over.homMk (Spec.map ρ) (by simp) :
        Over.mk (Spec.map (φ ≫ ρ)) ⟶ Over.mk (Spec.map φ)) ≫ b)).bundle.1 ≅
      SheafOfModules.unit (A ⊗ Over.mk (Spec.map (φ ≫ ρ))).left.ringCatSheaf) := by
  have hψ' : (φ ≫ ρ) ≫ ψ' = 𝟙 _ := by rw [Category.assoc, hρψ, hψ]
  let t : Over.mk (Spec.map (φ ≫ ρ)) ⟶ Over.mk (Spec.map φ) :=
    Over.homMk (Spec.map ρ) (by simp)
  have hyt : retractionPoint ψ' hψ' ≫ t = retractionPoint ψ hψ := Over.OverMorphism.ext (by
    simp [retractionPoint, t, ← Spec.map_comp, hρψ])
  let f := (snd A (Over.mk (Spec.map φ))).left
  let f' := (snd A (Over.mk (Spec.map (φ ≫ ρ)))).left
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper f := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map φ)))
  have : IsProper f' := inferInstanceAs (IsProper (pullback.snd A.hom (Spec.map (φ ≫ ρ))))
  have := isSeparated_of_spec f
  have := (P.pullback b).bundle.2.isQuasicoherent
  let g := (A ◁ t).left
  have hsq : IsPullback g f' f (Spec.map ρ) :=
    ((FourierMukai.isPullback_snd_whiskerLeft A t).flip).map (Over.forget _)
  have : IsAffineHom g :=
    MorphismProperty.of_isPullback hsq.flip (isAffineHom_of_isAffine (Spec.map ρ))
  let ι₀ : (Scheme.Modules.pullback g).obj (P.pullback b).bundle.1 ≅
      (P.pullback (t ≫ b)).bundle.1 :=
    (pullbackComp _ _).app _ ≪≫
      (pullbackCongr (by simp only [g, ← Over.comp_left, MonoidalCategory.whiskerLeft_comp])).app _
  have : (extendScalars.{u, u, u} ρ.hom).Additive :=
    (ModuleCat.extendRestrictScalarsAdj ρ.hom).left_adjoint_additive
  let K' : CochainComplex (ModuleCat.{u} R') ℤ :=
    ((extendScalars.{u, u, u} ρ.hom).mapHomologicalComplex _).obj K
  have : K'.IsStrictlyGE 0 := CochainComplex.isStrictlyGE_mapHomologicalComplex _ _ _
  have : K'.IsStrictlyLE n := CochainComplex.isStrictlyLE_mapHomologicalComplex _ _ _
  let q₀ := ((extendScalars.{u, u, u} ρ.hom).mapHomologicalComplex _).map q ≫
    (ModuleCat.extendRestrictScalarsAdj ρ.hom).transposeComplexHom
      (cechModuleComplexMap f f' g hsq.w (cechPullbackComplex g (P.pullback b).bundle.1 U))
  have : QuasiIso q₀ := quasiIso_extendScalars_comp_cechModuleComplexMap f hsq
    (isFlatOverSpec_pullback_bundle P b) haff q n hK
  let q' := q₀ ≫ (cechModuleComplexMapIso f' _ ι₀).hom
  have : QuasiIso q' := inferInstance
  exact nonempty_bundle_iso_unit_of_cocycle P (t ≫ b)
    (by rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top])
    (fun i ↦ (haff i).preimage g) q' n
    (fun i ↦ have := hK i; ModuleCat.flat_extendScalars_obj ρ.hom (K.X i)) hψ'
    (by rw [← Category.assoc, hyt]; exact h)
    (x := (1 : R') ⊗ₜ[R, ρ.hom] x)
    ((ExtendScalars.map_tmul _ _ _ _).trans (one_tmul_eq_zero_of_mem_smul_top ρ.hom (fun a ha ↦
      RingHom.mem_ker.1 (hJ ha)) hdx))
    fun h ↦ hx (mem_smul_top_of_one_tmul_mem (RingHom.ker ψ.hom) ρ.hom
      ((Ideal.Quotient.mk _).comp (φ.hom.comp ψ'.hom))
      (RingHom.ext fun a ↦ Ideal.Quotient.eq.2 (RingHom.mem_ker.2 (by
        exact (map_sub ψ.hom _ _).trans (sub_eq_zero.2
          ((congr($(hψ) (ψ'.hom (ρ a)))).trans (congr($(hρψ) a)))))))
      (Submodule.smul_mono_left (fun a ha ↦ RingHom.mem_ker.2 (by
        simp [RingHom.mem_ker.1 ha])) h))

include hU haff q n hK hψ in
/-- If the family is not constant on a thickening of a rational point over the origin, no class
of degree zero at the point lifts to it. -/
theorem exists_notMem_mul_mem_of_cocycle_mod [Mono b]
    (hb : retractionPoint ψ hψ ≫ b = 1)
    (htriv : ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ B), Nonempty ((P.pullback f).bundle.1 ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) → f = 1)
    (h₁ : Nonempty (pointBundle P (1 : 𝟙_ _ ⟶ B) ≅ SheafOfModules.unit A.left.ringCatSheaf))
    (J : Ideal R) {x : K.X 0} (hx : x ∉ RingHom.ker ψ.hom • (⊤ : Submodule R (K.X 0)))
    (hdx : K.d 0 1 x ∈ J • (⊤ : Submodule R (K.X 1))) {r : R} (hr : r ∈ RingHom.ker ψ.hom) :
    ∃ s ∉ RingHom.ker ψ.hom, s * r ∈ J := by
  have hsurj : Function.Surjective ψ.hom := fun a ↦ ⟨φ a, congr($(hψ) a)⟩
  let m := RingHom.ker ψ.hom
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ.hom hsurj
  by_cases hJm : J ≤ m
  swap
  · obtain ⟨s, hs, hsm⟩ := SetLike.not_le_iff_exists.1 hJm
    exact ⟨s, hsm, J.mul_mem_right r hs⟩
  let Rm := Localization.AtPrime m
  let lift : Rm →+* k := IsLocalization.lift (M := m.primeCompl) (g := ψ.hom)
    fun s ↦ isUnit_iff_ne_zero.2 fun h ↦ s.2 (RingHom.mem_ker.2 h)
  have hlift : ∀ a, lift (algebraMap R Rm a) = ψ.hom a := fun a ↦ IsLocalization.lift_eq _ a
  have hker : J.map (algebraMap R Rm) ≤ RingHom.ker lift := Ideal.map_le_iff_le_comap.2 fun a ha ↦
    RingHom.mem_ker.2 ((hlift a).trans (RingHom.mem_ker.1 (hJm ha)))
  let R' : CommRingCat.{u} := CommRingCat.of (Rm ⧸ J.map (algebraMap R Rm))
  let ρ : R ⟶ R' := CommRingCat.ofHom ((Ideal.Quotient.mk _).comp (algebraMap R Rm))
  let ψ' : R' ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (Ideal.Quotient.lift _ lift fun a ha ↦ RingHom.mem_ker.1 (hker ha))
  have hρψ : ρ ≫ ψ' = ψ := CommRingCat.hom_ext (RingHom.ext hlift)
  have : Nontrivial R' := ψ'.hom.domain_nontrivial
  have : IsLocalRing R' :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (J.map (algebraMap R Rm)))
      Ideal.Quotient.mk_surjective
  let t : Over.mk (Spec.map (φ ≫ ρ)) ⟶ Over.mk (Spec.map φ) :=
    Over.homMk (Spec.map ρ) (by simp)
  have htriv' := htriv _ (t ≫ b) (nonempty_bundle_iso_unit_of_cocycle_mod P b hU haff q n hK hψ
    ρ ψ' hρψ (hb ▸ h₁) (fun a ha ↦ RingHom.mem_ker.2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))) hx hdx)
  have ht : t = toUnit _ ≫ retractionPoint ψ hψ := (cancel_mono b).1 (by
    rw [htriv', Category.assoc, hb, MonObj.comp_one])
  have hρ : ρ = ψ ≫ φ ≫ ρ := Spec.map_injective (by
    rw [Spec.map_comp]
    exact congrArg Over.Hom.left ht)
  have hρr : ρ r = 0 := by
    rw [congr($(hρ) r)]
    change ρ (φ (ψ.hom r)) = 0
    rw [RingHom.mem_ker.1 hr, map_zero, map_zero]
  obtain ⟨s, hs, hsr⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Rm J r).1
    (Ideal.Quotient.eq_zero_iff_mem.1 hρr)
  exact ⟨s, hs, hsr⟩

end Model

end SatakeTheory.RankOne.AlgebraicGeometry
