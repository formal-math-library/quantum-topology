import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor
import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor.Sanity
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace NT.Witnesses.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor

/-- `ℂ` as a commutative ring. -/
abbrev CC : CommRingCat.{0} := .of ℂ

/-- Restriction to an open equal to `⊤` is bijective. -/
theorem bijective_map_of_eq_top (M : TopCat.Sheaf (ModuleCat CC) (Spec CC))
    (U : (Spec CC).Opens) (h : U = ⊤) : Function.Bijective (M.obj.map U.leTop.op).hom := by
  subst h
  rw [show (⊤ : (Spec CC).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _, M.obj.map_id]
  exact Function.bijective_id

/-- Every `𝒪`-module on `Spec ℂ` is localizing (`D(f)` is `⊤` or `∅`). -/
theorem isLocalizing_specC (M : (Spec CC).Modules) : IsLocalizing (modulesSpecToSheaf.obj M) := by
  intro f
  by_cases hf : f = 0
  · subst hf
    have hs : Subsingleton ((modulesSpecToSheaf.obj M).obj.obj (op (PrimeSpectrum.basicOpen 0))) :=
      ((modulesSpecToSheaf.obj M).isTerminalOfEqEmpty PrimeSpectrum.basicOpen_zero).isZero
        |> ModuleCat.subsingleton_of_isZero
    exact
      { map_units _ := isUnit_of_subsingleton _
        surj y := ⟨(0, 1), Subsingleton.elim _ _⟩
        exists_of_eq _ := ⟨⟨0, 1, pow_one _⟩, by
          simp only [Submonoid.smul_def, zero_smul]⟩ }
  · have hb := bijective_map_of_eq_top (modulesSpecToSheaf.obj M) _
      (top_unique fun p _ => (PrimeSpectrum.mem_basicOpen _ _).2 fun h =>
        p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_iff_ne_zero.2 hf)))
    exact
      { map_units s := by
          obtain ⟨n, hn⟩ := s.2
          have : IsUnit (s : ℂ) := isUnit_iff_ne_zero.2 (by rw [← hn]; exact pow_ne_zero _ hf)
          exact this.map _
        surj y := by
          obtain ⟨x, rfl⟩ := hb.2 y
          exact ⟨(x, 1), one_smul _ _⟩
        exists_of_eq h := ⟨1, by rw [hb.1 h]⟩ }

/-- `Γ(M)^~ ⟶ M` is an isomorphism on `Spec ℂ`. -/
instance isIso_fromTildeΓ_specC (M : (Spec CC).Modules) :
    IsIso (Scheme.Modules.fromTildeΓ (R := CC) M) :=
  (isIso_fromTildeΓ_iff_isLocalizing M).2 (isLocalizing_specC M)

/-- The counit of `tilde ⊣ Γ` is an isomorphism on `Spec ℂ`. -/
instance isIso_counit_specC : IsIso (tilde.adjunction (R := CC)).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  exact inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ (R := CC) M))

/-- The unit of `tilde ⊣ Γ`. -/
instance isIso_unit_specC : IsIso (tilde.adjunction (R := CC)).unit := by
  dsimp [tilde.adjunction]; infer_instance

/-- `Γ : (Spec ℂ).Modules ≌ ModuleCat ℂ`. -/
def specEquiv : (Spec CC).Modules ≌ ModuleCat CC :=
  (tilde.adjunction (R := CC)).toEquivalence.symm

/-- An open of `Spec ℂ` containing a point is `⊤`. -/
theorem eq_top_of_mem {U : (Spec CC).Opens} (p : Spec CC) (hp : p ∈ U) : U = ⊤ :=
  eq_top_iff.2 fun q _ => by
    rwa [show q = p from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]

/-- Restriction along `Spec ℂ ≅ ⊤` undoes `M ↦ M.over ⊤`. -/
def overTopIso : SheafOfModules.overFunctor (Spec CC).ringCatSheaf ⊤ ⋙
    (Scheme.Modules.overEquiv ⊤).functor ⋙ Scheme.Modules.restrictFunctor (Spec CC).topIso.inv ≅
      𝟭 _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
    (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
    Scheme.Modules.restrictFunctorCongr (Scheme.toIso_inv_ι _) ≪≫
    Scheme.Modules.restrictFunctorId

/-- Generating sections of `M.over ⊤` give generating sections of `M`. -/
theorem exists_generatingSections_of_over (M : SheafOfModules.{0} (Spec CC).ringCatSheaf)
    (U : (Spec CC).Opens) (hU : U = ⊤) (g : (M.over U).GeneratingSections) [Finite g.I] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  subst hU
  let Fn : SheafOfModules.{0} ((Spec CC).ringCatSheaf.over ⊤) ⥤
      SheafOfModules.{0} (Spec CC).ringCatSheaf := (Scheme.Modules.overEquiv ⊤).functor ⋙
    Scheme.Modules.restrictFunctor (Spec CC).topIso.inv
  have : PreservesColimitsOfSize.{0, 0}
      (Scheme.Modules.restrictFunctor (Spec CC).topIso.inv) := inferInstance
  have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.overEquiv (⊤ : (Spec CC).Opens)).functor :=
    inferInstance
  have : PreservesColimitsOfSize.{0, 0} Fn := by
    exact Limits.comp_preservesColimits (Scheme.Modules.overEquiv ⊤).functor
      (Scheme.Modules.restrictFunctor (Spec CC).topIso.inv)
  let g' := g.map Fn (Scheme.Modules.restrictUnitIso _).symm
  let e : Fn.obj (M.over ⊤) ≅ M := overTopIso.app M
  let e' : @Iso (SheafOfModules.{0} (Spec CC).ringCatSheaf) _ (Fn.obj (M.over ⊤)) M :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  exact ⟨g'.ofEpi e'.hom, inferInstanceAs (Finite g.I)⟩

/-- An `𝒪`-module of finite type on `Spec ℂ` has finitely many generating sections. -/
theorem exists_generatingSections (M : SheafOfModules.{0} (Spec CC).ringCatSheaf)
    [SheafOfModules.IsFiniteType M] :
    ∃ σ : SheafOfModules.GeneratingSections M, Finite σ.I := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have hcov := σ.coversTop
  rw [Opens.coversTop_iff] at hcov
  let p : Spec CC := default
  have : p ∈ iSup σ.X := hcov ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have hU := eq_top_of_mem p hi
  have hg : (σ.generators i).IsFiniteType := hσ.isFiniteType i
  exact exists_generatingSections_of_over M _ hU (σ.generators i)

/-- `Γ(Spec ℂ, F)` is finite-dimensional for `F` of finite type. -/
theorem finite_Γ (M : SheafOfModules.{0} (Spec CC).ringCatSheaf) [SheafOfModules.IsFiniteType M] :
    Module.Finite CC ((moduleSpecΓFunctor (R := CC)).obj M) := by
  obtain ⟨σ, hI⟩ := exists_generatingSections M
  let e : (moduleSpecΓFunctor (R := CC)).obj (SheafOfModules.free σ.I) ≅
      ModuleCat.of CC (σ.I →₀ CC) :=
    (moduleSpecΓFunctor (R := CC)).mapIso (tildeFinsupp σ.I).symm ≪≫ (tilde.isoTop _).symm
  have hπ : Epi (C := (Spec CC).Modules) σ.π := σ.epi
  have hepi : Epi ((moduleSpecΓFunctor (R := CC)).map σ.π) :=
    specEquiv.functor.map_epi σ.π
  have surj := (ModuleCat.epi_iff_surjective _).1 hepi
  exact Module.Finite.of_surjective (((moduleSpecΓFunctor (R := CC)).map σ.π).hom ∘ₗ e.inv.hom)
    (surj.comp (ConcreteCategory.bijective_of_isIso e.inv).2)

/-- Finitely many global generating sections give finite type. -/
theorem isFiniteType_of_generatingSections {X : Scheme.{0}} {M : X.Modules}
    (σ : M.GeneratingSections) [Finite σ.I] : SheafOfModules.IsFiniteType M :=
  ⟨⟨σ.localGeneratorsData, ⟨fun _ => ⟨inferInstanceAs (Finite σ.I)⟩⟩⟩⟩

/-- On `Spec R`, `M` with `Γ(M)^~ ≅ M` and `Γ(M)` finite over `R` is coherent. -/
theorem coherent_of_finite {R : CommRingCat.{0}} (N : (Spec R).Modules) [hN0 : IsIso N.fromTildeΓ]
    (hN : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj N)) :
    SheafOfModules.IsQuasicoherent N ∧ SheafOfModules.IsFiniteType N := by
  refine ⟨(isQuasicoherent_iff_isIso_fromTildeΓ N).2 inferInstance, ?_⟩
  obtain ⟨n, f, hf⟩ : ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] (moduleSpecΓFunctor (R := R)).obj N),
      Function.Surjective f :=
    Module.Finite.exists_fin' R _
  let g : ModuleCat.of R (Fin n →₀ R) ⟶ (moduleSpecΓFunctor (R := R)).obj N :=
    ConcreteCategory.ofHom (C := ModuleCat R)
      (f ∘ₗ (Finsupp.linearEquivFunOnFinite R R (Fin n)).toLinearMap)
  have hg : Epi g := by
    rw [ModuleCat.epi_iff_surjective, ConcreteCategory.hom_ofHom, LinearMap.coe_comp]
    exact hf.comp (Finsupp.linearEquivFunOnFinite R R (Fin n)).surjective
  have h1 : Epi ((tilde.functor R).map g) := (tilde.functor R).map_epi g
  let p : SheafOfModules.free (Fin n) ⟶ N :=
    (tildeFinsupp (Fin n)).inv ≫ (tilde.functor R).map g ≫ N.fromTildeΓ
  obtain ⟨k, hk⟩ := hN0.out
  have i1 : IsIso (C := SheafOfModules (Spec R).ringCatSheaf) N.fromTildeΓ := ⟨⟨k, hk⟩⟩
  have i2 : IsIso (C := SheafOfModules (Spec R).ringCatSheaf) (tildeFinsupp (R := R) (Fin n)).inv :=
    ⟨⟨(tildeFinsupp (Fin n)).hom, Iso.inv_hom_id _, Iso.hom_inv_id _⟩⟩
  have h1' : Epi (C := SheafOfModules (Spec R).ringCatSheaf) ((tilde.functor R).map g) :=
    ⟨fun u v w => h1.left_cancellation u v w⟩
  have : Epi p := epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ i2)
    (epi_comp' h1' (@IsIso.epi_of_iso _ _ _ _ _ i1))
  exact isFiniteType_of_generatingSections (M := N) ⟨Fin n, N.freeHomEquiv p, by simpa using this⟩

/-- `M^~` is coherent on `Spec ℂ` for `M` finite-dimensional. -/
theorem coherent_tilde (M : ModuleCat CC) [Module.Finite CC M] :
    SheafOfModules.IsQuasicoherent (tilde M) ∧ SheafOfModules.IsFiniteType (tilde M) :=
  coherent_of_finite _ (Module.Finite.equiv (tilde.isoTop M).toLinearEquiv)

/-- `𝒪_{Spec ℂ} = ℂ^~` is coherent. -/
theorem coherent_unit : SheafOfModules.IsQuasicoherent (SheafOfModules.unit (Spec CC).ringCatSheaf)
    ∧ SheafOfModules.IsFiniteType (SheafOfModules.unit (Spec CC).ringCatSheaf) :=
  coherent_tilde (ModuleCat.of CC CC)

/-- `dim_ℂ Γ(Spec ℂ, F)`. -/
def dimΓ (F : (Spec CC).Modules) : ℤ :=
  Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj F)

/-- `dim_ℂ Γ(M^~) = dim_ℂ M`. -/
theorem finrank_Γ_tilde (M : ModuleCat CC) :
    Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj (tilde M)) = Module.finrank ℂ M :=
  (tilde.isoTop M).toLinearEquiv.finrank_eq.symm

/-- `dim_ℂ Γ(𝒪) = 1`. -/
theorem dimΓ_unit : dimΓ (SheafOfModules.unit (Spec CC).ringCatSheaf) = 1 := by
  unfold dimΓ
  rw [show SheafOfModules.unit (Spec CC).ringCatSheaf = tilde (ModuleCat.of CC CC) from rfl,
    finrank_Γ_tilde]
  simp

/-- `dim_ℂ Γ` is additive on short exact sequences of finite type. -/
theorem dimΓ_shortExact (T : ShortComplex (Spec CC).Modules) (hT : T.ShortExact)
    (h₁ : SheafOfModules.IsFiniteType T.X₁) (h₃ : SheafOfModules.IsFiniteType T.X₃) :
    dimΓ T.X₂ = dimΓ T.X₁ + dimΓ T.X₃ := by
  have hT' := hT.map_of_exact specEquiv.functor
  have : Module.Finite CC (T.map specEquiv.functor).X₁ := finite_Γ T.X₁
  have : Module.Finite CC (T.map specEquiv.functor).X₃ := finite_Γ T.X₃
  have := ModuleCat.free_shortExact_finrank_add hT' rfl rfl
  simp only [dimΓ]
  exact_mod_cast this

/-- `[F] ↦ dim_ℂ Γ(F)` on `K(Spec ℂ)`. -/
def dimΓHom : (Spec CC).CoherentKGroup →+ ℤ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun F => dimΓ F.1) <| by
    rw [AddSubgroup.closure_le]
    rintro x ⟨T, h₁, h₂, h₃, hT, rfl⟩
    simp [dimΓ_shortExact T hT h₁.2 h₃.2]

theorem dimΓHom_mk (F : (Spec CC).Modules) (hF) :
    dimΓHom (Scheme.CoherentKGroup.mk F hF) = dimΓ F := by
  simp [dimΓHom, Scheme.CoherentKGroup.mk]

/-- The zero sheaf `0^~` on `Spec ℂ`. -/
abbrev zeroModule : (Spec CC).Modules :=
  tilde (ModuleCat.of CC PUnit)

/-- `0^~` is a zero object. -/
theorem isZero_zeroModule : IsZero zeroModule :=
  specEquiv.inverse.map_isZero (ModuleCat.isZero_of_subsingleton _)

/-- `0^~` is coherent. -/
theorem coherent_zeroModule :
    SheafOfModules.IsQuasicoherent zeroModule ∧ SheafOfModules.IsFiniteType zeroModule :=
  coherent_tilde _

/-- `[0] = 0`. -/
theorem mk_zeroModule :
    Scheme.CoherentKGroup.mk zeroModule (coherent_zeroModule) = 0 := by
  have hc := coherent_zeroModule
  have h := WeightFactorSanity.coherentKGroup_mk_shortExact (ShortComplex.mk (𝟙 zeroModule) 0
    (Category.id_comp _))
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance)
      (isZero_zeroModule)).shortExact hc hc hc
  dsimp only at h
  exact add_eq_left.mp h.symm

/-- Isomorphic coherent sheaves have the same class in `K(X)`. -/
theorem mk_eq_of_iso {F F' : (Spec CC).Modules} (e : F ≅ F') (hF hF') :
    Scheme.CoherentKGroup.mk F hF = Scheme.CoherentKGroup.mk F' hF' := by
  have h := WeightFactorSanity.coherentKGroup_mk_shortExact
    (ShortComplex.mk e.hom (0 : F' ⟶ zeroModule) (by simp))
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance)
      (isZero_zeroModule)).shortExact hF hF' (coherent_zeroModule)
  dsimp only at h
  rw [h, mk_zeroModule, add_zero]

/-- On `Spec ℂ`, `[F] = dim_ℂ Γ(F) · [𝒪]`, by induction on the dimension: a nonzero
section `v` gives `0 → ℂ^~ → Γ(F)^~ → (Γ(F)/ℂv)^~ → 0`. -/
theorem mk_eq_dimΓ_smul (n : ℕ) : ∀ (F : (Spec CC).Modules) (hF),
    Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj F) = n →
      Scheme.CoherentKGroup.mk F hF = (n : ℤ) • Scheme.CoherentKGroup.mk _ coherent_unit := by
  induction n with
  | zero =>
    intro F hF hn
    have : Module.Finite CC ((moduleSpecΓFunctor (R := CC)).obj F) :=
      @finite_Γ F hF.2
    have hs : Subsingleton ((moduleSpecΓFunctor (R := CC)).obj F) :=
      Module.finrank_zero_iff.1 hn
    have hz0 : IsZero (specEquiv.functor.obj F) :=
      @ModuleCat.isZero_of_subsingleton _ _ (specEquiv.functor.obj F) hs
    have hz : IsZero F := IsZero.of_iso (specEquiv.inverse.map_isZero hz0)
      (specEquiv.unitIso.app F)
    rw [mk_eq_of_iso (hz.iso isZero_zeroModule) hF coherent_zeroModule, mk_zeroModule,
      Nat.cast_zero, zero_smul]
  | succ n ih =>
    intro F hF hn
    let V := (moduleSpecΓFunctor (R := CC)).obj F
    have : Module.Finite CC V := @finite_Γ F hF.2
    obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := V)).1
      (by rw [hn]; exact Nat.succ_pos n)
    let S : ShortComplex (ModuleCat CC) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.toSpanSingleton CC V v))
        (ModuleCat.ofHom (Submodule.mkQ (CC ∙ v))) (by
          ext
          simp)
    have hS : S.ShortExact :=
      { exact := by
          rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact, LinearMap.exact_iff]
          simp [S, LinearMap.span_singleton_eq_range]
        mono_f := (ModuleCat.mono_iff_injective _).2 (smul_left_injective CC hv)
        epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
    have hS' := hS.map_of_exact specEquiv.inverse
    have hQ : Module.finrank ℂ (V ⧸ CC ∙ v) = n := by
      have h := Submodule.finrank_quotient_add_finrank (CC ∙ v)
      rw [finrank_span_singleton hv] at h
      have hn' : Module.finrank ℂ V = n + 1 := hn
      have h' : Module.finrank ℂ (V ⧸ CC ∙ v) + 1 = Module.finrank ℂ V := h
      omega
    have h₃ := coherent_tilde (ModuleCat.of CC (V ⧸ CC ∙ v))
    have h₂ := coherent_tilde V
    have hE := WeightFactorSanity.coherentKGroup_mk_shortExact _ hS' coherent_unit h₂ h₃
    have e₃ := ih _ h₃ ((finrank_Γ_tilde _).trans hQ)
    have key : ∀ a b : (Spec CC).CoherentKGroup, b = (n : ℤ) • a →
        a + b = ((n + 1 : ℕ) : ℤ) • a := by
      rintro a b rfl
      rw [Nat.cast_succ, add_smul, one_smul, add_comm]
    exact (mk_eq_of_iso (specEquiv.unitIso.app F) hF h₂).trans (hE.trans (key _ _ e₃))

theorem dimΓHom_unit : dimΓHom (Scheme.CoherentKGroup.mk _ coherent_unit) = 1 :=
  (dimΓHom_mk _ coherent_unit).trans dimΓ_unit

/-- `K(Spec ℂ) ≅ ℤ`, `[F] ↦ dim_ℂ Γ(F)`, with inverse `n ↦ n · [𝒪]`. -/
def kPointEquiv : (Spec CC).CoherentKGroup ≃+ ℤ where
  toFun := dimΓHom
  invFun n := n • Scheme.CoherentKGroup.mk _ coherent_unit
  left_inv x := by
    have h : (zmultiplesHom _ (Scheme.CoherentKGroup.mk _ coherent_unit)).comp dimΓHom =
        AddMonoidHom.id _ := by
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      rintro ⟨F, hF⟩
      change dimΓHom (Scheme.CoherentKGroup.mk F hF) • _ = Scheme.CoherentKGroup.mk F hF
      rw [dimΓHom_mk, dimΓ, mk_eq_dimΓ_smul _ F hF rfl]
    exact DFunLike.congr_fun h x
  right_inv n := by
    change dimΓHom (n • _) = n
    rw [map_zsmul, dimΓHom_unit, smul_eq_mul, mul_one]
  map_add' := map_add dimΓHom

theorem kPointEquiv_mk (F : (Spec CC).Modules) (hF) :
    kPointEquiv (Scheme.CoherentKGroup.mk F hF) = dimΓ F :=
  dimΓHom_mk F hF

/-- `Γ(Spec ℂ, 𝒪)`. -/
abbrev R0 : RingCat.{0} := (Spec CC).ringCatSheaf.obj.obj (op ⊤)

/-- `Γ(Spec ℂ, 𝒪) ≅ ℂ` is a field. -/
abbrev fieldR0 : Field R0 :=
  ((Scheme.ΓSpecIso CC).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField ℂ)).toField

/-- `dim_ℂ Γ(F) = dim_{Γ(𝒪)} F(⊤)`. -/
theorem finrank_Γ_eq (M : (Spec CC).Modules) :
    Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj M) =
      Module.finrank R0 (M.val.obj (op ⊤)) := by
  have h := rank_eq_of_equiv_equiv (R := ℂ) (R' := R0)
    (M := (moduleSpecΓFunctor (R := CC)).obj M) (M₁ := M.val.obj (op ⊤))
    (Scheme.ΓSpecIso CC).inv.hom (AddEquiv.refl _)
    (Scheme.ΓSpecIso CC).commRingCatIsoToRingEquiv.symm.bijective (fun c m => by
      have e : ∀ (f : op (⊤ : (Spec CC).Opens) ⟶ op ⊤) (r : R0),
          (Spec CC).ringCatSheaf.obj.map f r = r := by
        intro f r
        rw [Subsingleton.elim f (𝟙 _), (Spec CC).ringCatSheaf.obj.map_id]
        rfl
      exact Eq.trans rfl (congrArg (fun r : R0 => r • (show M.val.obj (op ⊤) from m))
        (e _ ((Scheme.ΓSpecIso CC).inv.hom c))))
  simpa [Module.finrank] using congrArg Cardinal.toNat h

/-- `Spec ℂ` carries the indiscrete topology. -/
theorem str_eq_top : (Spec CC).toPresheafedSpace.carrier.str = ⊤ :=
  Subsingleton.elim _ _

/-- A presheaf of modules on `Spec ℂ` with no sections over `∅` is a sheaf, so its
sheafification has the same global sections. -/
theorem finrank_Γ_sheafification (P : PresheafOfModules (Spec CC).ringCatSheaf.obj)
    (hP : Subsingleton (P.obj (op ⊥))) :
    Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj
      ((PresheafOfModules.sheafification (𝟙 (Spec CC).ringCatSheaf.obj)).obj P)) =
      Module.finrank R0 (P.obj (op ⊤)) := by
  refine (finrank_Γ_eq _).trans ?_
  have hS : TopCat.Presheaf.IsSheaf P.presheaf :=
    TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete str_eq_top _
      (@AddCommGrpCat.isZero_of_subsingleton _ hP).isTerminal
  have : IsIso (CategoryTheory.toSheafify _ P.presheaf) := isIso_toSheafify _ hS
  let u := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (Spec CC).ringCatSheaf.obj)).unit.app P).app (op ⊤)
  have hb : Function.Bijective u.hom :=
    ConcreteCategory.bijective_of_isIso ((CategoryTheory.toSheafify _ P.presheaf).app (op ⊤))
  exact (LinearEquiv.ofBijective u.hom hb).finrank_eq.symm

/-- `M ⊗ N = 0` when `M = 0`. -/
theorem subsingleton_tensor {K : Type} [CommRing K] (M N : Type) [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Subsingleton M] : Subsingleton (M ⊗[K] N) :=
  subsingleton_of_forall_eq 0 fun x => TensorProduct.induction_on x rfl
    (fun m n => by rw [Subsingleton.elim m 0, TensorProduct.zero_tmul])
    (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])

/-- `dim_ℂ Γ((F ⊗ G)^#) = dim_ℂ Γ(F) · dim_ℂ Γ(G)` on `Spec ℂ`. -/
theorem dimΓ_tensor (F G : (Spec CC).Modules) :
    dimΓ ((PresheafOfModules.sheafification (𝟙 (Spec CC).ringCatSheaf.obj)).obj
      (show PresheafOfModules (Spec CC).ringCatSheaf.obj from
        MonoidalCategory.tensorObj
          (C := PresheafOfModules ((Spec CC).presheaf ⋙ forget₂ CommRingCat RingCat))
          F.val G.val)) = dimΓ F * dimΓ G := by
  have key : ∀ (K : Type) [Field K] (M N : Type) [AddCommGroup M] [Module K M]
      [AddCommGroup N] [Module K N],
      Module.finrank K (M ⊗[K] N) = Module.finrank K M * Module.finrank K N :=
    fun _ _ _ _ _ _ _ _ => Module.finrank_tensorProduct
  unfold dimΓ
  rw [finrank_Γ_sheafification _ ?_, finrank_Γ_eq F, finrank_Γ_eq G]
  · exact_mod_cast @key R0 fieldR0 (F.val.obj (op ⊤)) (G.val.obj (op ⊤)) _
      (F.val.obj (op ⊤)).isModule _ (G.val.obj (op ⊤)).isModule
  · have hs : Subsingleton ((modulesSpecToSheaf.obj F).obj.obj (op ⊥)) :=
      ModuleCat.subsingleton_of_isZero ((modulesSpecToSheaf.obj F).isTerminalOfEqEmpty rfl).isZero
    exact @subsingleton_tensor ((Spec CC).presheaf.obj (op ⊥)) _ _ _ _ (F.val.obj (op ⊥)).isModule _
      (G.val.obj (op ⊥)).isModule hs

/-- Isomorphic sheaves have the same `dim_ℂ Γ`. -/
theorem dimΓ_eq_of_iso {F F' : (Spec CC).Modules} (e : F ≅ F') : dimΓ F = dimΓ F' := by
  unfold dimΓ
  rw [((moduleSpecΓFunctor (R := CC)).mapIso e).toLinearEquiv.finrank_eq]

/-- Restriction along an isomorphism and back. -/
def restrictRestrictIso {Y X : Scheme.{0}} (f : Y ⟶ X) [IsIso f] (M : X.Modules) :
    M ≅ (M.restrict f).restrict (inv f) :=
  (Scheme.Modules.restrictFunctorId.app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (IsIso.inv_hom_id f)).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp (inv f) f).app M

/-- `dim_ℂ Γ(𝒪ⁿ) = n`. -/
theorem dimΓ_sigma_unit (n : ℕ) :
    dimΓ (∐ fun _ : Fin n => (SheafOfModules.unit (Spec CC).ringCatSheaf : (Spec CC).Modules)) =
      n := by
  have e := PreservesCoproduct.iso specEquiv.functor
    (fun _ : Fin n => (SheafOfModules.unit (Spec CC).ringCatSheaf : (Spec CC).Modules)) ≪≫
    (biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _
  have h1 : Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj
      (SheafOfModules.unit (Spec CC).ringCatSheaf)) = 1 := by
    have h := dimΓ_unit
    unfold dimΓ at h
    exact_mod_cast h
  have : Module.Finite ℂ ((moduleSpecΓFunctor (R := CC)).obj
      (SheafOfModules.unit (Spec CC).ringCatSheaf)) :=
    Module.finite_of_finrank_eq_succ h1
  have h2 : Module.finrank ℂ ((moduleSpecΓFunctor (R := CC)).obj
      (∐ fun _ : Fin n => (SheafOfModules.unit (Spec CC).ringCatSheaf : (Spec CC).Modules))) =
      Module.finrank ℂ (Fin n → (moduleSpecΓFunctor (R := CC)).obj
        (SheafOfModules.unit (Spec CC).ringCatSheaf)) :=
    e.toLinearEquiv.finrank_eq
  unfold dimΓ
  rw [h2, Module.finrank_pi_fintype, h1]
  simp

/-- A locally free sheaf of rank `n` on `Spec ℂ` has `dim_ℂ Γ = n`. -/
theorem dimΓ_of_locallyFree (F : (Spec CC).Modules) (n : ℕ)
    (h : ∀ x : Spec CC, ∃ U : (Spec CC).Opens, x ∈ U ∧ Nonempty (F.restrict U.ι ≅
      ∐ fun _ : Fin n => (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))) :
    dimΓ F = n := by
  obtain ⟨U, hx, ⟨e⟩⟩ := h default
  obtain rfl := eq_top_of_mem _ hx
  have : IsIso (⊤ : (Spec CC).Opens).ι := (Spec CC).topIso.isIso_hom
  let g := inv (⊤ : (Spec CC).Opens).ι
  refine (dimΓ_eq_of_iso (restrictRestrictIso _ F ≪≫
    (Scheme.Modules.restrictFunctor g).mapIso e ≪≫
    PreservesCoproduct.iso (Scheme.Modules.restrictFunctor g) _ ≪≫
    Sigma.mapIso fun _ => Scheme.Modules.restrictUnitIso g)).trans (dimΓ_sigma_unit n)

/-- `p_* 𝒪 ≅ 𝒪` for a closed immersion `p : Spec ℂ ⟶ Spec ℂ` (an isomorphism). -/
theorem dimΓ_pushforward_unit (p : Spec CC ⟶ Spec CC) [IsClosedImmersion p] :
    dimΓ ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit (Spec CC).ringCatSheaf)) = 1 := by
  have : Surjective p := ⟨fun y => ⟨y, Subsingleton.elim (α := PrimeSpectrum ℂ) _ _⟩⟩
  have : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  refine (dimΓ_eq_of_iso (restrictRestrictIso p _ ≪≫
    (Scheme.Modules.restrictFunctor (inv p)).mapIso
      ((Scheme.Modules.restrictFunctorAdjCounitIso p).app _) ≪≫
    Scheme.Modules.restrictUnitIso (inv p))).trans dimΓ_unit

/-- The grading of `H^•(pt, ℂ) = ℂ`: all of `ℂ` sits in degree `0`. -/
def pointGrading : ℕ → Submodule ℂ ℂ := fun k => if k = 0 then ⊤ else ⊥

theorem mem_pointGrading_zero (x : ℂ) : x ∈ pointGrading 0 := by
  simp [pointGrading]

theorem eq_zero_of_mem_pointGrading {k : ℕ} (hk : k ≠ 0) {x : ℂ} (hx : x ∈ pointGrading k) :
    x = 0 := by
  simpa [pointGrading, hk] using hx

instance pointGrading_gradedMonoid : SetLike.GradedMonoid pointGrading where
  one_mem := mem_pointGrading_zero 1
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi hj
        exact mem_pointGrading_zero _
      · rw [eq_zero_of_mem_pointGrading hj hb, mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_pointGrading hi ha, zero_mul]
      exact zero_mem _

/-- `H^•(pt, ℂ) = ℂ` is graded, concentrated in degree `0`. -/
instance pointGradedAlgebra : GradedAlgebra pointGrading :=
  GradedAlgebra.ofAlgHom pointGrading (Algebra.ofId ℂ _) (Subsingleton.elim _ _) fun i x => by
    by_cases hi : i = 0
    · subst hi
      rw [Algebra.ofId_apply, DirectSum.algebraMap_apply]
      congr 1
    · obtain ⟨x, hx⟩ := x
      obtain rfl := eq_zero_of_mem_pointGrading hi hx
      rw [Submodule.coe_mk, map_zero]
      exact (map_zero (DirectSum.of (fun i => ↥(pointGrading i)) i)).symm

/-- `ch : K(pt)_ℂ = ℂ ⊗ K(pt) ≃ ℂ ⊗ ℤ = ℂ`, the rank. -/
def pointCh : ℂ ⊗[ℤ] (Spec CC).CoherentKGroup ≃ₗ[ℂ] ℂ :=
  AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) kPointEquiv.toIntLinearEquiv
    ≪≫ₗ AlgebraTensorModule.rid ℤ ℂ ℂ

theorem pointCh_mk (F : (Spec CC).Modules) (hF) :
    pointCh (1 ⊗ₜ Scheme.CoherentKGroup.mk F hF) = (dimΓ F : ℂ) := by
  have e : kPointEquiv (Scheme.CoherentKGroup.mk F hF) = dimΓ F := kPointEquiv_mk F hF
  simp [pointCh, e]

/-- The Chern character of the point `X = Spec ℂ` (the variety `V` of §24 when
`r = dim V = 0`): `H = H^•(pt, ℂ) = ℂ` in degree `0`, orientation `H⁰ = ℂ`, and
`ch[F] = dim_ℂ Γ(F)`, so `ch[𝒪] = 1`, `ch[F ⊗ G] = ch[F] ch[G]`, `ch[𝒪ⁿ] = n`, `ch[p_* 𝒪] = 1`.
See more: clay-harmonic-analysis-trace-formula, §24.6.
Catalogue: nt-def-cohomological-weight-factor-v-m-g1-g2-h-v-c. -/
def pointChernCharacter : (Spec (.of ℂ)).ChernCharacter ℂ where
  toLinearEquiv := pointCh
  map_unit h := (pointCh_mk _ h).trans (by rw [dimΓ_unit, Int.cast_one])
  𝒜 := pointGrading
  gradedAlgebra := pointGradedAlgebra
  r := 0
  top k hk := by simp [pointGrading, show k ≠ 0 by omega]
  ori := LinearEquiv.ofTop _ (by simp [pointGrading])
  map_mul F G hF hG hFG _ _ :=
    (pointCh_mk _ hFG).trans ((congrArg Int.cast (dimΓ_tensor F G)).trans
      ((Int.cast_mul _ _).trans (congrArg₂ (· * ·) (pointCh_mk F hF).symm (pointCh_mk G hG).symm)))
  rank_eq F hF n hloc := by
    rw [DirectSum.decompose_of_mem_same _ (mem_pointGrading_zero _), pointCh_mk,
      dimΓ_of_locallyFree F n hloc, Int.cast_natCast]
  sub_one_mem L hL hloc := by
    rw [pointCh_mk, dimΓ_of_locallyFree L 1 hloc, Nat.cast_one, Int.cast_one, sub_self]
    exact zero_mem _
  map_exp L hL hloc := by
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pointCh_mk, dimΓ_of_locallyFree L 1 hloc, Nat.cast_one, Int.cast_one]
  ori_point p _ h := by
    rw [LinearEquiv.ofTop_apply, DirectSum.decompose_of_mem_same _ (mem_pointGrading_zero _),
      pointCh_mk, dimΓ_pushforward_unit, Int.cast_one]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℙ¹_ℂ = Proj ℂ[x₀, x₁]`, the carrier of the first nondegenerate Chern character
(`H = ℂ[t]/(t²)`, `r = 1`, `ch[𝒪(k)] = 1 + k t`). Its twisting sheaves `𝒪(k)` and `K(ℙ¹_ℂ) ≅ ℤ²` are not built:
Mathlib has no `𝒪`-modules on `Proj` (no `Proj.twistingSheaf`) and no coherent cohomology. -/
def projectiveLineC : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)

end NT.Witnesses.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor
