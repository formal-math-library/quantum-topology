/-
The sections of an inverse image of a D-module on affine opens.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBaseChange
import Canon.Lemmas.SatakeCategory.InverseImageStalk

/-!
# Sections of a universal map of D-modules

Let `M → N` be a map over `f : Z → X` out of a quasi-coherent D-module whose comparisons
`O_z ⊗ M_(f z) → N_z` are bijective. Then `N` has underlying module the pullback of that of `M`, so
it is quasi-coherent, and for affine opens `V ⊆ f⁻¹ U` its sections over `V` are the base change of
the sections of `M` over `U`. For smooth `X` and `Z` this holds for universal maps.

## Main results

* `DerivedGeometry.DModuleMap.pullbackHom`: the map `f^* M → N` given by a map over `f`.
* `DerivedGeometry.DModuleMap.isBaseChangeMap_of_bijective`.
* `DerivedGeometry.DModuleMap.IsUniversal.isIso_pullbackHom`.
* `DerivedGeometry.DModuleMap.IsUniversal.isBaseChangeMap`: sections on affine opens.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

/-- The module structure of a stalk of the underlying module is that through operators of order
zero. -/
theorem stalkSMul_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)
    (a : X.left.presheaf.stalk x) (y : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) :
    letI : Module ↑(X.left.presheaf.stalk x) ↑(((forgetAction X).obj M).presheaf.stalk x) :=
      Scheme.Modules.presheafStalkModule (R := X.left.presheaf) ((forgetAction X).obj M).val x
    (HSMul.hSMul (α := X.left.presheaf.stalk x)
      (β := ↑(((forgetAction X).obj M).presheaf.stalk x)) a y : _) = stalkCoeff X x a • y := by
  obtain ⟨U₁, hU₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf a
  obtain ⟨U₂, hU₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
  have hx : x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
      x hx a,
    ← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
      x hx m, stalkCoeff_germ]
  exact (PresheafOfModules.germ_smul (R := X.left.presheaf) ((forgetAction X).obj M).val x _ hx _
    _).symm.trans (PresheafOfModules.germ_ringCat_smul M.val x _ hx _ _)

namespace DModuleMap

variable {f : Z ⟶ X} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap f M N)

/-- A map over `f` as a map of modules to the direct image. -/
def toDirectImage :
    (forgetAction X).obj M ⟶ (Scheme.Modules.pushforward f.left).obj ((forgetAction Z).obj N) :=
  ⟨PresheafOfModules.homMk φ.toPushforward fun U a m => φ.app_smul U.unop a m⟩

/-- The map `f^* M → N` of modules given by a map of D-modules over `f`. -/
def pullbackHom :
    (Scheme.Modules.pullback f.left).obj ((forgetAction X).obj M) ⟶ (forgetAction Z).obj N :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm φ.toDirectImage

theorem pullbackHom_app_pullbackSection {U : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ f.left ⁻¹ᵁ U) (m : DSections M U) :
    φ.pullbackHom.app V
        (Scheme.Modules.pullbackSectionHom f.left ((forgetAction X).obj M) h m) =
      restrictDSection N h (φ.app U m) :=
  Scheme.Modules.homEquiv_symm_app_pullbackSection f.left φ.toDirectImage h m

end DModuleMap

end DerivedGeometry

namespace DerivedGeometry.DModuleMap

attribute [local instance] sectionsAlgebra

section Bijective

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModuleMap f M N}
  (hφ : ∀ z : Z.left,
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    Function.Bijective (φ.stalkBaseChange z))
  [((forgetAction X).obj M).IsQuasicoherent]

include hφ

/-- If `O_z ⊗ M_(f z) → N_z` is bijective at every point, then `f^* M → N` is bijective on
stalks. -/
theorem bijective_stalkFunctor_map_pullbackHom (z : Z.left) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor Ab.{u} z).map φ.pullbackHom.mapPresheaf) := by
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f.left z ∈ (⊤ : X.left.Opens) from trivial)
  obtain ⟨V, hV, hzV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (show z ∈ f.left ⁻¹ᵁ U from hzU)
  let P := (Scheme.Modules.pullback f.left).obj ((forgetAction X).obj M)
  have : P.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback_obj _ _
  let : Module ↑(Z.left.presheaf.stalk z) ↑(P.presheaf.stalk z) :=
    Scheme.Modules.presheafStalkModule (R := Z.left.presheaf) P.val z
  let A := X.left.presheaf.stalk (f.left z)
  let B := Z.left.presheaf.stalk z
  let ρ : A →+* B := (f.left.stalkMap z).hom
  let : Algebra A B := ρ.toAlgebra
  let := stalkFunctionModule M (f.left z)
  let := stalkFunctionModule N z
  -- germs at `f z` followed by base change
  let gU := (X.left.presheaf.germ U (f.left z) hzU).hom
  let := stalkAlgebra X hzU
  have := hU.isLocalization_stalk ⟨f.left z, hzU⟩
  let MU := Γ((forgetAction X).obj M, U)
  let Mx := ↑(TopCat.Presheaf.stalk M.val.presheaf (f.left z))
  let g₁ : MU →+ Mx := (TopCat.Presheaf.germ M.val.presheaf U (f.left z) hzU).hom
  have hg₁ : gU.IsBaseChangeMap g₁ := by
    let := Scheme.Modules.stalkModuleSections ((forgetAction X).obj M) hzU
    let : Module Γ(X.left, U) Mx := Module.compHom Mx gU
    have : IsScalarTower Γ(X.left, U) A Mx := .of_algebraMap_smul fun _ _ => rfl
    let l : MU →ₗ[Γ(X.left, U)] Mx :=
      { g₁ with
        map_smul' := fun r s =>
          ((Scheme.Modules.germLinearMap ((forgetAction X).obj M) hzU).map_smul r s).trans
            (stalkSMul_eq M (f.left z) (gU r) (g₁ s)) }
    have hl : IsLocalizedModule (hU.primeIdealOf ⟨f.left z, hzU⟩).asIdeal.primeCompl l := by
      have h := Scheme.Modules.isLocalizedModule_germLinearMap
        (M := (forgetAction X).obj M) hU hzU
      have hs : ∀ (r : Γ(X.left, U)) (y : Mx), r • y =
          (HSMul.hSMul (α := Γ(X.left, U))
            (β := ↑(((forgetAction X).obj M).presheaf.stalk (f.left z))) r y : _) :=
        fun r y => (stalkSMul_eq M (f.left z) (gU r) y).symm
      refine ⟨fun s => ?_, fun y => ?_, fun {a b} hab => h.exists_of_eq hab⟩
      · have hu := h.map_units s
        rw [Module.End.isUnit_iff] at hu ⊢
        refine ⟨fun a b hab => hu.1 ((hs _ a).symm.trans (hab.trans (hs _ b))), fun y => ?_⟩
        obtain ⟨a, ha⟩ := hu.2 y
        exact ⟨a, (hs _ a).trans ha⟩
      · obtain ⟨⟨a, s⟩, hs'⟩ := h.surj y
        exact ⟨⟨a, s⟩, (hs _ y).trans hs'⟩
    exact .of_isBaseChange ((isLocalizedModule_iff_isBaseChange
      (hU.primeIdealOf ⟨f.left z, hzU⟩).asIdeal.primeCompl A l).1 hl) rfl fun _ => rfl
  let t : Mx →+ B ⊗[A] Mx := (TensorProduct.mk A B Mx 1).toAddMonoidHom
  have ht : ρ.IsBaseChangeMap t :=
    .of_isBaseChange (TensorProduct.isBaseChange A Mx B) rfl fun _ => rfl
  have hu₂ := hg₁.comp ht
  -- pulled back sections followed by germs at `z`
  let gV := (Z.left.presheaf.germ V z hzV).hom
  let g₂ : Γ(P, V) →+ ↑(P.presheaf.stalk z) := (P.presheaf.germ V z hzV).hom
  have hg₂ : gV.IsBaseChangeMap g₂ := by
    let := Scheme.Modules.stalkModuleSections P hzV
    let := stalkAlgebra Z hzV
    have := hV.isLocalization_stalk ⟨z, hzV⟩
    have : IsScalarTower Γ(Z.left, V) B ↑(P.presheaf.stalk z) :=
      .of_algebraMap_smul fun _ _ => rfl
    have := Scheme.Modules.isLocalizedModule_germLinearMap (M := P) hV hzV
    exact .of_isBaseChange ((isLocalizedModule_iff_isBaseChange
      (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl B
      (Scheme.Modules.germLinearMap P hzV)).1 this) rfl fun _ => rfl
  have hu₁ := (Scheme.Modules.isBaseChangeMap_pullbackSection f.left
    ((forgetAction X).obj M) hU hV hVU).comp hg₂
  have hring : gV.comp (f.left.appLE U V hVU).hom = ρ.comp gU := RingHom.ext fun a => by
    change Z.left.presheaf.germ V z hzV (f.left.appLE U V hVU a) =
      f.left.stalkMap z (X.left.presheaf.germ U (f.left z) hzU a)
    rw [Scheme.Hom.germ_stalkMap_apply]
    exact TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE hVU) z hzV _
  rw [hring] at hu₁
  -- compare through the stalks
  let θ : ↑(P.presheaf.stalk z) →ₗ[B] ↑(TopCat.Presheaf.stalk N.val.presheaf z) :=
    { toFun := (TopCat.Presheaf.stalkFunctor Ab.{u} z).map φ.pullbackHom.mapPresheaf
      map_add' := fun x y => map_add _ x y
      map_smul' := fun b y => by
        obtain ⟨V₁, hV₁, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z.left.presheaf b
        obtain ⟨V₂, hV₂, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf y
        have hz : z ∈ V₁ ⊓ V₂ := ⟨hV₁, hV₂⟩
        rw [← TopCat.Presheaf.germ_res_apply Z.left.presheaf
            (homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) z hz b,
          ← TopCat.Presheaf.germ_res_apply P.presheaf
            (homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) z hz y]
        refine (congrArg _
          (PresheafOfModules.germ_smul (R := Z.left.presheaf) P.val z _ hz _ _).symm).trans ?_
        refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ z hz _ _).trans ?_
        refine (congrArg _ (Scheme.Modules.Hom.app_smul φ.pullbackHom _ _)).trans ?_
        refine (PresheafOfModules.germ_smul (R := Z.left.presheaf) ((forgetAction Z).obj N).val z
          _ hz _ _).trans ?_
        refine (stalkSMul_eq N z _ _).trans (congrArg (fun w => stalkCoeff Z z _ • w) ?_)
        exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V₁ ⊓ V₂) z hz
          φ.pullbackHom.mapPresheaf _).symm }
  let β : B ⊗[A] Mx ≃+ ↑(TopCat.Presheaf.stalk N.val.presheaf z) :=
    AddEquiv.ofBijective (φ.stalkBaseChange z) (hφ z)
  have hβsmul : ∀ (b : B) (y : B ⊗[A] Mx), β (b • y) = b • β y := fun b y => by
    change φ.stalkBaseChange z (b • y) = stalkCoeff Z z b • φ.stalkBaseChange z y
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add y y' hy hy' => simp only [smul_add, map_add, hy, hy']
    | tmul b' y =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, DModuleMap.stalkBaseChange_tmul,
        DModuleMap.stalkBaseChange_tmul, map_mul, mul_smul]
  have hu₃ : (ρ.comp gU).IsBaseChangeMap (β.toAddMonoidHom.comp (t.comp g₁)) :=
    hu₂.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _) β
      (fun _ _ => rfl) hβsmul fun _ => rfl
  refine hu₁.bijective_of_comp hu₃ θ fun s => ?_
  change _ = φ.stalkBaseChange z
    ((1 : B) ⊗ₜ TopCat.Presheaf.germ M.val.presheaf U (f.left z) hzU s)
  rw [DModuleMap.stalkBaseChange_tmul, map_one, one_smul]
  refine Eq.trans ?_ (φ.stalkHom_germ z hzU s).symm
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V z hzV φ.pullbackHom.mapPresheaf _).trans ?_
  refine (congrArg _ (φ.pullbackHom_app_pullbackSection hVU s)).trans ?_
  exact TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE hVU) z hzV _

/-- Then `f^* M → N` is an isomorphism. -/
theorem isIso_pullbackHom_of_bijective :
    IsIso φ.pullbackHom := by
  have h : ∀ z, IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} z).map φ.pullbackHom.mapPresheaf) :=
    fun z => (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_stalkFunctor_map_pullbackHom hφ z)
  let F : TopCat.Sheaf Ab.{u} Z.left.toTopCat :=
    ⟨((Scheme.Modules.pullback f.left).obj ((forgetAction X).obj M)).presheaf,
      Scheme.Modules.isSheaf _⟩
  let G : TopCat.Sheaf Ab.{u} Z.left.toTopCat :=
    ⟨((forgetAction Z).obj N).presheaf, Scheme.Modules.isSheaf _⟩
  let g : F ⟶ G := ⟨φ.pullbackHom.mapPresheaf⟩
  have : ∀ z : Z.left.toTopCat, IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} z).map g.1) := h
  have : IsIso g := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso g
  have hp : IsIso φ.pullbackHom.mapPresheaf :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab.{u} Z.left.toTopCat) g
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V => ?_
  exact (NatTrans.isIso_iff_isIso_app _).1 hp (op V)

/-- Then `N` is quasi-coherent. -/
theorem isQuasicoherent_of_bijective :
    ((forgetAction Z).obj N).IsQuasicoherent :=
  have := isIso_pullbackHom_of_bijective hφ
  have := Scheme.Modules.isQuasicoherent_pullback_obj f.left ((forgetAction X).obj M)
  Scheme.Modules.isQuasicoherent_of_iso (asIso φ.pullbackHom)

/-- Then the sections of `N` over an affine open are the base change of the sections of `M` over
an affine open below it. -/
theorem isBaseChangeMap_of_bijective {U : X.left.Opens} {V : Z.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f.left ⁻¹ᵁ U) :
    (f.left.appLE U V h).hom.IsBaseChangeMap (M := Γ((forgetAction X).obj M, U))
      (N := Γ((forgetAction Z).obj N, V)) ((restrictDSection N h).comp (φ.app U)) := by
  have := isIso_pullbackHom_of_bijective hφ
  refine (Scheme.Modules.isBaseChangeMap_pullbackSection f.left ((forgetAction X).obj M) hU hV
    h).of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _)
    (AddEquiv.ofBijective (φ.pullbackHom.app V).hom
      (ConcreteCategory.bijective_of_isIso (φ.pullbackHom.app V)))
    (fun _ _ => rfl) (fun s y => Scheme.Modules.Hom.app_smul φ.pullbackHom s y) fun x => ?_
  exact (φ.pullbackHom_app_pullbackSection h x).symm

end Bijective

namespace IsUniversal

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] {f : Z ⟶ X}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModuleMap f M N}

/-- The stalks of an inverse image are the base changes, at every point. -/
theorem bijective_stalkBaseChange_all (hφ : φ.IsUniversal) (z : Z.left) :
    letI := (f.left.stalkMap z).hom.toAlgebra
    letI := stalkFunctionModule M (f.left z)
    Function.Bijective (φ.stalkBaseChange z) :=
  let ⟨_, hzU, hU, _, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (f.left z)
  let ⟨_, hzW, hW, _, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem Z z
  hφ.bijective_stalkBaseChange f hU c hW e hzW hzU

/-- The map `f^* M → N` of a universal map is bijective on stalks. -/
theorem bijective_stalkFunctor_map (hφ : φ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent]
    (z : Z.left) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor Ab.{u} z).map φ.pullbackHom.mapPresheaf) :=
  bijective_stalkFunctor_map_pullbackHom hφ.bijective_stalkBaseChange_all z

/-- The underlying module of an inverse image is the pullback of the underlying module. -/
theorem isIso_pullbackHom (hφ : φ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent] :
    IsIso φ.pullbackHom :=
  isIso_pullbackHom_of_bijective hφ.bijective_stalkBaseChange_all

/-- An inverse image of a quasi-coherent D-module is quasi-coherent. -/
theorem isQuasicoherent (hφ : φ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent] :
    ((forgetAction Z).obj N).IsQuasicoherent :=
  isQuasicoherent_of_bijective hφ.bijective_stalkBaseChange_all

/-- The sections of an inverse image over an affine open are the base change of the sections over
an affine open below it. -/
theorem isBaseChangeMap (hφ : φ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent]
    {U : X.left.Opens} {V : Z.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f.left ⁻¹ᵁ U) :
    (f.left.appLE U V h).hom.IsBaseChangeMap (M := Γ((forgetAction X).obj M, U))
      (N := Γ((forgetAction Z).obj N, V)) ((restrictDSection N h).comp (φ.app U)) :=
  isBaseChangeMap_of_bijective hφ.bijective_stalkBaseChange_all hU hV h

end IsUniversal

end DerivedGeometry.DModuleMap
