import Canon.Lemmas.Algebra.Homology.ExtOfFullyFaithful
import Canon.Lemmas.Algebra.Homology.ExtSigma
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.InjectiveSections
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InductionCoherent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.DModuleCover

/-!
# Extensions of quasi-coherent D-modules among all D-modules

On a smooth separated scheme of finite type over a field of characteristic zero, the extensions
of quasi-coherent D-modules in the category of quasi-coherent ones are those in the category of
all sheaves of D-modules. On an affine scheme a quasi-coherent module is a quotient of a free one,
which has no higher extensions by quasi-coherent modules; the direct image from an affine open
carries this to the scheme, and every injective quasi-coherent module is a summand of a sum of
such direct images.

## Main results

* `ClassicalLanglands.subsingleton_ext_of_injective_dModule_of_isAffine`: the affine case.
* `ClassicalLanglands.subsingleton_ext_pushforwardDModules`: direct images.
* `ClassicalLanglands.mapExtAddHom_bijective_dModule`: the comparison.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
open CategoryTheory.Abelian

namespace SatakeTheory.RankOne.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] hasExt_differentialOperatorSheaf

/-- Sheaves of D-modules have enough injectives. -/
theorem enoughInjectives_differentialOperatorSheaf {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) :
    EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  inferInstance

attribute [local instance] enoughInjectives_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Unit

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Maps out of the free module on one generator are the global sections. -/
theorem bijective_unit_hom_app_top (M : SheafOfModules.{u} R) :
    Function.Bijective fun f : SheafOfModules.unit R ⟶ M =>
      f.val.app (op (⊤ : Opens T)) (1 : R.obj.obj (op ⊤)) := by
  have key : (fun f : SheafOfModules.unit R ⟶ M =>
      f.val.app (op (⊤ : Opens T)) (1 : R.obj.obj (op ⊤))) =
      (fun s : M.sections => s.val (op ⊤)) ∘ M.unitHomEquiv := rfl
  rw [key]
  refine Function.Bijective.comp ⟨fun s t h => ?_, fun m => ?_⟩ M.unitHomEquiv.bijective
  · refine Subtype.ext (funext fun V => ?_)
    rw [← s.2 (homOfLE (le_top : V.unop ≤ ⊤)).op, ← t.2 (homOfLE (le_top : V.unop ≤ ⊤)).op]
    exact congrArg _ h
  · refine ⟨⟨fun V => M.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op m, fun {V W} i => ?_⟩, ?_⟩
    · exact (congr((ConcreteCategory.hom $((M.val.presheaf.map_comp
        (homOfLE (le_top : V.unop ≤ ⊤)).op i))) m)).symm
    · exact congr((ConcreteCategory.hom $(M.val.presheaf.map_id (op ⊤))) m)

/-- The free module on the whole space is the free module on one generator. -/
def freeOnTopIso : SheafOfModules.freeOn R (⊤ : Opens T) ≅ SheafOfModules.unit R :=
  let e (M : SheafOfModules.{u} R) := (SheafOfModules.freeOnEquiv (R := R) ⊤ M).toEquiv.trans
    (Equiv.ofBijective _ (bijective_unit_hom_app_top M)).symm
  let e' (M : SheafOfModules.{u} R) := (e M).symm
  have he {M N : SheafOfModules.{u} R} (f : SheafOfModules.freeOn R ⊤ ⟶ M) (g : M ⟶ N) :
      e N (f ≫ g) = e M f ≫ g := by
    refine (bijective_unit_hom_app_top N).1 ?_
    refine (Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_unit_hom_app_top N)) _).trans ?_
    refine (SheafOfModules.freeOnEquiv_comp f g).trans ?_
    exact congrArg (g.val.app (op ⊤))
      (Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_unit_hom_app_top M)) _).symm
  Coyoneda.ext _ _ (fun {M} => e M) (fun {M} => e' M) (fun _ => (e _).symm_apply_apply _)
    (fun _ => (e _).apply_symm_apply _) fun {M N} f g => (e N).injective <| by
      rw [he, (e N).apply_symm_apply, (e M).apply_symm_apply]

end Unit

/-- On an affine scheme the free module has no higher extensions by quasi-coherent ones. -/
theorem subsingleton_ext_unit_of_isAffine [IsAffine X.left]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
    (n : ℕ) :
    Subsingleton (Ext (SheafOfModules.unit (differentialOperatorSheaf X)) N (n + 1)) := by
  have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
    (structureToDifferentialOperatorSheaf X) (isAffineOpen_top X.left) N hN n
  refine subsingleton_of_forall_eq 0 fun α => ?_
  rw [← Ext.mk₀_id_comp α, ← (freeOnTopIso (R := differentialOperatorSheaf X)).inv_hom_id,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add _) (by omega),
    this.elim (Ext.comp (Ext.mk₀ _) α _) 0, Ext.comp_zero]

section Affine

variable [Smooth X.hom] [IsAffine X.left]

/-- On an affine scheme a quasi-coherent D-module is a quotient of a free one. -/
theorem exists_epi_sigma_unit {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) :
    ∃ (ι : Type u) (π : (∐ fun _ : ι => SheafOfModules.unit (differentialOperatorSheaf X)) ⟶ M),
      Epi π ∧ isQuasicoherentDModule X
        (∐ fun _ : ι => SheafOfModules.unit (differentialOperatorSheaf X)) := by
  refine ⟨M.val.obj (op ⊤), Sigma.desc fun m =>
    (Equiv.ofBijective _ (bijective_unit_hom_app_top M)).symm m, ?_, ?_⟩
  · have hP := (isQuasicoherentDModule X).prop_colimit
      (Discrete.functor fun _ : M.val.obj (op (⊤ : X.left.Opens)) =>
        SheafOfModules.unit (differentialOperatorSheaf X)) fun _ => isQuasicoherentDModule_unit
    refine epi_of_forall_surjective _ hP hM (fun _ : PUnit.{1} => ⊤)
      (fun _ => isAffineOpen_top X.left) (iSup_const) fun _ m => ?_
    refine ⟨(Sigma.ι (fun _ : M.val.obj (op ⊤) =>
      SheafOfModules.unit (differentialOperatorSheaf X)) m).val.app (op ⊤)
        (1 : (differentialOperatorSheaf X).obj.obj (op ⊤)), ?_⟩
    refine Eq.trans ?_
      ((Equiv.ofBijective _ (bijective_unit_hom_app_top M)).apply_symm_apply m)
    exact congr(($(Sigma.ι_desc (fun m =>
      (Equiv.ofBijective _ (bijective_unit_hom_app_top M)).symm m) m)).val.app (op ⊤)
        (1 : (differentialOperatorSheaf X).obj.obj (op ⊤)))
  · exact (isQuasicoherentDModule X).prop_colimit _ fun _ => isQuasicoherentDModule_unit

/-- **On an affine scheme injective quasi-coherent D-modules have no higher extensions by
quasi-coherent ones, among all D-modules.** -/
theorem subsingleton_ext_of_injective_dModule_of_isAffine (J : DModule X) [Injective J] (n : ℕ) :
    ∀ {M : SheafOfModules.{u} (differentialOperatorSheaf X)}, isQuasicoherentDModule X M →
      Subsingleton (Ext M J.obj (n + 1)) := by
  induction n with
  | zero =>
    intro M hM
    obtain ⟨ι, π, hπ, hP⟩ := exists_epi_sigma_unit hM
    let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel π }
    have hK : isQuasicoherentDModule X S.X₁ := isQuasicoherentDModule_kernel π hP hM
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have := Ext.subsingleton_sigma (fun _ : ι => SheafOfModules.unit (differentialOperatorSheaf X))
      0 J.obj fun _ m => subsingleton_ext_unit_of_isAffine J.property m
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ α (Subsingleton.elim _ _)
      (show 1 + 0 = 0 + 1 from rfl)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    let i : (⟨S.X₁, hK⟩ : DModule X) ⟶ ⟨S.X₂, hP⟩ := ObjectProperty.homMk S.f
    have : Mono i := (isQuasicoherentDModule X).ι.mono_of_mono_map
      (inferInstanceAs (Mono (kernel.ι π)))
    let f' : (⟨S.X₁, hK⟩ : DModule X) ⟶ J := ObjectProperty.homMk f
    have hf : S.f ≫ (Injective.factorThru f' i).hom = f :=
      congrArg (fun g => ((isQuasicoherentDModule X).ι.map g))
        (Injective.comp_factorThru f' i)
    rw [← hf, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by omega),
      hS.extClass_comp, Ext.zero_comp]
  | succ n ih =>
    intro M hM
    obtain ⟨ι, π, hπ, hP⟩ := exists_epi_sigma_unit hM
    let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel π }
    have := ih (isQuasicoherentDModule_kernel π hP hM)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have := Ext.subsingleton_sigma (fun _ : ι => SheafOfModules.unit (differentialOperatorSheaf X))
      (n + 1) J.obj fun _ m => subsingleton_ext_unit_of_isAffine J.property m
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ α (Subsingleton.elim _ _)
      (show 1 + (n + 1) = n + 1 + 1 by omega)
    rw [Subsingleton.elim β 0, Ext.comp_zero]

end Affine

section OpenImmersion

variable {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X) [IsOpenImmersion j.left]
  [IsAffineHom j.left]

/-- The direct image along an affine open immersion keeps the short exactness of sequences whose
first term is acyclic on affine opens. -/
theorem shortExact_map_pushforwardDModules
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf V))} (hS : S.ShortExact)
    (h : ∀ U : V.left.Opens, IsAffineOpen U → ((forgetAction V).obj S.X₁).IsAcyclicOn U) :
    (S.map (pushforwardDModules j)).ShortExact := by
  have := Scheme.Modules.shortExact_map_pushforward (g := j.left) (hS.map_of_exact (forgetAction V))
    fun U hU => h U hU 0
  have h' := ShortComplex.shortExact_of_iso
    (S.mapNatIso (forgetActionPushforwardIso j)).symm this
  have : (forgetAction X).Faithful :=
    have : (forgetAction X ⋙ Scheme.Modules.toAbSheaf (X := X.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.left))
  exact
    { exact := (forgetAction X).reflects_exact_of_faithful _ h'.exact
      mono_f := (forgetAction X).mono_of_mono_map h'.mono_f
      epi_g := (forgetAction X).epi_of_epi_map h'.epi_g }

/-- Extensions by a direct image from an affine open immersion of a module acyclic on affine
opens vanish if those by the module do. -/
theorem subsingleton_ext_pushforwardDModules
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (n : ℕ) :
    ∀ (W : SheafOfModules.{u} (differentialOperatorSheaf V)),
      (∀ U : V.left.Opens, IsAffineOpen U → ((forgetAction V).obj W).IsAcyclicOn U) →
      Subsingleton (Ext ((restrictDModules j).obj M) W (n + 1)) →
      Subsingleton (Ext M ((pushforwardDModules j).obj W) (n + 1)) := by
  have : (pushforwardDModules j).IsRightAdjoint := (restrictDModulesAdjunction j).isRightAdjoint
  induction n with
  | zero =>
    intro W hW hM
    let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
      ShortComplex.mk (Injective.ι W) (cokernel.π (Injective.ι W)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel S.f) }
    have hS' := shortExact_map_pushforwardDModules j hS hW
    have : Injective (S.map (pushforwardDModules j)).X₂ :=
      (restrictDModulesAdjunction j).map_injective _ (Injective.injective_under W)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' α (Ext.eq_zero_of_injective _)
      (zero_add 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    let f' := ((restrictDModulesAdjunction j).homEquiv M S.X₃).symm f
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀ f') (zero_add 1) (hM.elim _ _)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    have hf : (restrictDModulesAdjunction j).homEquiv M S.X₂ g ≫
        (S.map (pushforwardDModules j)).g = f := by
      refine ((restrictDModulesAdjunction j).homEquiv_naturality_right g S.g).symm.trans ?_
      rw [(Ext.mk₀_bijective _ _).1 hy]
      exact Equiv.apply_symm_apply _ _
    rw [← hf, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (by omega),
      hS'.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro W hW hM
    let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
      ShortComplex.mk (Injective.ι W) (cokernel.π (Injective.ι W)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel S.f) }
    have hS' := shortExact_map_pushforwardDModules j hS hW
    have hI : Injective S.X₂ := Injective.injective_under W
    have : Injective (S.map (pushforwardDModules j)).X₂ :=
      (restrictDModulesAdjunction j).map_injective _ hI
    have hC : ∀ U : V.left.Opens, IsAffineOpen U → ((forgetAction V).obj S.X₃).IsAcyclicOn U :=
      fun U hU => Scheme.Modules.isAcyclicOn_of_shortExact (hS.map_of_exact (forgetAction V))
        (hW U hU) ((isFlasque_forgetAction_of_injective S.X₂).isAcyclicOn U)
    have := ih S.X₃ hC (subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ hS x (n₁ := n + 1 + 1) rfl (hM.elim _ _)
      rw [Ext.eq_zero_of_injective y, Ext.zero_comp])
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' α (Ext.eq_zero_of_injective _) rfl
    exact (congrArg (fun z => Ext.comp z _ _) (this.elim β 0)).trans (Ext.zero_comp ..)

end OpenImmersion

section Global

variable [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

omit [CharZero k] in
/-- A scheme smooth and quasi-compact over a field is Noetherian. -/
theorem isNoetherian_left_of_smooth : AlgebraicGeometry.IsNoetherian X.left :=
  have : LocallyOfFiniteType X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  {}

attribute [local instance] isNoetherian_left_of_smooth

/-- **Injective quasi-coherent D-modules have no higher extensions by quasi-coherent ones, among
all D-modules.** -/
theorem subsingleton_ext_of_injective_dModule (M I : DModule X) [Injective I] (n : ℕ) :
    Subsingleton (Ext M.obj I.obj (n + 1)) := by
  classical
  choose U hU hxU using fun x : X.left =>
    (exists_isAffineOpen_mem_and_subset (U := (⊤ : X.left.Opens)) (x := x) trivial).imp
      fun V h => (⟨h.1, h.2.1⟩ : IsAffineOpen V ∧ x ∈ V)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.left))
    (fun x => (U x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  let V (x : t) : Over (Spec (CommRingCat.of k)) := Over.mk ((U x).ι ≫ X.hom)
  let j (x : t) : V x ⟶ X := Over.homMk (U x).ι
  have (x : t) : IsAffine (V x).left := hU x
  have (x : t) : IsOpenImmersion (j x).left := inferInstanceAs (IsOpenImmersion (U x).ι)
  have (x : t) : Smooth (V x).hom := inferInstanceAs (Smooth ((U x).ι ≫ X.hom))
  have (x : t) : IsAffineHom (j x).left := by
    have : IsAffine (U x.1 : Scheme) := hU x
    have : IsAffineHom ((U x.1).ι ≫ X.hom) := inferInstance
    exact IsAffineHom.of_comp (U x.1).ι X.hom
  have (x : t) : AlgebraicGeometry.IsNoetherian (V x).left := by
    have : QuasiCompact (V x).hom := inferInstanceAs (QuasiCompact ((U x.1).ι ≫ X.hom))
    have : IsSeparated (V x).hom := inferInstanceAs (IsSeparated ((U x.1).ι ≫ X.hom))
    exact isNoetherian_left_of_smooth
  have hj : ∀ y : X.left, ∃ x : t, y ∈ (j x).left.opensRange := fun y => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ t, y ∈ (U x : Set X.left) := by simpa using ht (Set.mem_univ y)
    exact ⟨⟨x, hx⟩, (U x).opensRange_ι.symm ▸ hy⟩
  let R (x : t) := restrictQuasicoherentDModules (j x)
  let P (x : t) : DModule X :=
    (pushforwardQuasicoherentDModules (j x)).obj (Injective.under ((R x).obj I))
  let φ (x : t) : I ⟶ P x :=
    (restrictQuasicoherentDModulesAdjunction (j x)).homEquiv _ _ (Injective.ι _)
  have : HasFiniteBiproducts (DModule X) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : Mono (biproduct.lift φ) := by
    refine Preadditive.mono_of_isZero_kernel _ (isZero_of_restrict_cover j hj fun x => ?_)
    let κ := kernel.ι (biproduct.lift φ)
    have hκ : κ ≫ φ x = 0 := by
      rw [← biproduct.lift_π φ x, ← Category.assoc, kernel.condition, zero_comp]
    have h0 : (R x).map κ ≫ Injective.ι ((R x).obj I) = 0 := by
      refine ((restrictQuasicoherentDModulesAdjunction (j x)).homEquiv _ _).injective ?_
      rw [Adjunction.homEquiv_naturality_left]
      exact hκ.trans ((restrictQuasicoherentDModulesAdjunction (j x)).homEquiv_unit _ _ 0 |>.trans
        (by rw [Functor.map_zero, comp_zero])).symm
    exact IsZero.of_mono_eq_zero ((R x).map κ) (zero_of_comp_mono _ h0)
  let r : (⨁ P) ⟶ I := Injective.factorThru (𝟙 I) (biproduct.lift φ)
  have hr : biproduct.lift φ ≫ r = 𝟙 I := Injective.comp_factorThru _ _
  have hid : 𝟙 I.obj = ∑ x : t, (φ x).hom ≫ (biproduct.ι P x ≫ r).hom := by
    have h : 𝟙 I = ∑ x : t, φ x ≫ biproduct.ι P x ≫ r := by
      calc 𝟙 I = biproduct.lift φ ≫ 𝟙 (⨁ P) ≫ r := by rw [Category.id_comp, hr]
        _ = biproduct.lift φ ≫ (∑ x : t, biproduct.π P x ≫ biproduct.ι P x) ≫ r :=
          congrArg (fun f => biproduct.lift φ ≫ f ≫ r) (biproduct.hom_ext _ _ fun x => by
            rw [Preadditive.sum_comp, Finset.sum_eq_single x
              (fun y _ hy => by rw [Category.assoc, biproduct.ι_π_ne P hy, comp_zero])
              (fun hx => absurd (Finset.mem_univ x) hx), Category.assoc, biproduct.ι_π_self,
              Category.comp_id, Category.id_comp])
        _ = _ := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
            biproduct.lift_π_assoc]
    exact (congrArg (fun f => (isQuasicoherentDModule X).ι.map f) h).trans
      ((isQuasicoherentDModule X).ι.map_sum _ _)
  refine subsingleton_of_forall_eq 0 fun α => ?_
  rw [← Ext.comp_mk₀_id α, hid, Ext.mk₀_sum, Ext.comp_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have := subsingleton_ext_of_injective_dModule_of_isAffine (Injective.under ((R x).obj I)) n
    ((R x).obj M).property
  have hs := subsingleton_ext_pushforwardDModules (j x) M.obj n _
    (fun W hW => @Scheme.Modules.isAcyclicOn_of_isAffineOpen _ _
      (Injective.under ((R x).obj I)).property _ hW) this
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc _ _ _ (add_zero (n + 1)) (zero_add 0) (by omega),
    hs.elim (α.comp (Ext.mk₀ (φ x).hom) (add_zero _)) 0, Ext.zero_comp]

/-- **The extensions of quasi-coherent D-modules among quasi-coherent ones are those among all
D-modules.** -/
theorem mapExtAddHom_bijective_dModule [HasExt.{w} (isQuasicoherentDModule X).FullSubcategory]
    (M N : (isQuasicoherentDModule X).FullSubcategory) (n : ℕ) :
    Function.Bijective ((isQuasicoherentDModule X).ι.mapExtAddHom M N n) :=
  (isQuasicoherentDModule X).ι.mapExtAddHom_bijective_of_injective M
    (fun I _ m => subsingleton_ext_of_injective_dModule M I m) N n

end Global

end SatakeTheory.RankOne.ClassicalLanglands

end
