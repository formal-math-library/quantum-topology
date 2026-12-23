import Canon.Lemmas.Supplements.WebsterWilliamson.NormalisedComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Reductions

/-!
# Normalised complexes of systems of modules

A bounded complex of systems of modules over the rings `O / ℓ ^ m` is isomorphic to a normalised
complex of flat modules, if and only if it has no maps to the complexes whose cohomology is zero in
the sense of Artin and Rees.

## Main results

* `Supplements.ModuleSystem.leftOrthogonal_of_isNormalised`: a normalised complex has no maps.
* `Supplements.ModuleSystem.exists_isNormalised`: a complex without maps is normalised.
-/

open CategoryTheory Abelian Limits Opposite DerivedCategory WebsterWilliamson QuotientStack
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements

section Abelian

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {D R : A ⥤ A}

/-- A transformation to a functor that preserves monomorphisms vanishes on its kernels. -/
theorem app_kernel_eq_zero [PreservesFiniteLimits D] (τ : 𝟭 A ⟶ D) (X : A) :
    τ.app (kernel (τ.app X)) = 0 := by
  rw [← cancel_mono (D.map (kernel.ι (τ.app X))), zero_comp]
  exact (τ.naturality _).symm.trans (kernel.condition _)

/-- A transformation to a functor vanishes on its cokernels, if it commutes with the functor. -/
theorem app_cokernel_eq_zero [D.PreservesZeroMorphisms] {τ : 𝟭 A ⟶ D} {X : A}
    (h : τ.app (D.obj X) = D.map (τ.app X)) : τ.app (cokernel (τ.app X)) = 0 := by
  rw [← cancel_epi (cokernel.π (τ.app X)), comp_zero]
  refine (τ.naturality _).trans ((congrArg (· ≫ D.map (cokernel.π (τ.app X))) h).trans ?_)
  rw [← D.map_comp, cokernel.condition, D.map_zero]

theorem counitMap_f [D.Additive] [R.Additive] (τ : 𝟭 A ⟶ D) (adj : R ⊣ D) (P : CochainComplex A ℤ)
    (i : ℤ) : (counitMap τ adj P).f i = (adj.homEquiv _ _).symm (τ.app (P.X i)) := by
  rw [counitMap, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  rfl

/-- Let `M' (R V)` be the quotient of `M V` by `c ^ m`, and let the transformation `t` factor
through a map from `R P` to the complex `P`. This map is a quasi-isomorphism after `M'`, if and only
if `M' P` is the quotient of `M P` by `c ^ m`, up to quasi-isomorphism. -/
theorem quasiIso_cokernelDesc_iff [R.Additive] {M M' : A ⥤ B} [M.Additive] [M'.Additive]
    (π : M ⟶ R ⋙ M') {t : M ⟶ M'} {c m : ℕ} {P : CochainComplex A ℤ}
    {f : (R.mapHomologicalComplex (.up ℤ)).obj P ⟶ P}
    (hπ : ∀ V, Epi (π.app V) ∧ ∃ h, (ShortComplex.mk (c ^ m • 𝟙 (M.obj V)) (π.app V) h).Exact)
    (hf : ∀ i, π.app (P.X i) ≫ M'.map (f.f i) = t.app (P.X i)) :
    (∃ h : (c ^ m • 𝟙 _) ≫ (NatTrans.mapHomologicalComplex t (.up ℤ)).app P = 0,
      QuasiIso (cokernel.desc _ _ h)) ↔ QuasiIso ((M'.mapHomologicalComplex _).map f) := by
  let p : (M.mapHomologicalComplex (.up ℤ)).obj P ⟶
      (M'.mapHomologicalComplex _).obj ((R.mapHomologicalComplex _).obj P) :=
    { f i := π.app (P.X i)
      comm' i j _ := (π.naturality (P.d i j)).symm }
  have hp : (c ^ m • 𝟙 ((M.mapHomologicalComplex (.up ℤ)).obj P)) ≫ p = 0 := by
    ext i
    exact (hπ (P.X i)).2.choose
  have hp' : IsColimit (CokernelCofork.ofπ p hp) :=
    HomologicalComplex.isColimitOfEval _ _ fun i ↦
      (CokernelCofork.isColimitMapCoconeEquiv _ _).symm (by
        have := (hπ (P.X i)).1
        exact (hπ (P.X i)).2.choose_spec.gIsCokernel)
  have ht : p ≫ (M'.mapHomologicalComplex _).map f =
      (NatTrans.mapHomologicalComplex t (.up ℤ)).app P := by
    ext i
    exact hf i
  have h : (c ^ m • 𝟙 _) ≫ (NatTrans.mapHomologicalComplex t (.up ℤ)).app P = 0 := by
    rw [← ht, reassoc_of% hp, zero_comp]
  let e := (cokernelIsCokernel _).coconePointUniqueUpToIso hp'
  have he : cokernel.desc _ _ h = e.hom ≫ (M'.mapHomologicalComplex _).map f := by
    have hπ : cokernel.π _ ≫ e.hom = p :=
      (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom hp' .one
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, ← ht, reassoc_of% hπ]
  rw [exists_prop_of_true h, he, quasiIso_iff_comp_left]

/-- Exact functors that reflect isomorphisms together reflect quasi-isomorphisms. -/
theorem quasiIso_iff_forall {ι : Type*} (N : ι → A ⥤ B) [∀ m, (N m).Additive]
    [∀ m, PreservesFiniteLimits (N m)] [∀ m, PreservesFiniteColimits (N m)]
    (hN : ∀ {X Y : A} (f : X ⟶ Y), (∀ m, IsIso ((N m).map f)) → IsIso f) {K L : CochainComplex A ℤ}
    (f : K ⟶ L) : QuasiIso f ↔ ∀ m, QuasiIso (((N m).mapHomologicalComplex (.up ℤ)).map f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun i ↦ ?_⟩⟩
  let φ := (HomologicalComplex.shortComplexFunctor A (.up ℤ) i).map f
  let γ : ShortComplex.LeftHomologyMapData φ (ShortComplex.leftHomologyData _)
    (ShortComplex.leftHomologyData _) := default
  rw [quasiIsoAt_iff, γ.quasiIso_iff]
  refine hN _ fun m ↦ ?_
  have := (quasiIsoAt_iff _ i).1 ((h m).quasiIsoAt i)
  exact (γ.map (N m)).quasiIso_iff.1 this

/-- Let the member `N m` of `R V` be the quotient by `c ^ m` of the next member of `V`. The map from
`R P` to the complex `P` is a quasi-isomorphism, if and only if every member of `P` is the quotient
of the next one, up to quasi-isomorphism. -/
theorem isInvertible_iff [D.Additive] [R.Additive] (τ : 𝟭 A ⟶ D) (adj : R ⊣ D) (N : ℕ → A ⥤ B)
    [∀ m, (N m).Additive] [∀ m, PreservesFiniteLimits (N m)] [∀ m, PreservesFiniteColimits (N m)]
    (hN : ∀ {X Y : A} (f : X ⟶ Y), (∀ m, IsIso ((N m).map f)) → IsIso f)
    (t : ∀ m, N (m + 1) ⟶ N m) (π : ∀ m, N (m + 1) ⟶ R ⋙ N m) {c : ℕ}
    (hπ : ∀ m V, Epi ((π m).app V) ∧
      ∃ h, (ShortComplex.mk (c ^ m • 𝟙 ((N (m + 1)).obj V)) ((π m).app V) h).Exact)
    (ht : ∀ m V, (π m).app V ≫ (N m).map ((adj.homEquiv _ _).symm (τ.app V)) = (t m).app V)
    (P : CochainComplex A ℤ) :
    (∀ m, ∃ h : (c ^ m • 𝟙 _) ≫ (NatTrans.mapHomologicalComplex (t m) (.up ℤ)).app P = 0,
      QuasiIso (cokernel.desc _ _ h)) ↔ IsInvertible τ adj P :=
  (forall_congr' fun m ↦ quasiIso_cokernelDesc_iff (π m) (hπ m) fun i ↦ by
    rw [counitMap_f]
    exact ht m _).trans (quasiIso_iff_forall N hN _).symm

end Abelian

namespace ModuleSystem

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

theorem isIso_of_member {V W : Adic.ModuleSystem S F E} (f : V ⟶ W)
    (h : ∀ m, IsIso ((member S F E m).map f)) : IsIso f := by
  have (m : ℕᵒᵖ) : IsIso (((forgetSystem S F _).map f.hom).app m) := h m.unop
  have : IsIso ((forgetSystem S F _).map f.hom) := NatIso.isIso_of_isIso_app _
  have : IsIso ((ObjectProperty.ι _).map f) := isIso_of_reflects_iso f.hom (forgetSystem S F _)
  exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map f

/-- A complex is normalised, if and only if the map from the reductions of the next members to the
members is a quasi-isomorphism. -/
theorem isNormalised_iff {P : CochainComplex (Adic.ModuleSystem S F E) ℤ} :
    IsNormalised P ↔ IsInvertible (toDelayModule S F E) (reductionAdjunction S F E) P :=
  isInvertible_iff _ _ (member S F E) isIso_of_member (transition S F E) (reductionπ S F E)
    exact_reductionπ (fun m _ ↦ (reductionπ_comp m _).trans (congrArg (member S F E (m + 1)).map
      (((reductionAdjunction S F E).homEquiv _ _).apply_symm_apply _))) P

section Null

variable (S F E) in
/-- The systems of modules that are zero in the sense of Artin and Rees. -/
abbrev nullModule : ObjectProperty (Adic.ModuleSystem S F E) :=
  (nullSystem S F _).inverseImage (ObjectProperty.ι _)

theorem nullModule_of_toDelayModule_app_eq_zero {V : Adic.ModuleSystem S F E}
    (h : (toDelayModule S F E).app V = 0) : nullModule S F E V :=
  ⟨1, fun m ↦ congr((($h).hom.hom.f.app (op (m + 1))))⟩

theorem toDelayModule_delayModule (V : Adic.ModuleSystem S F E) :
    (toDelayModule S F E).app ((delayModule S F E).obj V) =
      (delayModule S F E).map ((toDelayModule S F E).app V) :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (delay.hom_ext fun m ↦ by
      obtain _ | m := m
      · exact (isZero_zero _).eq_of_tgt _ _
      · exact delay.map_succ m)))

/-- An object of the derived category has no maps to the systems that are zero in the sense of Artin
and Rees, if the transition maps are injective on the maps to the systems. -/
theorem eq_zero_of_nullModule {K : DerivedCategory (Adic.ModuleSystem S F E)} {i : ℤ}
    (hK : ∀ (W : Adic.ModuleSystem S F E) (f : K ⟶ (singleFunctor _ i).obj W),
      f ≫ (singleFunctor _ i).map ((toDelayModule S F E).app W) = 0 → f = 0)
    {W : Adic.ModuleSystem S F E} (hW : nullModule S F E W) (f : K ⟶ (singleFunctor _ i).obj W) :
    f = 0 := by
  obtain ⟨r, hr⟩ := hW
  suffices ∀ {W' : Adic.ModuleSystem S F E} (g : W ⟶ W'),
      (∀ m n : ℕ, (h : m + r = n) → W.obj.obj.a.map (homOfLE (h ▸ m.le_add_right r)).op ≫
        (member S F E m).map g = 0) → f ≫ (singleFunctor _ i).map g = 0 by
    rw [← Category.comp_id f, ← (singleFunctor _ i).map_id]
    refine this (𝟙 W) fun m n h ↦ ?_
    subst h
    exact (congrArg (· ≫ _) (hr m)).trans zero_comp
  intro W' g hg
  clear hr
  induction r generalizing W' with
  | zero =>
    have : g = 0 := ObjectProperty.hom_ext _ ((forgetSystem S F _).map_injective
      (NatTrans.ext (funext fun m ↦ (Category.id_comp _).symm.trans
        ((congrArg (· ≫ _) (W.obj.obj.a.map_id _).symm).trans (hg m.unop _ rfl)))))
    rw [this, Functor.map_zero, comp_zero]
  | succ r ih =>
    refine hK _ _ ?_
    rw [Category.assoc, ← Functor.map_comp]
    refine ih _ fun m n h ↦ ?_
    obtain _ | m := m
    · exact (isZero_zero _).eq_of_tgt _ _
    · refine (congrArg (_ ≫ ·) (g.hom.hom.f.naturality (homOfLE m.le_succ).op).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (W.obj.obj.a.map_comp _ _).symm).trans (hg m n (by lia)))

end Null

/-- A normalised bounded complex of flat modules has no maps to the complexes whose cohomology is
zero in the sense of Artin and Rees. -/
theorem leftOrthogonal_of_isNormalised {P : CochainComplex.Plus (Adic.ModuleSystem S F E)} {b : ℤ}
    (hb : P.obj.IsStrictlyLE b) (hP : ∀ i, flatModule S F E (P.obj.X i)) (h : IsNormalised P.obj) :
    (nullComplex S F E).leftOrthogonal (Plus.Q.obj P) := by
  intro N f hN
  obtain ⟨a, ha⟩ := P.property
  obtain ⟨c, hc⟩ := N.property
  have : (Q.obj P.obj).IsLE b := inferInstance
  have h₀ : f.hom = 0 :=
    eq_zero_of_singleFunctor (P := nullModule S F E) b (fun W hW i g ↦ eq_zero_of_nullModule
      (fun W g hg ↦ eq_zero_of_comp_singleFunctor_map (toDelayModule S F E) exists_epi_flatModule
        (reductionAdjunction S F E) extAcyclic_delayModule ha hb hP
          (isNormalised_iff.1 h) g hg) hW g) hc hN f.hom
  exact ObjectProperty.hom_ext _ h₀

/-- A bounded complex of systems of modules without maps to the complexes whose cohomology is zero
in the sense of Artin and Rees is a normalised complex of flat modules. -/
theorem exists_isNormalised {K : Plus (Adic.ModuleSystem S F E)}
    (hK : (nullComplex S F E).leftOrthogonal K) {b : ℤ} (hb : K.IsLE b) :
    ∃ P : CochainComplex.Plus (Adic.ModuleSystem S F E), (∃ n, P.obj.IsStrictlyLE n) ∧
      (∀ i, flatModule S F E (P.obj.X i)) ∧ IsNormalised P.obj ∧ Nonempty (Plus.Q.obj P ≅ K) := by
  obtain ⟨P, hb, hP, hq, he⟩ := exists_isInvertible (toDelayModule S F E) exists_epi_flatModule
    (reductionAdjunction S F E) extAcyclic_delayModule flatModule_biprod flatModule_of_ext_eq_zero
      (fun X ↦ nullModule_of_toDelayModule_app_eq_zero (app_kernel_eq_zero (toDelayModule S F E) X))
      (fun X ↦ nullModule_of_toDelayModule_app_eq_zero
        (app_cokernel_eq_zero (toDelayModule_delayModule X))) hK hb
  exact ⟨P, hb, hP, isNormalised_iff.2 hq, he⟩

end ModuleSystem

end Supplements
