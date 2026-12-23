import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualAction
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualLinear
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.RestrictedIsoSupported
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Congr
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ClosedDual.Homology

/-!
# The cohomology of homomorphisms into the inverse image of the duality resolution

For a closed immersion `g : X ⟶ Y`, on the part where `X` has dimension `m` and `Y` dimension `n`
the complex `Hom(D_{Y←X}, g⁻¹I_Y)` has cohomology only in degree `-m`, equal there to
`D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)` with both actions. All is proved over an arbitrary pair of spaces before it
is applied to `g`.

## Main results

* `LanglandsSatake.sectionsSupportedIn_homology`: the statement for a bimodule presented by
  pullbacks.
* `LanglandsSatake.sectionsSupportedIn_homology_embeddingDualityResolution`: that for `g`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement ClassicalLanglands SatakePackage.ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open SatakePackage

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra operatorsRing

attribute [local instance 10000] ClassicalLanglands.instAdditiveSheafOfModulesOpensCarrierSheafHom
  CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- An object equal to a zero object under other names of the category is zero. -/
theorem isZero_of_heq {C C' : Type (u + 1)} {iC : Category.{u} C} {iC' : Category.{u} C'} {A : C}
    {B : C'} (h : IsZero A) (hC : C = C') (hi : HEq iC iC') (hAB : HEq A B) : IsZero B := by
  subst hC; cases hi; cases hAB; exact h

/-- Restriction of scalars takes quasi-isomorphisms to isomorphisms of the derived category. -/
theorem isIso_Q_map_restrictScalars {Z : TopCat.{u}}
    {R E : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} (φ : R ⟶ E)
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {K L : CochainComplex (SheafOfModules.{u} E) ℤ}
    (ρ : K ⟶ L) (hρ : QuasiIso ρ) : IsIso (DerivedCategory.Q.map
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)) := by
  have := preservesHomology_restrictScalars φ
  infer_instance

section Lift

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {φ : R ⟶ E}
  {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} [Θ.Additive]
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} A)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint] {D : Opens X}

/-- A map of complexes which is a quasi-isomorphism after one inverted on `D` by a derived functor
is inverted there too. -/
theorem isIso_map_singleToFirst_of_comp {a j : ℤ} {W : SheafOfModules.{u} E} (j₀ : W ⟶ I.X a)
    (hj₀ : ∀ b, a + 1 = b → j₀ ≫ I.d a b = 0) {K₀ : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
      ((SheafOfModules.restrictScalars φ).obj W) ⟶ K₀)
    (r : K₀ ⟶ ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (hs : ι.f a ≫ r.f a = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a _).hom ≫
      (SheafOfModules.restrictScalars φ).map j₀)
    (hr : IsIso (DerivedCategory.Q.map r))
    (h₁ : IsIso ((restrictModules D A).map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map (DerivedCategory.Q.map ι))))) :
    IsIso ((restrictModules D A).map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map
        (DerivedCategory.Q.map (IsTensorPair.singleToFirst φ I j₀ hj₀))))) := by
  let Φ := DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived Θ ⋙
    DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A
  have hs' : IsTensorPair.singleToFirst φ I j₀ hj₀ = ι ≫ r :=
    HomologicalComplex.from_single_hom_ext
      ((HomologicalComplex.mkHomFromSingle_f _ _).trans hs.symm)
  have h₂ : IsIso (Φ.map r) := Functor.map_isIso (DerivedCategory.kInjectiveDerived Θ ⋙
    DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A) (DerivedCategory.Q.map r)
  change IsIso (Φ.map (IsTensorPair.singleToFirst φ I j₀ hj₀))
  rw [hs', Φ.map_comp]
  exact IsIso.comp_isIso' h₁ h₂

variable [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
  {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : A ⟶ E'}
  {L : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E'} [L.Additive]
  (eL : L ⋙ SheafOfModules.restrictScalars φ' ≅ SheafOfModules.restrictScalars φ ⋙ Θ)

include eL in
/-- The cohomology on `D` of a lift at a K-injective complex vanishes with that of the derived
functor at a complex quasi-isomorphic to it. -/
theorem isZero_sectionsSupportedIn_homology_lift {K₀ : CochainComplex (SheafOfModules.{u} R) ℤ}
    (r : K₀ ⟶ ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (hr : IsIso (DerivedCategory.Q.map r)) {j : ℤ} {J : CochainComplex (SheafOfModules.{u} E') ℤ}
    (hJ : J = (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (h₀ : IsZero ((restrictModules D A).obj ((DerivedCategory.homologyFunctor _ j).obj
      ((DerivedCategory.kInjectiveDerived Θ).obj (DerivedCategory.Q.obj K₀))))) :
    IsZero (sectionsSupportedIn (J.homology j) D) := by
  subst hJ
  have hζ := IsTensorPair.isIso_homologyToDerived_app (Θ := Θ)
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) j
  have h₁ : IsZero ((restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj
      (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j))) :=
    h₀.of_iso ((restrictModules D A).mapIso (IsTensorPair.firstHomologyIso eL I j ≪≫
        @asIso _ _ _ _ _ hζ) ≪≫
      ((DerivedCategory.kInjectiveDerived Θ ⋙ DerivedCategory.homologyFunctor _ j ⋙
        restrictModules D A).mapIso (@asIso _ _ _ _ (DerivedCategory.Q.map r) hr)).symm)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  exact ((IsZero.iff_id_eq_zero _).1 (isZero_sectionsSupportedIn_of_isZero_restrictModules
    le_rfl h₁) |> congrArg fun F => F.val.app W s :)

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} (hG : IsLocalAlong f G)
  {M : SheafOfModules.{u} (pairSheaf γ (α.pullback f))} {a j : ℤ}
  {K₁ : CochainComplex (SheafOfModules.{u} E) ℤ}
  (eM : (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj M ≅
    G.obj ((SheafOfModules.restrictScalars φ).obj (K₁.X a)))
  (heM : ∀ {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
    (x : M.val.obj (op U)), eM.hom.val.app (op U)
      ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU p) • x) =
      (h.moduleAction hφ hπ (K₁.X a)).mapEnd hG hU p (eM.hom.val.app (op U) x))
  (ν : G ⋙ restrictModules D A ≅ DerivedCategory.singleFunctor (SheafOfModules.{u} R) a ⋙
    DerivedCategory.kInjectiveDerived T.embeddingRestriction ⋙
      DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
include heM ν in
/-- Let `T` be presented by pullbacks on an open `D`, let `K₁` have zero differential and live near
`D` in degree `a` alone, and let `ρ` map it quasi-isomorphically to the K-injective `I` for the
first action. A comparison on `D` of a local functor with the derived restriction identifies there
a lift of that functor with the cohomology of `Hom(T, f⁻¹-)` at `I`, with both actions. -/
theorem nonempty_iso_sectionsSupportedIn_homology_biRestriction {d : ℕ}
    (hD : IsPresentedByPullbacks T D d) (hd : ∀ i l, K₁.d i l = 0)
    (hK : ∀ i, i ≠ a → ∀ x ∈ D, IsZero ((SheafOfModules.stalkAb R (f x)).obj
      ((((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        K₁).X i)))
    (ρ : K₁ ⟶ I) (hr : IsIso (DerivedCategory.Q.map
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)))
    {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
    (hJ : J = ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :
    Nonempty (sectionsSupportedIn M D ≅ sectionsSupportedIn (J.homology j) D) := by
  suffices H : ∀ J' : HomologicalComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f)))
      (ComplexShape.up ℤ), J' = ((biRestriction hT h hφ hπ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I →
      Nonempty (sectionsSupportedIn M D ≅ sectionsSupportedIn (J'.homology j) D) from H J hJ
  clear! J
  intro J hJ
  subst hJ
  let K₀ := ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  have hd₀ : ∀ i l, K₀.d i l = 0 := fun i l =>
    (congrArg (SheafOfModules.restrictScalars φ).map (hd i l)).trans (Functor.map_zero _ _ _)
  let ι : (CochainComplex.singleFunctor _ a).obj (K₀.X a) ⟶ K₀ :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun b _ => (Category.id_comp _).trans (hd₀ a b)
  have hf : ι.f a = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (K₀.X a)).hom :=
    (HomologicalComplex.mkHomFromSingle_f _ _).trans (Category.comp_id _)
  have : IsIso (ι.f a) := hf ▸ Iso.isIso_hom _
  have hj₀ : ∀ b, a + 1 = b → ρ.f a ≫ I.d a b = 0 := fun b _ =>
    (ρ.comm a b).trans ((congrArg (· ≫ ρ.f b) (hd a b)).trans zero_comp)
  have hg := isIso_map_singleToFirst_of_comp (Θ := T.embeddingRestriction) (D := D) (j := j) I
    (ρ.f a) hj₀ ι
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)
    (eq_whisker hf _) hr (by
      refine isIso_map₃_congr (isIso_map_homology hD ι hK j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
  obtain ⟨χ, hχ⟩ := IsTensorPair.exists_iso_restrict_homology
    (φ' := pairFirst γ (α.pullback f)) (π' := pairSecond γ (α.pullback f))
    (fun U a s => pairFirst_mul_pairSecond γ (α.pullback f) (op U) a s)
    (fun {_ _} h => toGerms h) (fun _ _ _ => Subtype.ext (funext fun _ => rfl))
    (fun {U} s x hx => by
      obtain ⟨U', V, r, hx', i, hU', hr⟩ := s.2 x hx
      exact ⟨U', i, V, hU', r, hx', Subtype.ext (funext fun w => hr w.1 w.2)⟩)
    h hφ hπ (isLocalAlong_embeddingRestriction T) (biRestrictionIso hT h hφ hπ)
    (fun N _ _ hU r x => biRestrictionIso_smul hT h hφ hπ N hU r x)
    I hG eM heM ν (ρ.f a) hj₀ hg
  exact (isTensorPair_pairPresheaf γ
    (α.pullback f)).nonempty_sectionsSupportedIn_iso_of_restrictModules
      (toE := toPairSheaf γ (α.pullback f)) (φ := pairFirst γ (α.pullback f))
      (π := pairSecond γ (α.pullback f)) rfl rfl D χ hχ

end Lift

section Smul

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule f A.obj R.obj}
  {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀) (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- The lift of `T ⊗ -` takes the carried-along action to that action. -/
theorem liftTensorIso_smul (W : SheafOfModules.{u} E) {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (r : R.obj.obj (op V))
    (x : ((T.liftTensor hc h hφ hψ).obj W).val.obj (op U)) :
    ((T.liftTensorIso hc h hφ hψ).hom.app W).val.app (op U)
        ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU r) • x) =
      (h.symm.moduleAction hψ hφ W).mapEnd T.isLocalAlong_sheafTensorOnSheaves_along hU r
        (((T.liftTensorIso hc h hφ hψ).hom.app W).val.app (op U) x) := by
  refine ((isTensorPair_pairPresheaf γ (α.pullback f)).liftModule_smul_right
    ((h.symm.moduleAction hψ hφ W).pullback T.isLocalAlong_sheafTensorOnSheaves_along)
    ((h.symm.hasConstants_moduleAction hψ hφ W).pullback T.isLocalAlong_sheafTensorOnSheaves_along
      (T.preserved_sheafTensorOnSheaves hc))
    (toE := toPairSheaf γ (α.pullback f))
    (π := pairSecond γ (α.pullback f)) rfl U (toGerms hU r) x).trans ?_
  exact (h.symm.moduleAction hψ hφ W).pullback_act_toGerms
    T.isLocalAlong_sheafTensorOnSheaves_along hU r x

end Smul

section Part

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {D : Opens X} {d : ℕ} (hD : IsPresentedByPullbacks T D d) {k : Type u} [Field k]
  (c : constRing Y k ⟶ R.obj) {S : RelativeBimodule f A.obj R.obj}
  {hS : TopCat.Presheaf.IsSheaf S.carrier.presheaf}
  (hiso : ∀ {I : SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f R.obj))) ℤ}
    (η : HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q)),
    Nonempty (IsoOn (topBimodule η hI hD.exists_presentation)
      ((S.overInverseImage hS).restrictSheafOpen (id_comp_inclusion' D)) ⊤))
  {K₁ I : CochainComplex (SheafOfModules.{u} E) ℤ} {a : ℤ} (hd : ∀ i l, K₁.d i l = 0)
  (hK : ∀ i, i ≠ a → ∀ x ∈ D, IsZero ((SheafOfModules.stalkAb R (f x)).obj
    ((SheafOfModules.restrictScalars φ).obj (K₁.X i))))
  (ρ : K₁ ⟶ I) (hρ : QuasiIso ρ) (hI : CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (hJ : J = ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
include hiso c hd hK ρ hρ hI hJ in
/-- Let `T` be presented by `d` pullbacks on `D`, and `I` a resolution of a complex with zero
differential which near `D` is one module in degree `a`, with projective stalks. Then on `D` the
complex `Hom(T, f⁻¹I)` has cohomology in degree `a + d` alone. -/
theorem isZero_sectionsSupportedIn_homology {j : ℤ} (hj : j ≠ a + d)
    (hM : ∀ x ∈ D, Projective ((DerivedTensor.moduleStalk R.obj (f x)).obj
      ((SheafOfModules.forget R).obj ((SheafOfModules.restrictScalars φ).obj (K₁.X a))))) :
    IsZero (sectionsSupportedIn (J.homology j) D) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  let := HasDerivedCategory.standard (SheafOfModules.{u} A)
  have := isLeftAdjoint_Qh_sheafOfModules R
  let K₀ := ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  have hd₀ : ∀ i l, K₀.d i l = 0 := fun i l =>
    (congrArg (SheafOfModules.restrictScalars φ).map (hd i l)).trans (Functor.map_zero _ _ _)
  let ι : (CochainComplex.singleFunctor _ a).obj (K₀.X a) ⟶ K₀ :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun b _ => (Category.id_comp _).trans (hd₀ a b)
  have hf : ι.f a = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (K₀.X a)).hom :=
    (HomologicalComplex.mkHomFromSingle_f _ _).trans (Category.comp_id _)
  have : IsIso (ι.f a) := hf ▸ Iso.isIso_hom _
  have h₀ := isZero_homology_of_single hD c hS hiso ι hK hj fun x hx =>
    have : Projective ((DerivedTensor.moduleStalk R.obj (f x)).obj
      ((SheafOfModules.forget R).obj (K₀.X a))) := hM x hx
    IsTorAcyclicAt.of_projective _ _
  exact isZero_sectionsSupportedIn_homology_lift (L := biRestriction hT h hφ hπ) I
    (biRestrictionIso hT h hφ hπ)
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)
    (isIso_Q_map_restrictScalars φ ρ hρ) hJ (isZero_of_heq h₀ rfl HEq.rfl
      (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl
        (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl))))

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
include hiso c hd hK ρ hρ hI hJ in
/-- There the cohomology is the tensor product of the module with `S`, with both actions. -/
theorem nonempty_iso_sectionsSupportedIn_homology
    (hc : (S.overInverseImage hS).HasConstants γ (α.pullback f)) {b : ℤ} (hb : a + d = b) :
    Nonempty (sectionsSupportedIn ((S.liftTensor hc h.symm hπ hφ).obj (K₁.X a)) D ≅
      sectionsSupportedIn (J.homology b) D) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  let := HasDerivedCategory.standard (SheafOfModules.{u} A)
  have := isLeftAdjoint_Qh_sheafOfModules R
  obtain ⟨ν⟩ := nonempty_tensor_iso_homology_single hD c hS hiso a b hb
  exact nonempty_iso_sectionsSupportedIn_homology_biRestriction I hT h hφ hπ
    S.isLocalAlong_sheafTensorOnSheaves_along ((S.liftTensorIso hc h.symm hπ hφ).app _)
    (fun hU r x => liftTensorIso_smul hc h.symm hπ hφ _ hU r x) ν hD hd hK ρ
    (isIso_Q_map_restrictScalars φ ρ hρ) hJ

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
include hiso c hd hK ρ hρ hI hJ in
/-- Both statements. -/
theorem sectionsSupportedIn_homology
    (hc : (S.overInverseImage hS).HasConstants γ (α.pullback f)) {b : ℤ} (hb : a + d = b)
    (hM : ∀ x ∈ D, Projective ((DerivedTensor.moduleStalk R.obj (f x)).obj
      ((SheafOfModules.forget R).obj ((SheafOfModules.restrictScalars φ).obj (K₁.X a))))) :
    (∀ j, j ≠ b → IsZero (sectionsSupportedIn (J.homology j) D)) ∧
      Nonempty (sectionsSupportedIn ((S.liftTensor hc h.symm hπ hφ).obj (K₁.X a)) D ≅
        sectionsSupportedIn (J.homology b) D) :=
  ⟨fun _ hj => isZero_sectionsSupportedIn_homology @hT h hφ hπ hD c hiso hd hK ρ hρ hI hJ
      (hb ▸ hj) hM,
    nonempty_iso_sectionsSupportedIn_homology @hT h hφ hπ hD c hiso hd hK ρ hρ hI hJ hc hb⟩

end Part

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] (p : ℕ × ℕ)

/-- **On a part the cohomology of `Hom(D_{Y←X}, g⁻¹I_Y)`** is in the degree of minus the dimension
of `X`, and equal there to the tensor product of `D_{X→Y}` with the term of `D_Y ⊗ ω⁻¹[dim Y]`,
with both actions. -/
theorem sectionsSupportedIn_homology_embeddingDualityResolution :
    (∀ j, j ≠ -(p.1 : ℤ) → IsZero (sectionsSupportedIn ((embeddingDualityResolution g).homology j)
      (dimensionPairLocus g p))) ∧
    Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((embeddingDualityResolution g).homology (-(p.1 : ℤ)))
        (dimensionPairLocus g p)) := by
  by_cases hL : dimensionPairLocus g p = ⊥
  · have hz : ∀ M : SheafOfModules.{u} (pairSheaf (operatorConstants X)
        ((operatorConstants Y).pullback g.left.base)),
        IsZero (sectionsSupportedIn M (dimensionPairLocus g p)) := fun M =>
      isZero_sectionsSupportedIn_of_isZero_restrictModules le_rfl
        (isZero_restrictModules_of_stalks fun x hx => absurd (hL.le hx) id)
    exact ⟨fun _ _ => hz _, ⟨(hz _).iso (hz _)⟩⟩
  have hp : -(p.2 : ℤ) + (p.2 - p.1 : ℕ) = -(p.1 : ℤ) := by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hL
    have := le_of_mem_dimensionPairLocus g hx
    omega
  have hI := isKInjective_firstFactor Y (dualityResolution Y)
  exact sectionsSupportedIn_homology (X := X.left.toPresheafedSpace.carrier)
    (@hasConstants_transferBimoduleLeft _ _ _ _ _ _ _ g)
    (isTensorPair_biOperators Y) (φ := firstFactor Y) (π := secondFactor Y)
    (toE := toBiOperatorSheaf Y) rfl rfl (isPresentedByPullbacks_transferBimoduleLeft g p)
    (_root_.ClassicalLanglands.constantsHom Y) (S := transferBimodule g) (hS :=
        isSheaf_transferBimodule g)
    (fun η _ hI => nonempty_isoOn_topBimodule_of_isClosedImmersion g p η hI)
    (J := embeddingDualityResolution g) (K₁ := dualityComplex Y) (fun _ _ => rfl)
    (fun _ hj _ hx => isZero_stalkAb_firstDualityComplex hx.2 hj) (dualityResolutionι Y)
    inferInstance (by refine isKInjective_obj_congr hI ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
    (eq_of_heq (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl))
    (@hasConstants_transferBimodule _ _ _ _ g) hp
    fun x hx => projective_moduleStalk_firstDualityComplex hx.2

end SatakePackage.LanglandsSatake

end
