import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.SplitSections
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.FreeOnTensor

/-!
# Derived tensor products of chart resolutions

Over an open `U` the derived tensor product of a module resolved there by summands of finite sums
of the free module on `U` is the tensor product of the resolution. Properties of sections that
split along finite sums and summands need only be checked on that free module.

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_iso_restrict_tensorComplex`
* `CategoryTheory.exists_sum_comp_eq_id_of_retract`
* `ClassicalLanglands.hasSplitSections_restrictModules`,
  `ClassicalLanglands.hasSplitSections_of_retract`
-/

noncomputable section

universe w u

open CategoryTheory SatakePackage.CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder
  ConditionallyCompletePartialOrderInf.toPartialOrder

namespace SatakePackage

/-- Quasi-isomorphisms in the image of a functor which has two spellings. -/
private theorem quasiIso_map_transfer.{a, b, d, e, r} {C : Type a} [CategoryTheory.Category.{b} C]
    {z z' : CategoryTheory.Limits.HasZeroMorphisms C} {κ : Type r} {c c' : ComplexShape κ}
    {D D' : Type d} {iD : CategoryTheory.Category.{e} D} {iD' : CategoryTheory.Category.{e} D'}
    {Γ : D ⥤ @HomologicalComplex κ C _ z c} {Γ' : D' ⥤ @HomologicalComplex κ C _ z' c'}
    {A B : D} {A' B' : D'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {h₁ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj A) i}
    {h₂ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj B) i}
    {h₁' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj A') i}
    {h₂' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj B') i}
    (h : @QuasiIso κ C _ z c _ _ (Γ.map f) h₁ h₂) (hz : z = z') (hc : c = c') (hD : D = D')
    (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A') (hB : HEq B B') (hf : HEq f f') :
    @QuasiIso κ C _ z' c' _ _ (Γ'.map f') h₁' h₂' := by
  subst hz hc hD
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hΓ
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hf
  exact h

end SatakePackage

namespace SatakePackage.CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {ι : Type} [Fintype ι] {N X : C}
  [HasBiproduct fun _ : ι => N]

/-- The identity of a summand of a finite sum of copies of `N` is a sum of maps through `N`. -/
theorem exists_sum_comp_eq_id_of_retract (r : Retract X (⨁ fun _ : ι => N)) :
    ∃ (a : ι → (X ⟶ N)) (b : ι → (N ⟶ X)), ∑ i, a i ≫ b i = 𝟙 X :=
  ⟨fun i => r.i ≫ biproduct.π _ i, fun i => biproduct.ι (fun _ : ι => N) i ≫ r.r, by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, r.retract]⟩

/-- Quasi-isomorphisms pass along an isomorphism of two composite functors of complexes, one of
which ends in a functor keeping quasi-isomorphisms. -/
theorem quasiIso_map_map_of_iso {A A' B B' : Type*} [Category A] [Category A'] [Category B]
    [Category B'] {zA : HasZeroMorphisms A} {zA' : HasZeroMorphisms A'} {zB : HasZeroMorphisms B}
    {zB' : HasZeroMorphisms B'} [CategoryWithHomology A'] [CategoryWithHomology B']
    {F₁ : CochainComplex A ℤ ⥤ CochainComplex B ℤ} {F₂ : CochainComplex B ℤ ⥤ CochainComplex B' ℤ}
    {G₁ : CochainComplex A ℤ ⥤ CochainComplex A' ℤ} {G₂ : CochainComplex A' ℤ ⥤ CochainComplex B' ℤ}
    (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) {X Y : CochainComplex A ℤ} (f : X ⟶ Y)
    (hG : ∀ {K L : CochainComplex A' ℤ} (g : K ⟶ L), QuasiIso g → QuasiIso (G₂.map g))
    (h : QuasiIso (G₁.map f)) : QuasiIso (F₂.map (F₁.map f)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app X) (e.app Y)
    (e.hom.naturality f).symm)).2 (hG _ h)

/-- Two quasi-isomorphisms from one complex identify their targets in the derived category. -/
theorem nonempty_iso_of_quasiIso_map {J : Type*} [Category J] {D : Type*} [Category D] [Abelian D]
    [HasDerivedCategory.{w} D] (r : J ⥤ CochainComplex D ℤ) {A B E : J} {f : B ⟶ A} {g : B ⟶ E}
    (hf : QuasiIso (r.map f)) (hg : QuasiIso (r.map g)) :
    Nonempty (DerivedCategory.Q.obj (r.obj A) ≅ DerivedCategory.Q.obj (r.obj E)) :=
  ⟨(asIso (DerivedCategory.Q.map (r.map f))).symm ≪≫ asIso (DerivedCategory.Q.map (r.map g))⟩

end SatakePackage.CategoryTheory

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

namespace RelativeBimodule

open _root_.ClassicalLanglands.RelativeBimodule

variable {X : TopCat.{u}} {k : Type u} [Field k]
  {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : constRing X k ⟶ R.obj)
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) (U : Opens X)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (restrictSheafRing U S))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (restrictSheafRing U S))] in
/-- The restricted derived tensor product keeps the quasi-isomorphisms over `U`. -/
theorem quasiIso_restrict_tensorComplex_map {F K : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ε : F ⟶ K)
    (hε : QuasiIso (((restrictModules U R).mapHomologicalComplex _ :
      CochainComplex (SheafOfModules.{u} R) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing U R)) ℤ).map ε)) :
    QuasiIso (((restrictModules U S).mapHomologicalComplex _ :
      CochainComplex (SheafOfModules.{u} S) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (restrictSheafRing U S)) ℤ).map
          ((tensorComplex α T).map ε)) :=
  quasiIso_map_map_of_iso (tensorComplexRestrictIso U α T (id_comp_inclusion' U)) ε
    (fun g hg => @DerivedTensor.quasiIso_tensorComplex_map _ _ _ _ _ _ _
      (restrictSheafScalar U α) (T.restrictSheafOpen (id_comp_inclusion' U)) _ _ g hg) hε

/-- **Over `U` the derived tensor product with a complex resolved there by summands of finite sums
of the free module on `U` is the tensor product of the resolution.** -/
theorem nonempty_iso_restrict_tensorComplex
    {F K : CochainComplex (SheafOfModules.{u} R) ℤ} (ε : F ⟶ K) (b : ℤ) [F.IsStrictlyLE b]
    (hε : QuasiIso (((restrictModules U R).mapHomologicalComplex (ComplexShape.up ℤ)).map ε))
    (hF : ∀ p, ∃ (m : ℕ) (_ : HasBiproduct fun _ : Fin m => SheafOfModules.freeOn R U),
      Nonempty (Retract (F.X p) (⨁ fun _ : Fin m => SheafOfModules.freeOn R U))) :
    Nonempty (DerivedCategory.Q.obj (((restrictModules U S).mapHomologicalComplex _).obj
        ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)) ≅
      DerivedCategory.Q.obj (((restrictModules U S).mapHomologicalComplex _).obj
        ((tensorComplex α T).obj K))) :=
  nonempty_iso_of_quasiIso_map ((restrictModules U S).mapHomologicalComplex _)
    (quasiIso_map_transfer (T.quasiIso_restrict_tensorComplexAugmentation U α F b hF) rfl rfl rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)
    (quasiIso_map_transfer (quasiIso_restrict_tensorComplex_map α T U ε (quasiIso_map_transfer hε
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl)

end RelativeBimodule

variable {X Y : Scheme.{u}} (A : X.Opens)
  {S : Sheaf (Opens.grothendieckTopology X.toTopCat) RingCat.{u}}

/-- A module whose sections split over coprime basic opens of the affine opens inside `A` has
split sections on `A`. -/
theorem hasSplitSections_restrictModules (g : A.toScheme ⟶ Y) {M : SheafOfModules.{u} S}
    (h : ∀ W : X.Opens, IsAffineOpen W → W ≤ A → ∀ a b : Γ(X, W), IsCoprime a b →
      ∀ s : M.val.obj (op (X.basicOpen a ⊓ X.basicOpen b)),
        ∃ (x : M.val.obj (op (X.basicOpen a))) (y : M.val.obj (op (X.basicOpen b))),
          resHom M (inf_le_left : X.basicOpen a ⊓ X.basicOpen b ≤ X.basicOpen a) x -
            resHom M (inf_le_right : X.basicOpen a ⊓ X.basicOpen b ≤ X.basicOpen b) y = s) :
    HasSplitSections (X := A.toScheme) g ((restrictModules A S).obj M) := by
  intro U hU V _ _ a b hab s
  let e := (A.ι.appIso U).inv.hom
  have ha : A.ι ''ᵁ A.toScheme.basicOpen a = X.basicOpen (e a) := Scheme.image_basicOpen A.ι a
  have hb : A.ι ''ᵁ A.toScheme.basicOpen b = X.basicOpen (e b) := Scheme.image_basicOpen A.ι b
  have hab' : IsCoprime (e a) (e b) := hab.map e
  have him : A.ι ''ᵁ (A.toScheme.basicOpen a ⊓ A.toScheme.basicOpen b) =
      X.basicOpen (e a) ⊓ X.basicOpen (e b) := by
    rw [← A.toScheme.basicOpen_mul, Scheme.image_basicOpen, map_mul, X.basicOpen_mul]
  have hle := him.ge
  obtain ⟨x, y, hxy⟩ := h (A.ι ''ᵁ U) (hU.image_of_isOpenImmersion A.ι) (A.ι_image_le U) (e a)
    (e b) hab' (resHom M hle s)
  refine ⟨resHom M ha.le x, resHom M hb.le y, ?_⟩
  have hle' := him.le
  refine Eq.trans ?_ ((congrArg (resHom M hle') hxy).trans
    ((resHom_resHom M hle' hle s).trans (resHom_self M _ s)))
  rw [map_sub, resHom_resHom, resHom_resHom]
  exact congrArg₂ (· - ·) (resHom_resHom M (A.ι.image_mono inf_le_left) ha.le x)
    (resHom_resHom M (A.ι.image_mono inf_le_right) hb.le y)

/-- Split sections pass to summands of finite sums of one module, along an additive functor. -/
theorem hasSplitSections_of_retract {C : Type*} [Category C] [Preadditive C]
    {R' : Sheaf (Opens.grothendieckTopology X.toTopCat) RingCat.{u}} {g : X ⟶ Y}
    (G : C ⥤ SheafOfModules.{u} R') [G.Additive] {N Z : C} {ι : Type} [Fintype ι]
    [HasBiproduct fun _ : ι => N] (r : Retract Z (⨁ fun _ : ι => N))
    (hN : HasSplitSections g (G.obj N)) : HasSplitSections g (G.obj Z) := by
  intro U hU V hV hUV a b hab s
  obtain ⟨p, q, hpq⟩ := exists_sum_comp_eq_id_of_retract r
  let F := G ⋙ SheafOfModules.toSheaf R'
  choose x y hxy using fun i =>
    hN U hU V hV hUV a b hab ((F.map (p i)).hom.app _ s)
  refine ⟨∑ i, (F.map (q i)).hom.app _ (x i), ∑ i, (F.map (q i)).hom.app _ (y i), ?_⟩
  have htot : ∑ i, (F.map (q i)).hom.app _ ((F.map (p i)).hom.app _ s) = s := by
    let E := G ⋙ SheafOfModules.evaluation R' (op (X.basicOpen a ⊓ X.basicOpen b))
    let ψ : (Z ⟶ Z) →+ E.obj Z :=
      AddMonoidHom.mk' (fun φ => (E.map φ).hom s) fun φ φ' =>
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E.map_add) s
    refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum ψ _ _).symm.trans
      ((congrArg ψ hpq).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (E.map_id Z)) s)))
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (E.map_comp (p i) (q i))) s).symm
  refine Eq.trans ?_ htot
  simp only [sheafRes, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hxy i, map_sub]
  exact congrArg₂ (· - ·) (app_sheafRes _ _ _).symm (app_sheafRes _ _ _).symm

end SatakePackage.ClassicalLanglands
