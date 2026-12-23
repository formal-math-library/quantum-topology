import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.FreeOnOpen
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.SectionsSystem

/-!
# Resolutions by free modules extended from opens

For a complex of modules over a sheaf of rings and an open `W`, the semifree resolution of the
complex of sections over `W` gives a complex of extensions from `W` of free modules, mapping to
the extension from `W` of the complex. Both are functorial in the open and in the complex.

## Main definitions

* `ClassicalLanglands.freeResolutionBifunctor`, `ClassicalLanglands.extensionBifunctor`;
* `ClassicalLanglands.freeResolutionAugmentation`: the natural map between them.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite Limits CochainComplex
  SatakeTheory.RankOne.CochainComplex

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {W W' W'' : Opens X}

/-- The sections over an open of a complex of modules. -/
def sectionsOn (W : Opens X) (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} (R.obj.obj (op W))) ℤ where
  X n := (K.X n).val.obj (op W)
  d i j := (K.d i j).val.app (op W)
  shape i j h := congr(($(K.shape i j h)).val.app (op W))
  d_comp_d' i j l _ _ := congr(($(K.d_comp_d i j l)).val.app (op W))

lemma ringRes_self (r : R.obj.obj (op W)) : ringRes R (le_refl W) r = r :=
  (ConcreteCategory.congr_hom (congrArg R.obj.map
    (Subsingleton.elim (homOfLE (le_refl W)).op (𝟙 (op W)))) r).trans
      (ConcreteCategory.congr_hom (R.obj.map_id _) r)

/-- A linear map, as one semilinear along the trivial restriction. -/
def ofLinear {A B : Type*} [AddCommGroup A] [Module (R.obj.obj (op W)) A] [AddCommGroup B]
    [Module (R.obj.obj (op W)) B] (f : A →ₗ[R.obj.obj (op W)] B) :
    A →ₛₗ[ringRes R (le_refl W)] B where
  toFun := f
  map_add' := map_add f
  map_smul' r x := (map_smul f r x).trans (congrArg (· • f x) (ringRes_self r).symm)

section FreeMap

variable {S S' S'' : Type u}

/-- The map of extended free modules given by a semilinear map of free modules. -/
def freeExtendMap (h : W' ≤ W)
    (g : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R h] (S' →₀ R.obj.obj (op W'))) :
    (extendFromOpen W R).obj (SheafOfModules.free S) ⟶
      (extendFromOpen W' R).obj (SheafOfModules.free S') :=
  freeExtendHom h fun s ↦ toFreeExtend R W' S' (g (Finsupp.single s 1))

lemma extendValue_freeExtendMap (h : W' ≤ W)
    (g : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R h] (S' →₀ R.obj.obj (op W')))
    (x : S →₀ R.obj.obj (op W)) :
    extendValue h (freeExtendMap h g) (toFreeExtend R W S x) = toFreeExtend R W' S' (g x) :=
  extendValue_toFreeExtend h _ ((toFreeExtend R W' S').comp g)
    (fun s ↦ extendValue_freeExtendHom h _ s) x

lemma freeExtendMap_id
    (g : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R (le_refl W)] (S →₀ R.obj.obj (op W)))
    (hg : ∀ x, g x = x) : freeExtendMap (le_refl W) g = 𝟙 _ := by
  refine freeExtend_hom_ext le_rfl fun s ↦ ?_
  rw [extendValue_id, ← toFreeExtend_single_one, extendValue_freeExtendMap, hg]

lemma freeExtendMap_eq_zero (h : W' ≤ W)
    (g : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R h] (S' →₀ R.obj.obj (op W')))
    (hg : ∀ x, g x = 0) : freeExtendMap h g = 0 := by
  refine freeExtend_hom_ext h fun s ↦ ?_
  rw [← toFreeExtend_single_one, extendValue_freeExtendMap, hg, map_zero]
  rfl

lemma freeExtendMap_comp (h : W' ≤ W) (h' : W'' ≤ W')
    (g : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R h] (S' →₀ R.obj.obj (op W')))
    (g' : (S' →₀ R.obj.obj (op W')) →ₛₗ[ringRes R h'] (S'' →₀ R.obj.obj (op W'')))
    (g'' : (S →₀ R.obj.obj (op W)) →ₛₗ[ringRes R (h'.trans h)] (S'' →₀ R.obj.obj (op W'')))
    (hg : ∀ x, g' (g x) = g'' x) :
    freeExtendMap h g ≫ freeExtendMap h' g' = freeExtendMap (h'.trans h) g'' := by
  refine freeExtend_hom_ext (h'.trans h) fun s ↦ ?_
  rw [← toFreeExtend_single_one, extendValue_comp h h', extendValue_freeExtendMap,
    extendValue_freeExtendMap, extendValue_freeExtendMap, hg]

end FreeMap

variable {K K' K'' : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- The complex of extended free modules of the semifree resolution of the sections over an
open. -/
def freeResolution (W : Opens X) (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    CochainComplex (SheafOfModules.{u} R) ℤ where
  X n := (extendFromOpen W R).obj
    (SheafOfModules.free (SemifreeResolution.Gen (sectionsOn W K) n))
  d i j := freeExtendMap le_rfl
    (ofLinear ((SemifreeResolution.complex (sectionsOn W K)).d i j).hom)
  shape i j h := freeExtendMap_eq_zero _ _ fun x ↦
    congr($((SemifreeResolution.complex (sectionsOn W K)).shape i j h) x)
  d_comp_d' i j l _ _ := by
    refine (freeExtendMap_comp le_rfl le_rfl _ _ (ofLinear 0) fun x ↦ ?_).trans
      (freeExtendMap_eq_zero _ _ fun _ ↦ rfl)
    exact congr($((SemifreeResolution.complex (sectionsOn W K)).d_comp_d i j l) x)

/-- Restriction of sections after a map of complexes, as semilinear maps. -/
def sectionsOnMap (h : W' ≤ W) (φ : K ⟶ K') (n : ℤ) :
    (sectionsOn W K).X n →ₛₗ[ringRes R h] (sectionsOn W' K').X n :=
  ((φ.f n).val.app (op W')).hom.comp (resSemilinear (K.X n) h)

lemma sectionsOnMap_d (h : W' ≤ W) (φ : K ⟶ K') (n : ℤ) (x : (sectionsOn W K).X n) :
    sectionsOnMap h φ (n + 1) ((sectionsOn W K).d n (n + 1) x) =
      (sectionsOn W' K').d n (n + 1) (sectionsOnMap h φ n x) :=
  (congrArg ((φ.f (n + 1)).val.app (op W')) (resHom_app (K.d n (n + 1)) h x).symm).trans
    congr(($(φ.comm n (n + 1))).val.app (op W') (resHom (K.X n) h x)).symm

/-- The semilinear maps of semifree resolutions of sections. -/
abbrev resolutionSemilinear (h : W' ≤ W) (φ : K ⟶ K') (n : ℤ) :=
  SemifreeResolution.map (ringRes R h) (sectionsOnMap h φ) (sectionsOnMap_d h φ) n

lemma resolutionSemilinear_comp (h : W' ≤ W) (h' : W'' ≤ W') (φ : K ⟶ K') (ψ : K' ⟶ K'')
    (n : ℤ) (x : SemifreeResolution.Gen (sectionsOn W K) n →₀ R.obj.obj (op W)) :
    resolutionSemilinear h' ψ n (resolutionSemilinear h φ n x) =
      resolutionSemilinear (h'.trans h) (φ ≫ ψ) n x :=
  SemifreeResolution.map_map_eq (congrArg RingCat.Hom.hom
      (R.obj.map_comp (homOfLE h).op (homOfLE h').op))
    _ _ _ _ _ _ (fun m y ↦ (congrArg ((ψ.f m).val.app (op W''))
      ((resHom_app (φ.f m) h' _).symm.trans
        (congrArg ((φ.f m).val.app (op W'')) (resHom_resHom (K.X m) h' h y))))) n x

lemma resolutionSemilinear_id (n : ℤ)
    (x : SemifreeResolution.Gen (sectionsOn W K) n →₀ R.obj.obj (op W)) :
    resolutionSemilinear (le_refl W) (𝟙 K) n x = x :=
  (SemifreeResolution.map_congr (RingHom.ext ringRes_self) _ _
    (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl) (fun m y ↦ resHom_self (K.X m) _ y) n x).trans
      (SemifreeResolution.map_id _ _ (fun _ _ ↦ rfl) n x)

/-- The map of resolutions along a restriction and a map of complexes. -/
def freeResolutionMap (h : W' ≤ W) (φ : K ⟶ K') : freeResolution W K ⟶ freeResolution W' K' where
  f n := freeExtendMap h (resolutionSemilinear h φ n)
  comm' i j _ := by
    refine freeExtend_hom_ext h fun s ↦ ?_
    rw [← toFreeExtend_single_one]
    change extendValue h (freeExtendMap h _ ≫ freeExtendMap le_rfl _) _ =
      extendValue h (freeExtendMap le_rfl _ ≫ freeExtendMap h _) _
    rw [extendValue_comp h (le_refl W'), extendValue_comp (le_refl W) h,
      extendValue_freeExtendMap, extendValue_freeExtendMap, extendValue_freeExtendMap,
      extendValue_freeExtendMap]
    exact congrArg _ (SemifreeResolution.map_complex_d _ _ _ i j _).symm

variable (R) in
/-- The resolutions, functorially in the open and in the complex. -/
def freeResolutionBifunctor :
    (Opens X)ᵒᵖ × CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ where
  obj p := freeResolution p.1.unop p.2
  map f := freeResolutionMap f.1.unop.le f.2
  map_id _ := HomologicalComplex.hom_ext _ _ fun n ↦
    freeExtendMap_id _ (resolutionSemilinear_id n)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n ↦
    (freeExtendMap_comp f.1.unop.le g.1.unop.le _ _ _
      (resolutionSemilinear_comp f.1.unop.le g.1.unop.le f.2 g.2 n)).symm

/-- The map between extensions of a map and a smaller open. -/
def extensionHom (h : W' ≤ W) {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (extendFromOpen W R).obj M ⟶ (extendFromOpen W' R).obj N :=
  (extendFromOpen W R).map f ≫ (extendFromOpenMap R h).app N

lemma unit_extensionHom (h : W' ≤ W) {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    (extendFromOpenUnit W R).app M ≫ extensionHom h f = f ≫ (extendFromOpenUnit W' R).app N := by
  rw [extensionHom, ← Category.assoc, ← (extendFromOpenUnit W R).naturality f, Category.assoc]
  refine congrArg (f ≫ ·) (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  obtain ⟨V⟩ := V
  change resHom N (inf_le_inf_right V h) (resHom N (inf_le_right : W ⊓ V ≤ V) x) =
    resHom N (inf_le_right : W' ⊓ V ≤ V) x
  exact resHom_resHom N _ _ x

lemma extensionHom_comp (h : W' ≤ W) (h' : W'' ≤ W') {M N P : SheafOfModules.{u} R}
    (f : M ⟶ N) (g : N ⟶ P) :
    extensionHom h f ≫ extensionHom h' g = extensionHom (h'.trans h) (f ≫ g) := by
  refine extend_hom_ext (h'.trans h) ?_
  rw [← Category.assoc, unit_extensionHom, Category.assoc, unit_extensionHom, ← Category.assoc,
    unit_extensionHom]

lemma extensionHom_le_refl {M N : SheafOfModules.{u} R} (f : M ⟶ N) :
    extensionHom (le_refl W) f = (extendFromOpen W R).map f :=
  extend_hom_ext (le_refl W)
    ((unit_extensionHom (le_refl W) f).trans ((extendFromOpenUnit W R).naturality f))

variable (R) in
/-- The extensions from opens, functorially in the open and in the complex. -/
def extensionBifunctor :
    (Opens X)ᵒᵖ × CochainComplex (SheafOfModules.{u} R) ℤ ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ where
  obj p := ((extendFromOpen p.1.unop R).mapHomologicalComplex _).obj p.2
  map {p q} f :=
    { f := fun n ↦ extensionHom f.1.unop.le (f.2.f n)
      comm' := fun i j _ ↦ by
        change extensionHom f.1.unop.le (f.2.f i) ≫
            (extendFromOpen q.1.unop R).map (q.2.d i j) =
          (extendFromOpen p.1.unop R).map (p.2.d i j) ≫ extensionHom f.1.unop.le (f.2.f j)
        rw [← extensionHom_le_refl, ← extensionHom_le_refl, extensionHom_comp, extensionHom_comp,
          f.2.comm i j] }
  map_id p := HomologicalComplex.hom_ext _ _ fun n ↦
    (extensionHom_le_refl (W := p.1.unop) (𝟙 (p.2.X n))).trans
    ((extendFromOpen p.1.unop R).map_id _)
  map_comp {_ _ _} f g := HomologicalComplex.hom_ext _ _ fun n ↦
    (extensionHom_comp f.1.unop.le g.1.unop.le (f.2.f n) (g.2.f n)).symm

variable (W K) in
/-- The sections of a module in those of its extension. -/
def unitSections (n : ℤ) :
    (sectionsOn W K).X n →ₗ[R.obj.obj (op W)] ExtendSections W (K.X n) :=
  (((extendFromOpenUnit W R).app (K.X n)).val.app (op W)).hom

variable (W K) in
/-- The augmentation of the resolution, in one degree. -/
def augmentationHom (n : ℤ) : (freeResolution W K).X n ⟶ (extendFromOpen W R).obj (K.X n) :=
  freeExtendHom le_rfl fun s ↦
    unitSections W K n ((SemifreeResolution.π (sectionsOn W K)).f n (Finsupp.single s 1))

variable (W K) in
lemma extendValue_augmentationHom (n : ℤ)
    (x : SemifreeResolution.Gen (sectionsOn W K) n →₀ R.obj.obj (op W)) :
    extendValue le_rfl (augmentationHom W K n) (toFreeExtend R W _ x) =
      unitSections W K n ((SemifreeResolution.π (sectionsOn W K)).f n x) :=
  extendValue_toFreeExtend le_rfl _
    (ofLinear ((unitSections W K n).comp ((SemifreeResolution.π (sectionsOn W K)).f n).hom))
    (fun s ↦ extendValue_freeExtendHom le_rfl _ s) x

/-- The value of a map between extensions on a section of the module. -/
lemma extendValue_extensionHom (h : W' ≤ W) {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (y : M.val.obj (op W)) :
    extendValue h (extensionHom h f) (((extendFromOpenUnit W R).app M).val.app (op W) y) =
      ((extendFromOpenUnit W' R).app N).val.app (op W') (f.val.app (op W') (resHom M h y)) := by
  rw [extendValue_apply, ← resHom_app]
  exact congr(($(unit_extensionHom h f)).val.app (op W') (resHom M h y))

variable (W K) in
/-- The augmentation of the resolution. -/
def augmentationComplex :
    freeResolution W K ⟶ ((extendFromOpen W R).mapHomologicalComplex _).obj K where
  f := augmentationHom W K
  comm' i j _ := by
    refine freeExtend_hom_ext le_rfl fun s ↦ ?_
    rw [← toFreeExtend_single_one]
    refine ((extendValue_comp (le_refl W) (le_refl W) (augmentationHom W K i)
      ((extendFromOpen W R).map (K.d i j)) _).trans ?_).trans
        (extendValue_comp (le_refl W) (le_refl W) (freeExtendMap le_rfl (ofLinear
          ((SemifreeResolution.complex (sectionsOn W K)).d i j).hom))
          (augmentationHom W K j) _).symm
    rw [extendValue_freeExtendMap, extendValue_augmentationHom, extendValue_augmentationHom,
      extendValue_apply, resHom_self]
    refine (congr(($((extendFromOpenUnit W R).naturality (K.d i j))).val.app (op W)
      ((SemifreeResolution.π (sectionsOn W K)).f i (Finsupp.single s 1)))).symm.trans ?_
    exact congrArg (unitSections W K j)
      congr($((SemifreeResolution.π (sectionsOn W K)).comm i j) _)

variable (R) in
/-- The natural augmentation of the resolutions. -/
def freeResolutionAugmentation : freeResolutionBifunctor R ⟶ extensionBifunctor R where
  app p := augmentationComplex p.1.unop p.2
  naturality {p q} f := HomologicalComplex.hom_ext _ _ fun n ↦ by
    refine freeExtend_hom_ext f.1.unop.le fun s ↦ ?_
    rw [← toFreeExtend_single_one]
    refine ((extendValue_comp f.1.unop.le (le_refl _)
      (freeExtendMap f.1.unop.le (resolutionSemilinear f.1.unop.le f.2 n))
      (augmentationHom q.1.unop q.2 n) _).trans ?_).trans
        (extendValue_comp (le_refl _) f.1.unop.le (augmentationHom p.1.unop p.2 n)
          (extensionHom f.1.unop.le (f.2.f n)) _).symm
    rw [extendValue_freeExtendMap, extendValue_augmentationHom, extendValue_augmentationHom]
    refine Eq.trans ?_ (extendValue_extensionHom f.1.unop.le (f.2.f n) _).symm
    exact congrArg (unitSections q.1.unop q.2 n) (SemifreeResolution.fTot_map _ _ _ n _)

end SatakeTheory.RankOne.ClassicalLanglands

end
