import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.GysinPart
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# A fundamental class corepresents on holonomic complexes

Let `γ` be a fundamental class of a closed immersion `g : X ⟶ Y` of codimension `d`. Composition
with `γ` is a bijection from the maps of `O_n` to a shift of a bounded holonomic complex `K` to the
maps of `O_(n+d)` to the shift of `g_* K` by `d` more.

## Main results

* `SatakeTheory.CupTransfer.bijective_gysinShifted`: the bijection.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory Pretriangulated

namespace SatakeTheory.CupTransfer

section Generic

variable {C D : Type*} [Category C] [Category D] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ]
  {S : C} {S' : D} {d : ℤ} (c : ShiftedHom S' (F.obj S) d)

/-- A shifted map to an image, as a map to the image of the shift. -/
abbrev toImageShift : S' ⟶ F.obj (S⟦d⟧) :=
  c ≫ (F.commShiftIso d).inv.app S

omit [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- Composition with a shifted class is precomposition after the functor. -/
theorem bijective_comp_map_iff {K : C} {j r : ℤ} (h : j + d = r)
    (hK : Function.Bijective (F.map : (S⟦d⟧ ⟶ K⟦r⟧) → _)) :
    (Function.Bijective fun y : ShiftedHom S K j => c.comp (y.map F) h) ↔
    Function.Bijective fun w : F.obj (S⟦d⟧) ⟶ F.obj (K⟦r⟧) => toImageShift F c ≫ w := by
  let ε := (shiftFunctorAdd' C j d r h).app K
  let E₁ : ShiftedHom S K j → (F.obj (S⟦d⟧) ⟶ F.obj (K⟦r⟧)) :=
    fun y => F.map (y⟦d⟧' ≫ ε.inv)
  have hE₁ : Function.Bijective E₁ := hK.comp
      (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C d)).homEquiv).trans
        ε.symm.homToEquiv).bijective
  let E₂ := ((F.commShiftIso r).app K).homToEquiv (Z := S')
  have heq : (fun y : ShiftedHom S K j => c.comp (y.map F) h) =
      E₂ ∘ (fun w => toImageShift F c ≫ w) ∘ E₁ := by
    funext y
    simp only [E₁, E₂, ε, toImageShift, ShiftedHom.comp, ShiftedHom.map, Function.comp_apply,
      Iso.homToEquiv_apply, Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc,
      F.commShiftIso_add' h, Functor.CommShift.isoAdd'_hom_app]
    simp [← F.map_comp_assoc, -Functor.map_comp]
  rw [heq]
  exact (E₂.bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff _ hE₁)

variable {Q : D} {q : F.obj (S⟦d⟧) ⟶ Q} {δ : Q ⟶ S'⟦(1 : ℤ)⟧}
  (hT : Triangle.mk (toImageShift F c) q δ ∈ distTriang D)

include hT

/-- An object on whose shifts composition with the class is bijective is killed by the cone. -/
theorem homologicalKernel_of_bijective {K : C}
    (hK : ∀ (A : C) (m : ℤ), Function.Bijective (F.map : (A ⟶ K⟦m⟧) → _))
    (h : ∀ {j r : ℤ} (h : j + d = r),
      Function.Bijective fun y : ShiftedHom S K j => c.comp (y.map F) h) :
    (F ⋙ preadditiveCoyoneda.obj (op Q)).homologicalKernel K := by
  intro m
  have hbij := fun m : ℤ =>
    (bijective_comp_map_iff F c (show m - d + d = m by omega) (hK _ m)).1 (h _)
  refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun a => ?_)
  change Q ⟶ F.obj (K⟦m⟧) at a
  have hq : toImageShift F c ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨b, rfl⟩ := Triangle.yoneda_exact₃ _ hT a ((hbij m).1
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hq).trans zero_comp)).trans
      comp_zero.symm))
  obtain ⟨e, he⟩ : ∃ e : (F.obj (K⟦m - 1⟧))⟦(1 : ℤ)⟧ ≅ F.obj (K⟦m⟧), True :=
    ⟨((F.commShiftIso (1 : ℤ)).app _).symm ≪≫
      F.mapIso ((shiftFunctorAdd' C (m - 1) 1 m (by omega)).app K).symm, trivial⟩
  obtain ⟨b', hb'⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (b ≫ e.inv)
  obtain ⟨w, rfl⟩ := (hbij (m - 1)).2 b'
  replace hb' := ((shiftFunctor D (1 : ℤ)).map_comp (toImageShift F c) w).symm.trans hb'
  have hδ : δ ≫ (toImageShift F c)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  change δ ≫ b = 0
  rw [← cancel_mono e.inv, zero_comp]
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (δ ≫ ·) hb'.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hδ).trans zero_comp))

/-- Composition with the class is bijective on the objects killed by the cone. -/
theorem bijective_comp_map_of_homologicalKernel {K : C}
    (h0 : (F ⋙ preadditiveCoyoneda.obj (op Q)).homologicalKernel K) {j r : ℤ} (h : j + d = r)
    (hK : ∀ (A : C) (m : ℤ), Function.Bijective (F.map : (A ⟶ K⟦m⟧) → _)) :
    Function.Bijective fun y : ShiftedHom S K j => c.comp (y.map F) h := by
  refine (bijective_comp_map_iff F c h (hK _ r)).2 ?_
  have hz : ∀ (m : ℤ) (a : Q ⟶ F.obj (K⟦m⟧)), a = 0 := fun m a =>
    @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero (h0 m)) a 0
  refine ⟨fun w w' hw => sub_eq_zero.1 ?_, fun v => ?_⟩
  · obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hT (w - w') (by
      change toImageShift F c ≫ (w - w') = 0
      exact (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 hw))
    rw [ha, hz r a]
    exact comp_zero
  · let ε : (F.obj (K⟦r⟧))⟦(1 : ℤ)⟧ ≅ F.obj (K⟦r + 1⟧) :=
      ((F.commShiftIso (1 : ℤ)).app _).symm ≪≫
        F.mapIso ((shiftFunctorAdd' C r 1 (r + 1) rfl).app K).symm
    have hv : δ ≫ v⟦(1 : ℤ)⟧' = 0 :=
      (cancel_mono ε.hom).1 ((hz (r + 1) _).trans zero_comp.symm)
    obtain ⟨z, hv'⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (v⟦(1 : ℤ)⟧' ) hv
    obtain ⟨w, rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective z
    refine ⟨-w, (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
    refine Eq.trans ?_ hv'.symm
    have key : ∀ {A B L : D} (p : A ⟶ B) (w : B ⟶ L),
        (p ≫ (-w))⟦(1 : ℤ)⟧' = (-p⟦(1 : ℤ)⟧' ) ≫ w⟦(1 : ℤ)⟧' := fun p w => by simp
    exact key _ _

end Generic

section Image

universe v v' u' w₁ w₂ w₁' w₂'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w₁} C] [HasDerivedCategory.{w₁'} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w₂} D] [HasDerivedCategory.{w₂'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A class into an image, as a shifted map into a derived image. -/
def overImage {P : D} {M : C} {d : ℕ} (A : Ext P (F.obj M) d) :
    ShiftedHom ((singleFunctor D 0).obj P)
      (F.mapDerivedCategory.obj ((singleFunctor C 0).obj M)) (d : ℤ) :=
  A.hom ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app M)⟦(d : ℤ)⟧'

/-- Composition with a class into an image commutes with the passage to derived categories. -/
theorem overImage_comp_map {P : D} {M N : C} {d l q : ℕ} (h : d + l = q) (A : Ext P (F.obj M) d)
    (x : Ext M N l) :
    ((overImage F A).comp (x.hom.map F.mapDerivedCategory) (show (l : ℤ) + d = q by omega)) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app N)⟦(q : ℤ)⟧' =
      (A.comp (x.mapExactFunctor F) h).hom := by
  rw [Ext.comp_hom, Ext.mapExactFunctor_hom]
  simp only [overImage, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  congr 3
  exact ((shiftFunctorAdd' (DerivedCategory D) (l : ℤ) (d : ℤ) (q : ℤ) (by omega)).inv.naturality
    ((F.mapDerivedCategorySingleFunctor 0).hom.app N)).symm

end Image

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {g : X ⟶ Y}
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {d : ℕ} {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

variable [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

variable (g γ) in
/-- The component of a class on the parts of dimensions `n + d` and `n`, as a shifted map to the
derived image. -/
def gysinShifted (n : ℕ) :
    ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim Y (n + d)))
      ((pushforwardDModule g).mapDerivedCategory.obj
        ((singleFunctor _ 0).obj (structureModuleOfDim X n))) (d : ℤ) :=
  overImage (pushforwardDModule g) (gysinClassPart γ (n + d) n)

/-- Composition with a class commutes with the passage to derived categories. -/
theorem gysinShifted_comp_map {n l q : ℕ} (h : d + l = q)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (x : Ext (structureModuleOfDim X n) M l) :
    ((gysinShifted g γ n).comp (x.hom.map (pushforwardDModule g).mapDerivedCategory)
        (show (l : ℤ) + d = q by omega)) ≫
      (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).hom.app M)⟦(q : ℤ)⟧' =
    ((gysinClassPart γ (n + d) n).comp (x.mapExactFunctor (pushforwardDModule g)) h).hom :=
  overImage_comp_map _ h _ x

set_option maxHeartbeats 800000 in
/-- The bijection on single modules. -/
theorem bijective_gysinShifted_single (hγ : IsFundamentalClass γ) (n : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {j r : ℤ} (h : j + d = r) :
    Function.Bijective fun y : ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n))
        ((singleFunctor _ 0).obj M) j =>
      (gysinShifted g γ n).comp (y.map (pushforwardDModule g).mapDerivedCategory) h := by
  let ι := ((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app M
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain rfl : r = ((d + l : ℕ) : ℤ) := by omega
    have key := (Ext.homEquiv.bijective.comp
      (LanglandsSatake.bijective_parts_of_isFundamentalClass g hγ n M (rfl : d + l = d + l))).comp
        (Ext.homEquiv (X := structureModuleOfDim X n) (Y := M) (n := l)).symm.bijective
    have he := (((shiftFunctor _ ((d + l : ℕ) : ℤ)).mapIso ι).homToEquiv
      (Z := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0).obj
        (structureModuleOfDim Y (n + d)))).bijective
    refine (he.of_comp_iff' _).1 ?_
    refine Eq.mpr (congrArg Function.Bijective ?_) key
    funext y
    obtain ⟨x, rfl⟩ := (Ext.homEquiv (X := structureModuleOfDim X n) (Y := M) (n := l)).surjective y
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact gysinShifted_comp_map rfl x
  · have hs := LanglandsStatement.subsingleton_hom_shift_of_neg (structureModuleOfDim X n) M hj
    have ht : Subsingleton (ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim Y (n + d)))
        ((pushforwardDModule g).mapDerivedCategory.obj ((singleFunctor _ 0).obj M)) r) := by
      refine @Equiv.subsingleton _ _ ((shiftFunctor _ r).mapIso ι).homToEquiv ?_
      rcases le_or_gt 0 r with hr | hr
      · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hr
        have := subsingleton_ext_of_lt hγ n M (q := q) (by omega)
        exact Ext.homEquiv.symm.subsingleton
      · exact LanglandsStatement.subsingleton_hom_shift_of_neg _ _ hr
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0, Subsingleton.elim _ _⟩⟩

variable [IsClosedImmersion g.left]

/-- The pushforward along a closed immersion is fully faithful into bounded complexes. -/
theorem bijective_mapDerivedCategory_pushforward
    (A B : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hB : TStructure.t.bounded B) :
    Function.Bijective fun f : A ⟶ B => (pushforwardDModule g).mapDerivedCategory.map f := by
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage g.left.isClosedEmbedding
  exact RelativeBimodule.bijective_map_embeddingImage g.left.isClosedEmbedding hflat
    (isKashiwaraNear_transferBimoduleLeft g) A B hB

/-- **A fundamental class corepresents on holonomic complexes.** -/
theorem bijective_gysinShifted [IsProper X.hom] (hγ : IsFundamentalClass γ) (n : ℕ)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) {j r : ℤ} (h : j + d = r) :
    Function.Bijective fun y : ShiftedHom ((singleFunctor _ 0).obj (structureModuleOfDim X n))
        K j =>
      (gysinShifted g γ n).comp (y.map (pushforwardDModule g).mapDerivedCategory) h := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := id hK
  obtain ⟨Q, q, δ, hT⟩ := distinguished_cocone_triangle
    (toImageShift (pushforwardDModule g).mapDerivedCategory (gysinShifted g γ n))
  refine bijective_comp_map_of_homologicalKernel _ _ hT
    (DerivedCategory.prop_of_homology_mem _ IsHolonomicDModule (fun i M hM => ?_) K a b
      fun i _ _ => hH i) h fun A m =>
      bijective_mapDerivedCategory_pushforward A _ ((holonomicComplexes X).le_shift m _ hK).1
  refine ObjectProperty.prop_of_iso _
    (((singleFunctors (SheafOfModules.{u} (differentialOperatorSheaf X))).shiftIso (-i) i 0
      (by omega)).app M) ?_
  refine ((pushforwardDModule g).mapDerivedCategory ⋙
    preadditiveCoyoneda.obj (op Q)).homologicalKernel.le_shift (-i) _ ?_
  exact homologicalKernel_of_bijective _ _ hT
    (fun A m => bijective_mapDerivedCategory_pushforward A _
      ((holonomicComplexes X).le_shift m _ (holonomicComplexes_single hM)).1)
    fun {j r} h => bijective_gysinShifted_single hγ n M h

end SatakeTheory.CupTransfer

end
