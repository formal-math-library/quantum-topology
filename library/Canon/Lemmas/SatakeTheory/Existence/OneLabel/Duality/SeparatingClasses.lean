import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DualVanishing
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IntermediateClasses

/-!
# Classes of least degree

Let `A` be a holonomic module on a smooth variety such that the holonomic modules living on a closed
subset `D` have no classes of degree less than `q` with values in `A`.  Then the part of `A`
supported on `D` begins in degree `q`, and a non-zero class of degree `q` of a simple module on `D`
is a monomorphism to the cohomology there.  Local cohomology commutes with inverse images along
smooth maps, which are exact: so the inverse image of the class still separates the maps from
modules living on the preimage of `D`.

## Main results

* `SatakeTheory.eq_zero_of_comp_mapExactFunctor`: the image of a class under an exact functor.
* `SatakeTheory.hom_pullback_eq_zero_of_supportedOn`: local cohomology and smooth inverse images.
* `SatakeTheory.eq_zero_of_comp_class`: classes of least degree separate.
* `SatakeTheory.eq_zero_of_comp_pullback_class_of_smooth`: so do their smooth inverse images.
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits Triangulated Pretriangulated DerivedCategory Abelian AlgebraicGeometry
  TopologicalSpace DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsSatake

namespace SatakeTheory

section Abstract

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]

/-- An object bounded below receives a non-zero map from its lowest cohomology. -/
theorem isGE_of_forall_hom_eq_zero (T : DerivedCategory A) {a b : ℤ} (ha : T.IsGE a)
    (h : ∀ i < b, ∀ H, Nonempty (H ≅ (homologyFunctor A i).obj T) →
      ∀ τ : (singleFunctor A i).obj H ⟶ T, τ = 0) : T.IsGE b := by
  obtain hab | hab := le_total b a
  · exact TStructure.t.isGE_of_ge T b a hab
  induction b, hab using Int.leInduction with
  | base => exact ha
  | succ b hb ih =>
    have := ih fun i hi => h i (by omega)
    obtain ⟨H, τ, ⟨e⟩, hτ⟩ := exists_lowestCohomology T b
    have hz : IsZero ((singleFunctor A b).obj H) := (IsZero.iff_id_eq_zero _).2
      (hτ (𝟙 _) (by rw [h b (by omega) H ⟨e⟩ τ, comp_zero]))
    refine (isGE_iff _ _).2 fun i hi => ?_
    obtain rfl | hi : i = b ∨ i < b := by omega
    · exact ((homologyFunctor A i).map_isZero hz).of_iso
        ((singleFunctorCompHomologyFunctorIso A i).app H ≪≫ e).symm
    · exact isZero_of_isGE _ b i hi

/-- A map between modules vanishes if it does on cohomology. -/
theorem eq_zero_of_homologyMap_single {K H : A} {g : K ⟶ H}
    (h : (homologyFunctor A 0).map ((singleFunctor A 0).map g) = 0) : g = 0 := by
  have h₀ : (singleFunctor A 0 ⋙ homologyFunctor A 0).map g = 0 := h
  exact (NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso A 0) g).symm.trans
    (by rw [h₀, zero_comp, comp_zero])

/-- A non-zero map from a module to an object without cohomology in negative degrees is not zero on
cohomology. -/
theorem homologyMap_ne_zero {K : A} {T : DerivedCategory A} [T.IsGE 0]
    {f : (singleFunctor A 0).obj K ⟶ T} (hf : f ≠ 0) : (homologyFunctor A 0).map f ≠ 0 := by
  let t : TStructure (DerivedCategory A) := TStructure.t
  have : t.IsGE ((t.truncLE 0).obj T) 0 := inferInstance
  have : ((t.truncLE 0).obj T).IsGE 0 := this
  have : ((t.truncLE 0).obj T).IsLE 0 := inferInstanceAs (t.IsLE _ 0)
  have : t.IsLE ((singleFunctor A 0).obj K) 0 :=
    inferInstanceAs (((singleFunctor A 0).obj K).IsLE 0)
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncLE 0).obj T) 0
  obtain ⟨g, hg⟩ := (singleFunctor A 0).map_surjective (t.liftTruncLE f 0 ≫ e.hom)
  have hgf : (singleFunctor A 0).map g ≫ e.inv ≫ (t.truncLEι 0).app T = f := by
    rw [hg, Category.assoc, e.hom_inv_id_assoc]
    exact t.liftTruncLE_ι f 0
  have hz : ∀ n < 1, IsZero ((homologyFunctor A n).obj ((t.truncGE 1).obj T)) :=
    (isGE_iff _ _).1 (inferInstanceAs (t.IsGE ((t.truncGE 1).obj T) 1))
  have : Mono ((homologyFunctor A 0).map ((t.truncLEι 0).app T)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ (t.triangleLTGE_distinguished 1 T) (-1) 0
      (by lia)).2 ((hz (-1) (by lia)).eq_of_src _ _)
  intro h
  rw [← hgf, Functor.map_comp, Functor.map_comp, ← Category.assoc] at h
  refine hf (hgf.symm.trans ?_)
  rw [eq_zero_of_homologyMap_single (g := g), Functor.map_zero, zero_comp]
  rw [← cancel_mono ((homologyFunctor A 0).map e.inv),
    ← cancel_mono ((homologyFunctor A 0).map ((t.truncLEι 0).app T)), zero_comp, zero_comp]
  exact h

/-- Maps from a module in degree `i` to a module in degree `-q` are classes of degree `q + i`. -/
theorem hom_single_eq_zero_of_subsingleton_ext [HasExt.{w} A] {H O : A} {q i : ℤ}
    (h : ∀ j : ℕ, (j : ℤ) = q + i → Subsingleton (Ext.{w} H O j))
    (g : (singleFunctor A i).obj H ⟶ ((singleFunctor A 0).obj O)⟦q⟧) : g = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, q + i = r := ⟨_, rfl⟩
  let α := ((singleFunctors A).shiftIso i 0 i (add_zero i)).app H
  let β := (shiftFunctorAdd' (DerivedCategory A) q i r hr).app ((singleFunctor A 0).obj O)
  have h₀ (u : (singleFunctor A 0).obj H ⟶ ((singleFunctor A 0).obj O)⟦r⟧) : u = 0 := by
    rcases lt_or_ge r 0 with hn | hn
    · exact (LanglandsStatement.subsingleton_hom_shift_of_neg H O hn).elim _ _
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have := h j hr.symm
      exact (Ext.homEquiv (X := H) (Y := O) (n := j)).symm.subsingleton.elim _ _
  refine (shiftFunctor _ i).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi α.inv, ← cancel_mono β.inv, comp_zero, zero_comp,
    Category.assoc]
  exact h₀ _

/-- **A class stays separating under an exact functor.** Let `t` be a class `M ⟶ O[q]` that factors
through an object `T` by a map injective on cohomology.  Its image under an exact functor separates
the maps out of a module from which maps to the image of `T` are seen at the image of `O`. -/
theorem eq_zero_of_comp_mapExactFunctor {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasDerivedCategory.{t'} B] [HasExt.{w} A] [HasExt.{w'} B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {M O : A} {q : ℕ} {x : Ext.{w} M O q}
    {T : DerivedCategory A} {ε : T ⟶ ((singleFunctor A 0).obj O)⟦(q : ℤ)⟧}
    {y : (singleFunctor A 0).obj M ⟶ T} (hy : y ≫ ε = x.hom)
    [Mono ((homologyFunctor A 0).map y)] {N : B}
    (hN : ∀ g : (singleFunctor B 0).obj N ⟶ F.mapDerivedCategory.obj T,
      g ≫ F.mapDerivedCategory.map ε = 0 → g = 0) {e : N ⟶ F.obj M}
    (he : (Ext.mk₀ e).comp (x.mapExactFunctor F) (zero_add q) = 0) : e = 0 := by
  have h₀ := congrArg Ext.hom he
  rw [Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom, ShiftedHom.mk₀_comp, ← hy,
    ShiftedHom.map, Ext.zero_hom, Functor.map_comp] at h₀
  simp only [Category.assoc] at h₀
  let u := (F.mapDerivedCategorySingleFunctor 0).inv.app M
  have h₁ : (singleFunctor B 0).map e ≫ u ≫ F.mapDerivedCategory.map y = 0 := by
    refine hN _ ?_
    simp only [Category.assoc]
    rw [← cancel_mono ((F.mapDerivedCategory.commShiftIso (q : ℤ)).hom.app _),
      ← cancel_mono (((F.mapDerivedCategorySingleFunctor 0).hom.app O)⟦(q : ℤ)⟧' )]
    simpa only [Category.assoc, zero_comp] using h₀
  have h₂ := congrArg (homologyFunctor B 0).map h₁
  have : Mono ((homologyFunctor A 0 ⋙ F).map y) :=
    inferInstanceAs (Mono (F.map ((homologyFunctor A 0).map y)))
  have : Mono ((F.mapDerivedCategory ⋙ homologyFunctor B 0).map y) := by
    rw [← NatIso.naturality_2 (F.mapDerivedHomologyIso 0) y]
    exact mono_comp _ _
  have : Mono ((homologyFunctor B 0).map (F.mapDerivedCategory.map y)) := this
  rw [Functor.map_comp, Functor.map_comp, Functor.map_zero, ← Category.assoc] at h₂
  refine eq_zero_of_homologyMap_single ?_
  rw [← cancel_mono ((homologyFunctor B 0).map u),
    ← cancel_mono ((homologyFunctor B 0).map (F.mapDerivedCategory.map y)), zero_comp, zero_comp]
  exact h₂

/-- A map killed by a functor is killed by an isomorphic one. -/
theorem map_eq_map_zero_of_natIso {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {F G : C ⥤ D} [G.PreservesZeroMorphisms] (α : F ≅ G) {X Y : C}
    {e : X ⟶ Y} (h : F.map e = 0) : G.map e = G.map 0 := by
  rw [G.map_zero, ← NatIso.naturality_1 α e, h, zero_comp, comp_zero]

/-- The third object of a distinguished triangle receives no maps from an object from which maps to
the second object come from the first, uniquely. -/
theorem hom_obj₃_eq_zero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {P : C} (h₀ : Function.Surjective fun f : P ⟶ T.obj₁ => f ≫ T.mor₁)
    (h₁ : Function.Injective fun f : P⟦(-1 : ℤ)⟧ ⟶ T.obj₁ => f ≫ T.mor₁) (g : P ⟶ T.obj₃) :
    g = 0 := by
  let adj := (shiftEquiv' C (-1 : ℤ) 1 (neg_add_cancel _)).toAdjunction
  have h₂ : g ≫ T.mor₃ = 0 := by
    refine (adj.homEquiv P T.obj₁).symm.injective (h₁ ?_)
    refine (adj.homEquiv_naturality_right_symm (X := P) (g ≫ T.mor₃) T.mor₁).symm.trans (Eq.trans
      (congrArg _ ?_) (adj.homEquiv_naturality_right_symm (X := P) 0 T.mor₁))
    exact ((Category.assoc _ _ _).trans ((congrArg _ (comp_distTriang_mor_zero₃₁ _ hT)).trans
      comp_zero)).trans zero_comp.symm
  obtain ⟨v, rfl⟩ := Triangle.coyoneda_exact₃ _ hT g h₂
  obtain ⟨w, rfl⟩ := h₀ v
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero)

omit [HasDerivedCategory.{t} A] in
/-- A relation between a map and the image of a class is kept by exact functors. -/
theorem comp_mapExactFunctor_eq_zero_of_iso [EnoughInjectives A] {B : Type u'} [Category.{v'} B]
    [Abelian B] {C : Type*} [Category* C] [Abelian C] [HasExt.{w} A] [HasExt.{w'} B] [HasExt.{t} C]
    {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ C} [F.Additive] [G.Additive] [F'.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
    (i : F ⋙ G ⟶ F') {M O : A} {q : ℕ} {x : Ext.{w} M O q} {N : B} {e : N ⟶ F.obj M}
    (he : (Ext.mk₀ e).comp (x.mapExactFunctor F) (zero_add q) = 0) :
    (Ext.mk₀ (G.map e ≫ i.app M)).comp (x.mapExactFunctor F') (zero_add q) = 0 := by
  have : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  have : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  have h := congrArg (fun z => (Ext.mapExactFunctor G z).comp (Ext.mk₀ (i.app O)) (add_zero q)) he
  rwa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← ExtAction.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero, ExtExternal.mapExactFunctor_naturality,
    Ext.mk₀_comp_mk₀_assoc, Ext.mapExactFunctor_zero, Ext.zero_comp] at h

end Abstract

section Modules

open CupTransfer (supportedOn)

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- Local cohomology and inverse images along maps of smooth varieties. -/
theorem hom_pullback_eq_zero_of_smoothVariety {Z Z' : SmoothVariety k} (f : Z' ⟶ Z) (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left]
    [PreservesFiniteLimits (transferBimodule f.hom).sheafTensorOnSheaves]
    [PreservesFiniteColimits (transferBimodule f.hom).sheafTensorOnSheaves]
    {D : Set Z.obj.left} (hD : IsClosed D)
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hC : holonomicComplexes Z.obj C) (h : ∀ P, supportedOn D P → ∀ g : P ⟶ C, g = 0)
    {P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z'.obj))}
    (hP : supportedOn (f.hom.left ⁻¹' D) P)
    (g : P ⟶ (transferBimodule f.hom).sheafTensorOnSheaves.mapDerivedCategory.obj C) : g = 0 := by
  have Q := LanglandsSatake.holonomicPreservation.{w} (k := k)
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs Q
  have hD' : IsClosed (f.hom.left ⁻¹' D) := hD.preimage f.hom.left.continuous
  let E : Closeds Z.obj.left := ⟨D, hD⟩
  let E' : Closeds Z'.obj.left := ⟨f.hom.left ⁻¹' D, hD'⟩
  obtain ⟨a⟩ := nonempty_shriekPullback_supportedSections_iso Q I f E E' (fun _ => Iff.rfl) hC
  let h₁ : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing ⟨Dᶜ, hD.isOpen_compl⟩ (differentialOperatorSheaf Z.obj))) := h₁
  let h₂ : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E'.compl (differentialOperatorSheaf Z'.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing ⟨_, hD'.isOpen_compl⟩ (differentialOperatorSheaf Z'.obj))) := h₂
  let S := (derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj C
  have hS := supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) C
  have hz : IsZero S := (IsZero.iff_id_eq_zero _).2
    ((bijective_comp_derivedSupportedSectionsι hS C).1
      ((h _ ((CupTransfer.supportOutside_iff_supportedOn hD _).1 hS) _).trans zero_comp.symm))
  have hz' := ((shriekPullback f.hom).map_isZero hz).of_iso a.symm
  have : Smooth f.hom.left := SmoothOfRelativeDimension.smooth d f.hom.left
  let i : (shriekPullback f.hom).obj C ≅
      ((transferBimodule f.hom).sheafTensorOnSheaves.mapDerivedCategory.obj C)⟦(d : ℤ)⟧ :=
    (shriekPullbackSmoothIso f.hom d).app C ≪≫ (shiftFunctor _ (d : ℤ)).mapIso
      (((isStalkFlat_transferBimodule f.hom).derivedTensorIsoOfFlat (constantsHom Z.obj)).app
        ⟨C, hC.1.2⟩)
  refine (shiftFunctor _ (d : ℤ)).map_injective ?_
  obtain ⟨v, hv⟩ := (bijective_comp_derivedSupportedSectionsι (Z := E')
    ((CupTransfer.supportOutside_iff_supportedOn hD' _).2
      (CupTransfer.supportedOn_shift hD' hP (d : ℤ))) ((shriekPullback f.hom).obj C)).2
    (g⟦(d : ℤ)⟧' ≫ i.inv)
  rw [Functor.map_zero, ← cancel_mono i.inv, zero_comp]
  exact hv.symm.trans ((congrArg (· ≫ _) (hz'.eq_of_tgt v 0)).trans zero_comp)

variable {X X' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [Smooth X'.hom] [IsSeparated X'.hom] [QuasiCompact X'.hom] (f : X' ⟶ X)
  (d : ℕ) [SmoothOfRelativeDimension d f.left]
  [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves]

include d in
/-- **Local cohomology commutes with smooth inverse images**: if a holonomic complex receives no
maps from complexes living on a closed subset, its inverse image receives none from complexes living
on the preimage. -/
theorem hom_pullback_eq_zero_of_supportedOn {D : Set X.left} (hD : IsClosed D)
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hC : holonomicComplexes X C) (h : ∀ P, supportedOn D P → ∀ g : P ⟶ C, g = 0)
    {P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X'))}
    (hP : supportedOn (f.left ⁻¹' D) P)
    (g : P ⟶ (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory.obj C) : g = 0 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨Z', rfl⟩ : ∃ Z' : SmoothVariety k, Z'.obj = X' := ⟨⟨X', ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : Z' ⟶ Z, f'.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  exact hom_pullback_eq_zero_of_smoothVariety f d hD hC h hP g

omit [CharZero k] [IsAlgClosed k] [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- A non-zero map from a simple module to a quasi-coherent one is a monomorphism. -/
theorem mono_of_isSimpleDModule {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsSimpleDModule M) (hN : isQuasicoherentDModule X N) {f : M ⟶ N} (hf : f ≠ 0) :
    Mono f := by
  obtain ⟨hMq, hS⟩ := hM
  let f' : (⟨M, hMq⟩ : DModule X) ⟶ ⟨N, hN⟩ := ObjectProperty.homMk f
  have : Mono f' := Preadditive.mono_of_kernel_zero
    (kernel_zero_of_nonzero_from_simple fun h0 => hf congr(($h0).hom))
  exact inferInstanceAs (Mono ((isQuasicoherentDModule X).ι.map f'))

attribute [local instance] SheafOfModules.hasExt

omit [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom] [IsAlgClosed k] [CharZero k] in
/-- A module placed in one degree lives where the module does. -/
theorem supportedOn_single {D : Set X.left} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))
    (n : ℤ) : supportedOn D ((singleFunctor _ n).obj M) := by
  intro i x hx
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isGE _ n i hi)
  · exact (hM x hx).of_iso
      ((SheafOfModules.stalkAb _ x).mapIso ((singleFunctorCompHomologyFunctorIso _ i).app M))
  · exact (SheafOfModules.stalkAb _ x).map_isZero (isZero_of_isLE _ n i hi)

omit [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

variable {D : Set X.left} (hD : IsClosed D)
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : IsHolonomicDModule A)
  (hM : IsSimpleDModule M)
  (hMD : ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M))
  {q : ℕ} (hq : ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule N →
    (∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj N)) →
      ∀ i < q, Subsingleton (Ext.{u} N A i)) {t : Ext.{u} M A q} (ht : t ≠ 0)

include hD hA hM hMD hq ht

omit [IsAlgClosed k] [Smooth X'.hom] [IsSeparated X'.hom] [QuasiCompact X'.hom] in
/-- A non-zero class of least degree factors through the part of its target supported on the closed
subset, by a monomorphism to the lowest cohomology of this part. -/
theorem exists_factorisation_supportedPart
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    ∃ (T : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
      (ε : T ⟶ ((singleFunctor _ 0).obj A)⟦(q : ℤ)⟧) (y : (singleFunctor _ 0).obj M ⟶ T),
      holonomicComplexes X T ∧ (∀ P, supportedOn D P → Function.Bijective fun f : P ⟶ T => f ≫ ε) ∧
        y ≫ ε = t.hom ∧ Mono ((homologyFunctor _ 0).map y) := by
  obtain ⟨T, ε, hT, hTD, hbij⟩ := exists_supportedPart_of_isSeparated hD
    ((holonomicComplexes X).le_shift (q : ℤ) _ (holonomicComplexes_of_module hA))
  obtain ⟨a, ha⟩ := hT.1.1
  have : T.IsGE 0 := isGE_of_forall_hom_eq_zero T ha fun i hi H ⟨j⟩ τ =>
    (hbij _ (supportedOn_single (fun x hx => (hTD i x hx).of_iso
      ((SheafOfModules.stalkAb _ x).mapIso j)) i)).1 ((hom_single_eq_zero_of_subsingleton_ext
        (fun l hl => hq H (ObjectProperty.prop_of_iso _ j.symm (hT.2 i)) (fun x hx =>
          (hTD i x hx).of_iso ((SheafOfModules.stalkAb _ x).mapIso j)) l (by omega)) _).trans
            zero_comp.symm)
  obtain ⟨y, hy⟩ := (hbij _ (supportedOn_single hMD 0)).2 t.hom
  let α := (singleFunctorCompHomologyFunctorIso _ 0).app M
  have hy₀ := homologyMap_ne_zero (f := y) fun h => ht (Ext.ext (hy.symm.trans
    ((congrArg (· ≫ ε) h).trans (zero_comp.trans (Ext.zero_hom _ _ _).symm))))
  have : Mono (α.inv ≫ (homologyFunctor _ 0).map y) := mono_of_isSimpleDModule hM
    (hT.2 0).1.1 fun h => hy₀ ((cancel_epi α.inv).1 (h.trans comp_zero.symm))
  refine ⟨T, ε, y, hT, hbij, hy, ?_⟩
  rw [← α.hom_inv_id_assoc ((homologyFunctor _ 0).map y)]
  exact mono_comp _ _

omit [IsAlgClosed k] [Smooth X'.hom] [IsSeparated X'.hom] [QuasiCompact X'.hom] in
/-- **Non-zero classes of least degree separate** the maps from modules living on the closed
subset. -/
theorem eq_zero_of_comp_class {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj N))
    {e : N ⟶ M} (he : (Ext.mk₀ e).comp t (zero_add q) = 0) : e = 0 := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨T, ε, y, -, hbij, hy, _⟩ := exists_factorisation_supportedPart hD hA hM hMD hq ht
  have h := congrArg Ext.hom he
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ← hy, Ext.zero_hom, ← Category.assoc] at h
  have h₀ := congrArg (homologyFunctor _ 0).map
    ((hbij _ (supportedOn_single hN 0)).1 (h.trans zero_comp.symm))
  rw [Functor.map_comp, Functor.map_zero] at h₀
  exact eq_zero_of_homologyMap_single
    ((cancel_mono ((homologyFunctor _ 0).map y)).1 (h₀.trans zero_comp.symm))

include d in
/-- **Classes of least degree stay separating** under inverse images along maps smooth of some
relative dimension. -/
theorem eq_zero_of_comp_pullback_class {N : SheafOfModules.{u} (differentialOperatorSheaf X')}
    (hN : ∀ x, x ∉ f.left ⁻¹' D →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X') x).obj N))
    {e : N ⟶ transferPullback f M}
    (he : (Ext.mk₀ e).comp (t.mapExactFunctor (transferBimodule f).sheafTensorOnSheaves)
      (zero_add q) = 0) : e = 0 := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let F := (transferBimodule f).sheafTensorOnSheaves
  obtain ⟨T, ε, y, hT, hbij, hy, _⟩ := exists_factorisation_supportedPart hD hA hM hMD hq ht
  obtain ⟨C, b, c, hC⟩ := distinguished_cocone_triangle ε
  have hC₀ := (holonomicComplexes X).ext_of_isTriangulatedClosed₃ _ hC hT
    ((holonomicComplexes X).le_shift (q : ℤ) _ (holonomicComplexes_of_module hA))
  have hC₁ : ∀ P, supportedOn D P → ∀ g : P ⟶ C, g = 0 := fun P hP =>
    hom_obj₃_eq_zero hC (hbij P hP).2 (hbij _ (CupTransfer.supportedOn_shift hD hP (-1))).1
  have hC₂ {P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X'))}
      (hP : supportedOn (f.left ⁻¹' D) P) : Subsingleton (P ⟶ F.mapDerivedCategory.obj C) :=
    subsingleton_of_forall_eq 0 (hom_pullback_eq_zero_of_supportedOn f d hD hC₀ hC₁ hP)
  exact eq_zero_of_comp_mapExactFunctor F hy (fun g hg => (bijective_comp_mor₁_of_subsingleton _
    (F.mapDerivedCategory.map_distinguished _ hC) (hC₂ (supportedOn_single hN 0))
      (hC₂ (CupTransfer.supportedOn_shift (hD.preimage f.left.continuous)
        (supportedOn_single hN 0) 1))).1 (hg.trans zero_comp.symm)) he

omit d [SmoothOfRelativeDimension d f.left] in
/-- **Classes of least degree stay separating** under inverse images along all smooth maps. -/
theorem eq_zero_of_comp_pullback_class_of_smooth [Smooth f.left]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X')}
    (hN : ∀ x, x ∉ f.left ⁻¹' D →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X') x).obj N))
    {e : N ⟶ transferPullback f M}
    (he : (Ext.mk₀ e).comp (t.mapExactFunctor (transferBimodule f).sheafTensorOnSheaves)
      (zero_add q) = 0) : e = 0 := by
  have : IsLocallyNoetherian X'.left := LocallyOfFiniteType.isLocallyNoetherian X'.hom
  refine eq_of_forall_exists_restrictDModules_map_eq e 0 fun x => ?_
  obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge (Set.mem_univ x))
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 fun h =>
    ((relativeDimensionPart_eq_bot_of_neg f h).le hr : x ∈ (⊥ : X'.left.Opens)))
  let U := relativeDimensionPart f (d : ℤ)
  let j : Over.mk (U.ι ≫ X'.hom) ⟶ X' := Over.homMk U.ι rfl
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : Smooth (Over.mk (U.ι ≫ X'.hom)).hom := inferInstanceAs (Smooth (U.ι ≫ X'.hom))
  have : IsSeparated (Over.mk (U.ι ≫ X'.hom)).hom := inferInstanceAs (IsSeparated (U.ι ≫ X'.hom))
  have : QuasiCompact (Over.mk (U.ι ≫ X'.hom)).hom := inferInstanceAs (QuasiCompact (U.ι ≫ X'.hom))
  have : SmoothOfRelativeDimension d (j ≫ f).left :=
    smoothOfRelativeDimension_relativeDimensionPart f d
  refine ⟨_, j, hj, U.opensRange_ι.ge hr, ?_⟩
  have := preservesFiniteLimits_transferPullback j
  have := preservesFiniteColimits_transferPullback j
  have : Smooth (j ≫ f).left := SmoothOfRelativeDimension.smooth d _
  have := preservesFiniteLimits_transferPullback (j ≫ f)
  have := preservesFiniteColimits_transferPullback (j ≫ f)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  let F := (transferBimodule f).sheafTensorOnSheaves
  let G := (transferBimodule j).sheafTensorOnSheaves
  let i := transferPullbackCompIso j f
  have h₀ : G.map e ≫ i.hom.app M = 0 := by
    refine eq_zero_of_comp_pullback_class (j ≫ f) d hD hA hM hMD hq ht (fun y hy => ?_)
      (comp_mapExactFunctor_eq_zero_of_iso i.hom he)
    exact (isZero_stalkAb_restrictDModules j N (hN _ hy)).of_iso
      ((SheafOfModules.stalkAb _ y).mapIso ((sheafTensorTransferIso j).app N))
  exact map_eq_map_zero_of_natIso (sheafTensorTransferIso j)
    ((cancel_mono (i.hom.app M)).1 (h₀.trans zero_comp.symm))

end Modules

end SatakeTheory

end
