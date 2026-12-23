import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.GlobalMultilinear
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.UniversalSections
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeCochain
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Exists

/-!
# Universal multilinear maps on semifree resolutions of global sections

Let `φ` be a universal multilinear map of K-flat complexes of quasi-coherent sheaves over a
morphism of affine schemes, and let semifree modules over the functions resolve the global
sections of its sources.  Then the tensor product of their base changes resolves the global
sections of its target, by the values of `φ`.

## Main results

* `Scheme.ComplexMultilinearMap.IsUniversal.exists_hom`, `.exists_iso`: comparison of targets;
* `Scheme.quasiIsomorphisms_tensor_of_isUniversal`: the resolution.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite DerivedGeometry DerivedGeometry.Koszul DirectSum

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.AlgebraicGeometry.Scheme.Modules

namespace Scheme.ComplexMultilinearMap.IsUniversal

open _root_.AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex X.Modules ℤ} {T N : CochainComplex Y.Modules ℤ}
  {u : ComplexMultilinearMap f K T}

/-- A multilinear map factors through a universal one by a map of complexes. -/
theorem exists_hom (hu : u.IsUniversal) (v : ComplexMultilinearMap f K N) :
    ∃ a : T ⟶ N, ∀ U x n, (a.f n).app (f ⁻¹ᵁ U) (u.app U x n) = v.app U x n := by
  choose H hH _ using fun n => hu n _ (v.degreeMap (𝟙 (N.X n)))
  refine ⟨{ f := H, comm' := ?_ }, fun U x n => hH n U x⟩
  rintro n _ (rfl : n + 1 = _)
  refine hu.hom_ext fun U x _ => ?_
  change (N.d n (n + 1)).app _ ((H n).app _ _) = (H (n + 1)).app _ ((T.d n (n + 1)).app _ _)
  refine (congrArg _ (hH n U x)).trans ((v.leibniz U x n).trans ?_)
  refine Eq.trans ?_ (congrArg ((H (n + 1)).app _) (u.leibniz U x n)).symm
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  exact congrArg _ (hH (n + 1) U _).symm

/-- Targets of universal maps are isomorphic, compatibly with the maps. -/
theorem exists_iso (hu : u.IsUniversal) {v : ComplexMultilinearMap f K N} (hv : v.IsUniversal) :
    ∃ e : T ≅ N, ∀ U x n, (e.hom.f n).app (f ⁻¹ᵁ U) (u.app U x n) = v.app U x n := by
  obtain ⟨a, ha⟩ := hu.exists_hom v
  obtain ⟨b, hb⟩ := hv.exists_hom u
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => hu.hom_ext fun U x _ => ?_
    exact (congrArg ((b.f n).app _) (ha U x n)).trans (hb U x n)
  · refine HomologicalComplex.hom_ext _ _ fun n => hv.hom_ext fun U x _ => ?_
    exact (congrArg ((a.f n).app _) (hb U x n)).trans (ha U x n)

end Scheme.ComplexMultilinearMap.IsUniversal

namespace IsAffineOpen

variable {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)

/-- The sections over `W` of the module of `P` are `P`, linearly. -/
def moduleOnValue (P : ModuleCat.{u} Γ(X, W)) : Γ(hW.moduleOn.obj P, W) ≃ₗ[Γ(X, W)] P :=
  LinearEquiv.ofBijective
    ({ toFun := hW.toModuleOnSection le_rfl (𝟙 (hW.moduleOn.obj P))
       map_add' := map_add _
       map_smul' := fun r x =>
        (hW.toModuleOnSection_smul le_rfl (𝟙 (hW.moduleOn.obj P)) r x).trans
          (congrArg (fun t : Γ(X, W) => t • _)
            (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r)) } :
      Γ(hW.moduleOn.obj P, W) →ₗ[Γ(X, W)] P)
    hW.bijective_toModuleOnSection_id

/-- The identification is natural. -/
theorem moduleOnValue_map {P P' : ModuleCat.{u} Γ(X, W)} (g : P ⟶ P')
    (x : Γ(hW.moduleOn.obj P, W)) :
    hW.moduleOnValue P' ((hW.moduleOn.map g).app W x) = g (hW.moduleOnValue P x) := by
  change hW.toModuleOnSection le_rfl (𝟙 _) _ = g (hW.toModuleOnSection le_rfl (𝟙 _) x)
  refine (hW.toModuleOnSection_comp le_rfl (hW.moduleOn.map g) (𝟙 _) x).symm.trans ?_
  rw [Category.comp_id]
  exact (congrArg (fun t => hW.toModuleOnSection le_rfl t x) (Category.id_comp _).symm).trans
    (hW.toModuleOnSection_comp_map le_rfl (𝟙 _) g x)

/-- On an affine scheme a complex with quasi-coherent terms is that of the modules of its global
sections. -/
theorem exists_moduleOnIso [QuasiSeparatedSpace X] (hX : IsAffineOpen (⊤ : X.Opens))
    (K : CochainComplex X.Modules ℤ) (hK : ∀ n, (K.X n).IsQuasicoherent) :
    ∃ e : K ≅ (hX.moduleOn.mapHomologicalComplex _).obj (Scheme.sectionsComplex K ⊤),
      ∀ n (x : Γ(K.X n, ⊤)), hX.moduleOnValue _ ((e.hom.f n).app ⊤ x) = x := by
  have := hK
  have hiso : ∀ n, IsIso (hX.toModuleOn (K.X n)) := fun n =>
    isIso_of_bijective_app_affine _ (fun V => IsAffineOpen V)
      (fun x U hx => by
        obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
        exact ⟨V, hV, hxV, hVU⟩)
      fun V hV => hX.bijective_toModuleOn_app (K.X n) hV le_top
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => asIso (hX.toModuleOn (K.X n)))
    fun i j _ => (hX.toModuleOn_naturality (K.d i j)).symm, fun n x => ?_⟩
  change hX.toModuleOnSection le_rfl (𝟙 _) ((hX.toModuleOn (K.X n)).app ⊤ x) = x
  exact (hX.toModuleOnSection_comp le_rfl (hX.toModuleOn (K.X n)) (𝟙 _) x).symm.trans
    ((congrArg (fun t => hX.toModuleOnSection le_rfl t x) (Category.comp_id _)).trans
      (hX.toModuleOnSection_toModuleOn (K.X n) x))

/-- A complex of modules over the functions in the global sections of its sheaves. -/
def moduleOnSectionsHom (hX : IsAffineOpen (⊤ : X.Opens))
    (D : CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) :
    D ⟶ Scheme.sectionsComplex ((hX.moduleOn.mapHomologicalComplex _).obj D) ⊤ where
  f n := ModuleCat.ofHom (X := D.X n) (Y := (openModuleSections ⊤).obj (hX.moduleOn.obj (D.X n)))
    { toFun := (hX.moduleOnValue (D.X n)).symm
      map_add' := map_add _
      map_smul' := fun r d => (hX.moduleOnValue (D.X n)).symm.map_smul r d }
  comm' n m _ := ModuleCat.hom_ext (LinearMap.ext fun d => by
    refine (hX.moduleOnValue (D.X m)).injective ?_
    refine (hX.moduleOnValue_map (D.d n m) _).trans ?_
    exact (congrArg (D.d n m) ((hX.moduleOnValue (D.X n)).apply_symm_apply d)).trans
      ((hX.moduleOnValue (D.X m)).apply_symm_apply _).symm)

/-- Linear functions on a module over the functions are maps of its sheaf to the structure
sheaf. -/
theorem exists_toStructureModule [QuasiSeparatedSpace X] (hX : IsAffineOpen (⊤ : X.Opens))
    (P : ModuleCat.{u} Γ(X, ⊤)) (l : P →ₗ[Γ(X, ⊤)] Γ(X, ⊤)) :
    ∃ C : hX.moduleOn.obj P ⟶ structureModule X,
      ∀ d, (show Γ(X, ⊤) from C.app ⊤ ((hX.moduleOnValue P).symm d)) = l d := by
  have : (structureModule X).IsQuasicoherent := isQuasicoherent_unit X
  let κ : P ⟶ (openModuleSections ⊤).obj (structureModule X) :=
    ModuleCat.ofHom (X := P) (Y := (openModuleSections ⊤).obj (structureModule X))
      { toFun := fun d => l d
        map_add' := l.map_add
        map_smul' := fun r d => l.map_smul r d }
  have hiso : IsIso (hX.toModuleOn (structureModule X)) :=
    isIso_of_bijective_app_affine _ (fun V => IsAffineOpen V)
      (fun x U hx => by
        obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
        exact ⟨V, hV, hxV, hVU⟩)
      fun V hV => hX.bijective_toModuleOn_app _ hV le_top
  refine ⟨hX.moduleOn.map κ ≫ inv (hX.toModuleOn (structureModule X)), fun d => ?_⟩
  let z := (hX.moduleOn.map κ ≫ inv (hX.toModuleOn (structureModule X))).app ⊤
    ((hX.moduleOnValue P).symm d)
  change z = κ d
  refine (hX.toModuleOnSection_toModuleOn (structureModule X) z).symm.trans ?_
  rw [← hX.toModuleOnSection_comp]
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun t => hX.toModuleOnSection le_rfl t ((hX.moduleOnValue P).symm d))
    (Category.id_comp (hX.moduleOn.map κ)).symm).trans ?_
  exact (hX.toModuleOnSection_comp_map le_rfl (𝟙 _) κ _).trans
    (congrArg κ ((hX.moduleOnValue P).apply_symm_apply d))

end IsAffineOpen

namespace Scheme

open _root_.AlgebraicGeometry.Scheme

attribute [local instance] functionsAlgebraStructure DerivedGeometry.DGModule.degreeZeroModule

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The map of dg modules of sections of a map of complexes. -/
def sectionsModuleMap {K L : CochainComplex X.left.Modules ℤ} (a : K ⟶ L) :
    sectionsModule X K ⟶ sectionsModule X L :=
  DGModule.toOfComplex ((DGModule.cochainOfComplexIso (sectionsComplex K ⊤)).inv ≫
    ((openModuleSections ⊤).mapHomologicalComplex _).map a)

/-- Its values on the terms. -/
theorem sectionsModuleMap_of {K L : CochainComplex X.left.Modules ℤ} (a : K ⟶ L) (n : ℤ)
    (y : Γ(K.X (-n), ⊤)) :
    (sectionsModuleMap a).toLinearMap
        (DirectSum.of (fun n : ℤ => (sectionsComplex K ⊤).X (-n)) n y) =
      DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) n ((a.f (-n)).app ⊤ y) := by
  let C := sectionsComplex K ⊤
  have hx : DGModule.inclAt (A := functionsAlgebra X) C n (-n) rfl y ∈
      (sectionsModule X K).deg (- -n) := by
    rw [neg_neg]
    exact DGModule.inclAt_mem C n (-n) rfl y
  refine (DGModule.toOfComplexAddHom_apply (L := sectionsComplex L ⊤) _ rfl hx).trans ?_
  refine congrArg (DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) n)
    (congrArg ((a.f (-n)).app ⊤) ?_)
  change (DGModule.cochainOfComplexIso C).inv.f (-n) _ = y
  refine Eq.trans (congrArg _ ?_) (ConcreteCategory.congr_hom (congrArg (fun g => g.f (-n))
    (DGModule.cochainOfComplexIso C).hom_inv_id) (show C.X (-n) from y))
  refine DGModule.cochainVal_injective _ _ ?_
  have key : ∀ n' (h : -n' = -n), DGModule.inclAt C n (-n) rfl y =
      DGModule.inclAt C n' (-n) h y := by
    intro n' h
    obtain rfl : n = n' := (neg_injective h).symm
    rfl
  exact key (- -n) (neg_neg _)

/-- Maps of complexes that are quasi-isomorphisms on sections give such maps of dg modules. -/
theorem quasiIsomorphisms_sectionsModuleMap {K L : CochainComplex X.left.Modules ℤ} (a : K ⟶ L)
    [QuasiIso (((openModuleSections ⊤).mapHomologicalComplex (ComplexShape.up ℤ)).map a)] :
    DGModule.quasiIsomorphisms _ (sectionsModuleMap a) := by
  rw [← DGModule.quasiIso_degreeCochainMap_iff, sectionsModuleMap,
    DGModule.degreeCochainMap_toOfComplex]
  infer_instance

/-- The sections of an image under the map of dg modules of a map of complexes. -/
theorem homogSection_sectionsModuleMap {K L : CochainComplex X.left.Modules ℤ} (a : K ⟶ L)
    (z : (sectionsModule X K).Homog) :
    homogSection (⟨z.degree, (sectionsModuleMap a).toLinearMap z.val,
        (sectionsModuleMap a).map_mem z.mem⟩ : (sectionsModule X L).Homog) =
      GradedSection.mapHom a (homogSection z) := by
  obtain ⟨y, hy⟩ := exists_val_eq z
  rw [homogSection_eq z y rfl hy]
  exact homogSection_eq (n := z.degree) _ ((a.f _).app ⊤ y) rfl
    ((congrArg (sectionsModuleMap a).toLinearMap hy).trans (sectionsModuleMap_of a _ y))

/-- A generator of degree `-m`, in the complex of pieces. -/
def genPiece (P : SemifreeModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj) (m : ℤ)
    (i : {i : P.basis // P.degree i = -m}) : (DGModule.degreeCochain P.toDGModule).X m :=
  DGModule.cochainMk _ m (P.gen i.1).val
    ((congrArg (fun d => (P.gen i.1).val ∈ P.toDGModule.deg d) i.2).mp (P.gen i.1).mem)

/-- The pieces of a semifree module are spanned by the generators of their degree. -/
theorem span_range_genPiece (P : SemifreeModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj)
    (m : ℤ) : Submodule.span (functionsAlgebra X) (Set.range (genPiece P m)) = ⊤ := by
  classical
  refine eq_top_iff.2 fun d _ => ?_
  let y : P.basis →₀ functionsAlgebra X := DGModule.cochainVal _ d
  have hy : ∀ i, y i ≠ 0 → P.degree i = -m := fun i hi => by
    by_contra hne
    exact hi (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (fun e => hne (by omega))
      (DGModule.cochainVal_mem _ d i))
  have hd : d = ∑ i ∈ y.support.attach,
      y i.1 • genPiece P m ⟨i.1, hy i.1 (Finsupp.mem_support_iff.1 i.2)⟩ := by
    refine DGModule.cochainVal_injective _ _ ?_
    refine y.sum_single.symm.trans (Eq.trans ?_ (map_sum
      (DGModule.degreePiece P.toDGModule (-m)).subtype _ _).symm)
    rw [Finsupp.sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun i _ =>
      ((Finsupp.smul_single (y i.1) i.1 (1 : functionsAlgebra X)).trans
        (congrArg _ (mul_one (y i.1)))).symm
  rw [hd]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A semifree resolution of the sections of a K-flat complex on an affine scheme is that of a
K-flat complex with global bases, with its coordinate functions. -/
theorem exists_sheafResolution (hX : IsAffineOpen (⊤ : X.left.Opens))
    {K : CochainComplex X.left.Modules ℤ} (hK : isKFlatQuasicoherent X.left K)
    (P : SemifreeModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj)
    (ρ : P.toDGModule ⟶ sectionsModule X K) (hρ : DGModule.quasiIsomorphisms _ ρ) :
    ∃ (A : CochainComplex X.left.Modules ℤ) (Φ : A ⟶ K) (ρ' : P.toDGModule ⟶ sectionsModule X A)
      (b : ∀ m, {i : P.basis // P.degree i = -m} → Γ(A.X m, ⊤)),
      isKFlatQuasicoherent X.left A ∧ QuasiIso Φ ∧ ρ' ≫ sectionsModuleMap Φ = ρ ∧
      (∀ i, homogSection (⟨P.degree i, ρ'.toLinearMap (P.gen i).val, ρ'.map_mem (P.gen i).mem⟩ :
        (sectionsModule X A).Homog) = ⟨-P.degree i, b _ ⟨i, (neg_neg _).symm⟩⟩) ∧
      (∀ m, Submodule.span Γ(X.left, ⊤) (Set.range (b m)) = ⊤) ∧
      ∀ m i, ∃ C : A.X m ⟶ structureModule X.left, (show Γ(X.left, ⊤) from C.app ⊤ (b m i)) = 1 ∧
        ∀ j, i ≠ j → C.app ⊤ (b m j) = 0 := by
  classical
  have : IsAffine X.left := (IsAffine.iff_of_isIso X.left.topIso.hom).1 hX
  let D : CochainComplex (ModuleCat.{u} Γ(X.left, ⊤)) ℤ := DGModule.degreeCochain P.toDGModule
  let A := (hX.moduleOn.mapHomologicalComplex _).obj D
  have hA : isKFlatQuasicoherent X.left A :=
    haveI : D.IsKProjective := SemifreeModule.isKProjective_degreeCochain P
    hX.isKFlatQuasicoherent_moduleOn (CochainComplex.isKFlat_of_isKProjective D)
  let ψ : D ⟶ sectionsComplex K ⊤ :=
    DGModule.degreeCochainMap ρ ≫ (DGModule.cochainOfComplexIso _).inv
  have : QuasiIso ψ := by
    have := (DGModule.quasiIso_degreeCochainMap_iff ρ).2 hρ
    dsimp only [ψ]
    infer_instance
  obtain ⟨e, he⟩ := hX.exists_moduleOnIso K hK.1
  let Φ : A ⟶ K := (hX.moduleOn.mapHomologicalComplex _).map ψ ≫ e.inv
  have hΦ : QuasiIso Φ := by
    have := hX.quasiIso_moduleOn ψ
    dsimp only [Φ]
    infer_instance
  let s := hX.moduleOnSectionsHom D
  have hΦs : ∀ n (d : D.X n), (Φ.f n).app ⊤ (s.f n d) = ψ.f n d := by
    intro n d
    refine (he n _).symm.trans ?_
    have h₁ := ConcreteCategory.congr_hom (congrArg (fun g => (g.f n).app ⊤)
      (show Φ ≫ e.hom = (hX.moduleOn.mapHomologicalComplex _).map ψ by
        simp only [Φ, Category.assoc, Iso.inv_hom_id, Category.comp_id])) (s.f n d)
    refine (congrArg (hX.moduleOnValue _) h₁).trans ?_
    exact (hX.moduleOnValue_map (ψ.f n) _).trans
      (congrArg (ψ.f n) ((hX.moduleOnValue _).apply_symm_apply d))
  let ρ' : P.toDGModule ⟶ sectionsModule X A := DGModule.toOfComplex s
  have hρ'i : ∀ i, ρ'.toLinearMap (P.gen i).val =
      DirectSum.of (fun n : ℤ => (sectionsComplex A ⊤).X (-n)) (P.degree i)
        (s.f _ (genPiece P _ ⟨i, (neg_neg _).symm⟩)) := fun i =>
    DGModule.toOfComplexAddHom_apply s rfl (DGModule.cochainVal_mem _
      (genPiece P _ ⟨i, (neg_neg (P.degree i)).symm⟩))
  refine ⟨A, Φ, ρ', fun m i => s.f m (genPiece P m i), hA, hΦ, ?_, fun i => ?_, fun m => ?_,
    fun m i => ?_⟩
  · refine SemifreeModule.hom_ext _ fun i => ?_
    refine (congrArg (sectionsModuleMap Φ).toLinearMap (hρ'i i)).trans
      ((sectionsModuleMap_of Φ _ _).trans ?_)
    rw [hΦs]
    have h₁ := congrArg (DGModule.cochainVal _) (ConcreteCategory.congr_hom (congrArg
      (fun g => g.f (-P.degree i)) (show ψ ≫ (DGModule.cochainOfComplexIso _).hom =
        DGModule.degreeCochainMap ρ by
          simp only [ψ, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
      (genPiece P _ ⟨i, (neg_neg _).symm⟩))
    refine Eq.trans ?_ h₁
    have key : ∀ n (h : -n = -P.degree i) (y : (sectionsComplex K ⊤).X (-P.degree i)),
        DirectSum.of (fun n : ℤ => (sectionsComplex K ⊤).X (-n)) (P.degree i) y =
          DGModule.inclAt (sectionsComplex K ⊤) n _ h y := by
      intro n h y
      obtain rfl := neg_injective h
      rfl
    exact key _ (neg_neg _) _
  · exact homogSection_eq _ _ rfl (hρ'i i)
  · refine eq_top_iff.2 fun t _ => ?_
    obtain ⟨d, rfl⟩ := (hX.moduleOnValue (D.X m)).symm.surjective t
    have h : d ∈ Submodule.span Γ(X.left, ⊤) (Set.range (genPiece P m)) :=
      (span_range_genPiece P m).symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun d _ => (hX.moduleOnValue (D.X m)).symm d ∈
      Submodule.span Γ(X.left, ⊤) (Set.range fun i => s.f m (genPiece P m i))) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [LinearEquiv.map_smul]
      exact Submodule.smul_mem _ _ hx
  · let l : D.X m →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤) :=
      { toFun := fun d =>
          (show P.basis →₀ Γ(X.left, ⊤) from DGModule.cochainVal P.toDGModule d) i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨C, hC⟩ := hX.exists_toStructureModule (D.X m) l
    refine ⟨C, (hC _).trans ?_, fun j hij => (hC _).trans ?_⟩
    · exact Finsupp.single_eq_same
    · exact Finsupp.single_eq_of_ne fun e => hij (Subtype.ext e)

variable {p : ℕ} {K : Fin p → CochainComplex X.left.Modules ℤ}
  {L : CochainComplex Y.left.Modules ℤ} {S : Finset (Fin p)} {c : Fin p → Prop} [DecidablePred c]
  (hc : ∀ a, a ∈ S ↔ c a) (f : Y ⟶ X)
  {φ : ComplexMultilinearMap f.left (fun a : {a : Fin p // c a} => K a.1) L}

/-- The tensor product of semifree modules with global bases is carried bijectively to the sections
of the target of a universal map, by its values. -/
theorem bijective_degreeCochainMap_lift (hX : IsAffineOpen (⊤ : X.left.Opens))
    (hY : IsAffineOpen (⊤ : Y.left.Opens)) {T : CochainComplex Y.left.Modules ℤ}
    {u : ComplexMultilinearMap f.left (fun a : {a : Fin p // c a} => K a.1) T}
    (hu : u.IsUniversal) (hK : ∀ a n, ((K a).X n).IsQuasicoherent)
    (hT : ∀ n, (T.X n).IsQuasicoherent)
    (P : Fin p → SemifreeModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj)
    (b : ∀ a m, {i : (P a).basis // (P a).degree i = -m} → Γ((K a).X m, ⊤))
    (hspan : ∀ a m, Submodule.span Γ(X.left, ⊤) (Set.range (b a m)) = ⊤)
    (C : ∀ a m, {i : (P a).basis // (P a).degree i = -m} → ((K a).X m ⟶ structureModule X.left))
    (hC₁ : ∀ a m i, (show Γ(X.left, ⊤) from (C a m i).app ⊤ (b a m i)) = 1)
    (hC₀ : ∀ a m i j, i ≠ j → (C a m i).app ⊤ (b a m j) = 0)
    (ζ : (semifreeTensor (DGModule.degreeZeroHom (functionsMap f)) P S).toDGModule ⟶
      sectionsModule Y T)
    (hζ : ∀ i : Gens P S, ζ.toLinearMap
        ((semifreeTensor (DGModule.degreeZeroHom (functionsMap f)) P S).gen i).val =
      DirectSum.of (fun n : ℤ => (sectionsComplex T ⊤).X (-n)) (∑ a ∈ S, (genTuple i a).degree)
        (u.app ⊤ (fun a => ⟨-(P a.1).degree (i ⟨a.1, (hc a.1).2 a.2⟩),
          b a.1 _ ⟨i ⟨a.1, (hc a.1).2 a.2⟩, (neg_neg _).symm⟩⟩)
            (-∑ a ∈ S, (genTuple i a).degree))) (m : ℤ) :
    Function.Bijective ((DGModule.degreeCochainMap ζ).f m) := by
  classical
  have : IsAffine Y.left := (IsAffine.iff_of_isIso Y.left.topIso.hom).1 hY
  let Q := semifreeTensor (DGModule.degreeZeroHom (functionsMap f)) P S
  let τgens : {τ : ∀ a : {a : Fin p // c a}, Σ m, {i : (P a.1).basis // (P a.1).degree i = -m} //
      ∑ a, (τ a).1 = m} → Gens P S := fun τ a => (τ.1 ⟨a.1, (hc a.1).1 a.2⟩).2.1
  have hdeg : ∀ τ, ∑ a : S, (P a.1).degree (τgens τ a) = -m := fun τ => by
    rw [← τ.2, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight hc) _ _ fun a => ?_
    exact (τ.1 ((Equiv.subtypeEquivRight hc) a)).2.2
  let piece : ∀ τ, (DGModule.degreeCochain Q.toDGModule).X m := fun τ =>
    genPiece (X := Y) Q m ⟨τgens τ, hdeg τ⟩
  have hR : Function.Surjective (Finsupp.linearCombination (functionsAlgebra Y) piece) := by
    refine LinearMap.range_eq_top.1 ?_
    rw [Finsupp.range_linearCombination, eq_top_iff, ← span_range_genPiece Q m, Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨fun a => ⟨-(P a.1).degree (i ⟨a.1, (hc a.1).2 a.2⟩),
      ⟨i ⟨a.1, (hc a.1).2 a.2⟩, (neg_neg _).symm⟩⟩, ?_⟩, rfl⟩
    rw [← neg_neg m, ← hi, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Fintype.sum_equiv (Equiv.subtypeEquivRight hc) _ _ fun a => rfl).symm
  let val := ComplexMultilinearMap.basisValue
    (β := fun (a : {a : Fin p // c a}) m => {i : (P a.1).basis // (P a.1).degree i = -m})
    (fun a m => b a.1 m) u m
  let ι₀ := ((DGModule.toCochainOfComplex (k := k) (A := functionsAlgebra Y)
    (sectionsComplex T ⊤)).f m).hom
  have hpiece : ∀ τ, (DGModule.degreeCochainMap ζ).f m (piece τ) = ι₀ (val τ) := by
    intro τ
    refine DGModule.cochainVal_injective _ _ ((hζ (τgens τ)).trans ?_)
    have key : ∀ D (_ : D = -m) (x : ∀ a : {a : Fin p // c a}, GradedSection (K a.1) ⊤)
        (_ : x = ComplexMultilinearMap.basisTuple (fun a m => b a.1 m) τ.1),
        DirectSum.of (fun n : ℤ => (sectionsComplex T ⊤).X (-n)) D (u.app ⊤ x (-D)) =
          DGModule.inclAt (A := functionsAlgebra Y) (sectionsComplex T ⊤) (-m) m (neg_neg m)
            (val τ) := by
      rintro D rfl x rfl
      have e : ∀ m' (h : -(-m) = m') (y : ∀ n, (sectionsComplex T ⊤).X n),
          DirectSum.of (fun n : ℤ => (sectionsComplex T ⊤).X (-n)) (-m) (y (- -m)) =
          DGModule.inclAt (A := functionsAlgebra Y) (sectionsComplex T ⊤) (-m) m' h (y m') := by
        rintro _ rfl y
        rfl
      exact e m (neg_neg m) fun n => u.app ⊤ (ComplexMultilinearMap.basisTuple (fun a m => b a.1 m)
        τ.1) n
    refine key _ ((sum_degree_genTuple _).trans (hdeg τ)) _ (funext fun a => ?_)
    have key' : ∀ (z : Σ m', {i : (P a.1).basis // (P a.1).degree i = -m'}),
        (⟨-(P a.1).degree z.2.1, b a.1 _ ⟨z.2.1, (neg_neg _).symm⟩⟩ : GradedSection (K a.1) ⊤) =
          ⟨z.1, b a.1 _ z.2⟩ := by
      rintro ⟨m', i, hi⟩
      obtain rfl : m' = -(P a.1).degree i := by omega
      rfl
    exact key' (τ.1 a)
  have hl : ∀ l, (DGModule.degreeCochainMap ζ).f m
      (Finsupp.linearCombination (functionsAlgebra Y) piece l) =
        ι₀ (Finsupp.linearCombination Γ(Y.left, ⊤) val l) := by
    intro l
    induction l using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add l l' e e' => simp only [map_add, e, e']
    | single τ r =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      refine (LinearMap.map_smul ((DGModule.degreeCochainMap ζ).f m).hom r (piece τ)).trans ?_
      refine Eq.trans ?_ (ι₀.map_smul r (val τ)).symm
      exact congrArg (r • ·) (hpiece τ)
  have hb := (DGModule.bijective_toCochainOfComplex (k := k) (A := functionsAlgebra Y)
    (sectionsComplex T ⊤) m).comp
      (hu.bijective_linearCombination hX hY (fun a n => hK a.1 n) hT
        (β := fun (a : {a : Fin p // c a}) m => {i : (P a.1).basis // (P a.1).degree i = -m})
        (b := fun a m => b a.1 m) (fun a m => hspan a.1 m) (fun a m i => C a.1 m i)
        (fun a m i => hC₁ a.1 m i) (fun a m i j hij => hC₀ a.1 m i j hij) m)
  refine ⟨fun x y exy => ?_, fun z => ?_⟩
  · obtain ⟨l, rfl⟩ := hR x
    obtain ⟨l', rfl⟩ := hR y
    exact congrArg _ (hb.1 ((hl l).symm.trans (exy.trans (hl l'))))
  · obtain ⟨l, rfl⟩ := hb.2 z
    exact ⟨_, hl l⟩

/-- **A multilinear map over affine schemes on semifree resolutions**: if it is universal up to a
quasi-isomorphism, the tensor product of their base changes resolves the target. -/
theorem quasiIsomorphisms_tensor_of_isUniversal (hX : IsAffineOpen (⊤ : X.left.Opens))
    (hY : IsAffineOpen (⊤ : Y.left.Opens)) {N : CochainComplex Y.left.Modules ℤ}
    {v : ComplexMultilinearMap f.left (fun a : {a : Fin p // c a} => K a.1) N} (hv : v.IsUniversal)
    (w : N ⟶ L) [QuasiIso w] (hw : ∀ U x n, (w.f n).app _ (v.app U x n) = φ.app U x n)
    (hK : ∀ a, isKFlatQuasicoherent X.left (K a)) (hL : ∀ n, (L.X n).IsQuasicoherent)
    (P : Fin p → SemifreeModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj)
    (ρ : ∀ a, (P a).toDGModule ⟶ sectionsModule X (K a))
    (hρ : ∀ a, DGModule.quasiIsomorphisms _ (ρ a))
    (h : (semifreeTensor (DGModule.degreeZeroHom (functionsMap f)) P S).toDGModule ⟶
      sectionsModule Y L)
    (hh : ∀ i : Gens P S, h.toLinearMap
        ((semifreeTensor (DGModule.degreeZeroHom (functionsMap f)) P S).gen i).val =
      (sectionsMultilinear f φ hc).toFun (mapTuple (fun a => (ρ a).toLinearMap.toAddMonoidHom)
        (fun a _ _ hu => (ρ a).map_mem hu) (genTuple i))) :
    DGModule.quasiIsomorphisms _ h := by
  classical
  have : IsAffine X.left := (IsAffine.iff_of_isIso X.left.topIso.hom).1 hX
  have : IsAffine Y.left := (IsAffine.iff_of_isIso Y.left.topIso.hom).1 hY
  choose A Φ ρ' b hA hΦ hρΦ hb hspan hC using fun a =>
    exists_sheafResolution hX (hK a) (P a) (ρ a) (hρ a)
  choose C hC₁ hC₀ using hC
  obtain ⟨T', T₂, u', u₂, a₀, hT', hT₂, hu', hu₂, ha₀, hrel⟩ :=
    ComplexMultilinearMap.exists_isUniversal_quasiIso f.left
      (fun a : {a : Fin p // c a} => A a.1) (fun a => K a.1) (fun a => hA a.1)
      (fun a => hK a.1) (fun a => Φ a.1) fun a => hΦ a.1
  obtain ⟨e₂, he₂⟩ := hu₂.exists_iso hv
  have : QuasiIso (a₀ ≫ e₂.hom ≫ w) := inferInstance
  have := quasiIso_moduleSections (a₀ ≫ e₂.hom ≫ w) hT'.1 hL hY
  obtain ⟨F, hF⟩ := (sectionsMultilinear f u' hc).exists_precompHom ρ'
  obtain ⟨ζ, hζ⟩ := exists_semifreeTensor_liftAlong F
  have hx : ∀ (i : Gens P S) (a : {a : Fin p // c a}),
      tupleSections (c := c) (K' := A) (mapTuple (fun a => (ρ' a).toLinearMap.toAddMonoidHom)
          (fun a _ _ hu => (ρ' a).map_mem hu) (genTuple i)) a =
        ⟨-(P a.1).degree (i ⟨a.1, (hc a.1).2 a.2⟩),
          b a.1 _ ⟨i ⟨a.1, (hc a.1).2 a.2⟩, (neg_neg _).symm⟩⟩ := fun i a =>
    (congrArg (fun z : (P a.1).toDGModule.Homog =>
      homogSection (⟨z.degree, (ρ' a.1).toLinearMap z.val,
      (ρ' a.1).map_mem z.mem⟩ : (sectionsModule X (A a.1)).Homog))
        (genTuple_of_mem i ((hc a.1).2 a.2))).trans (hb a.1 _)
  have hh' : h = ζ ≫ sectionsModuleMap (a₀ ≫ e₂.hom ≫ w) := semifreeTensor_hom_ext_genTuple fun i =>
    by
    refine ((congrArg h.toLinearMap (semifreeTensorMap_genTuple _ _ _ i)).trans (hh i)).trans
      (Eq.symm ?_)
    refine (congrArg (sectionsModuleMap (a₀ ≫ e₂.hom ≫ w)).toLinearMap ((hζ _).trans (hF _))).trans
      ?_
    refine (sectionsModuleMap_of _ _ _).trans (congrArg (DirectSum.of _ _) ?_)
    refine (congrArg (fun t => (w.f _).app _ ((e₂.hom.f _).app _ t)) (hrel ⊤ _ _)).trans
      ((congrArg ((w.f _).app _) (he₂ ⊤ _ _)).trans ((hw ⊤ _ _).trans ?_))
    refine congrArg (φ.app ⊤ · _) (funext fun a => ?_)
    refine (homogSection_sectionsModuleMap (Φ a.1) _).symm.trans (congrArg homogSection ?_)
    exact DGModule.Homog.ext rfl (congrArg (fun g => g.toLinearMap (genTuple i a.1).val) (hρΦ a.1))
  have hbij : ∀ m, Function.Bijective ((DGModule.degreeCochainMap ζ).f m) :=
    bijective_degreeCochainMap_lift hc f hX hY hu' (fun a n => (hA a).1 n) hT'.1 P b hspan C hC₁
      hC₀ ζ fun i => by
        rw [← semifreeTensorMap_genTuple]
        refine (hζ _).trans ((hF _).trans (congrArg (DirectSum.of _ _) ?_))
        exact congrArg (fun x => u'.app ⊤ x _) (funext fun a => hx i a)
  have : ∀ m, IsIso ((DGModule.degreeCochainMap ζ).f m) := fun m =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hbij m)
  have : IsIso (DGModule.degreeCochainMap ζ) :=
    HomologicalComplex.Hom.isIso_of_components _
  have hcomp : DGModule.degreeCochainMap (ζ ≫ sectionsModuleMap (a₀ ≫ e₂.hom ≫ w)) =
      DGModule.degreeCochainMap ζ ≫ DGModule.degreeCochainMap
        (sectionsModuleMap (a₀ ≫ e₂.hom ≫ w)) :=
    HomologicalComplex.hom_ext _ _ fun m => ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
  have := (DGModule.quasiIso_degreeCochainMap_iff _).2
    (quasiIsomorphisms_sectionsModuleMap (a₀ ≫ e₂.hom ≫ w))
  rw [hh', ← DGModule.quasiIso_degreeCochainMap_iff, hcomp]
  infer_instance

end Scheme

end SatakeTheory.RankOne.AlgebraicGeometry
