import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Universal elements of functors to modules

An element `u` of `H P` is universal when every element of every `H E` is the image of `u` under a
unique morphism from `P` to `E`.  The cohomology of complexes of modules in degree zero has a
universal element, on the ring in degree zero, and universal elements pass along adjunctions.
-/

universe w u

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {k : Type u} [Ring k] {C D : Type*} [Category* C] [Category* D]

/-- The functor `H` has a universal element on `P`. -/
def HasUniversalElement (H : C ⥤ ModuleCat.{w} k) (P : C) : Prop :=
  ∃ u : H.obj P, ∀ E, Function.Bijective fun f : P ⟶ E => (H.map f).hom u

namespace HasUniversalElement

variable {H H' : C ⥤ ModuleCat.{w} k} {P P' : C}

theorem of_iso (h : HasUniversalElement H P) (e : P ≅ P') : HasUniversalElement H P' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(H.map e.hom).hom u, fun E => ?_⟩
  have h₁ : (fun f : P' ⟶ E => (H.map f).hom ((H.map e.hom).hom u)) =
      (fun f : P ⟶ E => (H.map f).hom u) ∘ fun f : P' ⟶ E => e.hom ≫ f := by
    funext f
    simp
  rw [h₁]
  exact (hu E).comp (Iso.homFromEquiv e).symm.bijective

theorem of_natIso (h : HasUniversalElement H P) (e : H ≅ H') : HasUniversalElement H' P := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(e.hom.app P).hom u, fun E => ?_⟩
  have h₁ : (fun f : P ⟶ E => (H'.map f).hom ((e.hom.app P).hom u)) =
      (e.hom.app E).hom ∘ fun f : P ⟶ E => (H.map f).hom u := by
    funext f
    exact (ConcreteCategory.congr_hom (e.hom.naturality f) u).symm
  rw [h₁]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app E)).comp (hu E)

/-- A universal element passes along an adjunction. -/
theorem of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (h : HasUniversalElement H P) :
    HasUniversalElement (G ⋙ H) (F.obj P) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(H.map (adj.unit.app P)).hom u, fun E => ?_⟩
  have h₁ : (fun f : F.obj P ⟶ E => ((G ⋙ H).map f).hom ((H.map (adj.unit.app P)).hom u)) =
      (fun f : P ⟶ G.obj E => (H.map f).hom u) ∘ adj.homEquiv P E := by
    funext f
    simp [Adjunction.homEquiv_unit]
  rw [h₁]
  exact (hu _).comp (adj.homEquiv P E).bijective

theorem of_fullyFaithful {ι : D ⥤ C} (hι : ι.FullyFaithful) {P : D}
    (h : HasUniversalElement H (ι.obj P)) : HasUniversalElement (ι ⋙ H) P := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun E => (hu _).comp (hι.map_bijective P E)⟩

/-- An element that reaches every element, and that only the identity of `P` fixes, is universal. -/
theorem bijective_of_surjective [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [H.IsHomological] (u : H.obj P)
    (hu : ∀ E, Function.Surjective fun f : P ⟶ E => (H.map f).hom u)
    (hP : ∀ f : P ⟶ P, (H.map f).hom u = u → f = 𝟙 P) (E : C) :
    Function.Bijective fun f : P ⟶ E => (H.map f).hom u := by
  refine ⟨fun f g hfg => ?_, hu E⟩
  obtain ⟨N, i, d, hT⟩ := distinguished_cocone_triangle₁ (f - g)
  have hex := H.map_distinguished_exact _ hT
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨v, hv⟩ := hex u (by
    change (H.map (f - g)).hom u = 0
    rw [Functor.map_sub]
    exact sub_eq_zero.2 hfg)
  obtain ⟨s, hs⟩ := hu N v
  have hsi : s ≫ i = 𝟙 P := by
    refine hP _ ?_
    rw [Functor.map_comp]
    exact (congrArg (H.map i).hom hs).trans hv
  have h0 : i ≫ (f - g) = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [← sub_eq_zero, ← Category.id_comp (f - g), ← hsi, Category.assoc, h0, comp_zero]

/-- An additive functor with a universal element is homological. -/
theorem isHomological [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [H.Additive]
    (h : HasUniversalElement H P) : H.IsHomological := by
  obtain ⟨u, hu⟩ := h
  have hH {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : H.obj X) :
      H.map g (H.map f x) = H.map (f ≫ g) x :=
    (ConcreteCategory.congr_hom (H.map_comp f g) x).symm
  refine ⟨fun T hT => (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_⟩
  obtain ⟨f, rfl⟩ := (hu _).2 x
  have h₁ : f ≫ T.mor₂ = 0 := (hu _).1 ((hH f T.mor₂ u).symm.trans
    (hx.trans (congrArg (fun g => g.hom u) (H.map_zero P T.obj₃)).symm))
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f h₁
  exact ⟨H.map g u, hH g T.mor₁ u⟩

end HasUniversalElement

open DerivedCategory

/-- A class in degree zero of a complex is the image of the class of the one under a map from the
ring in degree zero. -/
theorem exists_map_single {k : Type u} [Ring k] (K : CochainComplex (ModuleCat.{u} k) ℤ)
    (x : K.homology 0) : ∃ m : (HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k) ⟶ K,
      (HomologicalComplex.homologyMap m 0).hom
        ((HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).inv.hom 1) = x := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).1 inferInstance x
  let φ : ModuleCat.of k k ⟶ K.cycles 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ z)
  let m : (HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (φ ≫ K.iCycles 0) (by simp)
  have hm : (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).inv ≫
      HomologicalComplex.homologyMap m 0 = φ ≫ K.homologyπ 0 := by
    rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
      HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    congr 1
    rw [← cancel_mono (K.iCycles 0), Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
    simp [m]
  refine ⟨m, ?_⟩
  have h1 := ConcreteCategory.congr_hom hm (1 : k)
  refine h1.trans ?_
  change (K.homologyπ 0).hom (φ.hom (1 : k)) = x
  rw [show φ.hom (1 : k) = z from one_smul k z]
  exact hz

variable (k : Type u) [Ring k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- Cohomology in degree zero has a universal element on the ring. -/
theorem hasUniversalElement_homologyFunctor :
    HasUniversalElement (homologyFunctor (ModuleCat.{u} k) 0)
      ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) := by
  let S : CochainComplex (ModuleCat.{u} k) ℤ :=
    (HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k)
  let e := homologyFunctorFactors (ModuleCat.{u} k) 0
  let v : S.homology 0 :=
    (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).inv.hom (1 : k)
  have he {K : CochainComplex (ModuleCat.{u} k) ℤ} (m : S ⟶ K) :
      ((homologyFunctor _ 0).map (Q.map m)).hom ((e.inv.app S).hom v) =
        (e.inv.app K).hom ((HomologicalComplex.homologyMap m 0).hom v) :=
    (ConcreteCategory.congr_hom (e.inv.naturality m) v).symm
  refine ⟨(e.inv.app S).hom v, HasUniversalElement.bijective_of_surjective _ (fun E x => ?_)
    fun f hf => ?_⟩
  · let a : Q.obj (Q.objPreimage E) ≅ E := Q.objObjPreimageIso E
    obtain ⟨m, hm⟩ := exists_map_single (Q.objPreimage E)
      ((e.hom.app _).hom (((homologyFunctor _ 0).map a.inv).hom x))
    refine ⟨Q.map m ≫ a.hom, ?_⟩
    change ((homologyFunctor _ 0).map (Q.map m ≫ a.hom)).hom ((e.inv.app S).hom v) = x
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, he]
    erw [hm]
    simp only [Iso.hom_inv_id_app_apply]
    exact ((homologyFunctor _ 0).mapIso a).inv_hom_id_apply x
  · obtain ⟨g, rfl⟩ := (singleFunctor (ModuleCat.{u} k) 0).map_surjective f
    have h1 := (he ((HomologicalComplex.single _ _ 0).map g)).symm.trans hf
    have h2 := (ConcreteCategory.bijective_of_isIso (e.inv.app S)).1 h1
    have h3 : (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).inv.hom
        (g.hom (1 : k)) = (HomologicalComplex.homologyMap
          ((HomologicalComplex.single _ (.up ℤ) 0).map g) 0).hom v :=
      (ConcreteCategory.congr_hom
        (HomologicalComplex.singleObjHomologySelfIso_inv_naturality (.up ℤ) 0 g) (1 : k)).symm
    have h4 : g.hom (1 : k) = (1 : k) := (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of k k)).inv).1 (h3.trans h2)
    have h5 : g = 𝟙 _ := by
      ext
      exact h4
    rw [h5, CategoryTheory.Functor.map_id]

end StatementNotions.WebsterWilliamson
