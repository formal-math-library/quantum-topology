import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Parts
import Canon.Lemmas.SatakeTheory.CompactDeRham.SupportedPart
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Corepresented

/-!
# A fundamental class corepresents, on all components at once

Let `γ` be a fundamental class of a closed immersion `g : X ⟶ Y` of smooth proper varieties whose
codimension is everywhere the same. Composition with `γ` is a bijection from the maps of `O_X` to
the shifts of a holonomic complex `K` to the maps of `O_Y` to the shifts of `g_* K`.

## Main results

* `SatakeTheory.bijective_shiftedClass_comp`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

section Generic

variable {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C] [Category D] [Abelian D]
  [HasExt D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {d : ℕ}

/-- A square of extensions into the image of an exact functor, in the derived category. -/
theorem single_map_comp_class {A A' : C} {B B' : D} {γ : Ext B (F.obj A) d}
    {γ' : Ext B' (F.obj A') d} {i : A' ⟶ A} {j : B' ⟶ B}
    (h : γ'.comp (Ext.mk₀ (F.map i)) (add_zero d) = (Ext.mk₀ j).comp γ (zero_add d)) :
    (singleFunctor _ 0).map j ≫ γ.hom ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(d : ℤ)⟧' =
      (γ'.hom ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app A')⟦(d : ℤ)⟧' ) ≫
        (F.mapDerivedCategory.map ((singleFunctor _ 0).map i))⟦(d : ℤ)⟧' := by
  have h := congrArg Ext.hom h
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    ShiftedHom.comp_mk₀] at h
  have hn := (F.mapDerivedCategorySingleFunctor 0).inv.naturality i
  dsimp only [Functor.comp_map] at hn
  rw [Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp, ← Category.assoc,
    ← Category.assoc, h]

/-- Composition after a functor with a square of maps to shifts. -/
theorem comp_shiftedHom_map {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {S S' : C} {T T' : D} {d p r : ℤ} {c : ShiftedHom T (G.obj S) d}
    {c' : ShiftedHom T' (G.obj S') d} {i : S' ⟶ S} {j : T' ⟶ T} (hs : j ≫ c = c' ≫ (G.map i)⟦d⟧' )
    {K : C} (y : ShiftedHom S K p) (h : p + d = r) :
    j ≫ c.comp (y.map G) h = c'.comp (ShiftedHom.map (i ≫ y) G) h := by
  simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, hs, Category.assoc]

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {d : ℕ}

/-- A class of a map as a map of the structure sheaves in the derived category. -/
def shiftedClass (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d) :
    ShiftedHom ((singleFunctor _ 0).obj (structureModule Y))
      ((pushforwardDModule g).mapDerivedCategory.obj
        ((singleFunctor _ 0).obj (structureModule X))) (d : ℤ) :=
  γ.hom ≫ (((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).inv.app
    (structureModule X))⟦(d : ℤ)⟧'

omit [CharZero k] [Smooth Y.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- Maps out of the structure sheaf may be given on the part of each dimension. -/
theorem exists_hom_parts [QuasiCompact X.hom]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (y : ∀ n, (singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ N) :
    ∃ f : (singleFunctor _ 0).obj (structureModule X) ⟶ N, ∀ n,
      (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫ f =
        y n := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  refine ⟨∑ n ∈ s, (singleFunctor _ 0).map (structureModuleRetraction X n) ≫ y n, fun n => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_]
  · rw [← Functor.map_comp_assoc, sectionsSupportedInι_retraction_self,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [← Functor.map_comp_assoc, sectionsSupportedInι_retraction_of_ne hm.symm,
      Functor.map_zero, zero_comp]
  · exact ((singleFunctor _ 0).map_isZero
      (isZero_sectionsSupportedIn (structureModule X) (hs n hn))).eq_of_src _ _

variable {g} [IsClosedImmersion g.left] [QuasiCompact X.hom] [QuasiCompact Y.hom]
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

omit [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hc in
/-- On the part of dimension `n + d` a class is its component at the part of dimension `n`. -/
theorem gysinClassPart_comp_ι (n : ℕ) :
    (gysinClassPart γ (n + d) n).comp (Ext.mk₀ ((pushforwardDModule g).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)))) (add_zero d) =
      (Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y (n + d)))).comp γ
        (zero_add d) := by
  classical
  let F := pushforwardDModule g
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  let z := (Ext.mk₀ (sectionsSupportedInι (structureModule Y) (dimensionLocus Y (n + d)))).comp γ
    (zero_add d)
  have hz m : z.comp (Ext.mk₀ (F.map (dimensionProjection X m))) (add_zero d) =
      (gysinClassPart γ (n + d) m).comp (Ext.mk₀ (F.map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X m)))) (add_zero d) := by
    rw [← structureModuleRetraction_sectionsSupportedInι, Functor.map_comp, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero]
    exact congrArg (fun w => Ext.comp w _ _) (Ext.comp_assoc_of_third_deg_zero _ _ _ _)
  refine Eq.trans ?_ (sum_comp_mk₀_eq s (fun m => F.map (dimensionProjection X m))
    (by rw [← Functor.map_sum, sum_dimensionProjection X hs, F.map_id]) z)
  rw [Finset.sum_eq_single n (fun m _ hm => by
    rw [hz, gysinClassPart_eq_zero g hc γ (by omega), Ext.zero_comp]) fun hn => ?_, hz]
  rw [hz, (isZero_sectionsSupportedIn (structureModule X) (hs n hn)).eq_of_src
    (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) 0, F.map_zero, Ext.mk₀_zero,
    Ext.comp_zero]

include hc in
/-- The same in the derived category. -/
theorem ι_comp_shiftedClass (n : ℕ) :
    (singleFunctor _ 0).map (sectionsSupportedInι (structureModule Y) (dimensionLocus Y (n + d))) ≫
        shiftedClass g γ =
      CupTransfer.gysinShifted g γ n ≫ ((pushforwardDModule g).mapDerivedCategory.map
        ((singleFunctor _ 0).map
          (sectionsSupportedInι (structureModule X) (dimensionLocus X n))))⟦(d : ℤ)⟧' :=
  single_map_comp_class (pushforwardDModule g) (gysinClassPart_comp_ι hc n)

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] in
/-- The image of a complex vanishing on the preimage of an open vanishes on the open. -/
theorem supportOutside_map {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {U : X.left.Opens} {V : Y.left.Opens} (h : g.left ⁻¹ᵁ V ≤ U)
    (hK : supportOutside U (differentialOperatorSheaf X) K) :
    supportOutside V (differentialOperatorSheaf Y)
      ((pushforwardDModule g).mapDerivedCategory.obj K) := by
  have key : ∀ i, ∀ y ∈ V, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj
      ((homologyFunctor _ i).obj ((pushforwardDModule g).mapDerivedCategory.obj K))) :=
    fun i y hy => (Semipurity.isZero_stalkAb_of_isZeroOn ((isZeroOn_pushforwardDModule_iff g _).2
      (isZeroOn_of_isZero_stalkAb fun x hx =>
        isZero_stalkAb_homology_of_mem hK i (h hx))) hy).of_iso
      ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).mapIso
        (((pushforwardDModule g).mapDerivedHomologyIso i).app K))
  exact supportOutside_of_isZero_stalkAb_homology (R := differentialOperatorSheaf Y) (U := V) key

omit [CharZero k] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hc in
/-- Nothing lies over the parts of dimension less than the codimension. -/
theorem preimage_dimensionLocus_eq_bot {p : ℕ} (hp : p < d) :
    g.left ⁻¹ᵁ dimensionLocus Y p = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_dimensionLocus X).ge (TopologicalSpace.Opens.mem_top x))
  exact absurd (dimensionLocus_unique hx (hc n hn)) (by omega)

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] in
include hc in
/-- The parts of dimension less than the codimension have no maps to an image. -/
theorem eq_zero_of_dim_lt {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {p : ℕ} (hp : p < d) {r : ℤ} (f : (singleFunctor _ 0).obj (structureModuleOfDim Y p) ⟶
      ((pushforwardDModule g).mapDerivedCategory.obj K)⟦r⟧) : f = 0 := by
  let V := dimensionLocus Y p
  have hK : supportOutside V (differentialOperatorSheaf Y)
      ((pushforwardDModule g).mapDerivedCategory.obj K) :=
    supportOutside_map (preimage_dimensionLocus_eq_bot hc hp).le
      (supportOutside_of_isZero_stalkAb_homology (U := (⊥ : X.left.Opens)) fun _ _ hx => hx.elim)
  have := isTriangulated_supportOutside V (differentialOperatorSheaf Y)
  have := isIso_sectionsSupportedInι_self V (structureModule Y) (le_refl V)
  exact leftOrthogonal_supportOutside V 0 f
    ((supportOutside V (differentialOperatorSheaf Y)).le_shift r _ hK)

variable [IsProper X.hom]

include hc in
/-- **A fundamental class corepresents**: composition with it is a bijection from the maps of the
structure sheaf to a holonomic complex to the maps of that of the ambient to the image. -/
theorem bijective_shiftedClass_comp (hγ : IsFundamentalClass γ)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) {j r : ℤ} (h : j + d = r) :
    Function.Bijective fun y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K j =>
      (shiftedClass g γ).comp (y.map (pushforwardDModule g).mapDerivedCategory) h := by
  have hb := fun n => CupTransfer.bijective_gysinShifted hγ n hK h
  have hpart : ∀ (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K j) (n : ℕ),
      (singleFunctor _ 0).map (sectionsSupportedInι (structureModule Y)
          (dimensionLocus Y (n + d))) ≫
        (shiftedClass g γ).comp (y.map (pushforwardDModule g).mapDerivedCategory) h =
      (CupTransfer.gysinShifted g γ n).comp (ShiftedHom.map ((singleFunctor _ 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫ y)
          (pushforwardDModule g).mapDerivedCategory) h :=
    fun y n => comp_shiftedHom_map _ (ι_comp_shiftedClass hc n) y h
  refine ⟨fun y y' hy => hom_ext_parts fun n => (hb n).1 ?_, fun z => ?_⟩
  · exact (hpart y n).symm.trans ((congrArg (_ ≫ ·) hy).trans (hpart y' n))
  · choose y hy using fun n => (hb n).2 ((singleFunctor _ 0).map
      (sectionsSupportedInι (structureModule Y) (dimensionLocus Y (n + d))) ≫ z)
    obtain ⟨f, hf⟩ := exists_hom_parts y
    refine ⟨f, hom_ext_parts fun p => ?_⟩
    by_cases hp : p < d
    · exact (eq_zero_of_dim_lt hc hp _).trans (eq_zero_of_dim_lt hc hp _).symm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hp)
      exact (hpart f n).trans ((congrArg (fun w => (CupTransfer.gysinShifted g γ n).comp
        (ShiftedHom.map w (pushforwardDModule g).mapDerivedCategory) h) (hf n)).trans (hy n))

end SatakeTheory

end
