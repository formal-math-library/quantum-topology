import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.InfinityCat.Filtered.LexElements
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.FilteredNerveHomotopy
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Filtered colimits in nerves of categories

A functor between categories preserves small filtered colimits exactly when its nerve does. The
colimit of a diagram `K ⟶ nerve D` indexed by a filtered quasicategory `K` is the colimit of the
functor that it induces on the homotopy category of `K`, which is filtered and as small as `K`.

## Main results

* `SatakeTheory.IndCompletion.isCardinalFiltered_nerve`: the nerve of a filtered category is
  filtered.
* `SatakeTheory.IndCompletion.preservesFilteredColimits_nerveMap_iff`: the comparison with the
  preservation of filtered colimits in category theory.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.IndCompletion

section HomotopyCategory

variable {K : SSet.{u}} [Quasicategory K]

/-- The homotopy category of a small quasicategory is essentially small. -/
theorem essentiallySmall_homotopyCategory [Small.{w} (K _⦋0⦌)] [Small.{w} (K _⦋1⦌)] :
    EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory := by
  have : Small.{w} ((truncation 2).obj K).HomotopyCategory :=
    small_of_surjective (α := K _⦋0⦌) (f := fun x : K _⦋0⦌ => Truncated.HomotopyCategory.mk x)
      Truncated.HomotopyCategory.mk_surjective
  have : LocallySmall.{w} ((truncation 2).obj K).HomotopyCategory := by
    constructor
    intro X Y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    have : Small.{w} (@Edge K x y) :=
      small_of_injective (β := K _⦋1⦌) (f := Edge.edge) fun _ _ h => Edge.ext h
    exact small_of_surjective (α := @Edge K x y)
      (f := fun e => Truncated.HomotopyCategory.homMk e.toTruncated)
      InfinityCat.TwoCells.exists_homMk_eq
  exact essentiallySmall_of_small_of_locallySmall _

end HomotopyCategory

section Diagram

variable {D : Type (max u v)} [Category.{v} D] {K : SSet.{max u v}}

/-- The functor from the homotopy category of `K` that a diagram in the nerve of `D` gives. -/
noncomputable def homotopyFunctor (p : K ⟶ nerve D) :
    ((truncation 2).obj K).HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj K)
    (fun x => nerveEquiv (p.app (op ⦋0⦌) x))
    (fun e => nerve.homEquiv ((Edge.ofTruncated e).map p))
    (fun x => by
      have h : (Edge.id (X := K) x).map p = Edge.id _ := Edge.map_id _ _
      exact (congrArg nerve.homEquiv h).trans (nerve.homEquiv_id _))
    (fun h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map p))

/-- The functor on the class of an edge. -/
theorem homotopyFunctor_map (p : K ⟶ nerve D) {x y : K _⦋0⦌} (e : Edge x y) :
    (homotopyFunctor p).map (Truncated.HomotopyCategory.homMk e.toTruncated) =
      nerve.homEquiv (e.map p) :=
  Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj K)
    (fun x => nerveEquiv (p.app (op ⦋0⦌) x))
    (fun e => nerve.homEquiv ((Edge.ofTruncated e).map p)) _
    (fun h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map p)) e.toTruncated

variable (p : K ⟶ nerve D) {a : D} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
  (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k)

/-- The cocone on the homotopy category of a family of morphisms that is compatible with the
edges. -/
noncomputable def familyCocone : Cocone (homotopyFunctor p) where
  pt := a
  ι := Truncated.HomotopyCategory.mkNatTrans (fun k => α k) fun _ y e =>
    ((congrArg (· ≫ α y) (homotopyFunctor_map p (Edge.ofTruncated e))).trans
      (hα (Edge.ofTruncated e))).trans (Category.comp_id _).symm

/-- The legs of the cocone of a family. -/
theorem familyCocone_ι_app (k : K _⦋0⦌) :
    (familyCocone p α hα).ι.app (Truncated.HomotopyCategory.mk k) = α k :=
  rfl

/-- The family is universal exactly when its cocone is a colimit cocone. -/
theorem nonempty_isColimit_familyCocone_iff :
    Nonempty (IsColimit (familyCocone p α hα)) ↔
      ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
        (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
          ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k := by
  constructor
  · rintro ⟨h⟩ b β hβ
    obtain ⟨f, hf, hu⟩ := h.existsUnique (familyCocone p β hβ)
    refine ⟨f, fun k => hf (Truncated.HomotopyCategory.mk k), fun g hg => hu g fun X => ?_⟩
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact hg k
  · intro H
    refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
    obtain ⟨f, hf, hu⟩ := H s.pt (fun k => s.ι.app (Truncated.HomotopyCategory.mk k))
      fun {k k'} e => by
        rw [← homotopyFunctor_map]
        exact s.w _
    refine ⟨f, fun X => ?_, fun g hg => hu g fun k => hg (Truncated.HomotopyCategory.mk k)⟩
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    exact hf k

end Diagram

section Functor

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- **The nerve of a functor that preserves small filtered colimits preserves them.** -/
theorem preservesFilteredColimits_nerveMap (F : D ⥤ D')
    [PreservesFilteredColimitsOfSize.{w, w} F] :
    InfinityCat.PreservesFilteredColimits.{w} (nerveMap F) := by
  intro K hK p c hfil hcol
  have := hfil.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory
  have := InfinityCat.isFilteredOrEmpty_homotopyCategory hfil
  obtain ⟨k₀⟩ := SSet.nonempty_vertex_of_isCardinalFiltered Cardinal.aleph0_ne_zero hfil
  have : IsFiltered ((truncation 2).obj K).HomotopyCategory :=
    { nonempty := ⟨Truncated.HomotopyCategory.mk k₀⟩ }
  have : IsFiltered (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory) :=
    IsFiltered.of_equivalence (equivSmallModel _)
  have : PreservesColimitsOfShape ((truncation 2).obj K).HomotopyCategory F := by
    have := PreservesFilteredColimitsOfSize.preserves_filtered_colimits (F := F)
      (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
    exact preservesColimitsOfShape_of_equiv (equivSmallModel _).symm F
  rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
    coconeApex_coconeSpaceMap]
  refine (InfinityCat.preservesColimitsOfShape_nerveMap_of_legs (K := K) F ?_ :
    InfinityCat.PreservesColimitsOfShape K (nerveMap F)) _ _
      ((isColimitCocone_nerve_iff_infinityCat c).1 hcol)
  intro q a α hα hu
  obtain ⟨h⟩ := (nonempty_isColimit_familyCocone_iff q α hα).2 hu
  intro b β hβ
  obtain ⟨f, hf, hf'⟩ := (isColimitOfPreserves F h).existsUnique
    { pt := b
      ι := Truncated.HomotopyCategory.mkNatTrans (fun k => β k) fun _ y e =>
        ((congrArg (fun g => F.map g ≫ β y) (homotopyFunctor_map q (Edge.ofTruncated e))).trans
          (hβ (Edge.ofTruncated e))).trans (Category.comp_id _).symm }
  refine ⟨f, fun k => hf (Truncated.HomotopyCategory.mk k), fun g hg => hf' g fun X => ?_⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact hg k

/-- **The nerve of a filtered category is a filtered quasicategory.** -/
theorem isCardinalFiltered_nerve [IsFiltered D] :
    SSet.IsCardinalFiltered.{w} Cardinal.aleph0 (nerve D) := by
  classical
  refine ⟨inferInstance, fun A p hA => ?_⟩
  have : A.Finite := finite_of_lift_mk_lt hA
  let := Fintype.ofFinite (A _⦋0⦌)
  let := Fintype.ofFinite (A _⦋1⦌)
  let O : Finset D := Finset.univ.image fun x : A _⦋0⦌ => nerveEquiv (p.app _ x)
  have hO : ∀ x : A _⦋0⦌, nerveEquiv (p.app _ x) ∈ O := fun x =>
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let H : Finset (Σ' (X Y : D) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image fun e : A _⦋1⦌ =>
      ⟨_, _, hO _, hO _, nerve.homEquiv ((Edge.mk' e).map p)⟩
  obtain ⟨t, m, hm⟩ := IsFiltered.sup_exists O H
  obtain ⟨h, hp, hx, -⟩ := InfinityCat.exists_cocone_of_legs p t (fun k => m (hO k))
    fun {k k'} e => hm _ _ (Finset.mem_image.2 ⟨e.edge, Finset.mem_univ _, by
      obtain ⟨s, rfl, rfl⟩ := e
      rfl⟩)
  obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq h _ hp hx
  exact ⟨c⟩

/-- The nerve of a functor preserves colimits indexed by the nerves of small filtered categories
when it preserves small filtered colimits. -/
theorem preservesColimitsOfShape_of_nerveMap {F : D ⥤ D'}
    (h : InfinityCat.PreservesFilteredColimits.{w} (nerveMap F)) (J : Type (max u v))
    [Category.{v} J] [IsFiltered J] [Small.{w} J] [LocallySmall.{w} J] :
    PreservesColimitsOfShape J F := by
  rw [← InfinityCat.preservesColimitsOfShape_nerve_nerveMap_iff]
  intro q x hq
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ q) q x rfl hq.1
  have h1 := (mapsToColimit_iff (nerveMap F) c).1 (h _ (fun n =>
    small_nerve_obj_of_locallySmall _ n) _ c isCardinalFiltered_nerve
      ((isColimitCocone_nerve_iff_infinityCat c).2 (by rwa [hc])))
  rwa [isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
    coconeApex_coconeSpaceMap, hc] at h1

attribute [local instance] uliftCategory in
/-- **A functor between categories preserves small filtered colimits exactly when its nerve
does.** -/
theorem preservesFilteredColimits_nerveMap_iff (F : D ⥤ D') :
    InfinityCat.PreservesFilteredColimits.{v} (nerveMap F) ↔ PreservesFilteredColimits F :=
  ⟨fun h => ⟨fun J _ _ => by
    have : IsFiltered (ULift.{u} J) := IsFiltered.of_equivalence ULift.equivalence
    have := preservesColimitsOfShape_of_nerveMap h (ULift.{u} J)
    exact preservesColimitsOfShape_of_equiv ULift.equivalence.symm F⟩,
    fun _ => preservesFilteredColimits_nerveMap F⟩

end Functor

end SatakeTheory.IndCompletion
