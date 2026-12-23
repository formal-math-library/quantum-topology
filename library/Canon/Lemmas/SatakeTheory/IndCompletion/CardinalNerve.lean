import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve
import Canon.SatakeTheory.CardinalFilteredColimits
import Mathlib.CategoryTheory.Presentable.Basic

/-!
# `κ`-filtered colimits in nerves of categories

For a regular cardinal `κ` the nerve of a category has small `κ`-filtered colimits exactly when
the category has them, and the nerve of a functor is `κ`-continuous exactly when the functor is
`κ`-accessible.  The colimit of a diagram `K ⟶ nerve D` indexed by a `κ`-filtered quasicategory
`K` is the colimit of the functor that it induces on the homotopy category of `K`, which is
`κ`-filtered and as small as `K`.

## Main results

* `SatakeTheory.IndCompletion.isCardinalFiltered_nerve_iff`: the nerve of a category is
  `κ`-filtered exactly when the category is.
* `SatakeTheory.IndCompletion.hasCardinalFilteredColimits_nerve_iff`: the comparison with
  `κ`-filtered colimits in category theory.
* `SatakeTheory.IndCompletion.isCardinalContinuous_nerveMap_iff`: the comparison with accessible
  functors.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.IndCompletion

variable {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular]

/-- The homotopy category of a `κ`-filtered quasicategory is `κ`-filtered. -/
theorem isCardinalFiltered_homotopyCategory {K : SSet.{u}} (hK : SSet.IsCardinalFiltered κ K) :
    CategoryTheory.IsCardinalFiltered ((truncation 2).obj K).HomotopyCategory κ where
  nonempty_cocone {A _} F hA := by
    have := hK.1
    choose x hx using fun a => Truncated.HomotopyCategory.mk_surjective (F.obj a)
    choose e he using fun f : Arrow A => InfinityCat.TwoCells.exists_homMk_eq
      (eqToHom (hx f.left) ≫ F.map f.hom ≫ eqToHom (hx f.right).symm)
    obtain ⟨z, leg, h⟩ := hK.exists_cocone_edges hκ.out (hasCardinalLT_of_hasCardinalLT_arrow hA)
      hA x (fun f => f.left) (fun f => f.right) e
    refine ⟨{
      pt := Truncated.HomotopyCategory.mk z
      ι :=
        { app a := eqToHom (hx a).symm ≫ Truncated.HomotopyCategory.homMk (leg a).toTruncated
          naturality a b f := ?_ } }⟩
    obtain ⟨s⟩ := h (Arrow.mk f)
    have key : (eqToHom (hx a) ≫ F.map f ≫ eqToHom (hx b).symm) ≫
        Truncated.HomotopyCategory.homMk (leg b).toTruncated =
          Truncated.HomotopyCategory.homMk (leg a).toTruncated :=
      (congrArg (· ≫ Truncated.HomotopyCategory.homMk (leg b).toTruncated)
        (he (Arrow.mk f)).symm).trans (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated)
    simp [← key]

/-- A simplicial set with fewer than `κ` nondegenerate simplices has fewer than `κ` simplices of
each dimension. -/
theorem hasCardinalLT_simplices {A : SSet.{u}} (hA : HasCardinalLT (Σ n, A.nonDegenerate n) κ)
    (n : ℕ) : HasCardinalLT (A _⦋n⦌) κ :=
  (hasCardinalLT_sigma (fun t : Σ m, A.nonDegenerate m => (⦋n⦌ ⟶ ⦋t.1⦌)) κ hA fun _ =>
    hasCardinalLT_of_finite _ κ hκ.out.aleph0_le).of_surjective
      (fun t => A.map t.2.op t.1.2.1) fun x => by
        obtain ⟨m, f, _, y, hy⟩ := A.exists_nonDegenerate x
        exact ⟨⟨⟨m, y⟩, f⟩, hy.symm⟩

/-- In a `κ`-filtered category fewer than `κ` arrows between fewer than `κ` objects have a
cocone. -/
theorem exists_cocone_arrows {D : Type u} [Category.{v} D] [CategoryTheory.IsCardinalFiltered D κ]
    {J ι : Type*} (hJ : HasCardinalLT J κ) (hι : HasCardinalLT ι κ) (X : J → D) (s t : ι → J)
    (f : ∀ i, X (s i) ⟶ X (t i)) :
    ∃ (z : D) (leg : ∀ j, X j ⟶ z), ∀ i, f i ≫ leg (t i) = leg (s i) := by
  have := isFiltered_of_isCardinalFiltered D κ
  let m (j : J) := CategoryTheory.IsCardinalFiltered.toMax X hJ j
  obtain ⟨z, a, b, h⟩ := CategoryTheory.IsCardinalFiltered.wideSpan
    (fun i => IsFiltered.coeqHom (f i ≫ m (t i)) (m (s i))) hι
  refine ⟨z, fun j => m j ≫ b, fun i => ?_⟩
  have key := IsFiltered.coeq_condition_assoc (f i ≫ m (t i)) (m (s i)) (a i)
  rw [h i, Category.assoc] at key
  exact key

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- The nerve of a category is a `κ`-filtered quasicategory exactly when the category is
`κ`-filtered. -/
theorem isCardinalFiltered_nerve_iff :
    SSet.IsCardinalFiltered κ (nerve D) ↔ CategoryTheory.IsCardinalFiltered D κ := by
  constructor
  · intro hD
    refine ⟨fun {A _} F hA => ?_⟩
    obtain ⟨z, leg, h⟩ := hD.exists_cocone_edges hκ.out (hasCardinalLT_of_hasCardinalLT_arrow hA)
      hA (fun a => nerveEquiv.symm (F.obj a)) (fun f => f.left) (fun f => f.right)
      fun f => nerve.homEquiv.symm (F.map f.hom)
    refine ⟨{
      pt := nerveEquiv z
      ι :=
        { app a := nerve.homEquiv (leg a)
          naturality a b f := ?_ } }⟩
    obtain ⟨s⟩ := h (Arrow.mk f)
    exact ((congrArg (· ≫ nerve.homEquiv (leg b)) (Equiv.apply_symm_apply _ _).symm).trans
      (nerve.homEquiv_comp s)).trans (Category.comp_id _).symm
  · intro _
    refine ⟨inferInstance, fun A p hA => ?_⟩
    obtain ⟨z, leg, h⟩ := exists_cocone_arrows (hasCardinalLT_simplices hA 0)
      (hasCardinalLT_simplices hA 1) (fun x => nerveEquiv (p.app _ x))
      (fun e => A.δ 1 e) (fun e => A.δ 0 e) fun e => nerve.homEquiv ((Edge.mk' e).map p)
    obtain ⟨H, hp, hx, -⟩ := InfinityCat.exists_cocone_of_legs p z leg fun {k k'} e => by
      obtain ⟨s, rfl, rfl⟩ := e
      exact h s
    obtain ⟨c, -, -⟩ := exists_coconeCylinder_eq H _ hp hx
    exact ⟨c⟩

section Small

variable {K : SSet.{max u v}} (hK : ∀ n, Small.{w} (K.obj n)) (hf : SSet.IsCardinalFiltered κ K)

include hK hf

/-- A category with `κ`-filtered colimits has the colimits indexed by the homotopy category of a
small `κ`-filtered quasicategory. -/
theorem hasColimitsOfShape_homotopyCategory [CategoryTheory.HasCardinalFilteredColimits D κ] :
    Limits.HasColimitsOfShape ((truncation 2).obj K).HomotopyCategory D := by
  have := hf.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory
  have := isCardinalFiltered_homotopyCategory hf
  have := CategoryTheory.IsCardinalFiltered.of_equivalence κ
    (equivSmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
  have := CategoryTheory.HasCardinalFilteredColimits.hasColimitsOfShape (κ := κ) D
    (SmallModel.{w} ((truncation 2).obj K).HomotopyCategory)
  exact hasColimitsOfShape_of_equivalence (equivSmallModel.{w} _).symm

/-- A `κ`-accessible functor preserves the colimits indexed by the homotopy category of a small
`κ`-filtered quasicategory. -/
theorem preservesColimitsOfShape_homotopyCategory (F : D ⥤ D') [F.IsCardinalAccessible κ] :
    Limits.PreservesColimitsOfShape ((truncation 2).obj K).HomotopyCategory F := by
  have := hf.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory
  have := isCardinalFiltered_homotopyCategory hf
  exact F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _

end Small

/-- The nerve of a category with `κ`-filtered colimits has small `κ`-filtered colimits. -/
theorem hasCardinalFilteredColimits_nerve [CategoryTheory.HasCardinalFilteredColimits D κ] :
    HasCardinalFilteredColimits κ (nerve D) := by
  intro K hK hf p
  have := hf.1
  have := hasColimitsOfShape_homotopyCategory (D := D) hK hf
  rw [exists_isColimitCocone_nerve_iff_exists_infinityCat]
  refine (InfinityCat.hasColimitsOfShape_nerve_of_exists_legs (K := K) fun q => ?_) p
  let c := colimit.cocone (homotopyFunctor q)
  let α (k : K _⦋0⦌) : nerveEquiv (q.app _ k) ⟶ c.pt := c.ι.app (Truncated.HomotopyCategory.mk k)
  have hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map q) ≫ α k' = α k :=
    fun {k k'} e => by
      rw [← homotopyFunctor_map]
      exact c.w _
  refine ⟨c.pt, α, hα, (nonempty_isColimit_familyCocone_iff q α hα).1
    ⟨(colimit.isColimit (homotopyFunctor q)).ofIsoColimit (Cocone.ext (Iso.refl _) fun X => ?_)⟩⟩
  obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  exact Category.comp_id _

/-- The nerve of a `κ`-accessible functor is `κ`-continuous. -/
theorem isCardinalContinuous_nerveMap (F : D ⥤ D') [F.IsCardinalAccessible κ] :
    IsCardinalContinuous κ (nerveMap F) := by
  intro K hK p c hf hc
  have := hf.1
  have := preservesColimitsOfShape_homotopyCategory hK hf F
  rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
    coconeApex_coconeSpaceMap]
  refine (InfinityCat.preservesColimitsOfShape_nerveMap_of_legs (K := K) F ?_ :
    InfinityCat.PreservesColimitsOfShape K (nerveMap F)) _ _
      ((isColimitCocone_nerve_iff_infinityCat c).1 hc)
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

section Universe

variable {κ : Cardinal.{v}} [Fact κ.IsRegular]

attribute [local instance] uliftCategory in
/-- **The nerve of a category has small `κ`-filtered colimits exactly when the category has
them.** -/
theorem hasCardinalFilteredColimits_nerve_iff :
    HasCardinalFilteredColimits κ (nerve D) ↔ CategoryTheory.HasCardinalFilteredColimits D κ := by
  refine ⟨fun h => ⟨fun J _ _ => ?_⟩, fun _ => hasCardinalFilteredColimits_nerve⟩
  have := CategoryTheory.IsCardinalFiltered.of_equivalence κ (ULift.equivalence.{v, v, u} (C := J))
  have : Limits.HasColimitsOfShape (ULift.{u} J) D := by
    rw [← InfinityCat.hasColimitsOfShape_nerve_nerve_iff]
    intro p
    exact (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1
      (h _ (fun n => small_nerve_obj_of_locallySmall _ n) (isCardinalFiltered_nerve_iff.2 this) p)
  exact hasColimitsOfShape_of_equivalence ULift.equivalence.symm

attribute [local instance] uliftCategory in
/-- **The nerve of a functor is `κ`-continuous exactly when the functor is `κ`-accessible.** -/
theorem isCardinalContinuous_nerveMap_iff (F : D ⥤ D') :
    IsCardinalContinuous κ (nerveMap F) ↔ F.IsCardinalAccessible κ := by
  refine ⟨fun h => ⟨fun J _ _ => ?_⟩, fun _ => isCardinalContinuous_nerveMap F⟩
  have := CategoryTheory.IsCardinalFiltered.of_equivalence κ (ULift.equivalence.{v, v, u} (C := J))
  have : Limits.PreservesColimitsOfShape (ULift.{u} J) F := by
    rw [← InfinityCat.preservesColimitsOfShape_nerve_nerveMap_iff]
    intro q x hq
    obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ q) q x rfl hq.1
    have h1 := (mapsToColimit_iff (nerveMap F) c).1 (h _ (fun n =>
      small_nerve_obj_of_locallySmall _ n) _ c (isCardinalFiltered_nerve_iff.2 this)
        ((isColimitCocone_nerve_iff_infinityCat c).2 (by rwa [hc])))
    rwa [isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap, hc] at h1
  exact preservesColimitsOfShape_of_equiv ULift.equivalence.symm F

end Universe

end SatakeTheory.IndCompletion
