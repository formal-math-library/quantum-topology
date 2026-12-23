import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.CollageSquareFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.InitialVertical
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalArrows

/-!
# Vertical arrows in collages and in products with an initial object, as data for extensions

In the collage of `q : C ⥤ B` the arrows from the objects to their images are vertical data as soon
as the fibres of `q` are weakly contractible and final among the objects over their points; in a
product `K × T` with `t₀` initial in `T`, the arrows from the slice at `t₀` over identities of `K`
always are. Vertical data restrict to a full subcategory with the sources of vertical arrows into
it, and to a part of a collage where the parts of the fibres are contractible and final.

## Main results

* `Canon.NerveSection.isVerticalData_collage`, `Canon.NerveSection.isVerticalData_collage_part`,
  `Canon.NerveSection.isVerticalData_collage_square`
* `Canon.NerveSection.isVerticalData_initialVertical`
* `Canon.NerveSection.IsVerticalData.restrict`
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon.NerveSection

/-- An object of a full subcategory which comes from the source of a functor comes from the part of
the source over it. -/
theorem mem_range_restrictProperty {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] {j : D₀ ⥤ D}
    {R : ObjectProperty D} {d : R.FullSubcategory} (h : d.obj ∈ Set.range j.obj) :
    d ∈ Set.range (restrictProperty j R).obj := by
  obtain ⟨d, hd⟩ := d
  obtain ⟨c, rfl⟩ : ∃ c, j.obj c = d := h
  exact ⟨⟨c, hd⟩, rfl⟩

section FunctorCollage

variable {C B : Type} [SmallCategory C] [SmallCategory B] {q : C ⥤ B} {W : MorphismProperty C}

/-- In a collage the vertical arrows are vertical data when the fibres are weakly contractible and
final among the objects over their points and the class holds the arrows over identities. -/
theorem isVerticalData_collage
    (hW : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (h : q.obj c = q.obj c'), q.map f = eqToHom h → W f)
    (hcontr : ∀ b, IsWeakEquivalence (terminal.from (nerve (fibreArrows q b).FullSubcategory)))
    (hfinal : ∀ b (x : CostructuredArrow q b),
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (fibreArrows q b).ι)))) :
    IsVerticalData (FunctorCollage.inclLeft q) (FunctorCollage.vertical q W) where
  source f hf := FunctorCollage.exists_eq_left_of_vertical f hf
  contractible d hd := by
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right hd
    exact FunctorCollage.isWeakEquivalence_vertical W (hcontr b)
  final d hd x := by
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right hd
    exact FunctorCollage.isWeakEquivalence_vertical_under W x (hfinal b _)
  inverted d hd x y f := by
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right hd
    exact FunctorCollage.vertical_map_of_hom W hW x.property y.property f.hom

/-- In a part of a collage the vertical arrows are vertical data when the parts of the fibres are
weakly contractible and final among the objects of the part over their points. -/
theorem isVerticalData_collage_part {PC : ObjectProperty C} {PB : ObjectProperty B}
    (hW : ∀ ⦃c c' : C⦄ (f : c ⟶ c') (h : q.obj c = q.obj c'), q.map f = eqToHom h → W f)
    (hcontr : ∀ b, PB b →
      IsWeakEquivalence (terminal.from (nerve (FunctorCollage.partFibre q PC b).FullSubcategory)))
    (hfinal : ∀ b, PB b → ∀ x : CostructuredArrow q b, PC x.left →
      IsWeakEquivalence
        (terminal.from (nerve (StructuredArrow x (FunctorCollage.partFibre q PC b).ι)))) :
    IsVerticalData (restrictProperty (FunctorCollage.inclLeft q) (FunctorCollage.sides q PC PB))
      ((FunctorCollage.vertical q W).inverseImage (FunctorCollage.sides q PC PB).ι) where
  source f hf := mem_range_restrictProperty (FunctorCollage.exists_eq_left_of_vertical f.hom hf)
  contractible d hd := by
    obtain ⟨d, hd'⟩ := d
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right fun h ↦ hd (mem_range_restrictProperty h)
    have key := FunctorCollage.isWeakEquivalence_partVertical (q := q) (PC := PC) (PB := PB) W hd'
      (hcontr b hd')
    exact key
  final d hd x := by
    obtain ⟨d, hd'⟩ := d
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right fun h ↦ hd (mem_range_restrictProperty h)
    have key := FunctorCollage.isWeakEquivalence_partVertical_under (q := q) (PC := PC) (PB := PB) W
      hd' x
      (hfinal b hd' _ x.left.property)
    exact key
  inverted d hd x y f := by
    obtain ⟨d, hd'⟩ := d
    obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right fun h ↦ hd (mem_range_restrictProperty h)
    have key := FunctorCollage.vertical_map_of_hom W hW (b := b)
      (x := (restrictedComma _).obj x.obj) (y := (restrictedComma _).obj y.obj)
      x.property y.property ((restrictedComma _).map f.hom)
    exact key

/-- In the part of a collage given by the images of full subcategories of both sides the vertical
arrows are vertical data when the fibres of the restricted functor are weakly contractible and
final among the objects over their points. -/
theorem isVerticalData_collage_square {C' B' : Type} [SmallCategory C'] [SmallCategory B']
    {q' : C' ⥤ B'} {f : C' ⥤ C} {g : B' ⥤ B} [f.Full] [f.Faithful] [g.Full] [g.Faithful]
    (hg : Function.Injective g.obj) (h : f ⋙ q = q' ⋙ g) {PC : ObjectProperty C}
    {PB : ObjectProperty B} (hPC : ∀ c, PC c ↔ c ∈ Set.range f.obj)
    (hPB : ∀ b, PB b → b ∈ Set.range g.obj)
    (hW : ∀ ⦃c c' : C⦄ (u : c ⟶ c') (e : q.obj c = q.obj c'), q.map u = eqToHom e → W u)
    (hcontr : ∀ b, IsWeakEquivalence (terminal.from (nerve (fibreArrows q' b).FullSubcategory)))
    (hfinal : ∀ b (x : CostructuredArrow q' b),
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (fibreArrows q' b).ι)))) :
    IsVerticalData (restrictProperty (FunctorCollage.inclLeft q) (FunctorCollage.sides q PC PB))
      ((FunctorCollage.vertical q W).inverseImage (FunctorCollage.sides q PC PB).ι) := by
  have h₁ : ∀ c, PC (f.obj c) := fun c ↦ (hPC _).2 ⟨c, rfl⟩
  have h₂ : ∀ c, PC c → c ∈ Set.range f.obj := fun c ↦ (hPC c).1
  refine isVerticalData_collage_part hW (fun b hb ↦ ?_) fun b hb x hx ↦ ?_
  · obtain ⟨b, rfl⟩ := hPB b hb
    exact FunctorCollage.isWeakEquivalence_partFibre_of_square hg h h₁ h₂ (hcontr b)
  · obtain ⟨b, rfl⟩ := hPB b hb
    exact FunctorCollage.isWeakEquivalence_partFibre_under_of_square hg h h₁ h₂ (hfinal b) x hx

end FunctorCollage

/-- In a product with a category with an initial object, the arrows from the slice at the initial
object over identities, with any class on the slice, are vertical data. -/
theorem isVerticalData_initialVertical {K T : Type} [SmallCategory K] [SmallCategory T] {t₀ : T}
    (ht : IsInitial t₀) (W : MorphismProperty K) :
    IsVerticalData (atObjectFunctor K t₀) (initialVertical t₀ W) where
  source f hf := mem_range_of_initialVertical W f hf
  contractible _ _ := isWeakEquivalence_initialVertical ht
  final _ _ x := isWeakEquivalence_initialVertical_under ht x
  inverted _ hd x y f := initialVertical_map hd x.property y.property f.hom

/-- Vertical data restrict to a full subcategory holding the sources of the vertical arrows into
it. -/
theorem IsVerticalData.restrict {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] {j : D₀ ⥤ D}
    {W : MorphismProperty D} (hV : IsVerticalData j W) {R : ObjectProperty D}
    (hR : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → R y → R x) :
    IsVerticalData (restrictProperty j R) (W.inverseImage R.ι) where
  source f hf := mem_range_restrictProperty (hV.source f.hom hf)
  contractible d hd := isWeakEquivalence_restrictedVertical hR
    (hV.contractible d.obj fun h ↦ hd (mem_range_restrictProperty h))
  final d hd x := isWeakEquivalence_restrictedVertical_under hR x
    (hV.final d.obj (fun h ↦ hd (mem_range_restrictProperty h)) _)
  inverted d hd _ _ f := hV.inverted d.obj (fun h ↦ hd (mem_range_restrictProperty h))
    ((restrictedVertical W d).map f)

end Canon.NerveSection
