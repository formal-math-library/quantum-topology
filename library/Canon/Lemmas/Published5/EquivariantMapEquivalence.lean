/-
Equivalences between the categories of equivariant objects.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap

/-!
# Equivalences between equivariantizations

A functor that commutes with the actions of a group on two monoidal categories gives a functor
between the categories of equivariant objects.

* `Published5.isEquivalence_mapFunctor`: if the functor is an equivalence, so is the functor between
  the categories of equivariant objects.
-/

universe w v v' u u'

namespace Published5

open CategoryTheory MonoidalCategory TensorCat Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {T : GroupAction G C} {T' : GroupAction G D}
  {F : C ⥤ D} {e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g} (hγ : CompatibleWithγ F e)

/-- The functor between the categories of equivariant objects given by a fully faithful functor is
full. -/
theorem full_mapFunctor [F.Full] [F.Faithful] : (mapFunctor hγ).Full where
  map_surjective {X Y} := fun ⟨(φ : F.obj X.obj ⟶ F.obj Y.obj), hφ⟩ => by
    obtain ⟨f, rfl⟩ := F.map_surjective φ
    refine ⟨⟨f, fun g => F.map_injective ?_⟩, rfl⟩
    have h1 : (T'.F g).map (F.map f) ≫ (e g).inv.app Y.obj ≫ F.map (Y.u g).hom =
      ((e g).inv.app X.obj ≫ F.map (X.u g).hom) ≫ F.map f := hφ g
    have h2 : (T'.F g).map (F.map f) ≫ (e g).inv.app Y.obj =
      (e g).inv.app X.obj ≫ F.map ((T.F g).map f) := (e g).inv.naturality f
    rw [reassoc_of% h2, Category.assoc, cancel_epi] at h1
    rw [F.map_comp, F.map_comp, h1]

/-- An equivariant object structure on `F X` comes from one on `X`, for a fully faithful functor
`F`. -/
theorem exists_mapObj_iso [F.Full] [F.Faithful] (M : Equivariant T') {X : C} (i : F.obj X ≅ M.obj) :
    ∃ Y : Equivariant T, Nonempty (mapObj hγ Y ≅ M) := by
  let u (g : G) : (T.F g).obj X ≅ X :=
    F.preimageIso ((e g).app X ≪≫ (T'.F g).mapIso i ≪≫ M.u g ≪≫ i.symm)
  have hu (g : G) : F.map (u g).hom = (e g).hom.app X ≫ (T'.F g).map i.hom ≫ (M.u g).hom ≫ i.inv :=
    F.map_preimage _
  refine ⟨⟨X, u, fun g h => F.map_injective ?_⟩, ⟨isoMk i fun g => ?_⟩⟩
  · have h1 : F.map ((T.F g).map (u h).hom) ≫ (e g).hom.app X =
      (e g).hom.app ((T.F h).obj X) ≫ (T'.F g).map (F.map (u h).hom) :=
      (e g).hom.naturality (u h).hom
    have h2 : (T'.F g).map ((T'.F h).map i.hom) ≫ (T'.γ g h).hom.app M.obj =
      (T'.γ g h).hom.app (F.obj X) ≫ (T'.F (g * h)).map i.hom := (T'.γ g h).hom.naturality i.hom
    have h3 := hγ g h X
    have h4 := M.comm g h
    rw [F.map_comp, F.map_comp, hu, hu, reassoc_of% h1, hu, ← reassoc_of% h3, ← reassoc_of% h2,
      ← reassoc_of% h4]
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.map_comp_assoc (T'.F g) i.inv i.hom, Iso.inv_hom_id, (T'.F g).map_id,
      Category.id_comp]
  · change (T'.F g).map i.hom ≫ (M.u g).hom = ((e g).inv.app X ≫ F.map (u g).hom) ≫ i.hom
    rw [hu]
    simp

/-- The functor between the categories of equivariant objects given by an equivalence is an
equivalence. -/
theorem isEquivalence_mapFunctor [F.IsEquivalence] : (mapFunctor hγ).IsEquivalence where
  full := full_mapFunctor hγ
  essSurj := ⟨fun M => exists_mapObj_iso hγ M (F.objObjPreimageIso M.obj)⟩

end Published5
