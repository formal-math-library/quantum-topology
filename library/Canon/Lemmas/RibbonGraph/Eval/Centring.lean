/-
Every object of the category of ribbon diagrams over the square is isomorphic to a centred
object, and the category is equivalent to its full subcategory of centred objects.
-/
import Canon.Lemmas.RibbonGraph.BraidedStructure
import Canon.Lemmas.RibbonGraph.Eval.Flat
import Canon.Lemmas.TensorCat.Functor

/-!
# Centrings of objects

A *centring* of an object of the category of ribbon diagrams over the square is a centred
object with the same list of colours and directions together with an isomorphism from the
object. Every object has a centring, and a flat object has the centring given by its slide to
the centre line. The chosen centrings make the inclusion of the centred objects an equivalence
of categories, with a braided monoidal, linear inverse.

## Main definitions and results

* `RibbonGraphB.RibbonCat.Centring`: the centrings of an object.
* `RibbonGraphB.RibbonCat.nonempty_centring`: every object has a centring.
* `RibbonGraphB.RibbonCat.flatCentring`: the centring of a flat object by its slide.
* `RibbonGraphB.RibbonCat.centring`: the chosen centring: the slide for a flat object.
* `RibbonGraphB.RibbonCat.centringFunctor`: the functor to the centred objects.
* `RibbonGraphB.RibbonCat.centredEquivalence`: the equivalence between the centred objects and
  all objects.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object without its first point, in their order. -/
theorem Boundary.pointList_erase {A : Boundary C} {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {l : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)} (h : A.pointList = a₀ :: l) :
    (A.erase a₀).pointList = l := by
  have hp := A.pairwise_pointList
  rw [h, List.pairwise_cons] at hp
  refine (Boundary.eq_pointList _ hp.2 fun a => ?_).symm
  constructor
  · intro ha
    refine ⟨A.mem_pointList.1 (by rw [h]; exact List.mem_cons_of_mem _ ha), ?_⟩
    rintro rfl
    exact Boundary.Before.irrefl _ (hp.1 _ ha)
  · rintro ⟨ha, hne⟩
    have ha' := A.mem_pointList.2 ha
    rw [h] at ha'
    exact (List.mem_cons.1 ha').resolve_left hne

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- A centring of an object `A` of the category of ribbon diagrams over the square: a centred
object, which has the list of colours, or duals of colours, of `A`, and an isomorphism from `A`
to it. -/
structure Centring (A : RibbonCat k C) where
  /-- The centred object. -/
  obj : RibbonCat k C
  /-- It is centred. -/
  centred : Boundary.IsCentred obj
  /-- The isomorphism from the object to the centred object. -/
  iso : A ≅ obj
  /-- The centred object has the list of colours, or duals of colours, of the object. -/
  points : (Boundary.pointList obj).map Boundary.ptObj =
    (Boundary.pointList A).map Boundary.ptObj

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

/-- **Every object has a centring**: it is isomorphic to a centred object with the same list
of colours and directions. -/
theorem nonempty_centring (A : RibbonCat k C) : Nonempty (Centring k A) := by
  suffices h : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) (A : RibbonCat k C),
      Boundary.pointList A = l → Nonempty (Centring k A) from h _ A rfl
  intro l
  induction l with
  | nil =>
    intro A hA
    have hc : Boundary.IsCentred A := fun a ha => by
      have h := (Boundary.mem_pointList A).2 ha
      rw [hA] at h
      exact absurd h List.not_mem_nil
    exact ⟨⟨A, hc, Iso.refl _, rfl⟩⟩
  | cons a₀ l ih =>
    intro A hA
    have hp := Boundary.pairwise_pointList A
    rw [hA, List.pairwise_cons] at hp
    have ha₀ : a₀ ∈ Boundary.pts A :=
      (Boundary.mem_pointList A).1 (by rw [hA]; exact List.mem_cons_self)
    have hmin : ∀ b ∈ Boundary.pts A, a₀.1.2 ≤ b.1.2 := by
      intro b hb
      have hb' := (Boundary.mem_pointList A).2 hb
      rw [hA] at hb'
      rcases List.mem_cons.1 hb' with rfl | hb''
      · exact le_rfl
      · rcases hp.1 b hb'' with h | ⟨h, -⟩
        · exact h.le
        · exact h.le
    have hP : (Boundary.point (1 / 2, 1 / 2) half_mem_openSquare a₀.2.2.1 a₀.2.2.2).pts =
        {((1 / 2, 1 / 2), (1, 0), a₀.2.2.1, a₀.2.2.2)} := rfl
    obtain ⟨f, g, hfg, hgf⟩ := exists_iso_point_tensor_erase k A ha₀ hmin hP
    obtain ⟨c⟩ := ih (Boundary.erase A a₀) (Boundary.pointList_erase hA)
    have key : ∀ P B B' : RibbonCat k C, (B ≅ B') → Nonempty (P ⊗ B ≅ P ⊗ B') :=
      fun P _ _ i => ⟨whiskerLeftIso P i⟩
    obtain ⟨j⟩ := key (Boundary.point (1 / 2, 1 / 2) half_mem_openSquare a₀.2.2.1 a₀.2.2.2)
      (Boundary.erase A a₀) c.obj c.iso
    refine ⟨⟨(Boundary.point (1 / 2, 1 / 2) half_mem_openSquare a₀.2.2.1 a₀.2.2.2).tensor c.obj,
      (Boundary.isCentred_of_pts_eq_singleton hP).tensor c.centred,
      (⟨f, g, hfg, hgf⟩ : A ≅ _) ≪≫ j, ?_⟩⟩
    have h1 := Boundary.map_ptObj_pointList_tensor
      (Boundary.point (1 / 2, 1 / 2) half_mem_openSquare a₀.2.2.1 a₀.2.2.2) c.obj
    rw [c.points, Boundary.pointList_erase hA, Boundary.pointList_of_pts_eq_singleton hP] at h1
    rw [hA]
    exact h1

/-- The centring of a flat object by its slide to the centre line. -/
def flatCentring {A : RibbonCat k C} {x : ℝ} (h : Boundary.IsFlat A x) : Centring k A where
  obj := h.centre
  centred := h.isCentred_centre
  iso := ⟨centreHom k h, centreInvHom k h, stackHom_centreHom_centreInvHom k h,
    stackHom_centreInvHom_centreHom k h⟩
  points := h.map_ptObj_pointList_centre

/-- The centring of a flat object by its slide does not depend on how its depth is given. -/
theorem flatCentring_congr {A : RibbonCat k C} {x x' : ℝ} (h : Boundary.IsFlat A x)
    (h' : Boundary.IsFlat A x') (e : x = x') : flatCentring k h = flatCentring k h' := by
  subst e
  rfl

open Classical in
/-- **The chosen centring of an object**: the slide to the centre line for an object that is
flat at some depth, and some centring otherwise. -/
def centring (A : RibbonCat k C) : Centring k A :=
  if h : ∃ x, Boundary.IsFlat A x then flatCentring k h.choose_spec
  else (nonempty_centring k A).some

/-- The chosen centring of a flat object with a point is its slide to the centre line. -/
theorem centring_eq_flatCentring {A : RibbonCat k C} {x : ℝ} (h : Boundary.IsFlat A x)
    (hne : (Boundary.pts A).Nonempty) : centring k A = flatCentring k h := by
  have hex : ∃ x, Boundary.IsFlat A x := ⟨x, h⟩
  rw [centring, dif_pos hex]
  exact flatCentring_congr k _ h (hex.choose_spec.eq_of_nonempty h hne)

end RibbonCat

namespace RibbonCat

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

/-- **The centring functor**: it sends an object of the category of ribbon diagrams over the
square to its chosen centred object, and a morphism to its conjugate by the chosen
isomorphisms. -/
def centringFunctor : RibbonCat k C ⥤ (centred k C).FullSubcategory where
  obj A := ⟨(centring k A).obj, (centring k A).centred⟩
  map {A B} f := ObjectProperty.homMk ((centring k A).iso.inv ≫ f ≫ (centring k B).iso.hom)
  map_id A := ObjectProperty.hom_ext _ (by simp)
  map_comp f g := ObjectProperty.hom_ext _ (by simp)

/-- **The centred objects are equivalent to all objects**: the inclusion of the full
subcategory of centred objects into the category of ribbon diagrams over the square is an
equivalence, with the centring functor as inverse. -/
def centredEquivalence : (centred k C).FullSubcategory ≌ RibbonCat k C where
  functor := (centred k C).ι
  inverse := centringFunctor k C
  unitIso := NatIso.ofComponents (fun A => (centred k C).isoMk (centring k A.obj).iso)
    (fun {A B} f => ObjectProperty.hom_ext _ (by
      show f.hom ≫ (centring k B.obj).iso.hom = (centring k A.obj).iso.hom ≫
        (centring k A.obj).iso.inv ≫ f.hom ≫ (centring k B.obj).iso.hom
      rw [Iso.hom_inv_id_assoc]))
  counitIso := NatIso.ofComponents (fun A => (centring k A).iso.symm)
    (fun {A B} f => by
      show ((centring k A).iso.inv ≫ f ≫ (centring k B).iso.hom) ≫ (centring k B).iso.inv =
        (centring k A).iso.inv ≫ f
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  functor_unitIso_comp A := (centring k A.obj).iso.hom_inv_id

/-- The inclusion of the centred objects, the functor of `centredEquivalence k C`, is a braided
monoidal functor. -/
instance : (centredEquivalence k C).functor.Braided :=
  inferInstanceAs ((centred k C).ι.Braided)

/-- The centring functor is a braided monoidal functor. -/
@[instance_reducible]
def centringFunctorBraided : (centringFunctor k C).Braided :=
  TensorCat.inverseBraided (centredEquivalence k C)

/-- The centring functor is full. -/
instance centringFunctor_full : (centringFunctor k C).Full :=
  inferInstanceAs (centredEquivalence k C).inverse.Full

/-- The centring functor is additive. -/
instance centringFunctor_additive : (centringFunctor k C).Additive where
  map_add {A B f g} := ObjectProperty.hom_ext _ (by
    show (centring k A).iso.inv ≫ (f + g) ≫ (centring k B).iso.hom =
      (centring k A).iso.inv ≫ f ≫ (centring k B).iso.hom +
        (centring k A).iso.inv ≫ g ≫ (centring k B).iso.hom
    rw [Preadditive.add_comp, Preadditive.comp_add])

/-- The centring functor is linear. -/
instance centringFunctor_linear : (centringFunctor k C).Linear k where
  map_smul {A B} f r := ObjectProperty.hom_ext _ (by
    show (centring k A).iso.inv ≫ (r • f) ≫ (centring k B).iso.hom =
      r • ((centring k A).iso.inv ≫ f ≫ (centring k B).iso.hom)
    rw [Linear.smul_comp, Linear.comp_smul])

end RibbonCat

end RibbonGraphB

end
