import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.ShortProofs.WittVertices.Extension
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The contexts on one object have the components of `BMF1C^ndeg(sVect)`

Every context on one object receives a weak equivalence from the delooping of the endomorphisms
of its unit, and a compatible braided equivalence of those endomorphisms gives one from a single
delooping to both contexts.  Hence `omega` is a bijection on connected components: no two
components of the contexts on one object have the same braided category, and every category over
`sVect` occurs.

## Main results

* `ShortProofs.HigherFusion.WittVertices.nonempty_hom_endUnit_context`: the endomorphisms of the
  unit of a delooping.
* `ShortProofs.HigherFusion.WittVertices.eqvGen_of_hom_endUnit`: compatible braided
  equivalences are seen by weak equivalences.
* `ShortProofs.HigherFusion.WittVertices.bijective_π₀_omega`: `omega` is bijective on components.
-/

universe u

open CategoryTheory Simplicial Opposite DouglasReutter HigherFusion HigherFusion.Delooping
  HigherFusion.WittContext

namespace ShortProofs.HigherFusion.WittVertices

variable {k : Type u} [Field k]

/-- A nondegenerate category maps, compatibly, to the endomorphisms of the unit of its
delooping. -/
noncomputable def toContextUnit (A : SVectNondegenerate k) :
    A ⟶ WittContext.endUnit (context A) where
  functor := word A ⋙ toEndUnit k A.carrier 0
  braided := (inferInstance : (word A ⋙ toEndUnit k A.carrier 0).Braided)
  equivalence := ⟨inferInstanceAs (word A ⋙ 𝟭 _).Additive,
    inferInstanceAs ((word A ⋙ 𝟭 _).Linear k), inferInstanceAs (word A ⋙ 𝟭 _).IsEquivalence⟩
  iso := (Functor.associator _ _ _).symm
  isMonoidal := by
    change NatTrans.IsMonoidal (Functor.associator A.embedding (word A)
      (toEndUnit k A.carrier 0)).inv
    infer_instance

/-- **The endomorphisms of the unit of a delooping are the category it was made from**: a
nondegenerate category over `sVect` has a compatible braided equivalence to them. -/
theorem nonempty_hom_endUnit_context (A : SVectNondegenerate k) :
    Nonempty (A ⟶ WittContext.endUnit (Delooping.context A)) :=
  ⟨toContextUnit A⟩

/-- Every context on one object receives a weak equivalence from the delooping of the
endomorphisms of its unit. -/
theorem nonempty_hom_from_delooping (X : WittContext.{u, u} k 0) :
    Nonempty (Delooping.context (endUnit X) ⟶ X) :=
  ⟨extendHom (𝟙 (endUnit X))⟩

/-- Contexts with endomorphisms of the units related by compatible braided equivalences are
related by weak equivalences. -/
theorem eqvGen_of_hom_endUnit {X Y : WittContext.{u, u} k 0} (f : endUnit X ⟶ endUnit Y) :
    Relation.EqvGen (fun X Y : WittContext.{u, u} k 0 => Nonempty (X ⟶ Y)) X Y :=
  .trans _ (Delooping.context (endUnit X)) _
    (.symm _ _ (.rel _ _ (nonempty_hom_from_delooping X))) (.rel _ _ ⟨extendHom f⟩)

/-- Contexts on one object are related by weak equivalences exactly when the endomorphisms of
their units are related by compatible braided equivalences. -/
theorem eqvGen_endUnit_iff {X Y : WittContext.{u, u} k 0} :
    Relation.EqvGen (fun X Y : WittContext.{u, u} k 0 => Nonempty (X ⟶ Y)) X Y ↔
      Relation.EqvGen (fun A B : SVectNondegenerate k => Nonempty (A ⟶ B))
        (endUnit X) (endUnit Y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b hab => exact .rel _ _ ⟨endUnitMap hab.some⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  · have key : ∀ {A B : SVectNondegenerate k},
        Relation.EqvGen (fun A B : SVectNondegenerate k => Nonempty (A ⟶ B)) A B →
          Relation.EqvGen (fun X Y : WittContext.{u, u} k 0 => Nonempty (X ⟶ Y))
            (Delooping.context A) (Delooping.context B) := by
      intro A B h
      induction h with
      | rel a b hab =>
        exact .rel _ _ ⟨extendHom (hab.some ≫ toContextUnit b)⟩
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
    exact .trans _ _ _ (.symm _ _ (.rel _ _ (nonempty_hom_from_delooping X)))
      (.trans _ _ _ (key h) (.rel _ _ (nonempty_hom_from_delooping Y)))

/-- Vertices of the nerve of a category are in one component exactly when their objects are
joined by a zigzag of morphisms. -/
theorem π₀_nerve_mk_eq_iff {C : Type*} [Category C] (x y : (nerve C) _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔
      Relation.EqvGen (fun a b : C => Nonempty (a ⟶ b)) (x.obj 0) (y.obj 0) := by
  rw [SSet.π₀.mk_eq_mk_iff]
  constructor
  · intro h
    induction h with
    | rel a b hab => exact .rel _ _ ⟨nerve.homEquiv hab.some⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  · have hv : ∀ z : (nerve C) _⦋0⦌, ∃ X : C, z = ComposableArrows.mk₀ X ∧ z.obj 0 = X :=
      fun z => ⟨z.obj 0, ComposableArrows.ext₀ rfl, rfl⟩
    intro h
    obtain ⟨X, rfl, hX⟩ := hv x
    obtain ⟨Y, rfl, hY⟩ := hv y
    rw [hX, hY] at h
    clear hX hY
    induction h with
    | rel a b hab => exact .rel _ _ ⟨nerve.homEquiv.symm hab.some⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

variable (k)

/-- The map `omega` from the contexts on one object to `BMF1C^ndeg(sVect)` is bijective on
connected components. -/
theorem bijective_π₀_omega : Function.Bijective (SSet.mapπ₀ (omega k).hom) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨x, rfl⟩ := p.mk_surjective
    obtain ⟨y, rfl⟩ := q.mk_surjective
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    exact (π₀_nerve_mk_eq_iff _ _).2
      (eqvGen_endUnit_iff.2 ((π₀_nerve_mk_eq_iff _ _).1 h))
  · obtain ⟨y, rfl⟩ := q.mk_surjective
    refine ⟨SSet.π₀.mk (ComposableArrows.mk₀ (Delooping.context (y.obj 0))), ?_⟩
    exact (SSet.mapπ₀_mk _ _).trans ((π₀_nerve_mk_eq_iff _ _).2
      (.symm _ _ (.rel _ _ ⟨toContextUnit (y.obj 0)⟩)))

end ShortProofs.HigherFusion.WittVertices
