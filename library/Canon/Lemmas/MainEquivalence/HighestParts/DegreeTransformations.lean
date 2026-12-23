import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations

/-!
# Transformations of functors on objects with degrees

Functors on a part of `ℕ × C` are compared in one degree after another.

## Main definitions and result

* `MainEquivalence.underlyingRepresentation`, `MainEquivalence.representationDegree`: the two
  components of a representation with a degree, as monoidal functors.
* `MainEquivalence.exists_natTrans_of_degrees`: transformations from their restrictions in each
  degree.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory HopfAlgebra

noncomputable section

namespace CategoryTheory.Prod

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D]

/-- The first projection of a product of monoidal categories is monoidal. -/
abbrev monoidalFst : (fst C D).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _ }

/-- The second projection of a product of monoidal categories is monoidal. -/
abbrev monoidalSnd : (snd C D).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _ }

end CategoryTheory.Prod

namespace MainEquivalence

section Representations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (ψ : H →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The representation of a representation with a degree. -/
abbrev underlyingRepresentation : (boundedRepresentations ψ).FullSubcategory ⥤ FDComod.{u, u} k H :=
  (boundedRepresentations ψ).ι ⋙ CategoryTheory.Prod.snd _ _

instance : (underlyingRepresentation ψ).Monoidal :=
  letI := CategoryTheory.Prod.monoidalSnd (Discrete ℕ) (FDComod.{u, u} k H)
  inferInstance

/-- The degree of a representation with a degree. -/
abbrev representationDegree : (boundedRepresentations ψ).FullSubcategory ⥤ Discrete ℕ :=
  (boundedRepresentations ψ).ι ⋙ CategoryTheory.Prod.fst _ _

instance : (representationDegree ψ).Monoidal :=
  letI := CategoryTheory.Prod.monoidalFst (Discrete ℕ) (FDComod.{u, u} k H)
  inferInstance

end Representations

variable {C : Type u₁} [Category.{v₁} C] (P : ObjectProperty (Discrete ℕ × C))

/-- The objects that have a given degree. -/
abbrev ofDegreeProperty (w : ℕ) : ObjectProperty C := P.inverseImage (Prod.sectR (Discrete.mk w) C)

/-- The objects that have a given degree, as objects with degrees. -/
abbrev degreeInclusion (w : ℕ) : (ofDegreeProperty P w).FullSubcategory ⥤ P.FullSubcategory :=
  P.lift ((ofDegreeProperty P w).ι ⋙ Prod.sectR (Discrete.mk w) C) fun V => V.property

variable {P} {D : Type u₂} [Category.{v₂} D] {D' : ℕ → Type u₃} [∀ w, Category.{v₃} (D' w)]
  {ρ : ∀ w, D ⥤ D' w} {S T : P.FullSubcategory ⥤ D}

/-- **Transformations from their restrictions in each degree.** Let functors `ρ w` see the maps out
of the values at objects of degree `w`. Isomorphisms after these functors come from one natural
transformation. -/
theorem exists_natTrans_of_degrees
    (hS : ∀ p Y, Function.Bijective ((ρ p.obj.1.as).map : (S.obj p ⟶ Y) → _))
    (e : ∀ w, degreeInclusion P w ⋙ S ⋙ ρ w ≅ degreeInclusion P w ⋙ T ⋙ ρ w) :
    ∃ ι : S ⟶ T, ∀ p, IsIso ((ρ p.obj.1.as).map (ι.app p)) := by
  let n (p : P.FullSubcategory) : (ρ p.obj.1.as).obj (S.obj p) ⟶ (ρ p.obj.1.as).obj (T.obj p) :=
    (e p.obj.1.as).hom.app ⟨p.obj.2, p.property⟩
  choose m hm using fun p => (hS p (T.obj p)).2 (n p)
  refine ⟨⟨m, fun {p q} f => (hS p _).1 ?_⟩, fun p => ?_⟩
  · obtain ⟨⟨⟨v⟩, V⟩, hV⟩ := p
    obtain ⟨⟨⟨w⟩, W⟩, hW⟩ := q
    obtain ⟨⟨d, f⟩⟩ := f
    obtain rfl : v = w := Discrete.eq_of_hom d
    obtain rfl : d = 𝟙 _ := Subsingleton.elim _ _
    have h := (e v).hom.naturality (ObjectProperty.homMk f :
      (⟨V, hV⟩ : (ofDegreeProperty P v).FullSubcategory) ⟶ ⟨W, hW⟩)
    refine ((ρ v).map_comp _ _).trans (Eq.trans ?_ ((ρ v).map_comp _ _).symm)
    exact (congrArg (_ ≫ ·) (hm ⟨(⟨v⟩, W), hW⟩)).trans
      (h.trans (congrArg (· ≫ _) (hm ⟨(⟨v⟩, V), hV⟩).symm))
  · rw [hm]
    exact inferInstanceAs (IsIso ((e p.obj.1.as).hom.app ⟨p.obj.2, p.property⟩))

end MainEquivalence

end
