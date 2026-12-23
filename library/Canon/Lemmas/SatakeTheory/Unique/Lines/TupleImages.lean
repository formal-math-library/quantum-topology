import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues

/-!
# Universal images of tuples

In a category over the operators in which objects over a tuple of colours are tuples of objects, an
operation takes a tuple of objects to its universal image, unique up to isomorphism.  The image
under a composite is the image of the images.

See more: Lurie, *Higher algebra*, Section 2.1.2.

## Main definitions and results

* `SatakeTheory.IsImage P g A y`: the object `y` is the image of the tuple `A` under `g`.
* `SatakeTheory.IsImage.exists_retract`, `SatakeTheory.IsImage.exists_iso`: images of retracts and of
  isomorphic tuples.
* `SatakeTheory.IsImage.comp`, `SatakeTheory.IsImage.of_comp`: images of images.
-/

universe w v u

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{w})

/-- An object is the universal image of a tuple of objects under an operation. -/
def IsImage {S T : FactorisationOperad.{w}} (g : S ⟶ T) (A : Fin S.index.card → 𝒳) (y : 𝒳) : Prop :=
  ∃ (x : 𝒳) (π : ∀ a, x ⟶ A a) (φ : x ⟶ y),
    (∀ a, P.IsStronglyCocartesian (positionMap S a) (π a)) ∧ P.IsStronglyCocartesian g φ

variable {P} {S T U : FactorisationOperad.{w}} {f : S ⟶ T} {A A' : Fin S.index.card → 𝒳} {y y' : 𝒳}

/-- The members of a tuple lie over its colours. -/
theorem IsImage.obj_eq (h : IsImage P f A y) (a : Fin S.index.card) :
    P.obj (A a) = single (S.colour a) := by
  obtain ⟨x, π, φ, hπ, -⟩ := h
  exact IsHomLift.codomain_eq P (positionMap S a) (π a)

/-- A composite of arrows over an identity lies over it. -/
theorem isHomLift_id_comp {x y z : 𝒳} {i : x ⟶ y} {j : y ⟶ z} (hi : P.IsHomLift (𝟙 S) i)
    (hj : P.IsHomLift (𝟙 S) j) : P.IsHomLift (𝟙 S) (i ≫ j) :=
  isHomLift_comp hi hj (Category.comp_id _).symm

/-- Images of tuples are images of isomorphic tuples, up to isomorphism. -/
theorem IsImage.congr (h : IsImage P f A y) (e : ∀ a, A a ≅ A' a)
    (he : ∀ a, P.IsHomLift (𝟙 (single (S.colour a))) (e a).hom) (i : y ≅ y')
    (hi : P.IsHomLift (𝟙 T) i.hom) : IsImage P f A' y' := by
  obtain ⟨x, π, φ, hπ, hφ⟩ := h
  refine ⟨x, fun a => π a ≫ (e a).hom, φ ≫ i.hom, fun a => ?_, ?_⟩
  · have := he a
    exact isStronglyCocartesian_comp (hπ a) inferInstance (Category.comp_id _).symm
  · exact isStronglyCocartesian_comp hφ inferInstance (Category.comp_id _).symm

variable (hP : HasTuples P)

include hP

/-- Arrows to a tuple are equal when their members are. -/
theorem HasTuples.hom_ext {x y : 𝒳} {B : Fin T.index.card → 𝒳} {ρ : ∀ b, y ⟶ B b}
    (hρ : ∀ b, P.IsStronglyCocartesian (positionMap T b) (ρ b)) {φ ψ : x ⟶ y}
    (hφ : P.IsHomLift f φ) (hψ : P.IsHomLift f ψ) (h : ∀ b, φ ≫ ρ b = ψ ≫ ρ b) : φ = ψ :=
  (hP.hasMembers f (IsHomLift.domain_eq P f φ) (IsHomLift.codomain_eq P f φ) ρ hρ
    (fun b => ψ ≫ ρ b) fun _ => inferInstance).unique ⟨hφ, h⟩ ⟨hψ, fun _ => rfl⟩

/-- Arrows between the members of tuples are those of an arrow of tuples. -/
theorem HasTuples.exists_map {x x' : 𝒳} {π : ∀ a, x ⟶ A a} {π' : ∀ a, x' ⟶ A' a}
    (hx : P.obj x = S) (hx' : P.obj x' = S)
    (hπ : ∀ a, P.IsStronglyCocartesian (positionMap S a) (π a))
    (hπ' : ∀ a, P.IsStronglyCocartesian (positionMap S a) (π' a)) (i : ∀ a, A a ⟶ A' a)
    (hi : ∀ a, P.IsHomLift (𝟙 (single (S.colour a))) (i a)) :
    ∃ s : x ⟶ x', P.IsHomLift (𝟙 S) s ∧ ∀ a, s ≫ π' a = π a ≫ i a :=
  (hP.hasMembers (𝟙 S) hx hx' π' hπ' (fun a => π a ≫ i a) fun a =>
    isHomLift_comp (hπ a).toIsHomLift (hi a)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).exists

/-- **Arrows of tuples give arrows of their images**, and inverse arrows inverse ones. -/
theorem IsImage.exists_maps (h : IsImage P f A y) (h' : IsImage P f A' y') {i : ∀ a, A a ⟶ A' a}
    {r : ∀ a, A' a ⟶ A a} (hi : ∀ a, P.IsHomLift (𝟙 (single (S.colour a))) (i a))
    (hr : ∀ a, P.IsHomLift (𝟙 (single (S.colour a))) (r a)) :
    ∃ (i' : y ⟶ y') (r' : y' ⟶ y), P.IsHomLift (𝟙 T) i' ∧ P.IsHomLift (𝟙 T) r' ∧
      ((∀ a, i a ≫ r a = 𝟙 (A a)) → i' ≫ r' = 𝟙 y) ∧
        ((∀ a, r a ≫ i a = 𝟙 (A' a)) → r' ≫ i' = 𝟙 y') := by
  obtain ⟨x, π, φ, hπ, hφ⟩ := h
  obtain ⟨x', π', φ', hπ', hφ'⟩ := h'
  have hx := IsHomLift.domain_eq P f φ
  have hx' := IsHomLift.domain_eq P f φ'
  obtain ⟨s, hs, hsπ⟩ := hP.exists_map hx hx' hπ hπ' i hi
  obtain ⟨t, ht, htπ⟩ := hP.exists_map hx' hx hπ' hπ r hr
  obtain ⟨i', hi', hφi⟩ := exists_fac hφ (isHomLift_comp hs hφ'.toIsHomLift rfl)
    ((Category.id_comp f).trans (Category.comp_id f).symm)
  obtain ⟨r', hr', hφr⟩ := exists_fac hφ' (isHomLift_comp ht hφ.toIsHomLift rfl)
    ((Category.id_comp f).trans (Category.comp_id f).symm)
  refine ⟨i', r', hi', hr', fun hir => ?_, fun hri => ?_⟩
  · have hst : s ≫ t = 𝟙 x := hP.hom_ext hπ (isHomLift_id_comp hs ht) (IsHomLift.id hx) fun a => by
      rw [Category.assoc, htπ, reassoc_of% hsπ, hir, Category.comp_id, Category.id_comp]
    exact eq_of_fac hφ (isHomLift_id_comp hi' hr') (IsHomLift.id (IsHomLift.codomain_eq P f φ))
      (by rw [reassoc_of% hφi, hφr, reassoc_of% hst, Category.comp_id])
  · have hts : t ≫ s = 𝟙 x' := hP.hom_ext hπ' (isHomLift_id_comp ht hs) (IsHomLift.id hx')
      fun a => by rw [Category.assoc, hsπ, reassoc_of% htπ, hri, Category.comp_id, Category.id_comp]
    exact eq_of_fac hφ' (isHomLift_id_comp hr' hi') (IsHomLift.id (IsHomLift.codomain_eq P f φ'))
      (by rw [reassoc_of% hφr, hφi, reassoc_of% hts, Category.comp_id])

/-- **Images are unique.** -/
theorem IsImage.exists_iso (h : IsImage P f A y) (h' : IsImage P f A' y') (e : ∀ a, A a ≅ A' a)
    (he : ∀ a, P.IsHomLift (𝟙 (single (S.colour a))) (e a).hom) :
    ∃ i : y ≅ y', P.IsHomLift (𝟙 T) i.hom := by
  obtain ⟨i, r, hi, -, hir, hri⟩ := h.exists_maps hP h' he (r := fun a => (e a).inv)
    fun a => have := he a
      IsHomLift.lift_id_inv P (single (S.colour a)) (e a)
  exact ⟨⟨i, r, hir fun a => (e a).hom_inv_id, hri fun a => (e a).inv_hom_id⟩, hi⟩

/-- The image of a tuple may be taken from any object with these members. -/
theorem IsImage.exists_arrow (h : IsImage P f A y) {x : 𝒳} {π : ∀ a, x ⟶ A a} (hx : P.obj x = S)
    (hπ : ∀ a, P.IsStronglyCocartesian (positionMap S a) (π a)) :
    ∃ φ : x ⟶ y, P.IsStronglyCocartesian f φ := by
  obtain ⟨z, φ, hφ⟩ := hP.hasImages f x hx
  obtain ⟨i, hi⟩ := IsImage.exists_iso hP ⟨x, π, φ, hπ, hφ⟩ h (fun a => Iso.refl (A a))
    fun a => IsHomLift.id (h.obj_eq a)
  exact ⟨φ ≫ i.hom, isStronglyCocartesian_comp hφ inferInstance (Category.comp_id _).symm⟩

/-- Tuples have images. -/
theorem HasTuples.exists_isImage (f : S ⟶ T) (A : Fin S.index.card → 𝒳)
    (hA : ∀ a, P.obj (A a) = single (S.colour a)) : ∃ y, IsImage P f A y := by
  obtain ⟨x, π, hx, hπ⟩ := hP.exists_tuple S A hA
  obtain ⟨y, φ, hφ⟩ := hP.hasImages f x hx
  exact ⟨y, x, π, φ, hπ, hφ⟩

variable {B : Fin T.index.card → 𝒳} {g : T ⟶ U}

/-- **Images of images are images.** -/
theorem IsImage.comp (hA : ∀ a, P.obj (A a) = single (S.colour a))
    (h : ∀ b, IsImage P (f ≫ positionMap T b) A (B b)) (h' : IsImage P g B y) :
    IsImage P (f ≫ g) A y := by
  obtain ⟨x, π, hx, hπ⟩ := hP.exists_tuple S A hA
  obtain ⟨z, ρ, φ, hρ, hφ⟩ := h'
  choose ψ hψ using fun b => (h b).exists_arrow hP hx hπ
  obtain ⟨i, ⟨hi, hiψ⟩, -⟩ := hP.hasMembers f hx (IsHomLift.domain_eq P g φ) ρ hρ ψ
    fun b => (hψ b).toIsHomLift
  have := hP.isStronglyCocartesian_of_members hρ hi fun b => hiψ b ▸ hψ b
  exact ⟨x, π, i ≫ φ, hπ, inferInstance⟩

/-- The image under a composite is that of the images. -/
theorem IsImage.of_comp (h : ∀ b, IsImage P (f ≫ positionMap T b) A (B b))
    (h' : IsImage P (f ≫ g) A y) : IsImage P g B y := by
  obtain ⟨x, π, φ, hπ, hφ⟩ := h'
  have hx := IsHomLift.domain_eq P (f ≫ g) φ
  choose ψ hψ using fun b => (h b).exists_arrow hP hx hπ
  obtain ⟨z, ρ, hz, hρ⟩ := hP.exists_tuple T B fun b =>
    IsHomLift.codomain_eq P (f ≫ positionMap T b) (ψ b)
  obtain ⟨i, ⟨hi, hiψ⟩, -⟩ := hP.hasMembers f hx hz ρ hρ ψ fun b => (hψ b).toIsHomLift
  have hi' := hP.isStronglyCocartesian_of_members hρ hi fun b => hiψ b ▸ hψ b
  obtain ⟨χ, hχ, rfl⟩ := exists_fac hi' hφ.toIsHomLift rfl
  exact ⟨z, ρ, χ, hρ, isStronglyCocartesian_of_fac hi' hχ hφ rfl⟩

end SatakeTheory
