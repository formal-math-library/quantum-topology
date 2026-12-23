import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Full subcategories with tuples

Let a category lie over the operators of the factorisation operad, with universal images and tuples.
A class of objects that contains the universal images and the tuples of its objects is a full
subcategory with the same properties, and in it the universal arrows are those of the whole.

## Main definitions and results

* `SatakeTheory.IsTupleClass P 𝒬`: such classes of objects.
* `SatakeTheory.IsTupleClass.isStronglyCocartesian_iff`: universal arrows between their objects.
* `SatakeTheory.IsTupleClass.hasTuples`: the full subcategory has tuples.
-/

universe w v₂ u₂

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒬 : ObjectProperty 𝒳}

/-- A class of objects that contains the universal images and the tuples of its objects. -/
structure IsTupleClass (P : 𝒳 ⥤ FactorisationOperad.{w}) (𝒬 : ObjectProperty 𝒳) : Prop where
  image {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {x y : 𝒳} {φ : x ⟶ y} :
    P.IsStronglyCocartesian f φ → 𝒬 x → 𝒬 y
  tuple {Y : FactorisationOperad.{w}} {y : 𝒳} {z : Fin Y.index.card → 𝒳} {π : ∀ b, y ⟶ z b} :
    P.obj y = Y → (∀ b, P.IsStronglyCocartesian (positionMap Y b) (π b)) → (∀ b, 𝒬 (z b)) → 𝒬 y

/-- An arrow of a full subcategory lifts what it lifts in the whole. -/
theorem isHomLift_ι_comp_iff {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} {x y : 𝒬.FullSubcategory}
    {φ : x ⟶ y} : (𝒬.ι ⋙ P).IsHomLift f φ ↔ P.IsHomLift f φ.hom := by
  constructor <;> intro h
  · subst_hom_lift (𝒬.ι ⋙ P) f φ
    exact .map φ.hom
  · have hx : P.obj x.obj = X := IsHomLift.domain_eq P f φ.hom
    have hy : P.obj y.obj = Y := IsHomLift.codomain_eq P f φ.hom
    exact IsHomLift.of_fac (𝒬.ι ⋙ P) f φ hx hy (IsHomLift.fac P f φ.hom)

/-- An arrow of a full subcategory is universal when it is so in the whole. -/
theorem isStronglyCocartesian_ι_comp {X Y : FactorisationOperad.{w}} {f : X ⟶ Y}
    {x y : 𝒬.FullSubcategory} {φ : x ⟶ y} (hφ : P.IsStronglyCocartesian f φ.hom) :
    (𝒬.ι ⋙ P).IsStronglyCocartesian f φ where
  toIsHomLift := isHomLift_ι_comp_iff.2 hφ.toIsHomLift
  universal_property' {z} g ψ hψ := by
    have := isHomLift_ι_comp_iff.1 hψ
    obtain ⟨χ, ⟨hχ, e⟩, hu⟩ := hφ.universal_property' g ψ.hom
    exact ⟨𝒬.homMk χ, ⟨isHomLift_ι_comp_iff.2 hχ, 𝒬.hom_ext e⟩, fun χ' ⟨h, e'⟩ =>
      𝒬.hom_ext (hu χ'.hom ⟨isHomLift_ι_comp_iff.1 h, congrArg (·.hom) e'⟩)⟩

namespace IsTupleClass

variable (h𝒬 : IsTupleClass P 𝒬)
include h𝒬

/-- **Universal arrows** of the full subcategory are those of the whole. -/
theorem isStronglyCocartesian_iff (hP : HasImages P) {X Y : FactorisationOperad.{w}} {f : X ⟶ Y}
    {x y : 𝒬.FullSubcategory} {φ : x ⟶ y} :
    (𝒬.ι ⋙ P).IsStronglyCocartesian f φ ↔ P.IsStronglyCocartesian f φ.hom := by
  refine ⟨fun hφ => ?_, isStronglyCocartesian_ι_comp⟩
  obtain ⟨y', ψ, hψ⟩ := hP f x.obj (IsHomLift.domain_eq (𝒬.ι ⋙ P) f φ)
  let ψ' : x ⟶ ⟨y', h𝒬.image hψ x.property⟩ := 𝒬.homMk ψ
  have hψ' : (𝒬.ι ⋙ P).IsStronglyCocartesian f ψ' := isStronglyCocartesian_ι_comp hψ
  let i := Functor.IsCocartesian.codomainUniqueUpToIso (𝒬.ι ⋙ P) f ψ' φ
  have hi : (𝒬.ι ⋙ P).IsHomLift (𝟙 Y) i.hom := inferInstanceAs
    ((𝒬.ι ⋙ P).IsHomLift (𝟙 Y) (Functor.IsCocartesian.map (𝒬.ι ⋙ P) f ψ' φ))
  have := isHomLift_ι_comp_iff.1 hi
  have e : ψ ≫ i.hom.hom = φ.hom :=
    congrArg (·.hom) (Functor.IsCocartesian.fac (𝒬.ι ⋙ P) f ψ' φ)
  have hi' := Functor.IsStronglyCocartesian.of_isIso P (𝟙 Y) i.hom.hom
  exact e ▸ isStronglyCocartesian_comp hψ hi' (Category.comp_id f).symm

/-- The full subcategory has universal images. -/
theorem hasImages (hP : HasImages P) : HasImages (𝒬.ι ⋙ P) := fun f x hx => by
  obtain ⟨y, φ, hφ⟩ := hP f x.obj hx
  exact ⟨⟨y, h𝒬.image hφ x.property⟩, 𝒬.homMk φ, isStronglyCocartesian_ι_comp hφ⟩

/-- **The full subcategory has tuples.** -/
theorem hasTuples (hP : HasTuples P) : HasTuples (𝒬.ι ⋙ P) where
  hasImages := h𝒬.hasImages hP.hasImages
  hasMembers {R X D F} g hD hF E m hm φ hφ := by
    obtain ⟨θ, ⟨hθ, e⟩, hu⟩ := hP.hasMembers g hD hF (fun b => (m b).hom)
      (fun b => (h𝒬.isStronglyCocartesian_iff hP.hasImages).1 (hm b)) (fun b => (φ b).hom)
      fun b => isHomLift_ι_comp_iff.1 (hφ b)
    exact ⟨𝒬.homMk θ, ⟨isHomLift_ι_comp_iff.2 hθ, fun b => 𝒬.hom_ext (e b)⟩, fun θ' ⟨h, e'⟩ =>
      𝒬.hom_ext (hu θ'.hom ⟨isHomLift_ι_comp_iff.1 h, fun b => congrArg (·.hom) (e' b)⟩)⟩
  exists_tuple Y z hz := by
    obtain ⟨y, π, hy, hπ⟩ := hP.exists_tuple Y (fun b => (z b).obj) hz
    exact ⟨⟨y, h𝒬.tuple hy hπ fun b => (z b).property⟩, fun b => 𝒬.homMk (π b), hy,
      fun b => isStronglyCocartesian_ι_comp (hπ b)⟩

end IsTupleClass

end SatakeTheory
