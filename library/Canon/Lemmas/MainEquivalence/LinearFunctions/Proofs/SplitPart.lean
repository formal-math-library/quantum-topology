import Canon.Lemmas.MainEquivalence.AffineQuotient.Couniversal
import Canon.Lemmas.MainEquivalence.CompactValues.Telescope
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.SectionTelescope

/-!
# Functions on the part where a section of a vector bundle splits

Let `κ` be a section of a vector bundle on `Z`, and `g` the inclusion of the open part where it
splits.  If the terms of a telescope along `κ` are trivial there, compatibly with the steps, then
the telescope represents the functions on the open part.

## Main results

* `MainEquivalence.exists_isIso_of_telescope`: telescopes of objects that are compatibly isomorphic
  to one object.
* `MainEquivalence.exists_telescope_splitPart`: functions where a section splits, as a telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne Pretriangulated Triangulated.CompactThick
  SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open CategoryTheory.Triangulated.CompactLocalizing (exists_triangle_oneSubShift_const)

namespace MainEquivalence

/-- **The telescope of objects that are compatibly isomorphic to one object** is this object. -/
theorem exists_isIso_of_telescope {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproducts.{u} C] {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)} {T X : C} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} W s) a b ∈ distTriang C) {f : ∀ n, W n ⟶ X}
    [∀ n, IsIso (f n)] (hf : ∀ n, s n ≫ f (n + 1) = f n) : ∃ β : T ⟶ X, IsIso β ∧
      ∀ n, Sigma.ι (fun n : ULift.{u} ℕ => W n.down) ⟨n⟩ ≫ a ≫ β = f n := by
  obtain ⟨δ, hδ⟩ := exists_triangle_oneSubShift_const.{u} X
  let σ : (∐ fun n : ULift.{u} ℕ => W n.down) ≅ ∐ fun _ : ULift.{u} ℕ => X :=
    Sigma.mapIso fun n => asIso (f n.down)
  have hσ (n : ULift.{u} ℕ) : Sigma.ι (fun n : ULift.{u} ℕ => W n.down) n ≫ σ.hom =
      f n.down ≫ Sigma.ι (fun _ : ULift.{u} ℕ => X) n :=
    Sigma.ι_map (fun n : ULift.{u} ℕ => f n.down) n
  have h₁ : telescopeMap.{u} W s ≫ σ.hom = σ.hom ≫ telescopeMap.{u} (fun _ => X) fun _ => 𝟙 X := by
    refine Sigma.hom_ext _ _ fun n => ?_
    rw [reassoc_of% hσ, telescopeMap, telescopeMap, Sigma.ι_desc_assoc, Sigma.ι_desc,
      Preadditive.sub_comp, Preadditive.comp_sub, hσ, Category.assoc, hσ, reassoc_of% hf,
      Category.id_comp]
  obtain ⟨β, h₂, h₃⟩ : ∃ β : T ⟶ X, a ≫ β = σ.hom ≫ Sigma.desc (fun _ => 𝟙 X) ∧
      b ≫ (shiftFunctor C (1 : ℤ)).map σ.hom = β ≫ δ :=
    complete_distinguished_triangle_morphism _ _ hT hδ σ.hom σ.hom h₁
  let φ : Triangle.mk (telescopeMap.{u} W s) a b ⟶ Triangle.mk _ _ δ :=
    ⟨σ.hom, σ.hom, β, h₁, h₂, h₃⟩
  refine ⟨β, isIso₃_of_isIso₁₂ φ hT hδ σ.isIso_hom σ.isIso_hom, fun n => ?_⟩
  rw [h₂, reassoc_of% hσ, Sigma.ι_desc, Category.comp_id]

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Functions on the part where a section of a vector bundle splits** are the telescope along this
section of sheaves that are trivial there, with their values. -/
theorem exists_telescope_splitPart {Z B : Prestack k} {E : ColoursQCoh hm Z}
    (hE : toSkeleton E ∈ bundleClasses Z) {κ : 𝟙_ _ ⟶ E} {S : Set (Z.points _⦋0⦌)}
    (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
    (hκ : ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ))
    {t : B ⟶ subprestack Z hS} (ht : InfinityCat.IsEquivalence (Hom.points t)) {g : B ⟶ Z}
    (hg : t ≫ subprestackMap Z hS = g) {W : ℕ → ColoursQCoh hm Z} {p : ∀ m, E ⊗ W m ⟶ W (m + 1)}
    {ψ : ∀ m, (pullbackColourMap hm g).obj (W m) ⟶ 𝟙_ _} [∀ m, IsIso (ψ m)]
    (hψ : ∀ m, (pullbackColourMap hm g).map ((λ_ (W m)).inv ≫ κ ▷ W m ≫ p m) ≫ ψ (m + 1) = ψ m) :
    ∃ (T : ColoursQCoh hm Z) (a : _ ⟶ T) (b : T ⟶ _) (β : (pullbackColourMap hm g).obj T ⟶ 𝟙_ _),
      IsIso β ∧ Triangle.mk (telescopeMap.{u} W fun m => (λ_ (W m)).inv ≫ κ ▷ W m ≫ p m) a b ∈
        distTriang (ColoursQCoh hm Z) ∧
      (∀ N, Function.Bijective fun φ : N ⟶ T => (pullbackColourMap hm g).map φ ≫ β) ∧
      ∀ m, (pullbackColourMap hm g).map (Sigma.ι (fun m : ULift.{u} ℕ => W m.down) ⟨m⟩ ≫ a) ≫ β =
        ψ m := by
  subst hg
  let G := pullbackColourMap hm (t ≫ subprestackMap Z hS)
  have := Tori.preservesCoproducts_pullbackColourMap (t ≫ subprestackMap Z hS) (hq := hm)
    (ULift.{u} ℕ)
  have := isEquivalence_pullbackColourMap hm t ht
  obtain ⟨T, a, b, hT⟩ := distinguished_cocone_triangle
    (telescopeMap.{u} W fun m => (λ_ (W m)).inv ≫ κ ▷ W m ≫ p m)
  obtain ⟨β, hβ, hv⟩ := exists_isIso_of_telescope (map_telescope_distinguished G hT) hψ
  refine ⟨T, a, b, β, hβ, hT, fun N => (asIso β).homToEquiv.bijective.comp
    (bijective_map_of_comp_equivalence (pullbackColourMapComp hm t (subprestackMap Z hS))
      (bijective_map_of_telescope hE κ hS hκ p hT) N), fun m => ?_⟩
  rw [← hv, PreservesCoproduct.inv_hom, Category.assoc, ι_comp_sigmaComparison_assoc, G.map_comp,
    Category.assoc]

end MainEquivalence

end
