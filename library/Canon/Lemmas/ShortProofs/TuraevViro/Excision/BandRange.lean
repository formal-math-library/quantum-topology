/-
The maps of a band for all colours of the joined discs between the images of the cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandColours
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBijective

/-!
# The states of a banded surface from all colours of the joined discs

For colours of the discs that agree off the two joined discs, the maps of the band add up to one
map into the states of the banded surface.  When the pairs of colours glue a circle bijectively,
as the simple objects of the Drinfeld centre paired with duals do, it is a bijection between the
images of the operators of the cylinders.

## Main definitions

* `TuraevViro.Excision.IsBandGluing.bandSum`: the sum of the maps of the band.

## Main results

* `TuraevViro.Excision.IsBandGluing.bijOn_bandSum`: the images of the cylinders correspond.
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open StringNet (contractLeg extendedStateSpace)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct DirectSum

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle}
  {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}

namespace IsBandGluing

variable (hT : IsBandGluing Pl U T a b j emb cell ιD keep em) (hs : Pl.spokes ≠ [])
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {I : Type*} {Y₀ : ι₀ → Center C} {Y : I → ι₀ → Center C}
  (hY : ∀ i d, d ≠ a → d ≠ b → Y i d = Y₀ d)
  (π : ∀ i, Y i b ⊗ Y i a ⟶ 𝟙_ (Center C))

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
include hT hY in
/-- The colours of the banded surface do not see those of the joined discs. -/
theorem comp_keep_eq (i : I) : Y i ∘ j = Y₀ ∘ j :=
  funext fun c => hY i _ (hT.disc_ne c).1 (hT.disc_ne c).2

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
include hY in
/-- The colours of all 2-cells off the tube. -/
theorem colours_eq_of_ne (i : I) (f : K₀.OrdTriangle ⊕ ι₀) (ha : f ≠ Sum.inr a)
    (hb : f ≠ Sum.inr b) : U.colours (Y i) f = U.colours Y₀ f := by
  obtain f | d := f
  · rfl
  · exact congrArg some (hY i d (fun h => ha (congrArg Sum.inr h))
      fun h => hb (congrArg Sum.inr h))

open Classical in
/-- The maps of the band for a family of colours, added up. -/
def bandSum : (⨁ i, U.space k (Y i)) →ₗ[k] T.space k (Y₀ ∘ j) :=
  DirectSum.toModule k I _ fun i =>
    (eqToHom (congrArg (extendedStateSpace k C T.toMap T.orientation T.base)
      (congrArg T.colours (hT.comp_keep_eq hY i)))).hom ∘ₗ hT.bandMap k hs (Y i) r (π i)

include hY in
/-- The merging does not see the colours of the joined discs. -/
theorem mergeEquiv_comp_eqToHom (i : I) (x : T.space k (Y i ∘ j)) :
    hT.mergeEquiv k hs Y₀ r
        ((eqToHom (congrArg (extendedStateSpace k C T.toMap T.orientation T.base)
          (congrArg T.colours (hT.comp_keep_eq hY i)))).hom x) =
      (eqToHom (congrArg (extendedStateSpace k C (tubeMap U.toMap U.base hT.ne)
          (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne))
        (tubeColours_eq (colours_eq_of_ne (U := U) hY) i))).hom (hT.mergeEquiv k hs (Y i) r x) := by
  suffices key : ∀ Y₂ Y₂' (e : T.colours (Y i ∘ j) = Y₂)
      (e' : tubeColours (Sum.inr a) (Sum.inr b) (U.colours (Y i)) = Y₂') h₁ h₂ h₃,
      (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := Y₂)
          (base' := tubeBase U.toMap U.base hT.ne)
          (o' := tubeOrientation U.base U.orientation hT.ne) (Y' := Y₂') hT.isBand hs hT.isMerged
          hT.orientation_eq h₁ h₂ h₃).choose
          ((eqToHom (congrArg (extendedStateSpace k C T.toMap T.orientation T.base) e)).hom x) =
        (eqToHom (congrArg (extendedStateSpace k C (tubeMap U.toMap U.base hT.ne)
            (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)) e')).hom
          (hT.mergeEquiv k hs (Y i) r x) from
    key _ _ (congrArg T.colours (hT.comp_keep_eq hY i))
      (tubeColours_eq (colours_eq_of_ne (U := U) hY) i) (fun _ _ => rfl) (if_pos rfl)
      (hT.colours_keep Y₀)
  rintro Y₂ Y₂' rfl rfl h₁ h₂ h₃
  rfl

open Classical in
/-- The merging of the sum is the sum of the tubes. -/
theorem mergeEquiv_comp_bandSum :
    (hT.mergeEquiv k hs Y₀ r).toLinearMap ∘ₗ hT.bandSum k hs r hY π =
      tubeSum (base := U.base) k U.orientation hT.ne (fun _ => rfl) (fun _ => rfl)
        (colours_eq_of_ne (U := U) hY) π r.1 := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
  refine (congrArg (hT.mergeEquiv k hs Y₀ r)
    (DirectSum.toModule_lof (M := fun i => U.space k (Y i)) k i x)).trans ?_
  refine (hT.mergeEquiv_comp_eqToHom k hs r hY i _).trans ?_
  rw [hT.mergeEquiv_bandMap k r hs (Y i) (π i) x]
  dsimp only [tubeSum]
  refine Eq.trans ?_ (DirectSum.toModule_lof (M := fun i => extendedStateSpace k C U.toMap
    U.orientation U.base (U.colours (Y i))) k i x).symm
  rfl

open Classical in
/-- **The images of the operators of the cylinders correspond.** -/
theorem bijOn_bandSum [Finite I] (hglue : ∀ A B : C, Function.Bijective
      (tubeGlue k (fun i => Y i a) (fun i => Y i b) (fun i => (π i).f) A B)) :
    Set.BijOn (hT.bandSum k hs r hY π)
      (LinearMap.range (DirectSum.lmap fun i => U.projector k (Y i) r) :
        Set (⨁ i, U.space k (Y i)))
      (LinearMap.range (T.projector k (Y₀ ∘ j) r)) := by
  have : Finite K₀.OrdEdge := Subtype.finite
  have htube := bijOn_tubeSum (base := U.base) k U.orientation hT.ne (fun _ => rfl) (fun _ => rfl)
    (colours_eq_of_ne (U := U) hY) π r hglue
  let e := hT.mergeEquiv k hs Y₀ r
  have he : ∀ x, e (hT.bandSum k hs r hY π x) = tubeSum (base := U.base) k U.orientation hT.ne
      (fun _ => rfl) (fun _ => rfl) (colours_eq_of_ne (U := U) hY) π r.1 x :=
    LinearMap.congr_fun (hT.mergeEquiv_comp_bandSum k hs r hY π)
  have hc := LinearMap.congr_fun (hT.mergeEquiv_comp_cylinderOperator k hs Y₀ r)
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw⟩ := htube.mapsTo hx
    refine ⟨e.symm w, e.injective ((hc _).trans ?_)⟩
    exact ((congrArg _ (e.apply_symm_apply w)).trans hw).trans (he x).symm
  · exact htube.injOn hx hy (((he x).symm.trans (congrArg e hxy)).trans (he y))
  · obtain ⟨w, rfl⟩ := hz
    obtain ⟨x, hx, hxw⟩ := htube.surjOn ⟨e w, (hc w).symm⟩
    exact ⟨x, hx, e.injective ((he x).trans hxw)⟩

end IsBandGluing

end TuraevViro.Excision
