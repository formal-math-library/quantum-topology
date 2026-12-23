import Canon.Lemmas.CategoryTheory.LocalObjectRetract
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.ClopenCrystals

/-!
# Crystals on an open and closed part extend by zero

If a part of a prestack in groupoids and its complement are both cut out, then every crystal on the
part extends to one on the prestack with the same maps in both directions.

## Main results

* `SatakeTheory.Transforms.exists_isLocalObject`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (qcohHo sheafPullback)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory.Kashiwara (CutOut)
open LanglandsSpectral (colourPullback toSheafColours sheafTensor
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}

/-- **Crystals extend by zero** from an open and closed part. -/
theorem exists_isLocalObject {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {O : Set P.obj}
    (hff : ∀ a b, Function.Bijective (D.map : (a ⟶ b) → _))
    (hS : CutOut P (Set.range D.obj) O) (hO : CutOut P O (Set.range D.obj)) (N : Crystals P) :
    ∃ K : Crystals P, (Crystals.pull D).IsLocalObject K ∧
      Nonempty ((Crystals.pull D).obj K ≅ (Crystals.pull D).obj N) := by
  have hP : (toSheafColours P.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor P.deRham)
  have hE : (toSheafColours E.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor E.deRham)
  let i := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap D))
  have hD := coversLocus_range D
  let N₀ : qcohHo.obj (.op P.deRham) := (toSheafColours P.deRham).objPreimage N
  obtain ⟨K₀, hK₀, ⟨j⟩⟩ := hD.exists_hoPullback_iso (fun a b _ => hff a b) hS
    ((sheafPullback (deRhamMap D)).obj N₀)
  let K₁ : qcohHo.obj (.op P.deRham) := K₀
  have h₁ (J : qcohHo.obj (.op P.deRham)) :
      Function.Bijective ((sheafPullback (deRhamMap D)).map : (J ⟶ K₁) → _) :=
    hD.bijective_hoPullback_map_of_clopen (fun a b _ => hff a b) hS hO hK₀ J
  have h₂ (J : qcohHo.obj (.op P.deRham)) :
      Function.Bijective ((sheafPullback (deRhamMap D)).map : (K₁ ⟶ J) → _) :=
    hD.bijective_hoPullback_map (fun a b _ => hff a b) hS hK₀
  refine ⟨(toSheafColours P.deRham).obj K₁, fun J => ⟨?_, ?_⟩, ⟨?_⟩⟩
  · exact bijective_map_of_square (F := toSheafColours P.deRham) (F' := toSheafColours E.deRham) i
      (h₁ _) ((toSheafColours P.deRham).objObjPreimageIso J).symm (Iso.refl _)
  · exact bijective_map_of_square (F := toSheafColours P.deRham) (F' := toSheafColours E.deRham) i
      (h₂ _) (Iso.refl _) ((toSheafColours P.deRham).objObjPreimageIso J).symm
  · exact i.app K₁ ≪≫ (toSheafColours E.deRham).mapIso j ≪≫ (i.app N₀).symm ≪≫
      (colourPullback (deRhamMap D)).mapIso ((toSheafColours P.deRham).objObjPreimageIso N)

end SatakeTheory.Transforms
