import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SatakeTheory.Tori.Mates.Idempotents

/-!
# Idempotent actions that preserve small colimits

Let an endofunctor of a stable infinity-category preserve small colimits and take each object to an
isomorphic one.  If on the homotopy category it is its own square, in an associative way, then it is
an equivalence there.

See more: Lurie, *Higher algebra*, Section 4.8.2.

## Main results

* `SatakeTheory.isEquivalence_of_preservesSmallColimits`
-/

universe w u v₁ u₁

open CategoryTheory Limits Pretriangulated SSet InfinityCat InfinityFoundations
open InfinityCat.SegalFibration (mapHo)

namespace SatakeTheory

variable {B : SSet.{u}} {b : B ⟶ B}

/-- **Idempotent actions that preserve small colimits** and keep each object are equivalences. -/
theorem isEquivalence_of_preservesSmallColimits [UnivLE.{w, u}] (hB : IsStableCategory B)
    (hB' : IsCocomplete.{w} B) (hb : SSet.PreservesSmallColimits.{w} b)
    (h : ∀ x, Nonempty ((mapHo b).obj x ≅ x)) {C : Type u₁} [Category.{v₁} C]
    (Θ : ((truncation 2).obj B).HomotopyCategory ⥤ C) [Θ.IsEquivalence] {E : C ⥤ C}
    (i : mapHo b ⋙ Θ ≅ Θ ⋙ E) (μ : E ⋙ E ≅ E)
    (hμ : ∀ x, E.map (μ.hom.app x) = μ.hom.app (E.obj x)) : E.IsEquivalence := by
  have := hB.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hd⟩ := exists_isTriangulated_hoFunctor B hB
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{w} hb hB.exists_zero φ φ
    hB.exists_zero (hasColimitsOfShape_of_isCocomplete hB' fun _ => inferInstance) hd hd
  have hE : SplitsEqualImages (mapHo b) :=
    splitsEqualImages_of_isTriangulated (hoFunctor.map b).toFunctor
  have hb' : (mapHo b).ReflectsIsomorphisms := ⟨fun {x y} f hf => by
    obtain ⟨z, p, q, hT⟩ := distinguished_cocone_triangle (C := hoFunctor.obj B) f
    obtain ⟨i⟩ := h z
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (((Triangle.isZero₃_iff_isIso₁ _
      ((hoFunctor.map b).toFunctor.map_distinguished _ hT)).2 hf).of_iso i.symm)⟩
  have : E.ReflectsIsomorphisms := reflectsIsomorphisms_of_iso
    (Functor.isoWhiskerLeft Θ.inv i ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Θ.asEquivalence.counitIso E ≪≫ E.leftUnitor)
  have : E.EssSurj := ⟨fun y => ⟨y, by
    let j := Θ.objObjPreimageIso y
    obtain ⟨l⟩ := h (Θ.objPreimage y)
    exact ⟨E.mapIso j.symm ≪≫ (i.app _).symm ≪≫ Θ.mapIso l ≪≫ j⟩⟩⟩
  exact isEquivalence_of_idempotent ((hE.comp Θ).of_iso i).of_comp μ hμ

end SatakeTheory
