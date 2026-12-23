import Canon.Lemmas.CategoryTheory.Triangulated.LeftAdjointDescent
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Left adjoints from a jointly conservative family

A functor of stable infinity-categories that preserves small colimits has a left adjoint on homotopy
categories as soon as it has one after each functor of a jointly conservative family of right
adjoints that preserve small colimits.

## Main results

* `SatakeTheory.StableHomotopy.isRightAdjoint_of_forall_comp`
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.StableHomotopy

variable {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D} {ι : Type w}
  {B : ι → SSet.{u}} {hB : ∀ a, IsStableCategory (B a)}

/-- **A functor has a left adjoint if it has one after each functor of a family** of right adjoints
that preserve small colimits and are jointly conservative. -/
theorem isRightAdjoint_of_forall_comp [UnivLE.{w, u}] (hCc : SSet.IsCocomplete.{w} C)
    (hDc : SSet.IsCocomplete.{w} D) {c : D ⟶ C} (hc : SSet.PreservesSmallColimits.{w} c)
    {W : ∀ a, C ⟶ B a} (hW : ∀ a, SSet.PreservesSmallColimits.{w} (W a))
    (hWa : ∀ a, (map hC (hB a) (W a)).IsRightAdjoint)
    (hW₀ : ∀ {x y : C _⦋0⦌} (e : Edge x y), (∀ a, IsInvertibleEdge (e.map (W a))) →
      IsInvertibleEdge e)
    (hcW : ∀ a, (map hD (hB a) (c ≫ W a)).IsRightAdjoint) : (map hD hC c).IsRightAdjoint := by
  have := hC.quasicategory
  have (a : ι) := (hB a).quasicategory
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hCc
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD) hDc
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hD) (hD := hC) hc
  choose _ _ using fun a => exists_isTriangulated_map (hC := hC) (hD := hB a) (hW a)
  have (a : ι) := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC) (hD := hB a) hCc
    (hW a) (ULift.{w} ℕ)
  refine (map hD hC c).isRightAdjoint_of_forall_comp
    (fun a => Adjunction.ofIsRightAdjoint (map hC (hB a) (W a))) (fun X hX => ?_) fun a X => ?_
  · obtain ⟨z, hz⟩ := hC.exists_zero
    have hz₀ : IsZero (C := StableHomotopy hC) (hoObj z) := isZero_hoObj hz
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (hz₀.to_ (hoObj x))
    have he : IsInvertibleEdge e := hW₀ e fun a => by
      have h₀ : IsZero ((map hC (hB a) (W a)).obj (hoObj z)) := (map hC (hB a) (W a)).map_isZero hz₀
      exact (isInvertibleEdge_iff_isIso_class _).2
        ⟨(hX a).to_ _, h₀.eq_of_src _ _, (hX a).eq_of_src _ _⟩
    exact hz₀.of_iso
      (@asIso (StableHomotopy hC) _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he)).symm
  · rw [← map_comp (hD := hC)]
    exact Functor.leftAdjointObjIsDefined_of_adjunction
      (@Adjunction.ofIsRightAdjoint _ _ _ _ (map hD (hB a) (c ≫ W a)) (hcW a)) X

end SatakeTheory.StableHomotopy

end
