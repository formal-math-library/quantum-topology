import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# Sifted simplicial sets are weakly contractible

A cofinal map is a weak equivalence: sections of the projection from a product with a Kan complex
are maps into that complex. Of a sifted simplicial set a projection of its square is therefore a
weak equivalence, and the map to the point is a retract of that projection.

## Main results

* `SSet.IsCofinal.isWeakEquivalence`
* `SSet.IsSifted_o.isWeakEquivalence_terminal`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Limits Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {S S' T : SSet.{u}}

/-- The projection of a product with a Kan complex is a right fibration. -/
theorem isRightFibration_snd (Z T : SSet.{u}) [KanComplex Z] :
    IsRightFibration_o (snd Z T) := fun n i _ ↦ ⟨fun {f g} sq ↦ by
  obtain ⟨z, hz⟩ := KanComplex.hornFilling (f ≫ fst Z T)
  exact ⟨⟨⟨lift z g, by
    apply CartesianMonoidalCategory.hom_ext
    · simp [hz]
    · simpa using sq.w.symm, by simp⟩⟩⟩⟩

namespace sectionSpace_o

/-- Sections of a projection are maps into the factor. -/
noncomputable def toIhom (p : S ⟶ T) (Z : SSet.{u}) :
    (sectionSpace_o p (snd Z T) : SSet.{u}) ⟶ (ihom S).obj Z :=
  (sectionSpace_o p (snd Z T)).ι ≫ (ihom S).map (fst Z T)

/-- A map into the factor gives a section of the projection. -/
noncomputable def ofIhom (p : S ⟶ T) (Z : SSet.{u}) :
    (ihom S).obj Z ⟶ (sectionSpace_o p (snd Z T) : SSet.{u}) :=
  liftHom (lift (uncurry (𝟙 _)) (fst _ _ ≫ p)) (by simp)

instance isIso_toIhom (p : S ⟶ T) (Z : SSet.{u}) : IsIso (toIhom p Z) := by
  refine ⟨ofIhom p Z, (cancel_mono (sectionSpace_o p (snd Z T)).ι).1 (uncurry_injective ?_), ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, uncurry_natural_left]
      change (_ ◁ toIhom p Z ≫ uncurry (curry _)) ≫ _ = _
      rw [uncurry_curry]
      simp [toIhom, uncurry_natural_right, ← uncurry_natural_left]
    · rw [Category.assoc]
      exact (congrArg (fun f ↦ uncurry f ≫ _) (Category.assoc _ _ _).symm).trans
        ((uncurry_ι_comp _).trans (uncurry_ι_comp _).symm)
  · change (curry _ ≫ (ihom S).map _) = _
    rw [← curry_natural_right, CartesianMonoidalCategory.lift_fst, curry_uncurry]

/-- Restriction of sections of a projection is precomposition. -/
theorem restrict_toIhom (i : S' ⟶ S) (p : S ⟶ T) (Z : SSet.{u}) :
    restrict i p (snd Z T) ≫ toIhom (i ≫ p) Z = toIhom p Z ≫ (MonoidalClosed.pre i).app Z := by
  change ((sectionSpace_o p _).ι ≫ (MonoidalClosed.pre i).app _) ≫ (ihom S').map _ = _
  rw [toIhom, Category.assoc, Category.assoc, ← NatTrans.naturality]

end sectionSpace_o

/-- A cofinal map is a weak equivalence. -/
theorem IsCofinal.isWeakEquivalence {p : S ⟶ T} (hp : IsCofinal p) :
    Canon.IsWeakEquivalence p := fun Z hZ ↦ by
  have := hZ
  have h := (hp (snd Z T) (isRightFibration_snd Z T)).comp
    (Canon.IsWeakEquivalence.of_isIso (sectionSpace_o.toIhom (p ≫ 𝟙 T) Z))
  rw [sectionSpace_o.restrict_toIhom] at h
  exact ((Canon.IsWeakEquivalence.of_isIso
    (sectionSpace_o.toIhom (𝟙 T) Z)).comp_iff_right.1 h).bijective_mapπ₀

/-- A sifted simplicial set is weakly contractible. -/
theorem IsSifted_o.isWeakEquivalence_terminal {K : SSet.{0}} (h : IsSifted_o K) :
    Canon.IsWeakEquivalence (terminal.from K) := by
  obtain ⟨⟨v⟩, hd⟩ := h
  have hfst : Canon.IsWeakEquivalence (fst K K) := by
    refine hd.isWeakEquivalence.comp_iff_right.1 ?_
    rw [CartesianMonoidalCategory.lift_fst]
    exact .id K
  refine Canon.IsWeakEquivalence.of_retract
    (g' := fst K K)
    { i := Arrow.homMk (u := lift (const v) (𝟙 K)) (v := const v) ?_
      r := Arrow.homMk (u := snd K K) (v := terminal.from K) (terminal.hom_ext _ _)
      retract := ?_ } hfst
  · simp
  · ext : 1
    · exact CartesianMonoidalCategory.lift_snd _ _
    · exact terminal.hom_ext _ _

end SSet
