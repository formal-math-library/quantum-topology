import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.SSet.UliftUniverse
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Weak equivalences in a larger universe

A map of simplicial sets is a weak equivalence exactly when its lift to a larger universe is one.
Homotopies of maps descend, so lifting reflects weak equivalences.  Anodyne extensions stay
anodyne, lifting preserving colimits and horns, so a map is compared with one of Kan complexes,
where a weak equivalence has an inverse up to homotopy, which lifts.

## Main results

* `SSet.Ulift.anodyneExtensions_map`
* `SSet.Ulift.isWeakEquivalence_map_iff`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  MorphismProperty

namespace SSet.Ulift

variable {X Y : SSet.{u}}

/-- Homotopic maps stay homotopic in a larger universe, and conversely. -/
theorem nonempty_homotopy_map_iff (f g : X ⟶ Y) :
    Nonempty (Homotopy (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g)) ↔
      Nonempty (Homotopy f g) := by
  let c : uliftFunctor.{v}.obj (X ⊗ Δ[1]) ≅ uliftFunctor.{v}.obj X ⊗ Δ[1] :=
    tensorIso X Δ[1] ≪≫ whiskerLeftIso _ (simplexIso ⦋1⦌)
  have h₀ : uliftFunctor.{v}.map ι₀ ≫ c.hom = ι₀ := rfl
  have h₁ : uliftFunctor.{v}.map ι₁ ≫ c.hom = ι₁ := rfl
  constructor
  · rintro ⟨H⟩
    obtain ⟨H', hH'⟩ := fullyFaithful.{v}.map_surjective (c.hom ≫ H.h)
    refine ⟨{ h := H', h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · refine fullyFaithful.{v}.map_injective ?_
      rw [Functor.map_comp, hH', reassoc_of% h₀, H.h₀]
      rfl
    · refine fullyFaithful.{v}.map_injective ?_
      rw [Functor.map_comp, hH', reassoc_of% h₁, H.h₁]
      rfl
    · ext _ ⟨⟨_, hx⟩, _⟩
      exact hx.elim
  · rintro ⟨H⟩
    refine ⟨{ h := c.inv ≫ uliftFunctor.{v}.map H.h, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · rw [← h₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, H.h₀]
      rfl
    · rw [← h₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, H.h₁]
      rfl
    · ext _ ⟨⟨_, hx⟩, _⟩
      exact hx.elim

/-- Chains of homotopies lift, and descend. -/
theorem eqvGen_homotopy_map_iff (f g : X ⟶ Y) :
    Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b))
        (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) ↔
      Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) f g := by
  constructor
  · intro h
    suffices ∀ a b : uliftFunctor.{v}.obj X ⟶ uliftFunctor.{v}.obj Y,
        Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) a b →
        Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b))
          (fullyFaithful.preimage a) (fullyFaithful.preimage b) by simpa using this _ _ h
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine .rel _ _ ((nonempty_homotopy_map_iff.{v} _ _).1 ?_)
      simpa using hab
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel a b hab => exact .rel _ _ ((nonempty_homotopy_map_iff a b).2 hab)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Lifting preserves small colimits. -/
instance preservesColimitsOfSize : PreservesColimitsOfSize.{u, u} uliftFunctor.{v, u} :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))

/-- Lifting preserves colimits of shapes in the smallest universe. -/
instance preservesColimitsOfSize₀ : PreservesColimitsOfSize.{0, 0} uliftFunctor.{v, u} :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{v, u}))

/-- A horn inclusion stays anodyne. -/
theorem anodyneExtensions_map_of_mem_J {A B : SSet.{u}} {i : A ⟶ B}
    (hi : modelCategoryQuillen.J i) : anodyneExtensions (uliftFunctor.{v}.map i) := by
  simp only [modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  exact (anodyneExtensions.arrow_mk_iso_iff (hornArrowIso.{v} i)).2 (anodyneExtensions.horn_ι i)

/-- Anodyne extensions stay anodyne in a larger universe. -/
theorem anodyneExtensions_map {A B : SSet.{u}} {i : A ⟶ B} (hi : anodyneExtensions i) :
    anodyneExtensions (uliftFunctor.{v}.map i) := by
  suffices h : (coproducts.{u} modelCategoryQuillen.J.{u}).pushouts ≤
      anodyneExtensions.inverseImage uliftFunctor.{v, u} by
    rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
    obtain ⟨A', B', g, r, hg⟩ := hi
    refine MorphismProperty.of_retract (r.map uliftFunctor.{v, u}) ?_
    obtain ⟨hg⟩ := transfiniteCompositionsOfShape_monotone ℕ h _ hg
    have : PreservesWellOrderContinuousOfShape ℕ uliftFunctor.{v, u} :=
      ⟨fun _ _ ↦ inferInstance⟩
    exact transfiniteCompositionsOfShape_le _ _ _ hg.map.mem
  rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
  refine MorphismProperty.of_isPushout (P := anodyneExtensions) (sq.map uliftFunctor.{v, u}) ?_
  rw [coproducts_iff] at hg'
  obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩⟩ := hg'
  refine colimitsOfShape_le _ (colimitsOfShape.mk' (X₁ ⋙ uliftFunctor.{v, u})
    (X₂ ⋙ uliftFunctor.{v, u}) _ _ (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂)
    (Functor.whiskerRight f _) (fun j ↦ anodyneExtensions_map_of_mem_J (hf j)) _ fun j ↦ ?_)
  simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
    IsColimit.fac, NatTrans.comp_app]

/-- Weak equivalences are the maps inducing bijections on homotopy classes. -/
theorem isWeakEquivalence_iff_higherCat (f : X ⟶ Y) :
    SSet.IsWeakEquivalence f ↔ HigherCat.IsWeakEquivalence f := by
  have key : ∀ {A K : SSet.{u}} (a b : A ⟶ K),
      HigherCat.HomotopyClass.mk a = HigherCat.HomotopyClass.mk b ↔
        Relation.EqvGen (fun a b ↦ Nonempty (SSet.Homotopy a b)) a b :=
    fun a b ↦ HigherCat.HomotopyClass.mk_eq_mk_iff
  constructor
  · intro h K _
    obtain ⟨h₁, h₂⟩ := h K
    refine ⟨fun c c' hc ↦ ?_, fun c ↦ ?_⟩
    · induction c using Quot.inductionOn with | _ a => ?_
      induction c' using Quot.inductionOn with | _ b => ?_
      exact (key a b).2 (h₂ a b ((key _ _).1 hc))
    · induction c using Quot.inductionOn with | _ g => ?_
      obtain ⟨k, hk⟩ := h₁ g
      exact ⟨HigherCat.HomotopyClass.mk k, (key _ _).2 hk⟩
  · intro h K _
    obtain ⟨h₁, h₂⟩ := h K
    refine ⟨fun g ↦ ?_, fun a b hab ↦ (key a b).1 (h₁ ((key _ _).2 hab))⟩
    obtain ⟨c, hc⟩ := h₂ (HigherCat.HomotopyClass.mk g)
    induction c using Quot.inductionOn with | _ k => ?_
    exact ⟨k, (key _ _).1 hc⟩

/-- Every map has an anodyne replacement by a map of Kan complexes. -/
theorem exists_kanComplex_replacement (f : X ⟶ Y) :
    ∃ (X' Y' : SSet.{u}) (_ : KanComplex X') (_ : KanComplex Y') (a : X ⟶ X') (b : Y ⟶ Y')
      (f' : X' ⟶ Y'), anodyneExtensions a ∧ anodyneExtensions b ∧ a ≫ f' = f ≫ b := by
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  exact ⟨_, _, hR X, hR Y, η.app X, η.app Y, R.map f, hη X, hη Y, (η.naturality f).symm⟩

/-- A map is a weak equivalence exactly when its lift to a larger universe is one. -/
theorem isWeakEquivalence_map_iff (f : X ⟶ Y) :
    SSet.IsWeakEquivalence (uliftFunctor.{v}.map f) ↔ SSet.IsWeakEquivalence f := by
  constructor
  · intro h K _
    have := (kanComplex_iff.{v} K).2 inferInstance
    obtain ⟨h₁, h₂⟩ := h (uliftFunctor.{v}.obj K)
    refine ⟨fun g ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨k, hk⟩ := h₁ (uliftFunctor.{v}.map g)
      obtain ⟨k, rfl⟩ := fullyFaithful.{v}.map_surjective k
      exact ⟨k, (eqvGen_homotopy_map_iff.{v} _ _).1 (by rwa [Functor.map_comp])⟩
    · refine (eqvGen_homotopy_map_iff.{v} a b).1 (h₂ _ _ ?_)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact (eqvGen_homotopy_map_iff _ _).2 hab
  · intro hf
    obtain ⟨X', Y', _, _, a, b, f', ha, hb, w⟩ := exists_kanComplex_replacement f
    have hA := HigherCat.IsWeakEquivalence.of_anodyneExtensions ha
    have hB := HigherCat.IsWeakEquivalence.of_anodyneExtensions hb
    have hf' : HigherCat.IsWeakEquivalence f' := hA.of_comp_left
      (w ▸ ((isWeakEquivalence_iff_higherCat f).1 hf).comp hB)
    obtain ⟨g, hg, hg'⟩ := HigherCat.HomotopyClass.exists_homotopyInverse f'
      (hf' X').2 (hf' Y').1
    refine (isWeakEquivalence_iff_higherCat _).2 ?_
    have hA' := HigherCat.IsWeakEquivalence.of_anodyneExtensions (anodyneExtensions_map.{v} ha)
    have hB' := HigherCat.IsWeakEquivalence.of_anodyneExtensions (anodyneExtensions_map.{v} hb)
    refine hB'.of_comp_right ?_
    rw [← Functor.map_comp, ← w, Functor.map_comp]
    refine hA'.comp (HigherCat.isWeakEquivalence_of_homotopyInverse _ (uliftFunctor.{v}.map g)
      (HigherCat.HomotopyClass.mk_eq_mk_iff.2 ?_) (HigherCat.HomotopyClass.mk_eq_mk_iff.2 ?_))
    · rw [← Functor.map_comp, ← uliftFunctor.{v}.map_id]
      exact (eqvGen_homotopy_map_iff _ _).2 (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hg)
    · rw [← Functor.map_comp, ← uliftFunctor.{v}.map_id]
      exact (eqvGen_homotopy_map_iff _ _).2 (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hg')

end SSet.Ulift
