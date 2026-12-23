import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# The homotopy category of a base change

A family over the nerve of a category that is the base change of another one along a functor has
the pullback of the other homotopy category as homotopy category.

## Main results

* `SatakeTheory.isPullbackFunctor_comp_iso`: pullbacks of categories up to isomorphism.
* `SatakeTheory.isPullbackFunctor_mapHo`: the homotopy category of a base change.
* `SatakeTheory.comp_nerveHoFunctor_of_small`: sections restricted along a functor.
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

namespace SatakeTheory

/-- A pullback of categories may be replaced by an isomorphic category. -/
theorem isPullbackFunctor_comp_iso {𝒮 𝒟 E 𝒜 𝒜' : Type*} [Category* 𝒮] [Category* 𝒟] [Category* E]
    [Category* 𝒜] [Category* 𝒜'] {Φ : 𝒜 ⥤ E} {q : 𝒜 ⥤ 𝒟} {κ : 𝒟 ⥤ 𝒮} {P : E ⥤ 𝒮}
    (h : IsPullbackFunctor Φ q κ P) (F : 𝒜' ⥤ 𝒜) (G : 𝒜 ⥤ 𝒜') (h₁ : F ⋙ G = 𝟭 𝒜')
    (h₂ : G ⋙ F = 𝟭 𝒜) : IsPullbackFunctor (F ⋙ Φ) (F ⋙ q) κ P := by
  let e : 𝒜' ≌ 𝒜 := CategoryTheory.Equivalence.mk F G (eqToIso h₁.symm) (eqToIso h₂)
  have : F.Faithful := inferInstanceAs e.functor.Faithful
  have : F.Full := inferInstanceAs e.functor.Full
  have hF : ∀ {R S : 𝒟} (f : R ⟶ S) {a b : 𝒜'} (φ : a ⟶ b),
      (F ⋙ q).IsHomLift f φ ↔ q.IsHomLift f (F.map φ) := fun f _ _ φ =>
    ⟨fun _ => isHomLift_of_arrowMk_eq (P := q) (φ := F.map φ)
      (arrowMk_eq_of_isHomLift (F ⋙ q) f φ), fun _ => isHomLift_of_arrowMk_eq (P := F ⋙ q) (φ := φ)
        (arrowMk_eq_of_isHomLift q f (F.map φ))⟩
  refine ⟨fun f _ _ φ hφ => h.isHomLift_map f (F.map φ) ((hF f φ).1 hφ), fun d e he => ?_,
    fun f a b ha hb ψ hψ => ?_⟩
  · obtain ⟨a, rfl, rfl⟩ := h.exists_obj d e he
    exact ⟨G.obj a, congrArg q.obj (Functor.congr_obj h₂ a),
      congrArg Φ.obj (Functor.congr_obj h₂ a)⟩
  · obtain ⟨φ, ⟨hφ, rfl⟩, hu⟩ := h.existsUnique_hom f ha hb ψ hψ
    obtain ⟨φ, rfl⟩ := F.map_surjective φ
    exact ⟨φ, ⟨(hF f φ).2 hφ, rfl⟩, fun φ' ⟨h', e'⟩ => F.map_injective (hu _ ⟨(hF f φ').1 h', e'⟩)⟩

variable {D S : Type u} [Category.{v} D] [Category.{v} S] {X Y : SSet.{max u v}}

/-- **The homotopy category of a base change** is the pullback of that of the family. -/
theorem isPullbackFunctor_mapHo {p : X ⟶ nerve S} {κ : D ⥤ S} {q : Y ⟶ nerve D} {b : Y ⟶ X}
    (sq : IsPullback b q p (nerveMap κ)) [Quasicategory X] [Quasicategory Y] :
    IsPullbackFunctor (mapHo b) (indexFunctor q) κ (indexFunctor p) := by
  let i := sq.isoPullback
  have : Quasicategory (pullback p (nerveMap κ)) := quasicategory_of_iso i
  have h₁ : mapHo i.hom ⋙ mapHo i.inv = 𝟭 _ := by
    rw [← mapHo_comp, i.hom_inv_id, FreeSections.mapHo_id]
  have h₂ : mapHo i.inv ⋙ mapHo i.hom = 𝟭 _ := by
    rw [← mapHo_comp, i.inv_hom_id, FreeSections.mapHo_id]
  have h := isPullbackFunctor_comp_iso (isPullbackFunctor_homotopy p κ) (mapHo i.hom) (mapHo i.inv)
    h₁ h₂
  rwa [← mapHo_comp, sq.isoPullback_hom_fst, mapHomotopyCategory_comp_indexFunctor,
    sq.isoPullback_hom_snd] at h

/-- Restricting a map out of a nerve along a functor before it. -/
theorem comp_nerveHoFunctor_of_small (F : D ⥤ S) (φ : nerve S ⟶ X) :
    F ⋙ nerveHoFunctor φ = nerveHoFunctor (nerveMap F ≫ φ) := by
  have h₀ : ∀ i, (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm i) = nerveEquiv.symm (F.obj i) :=
    fun i => ComposableArrows.ext₀ rfl
  refine CategoryTheory.Functor.ext (fun i => congrArg (fun v : (nerve S) _⦋0⦌ =>
    HomotopyCategory.mk (V := (truncation 2).obj X) (φ.app (op ⦋0⦌) v)) (h₀ i).symm)
      fun i j f => ?_
  exact homMk_congr ((nerve.edgeMk (F.map f)).map φ) ((nerve.edgeMk f).map (nerveMap F ≫ φ))
    (congrArg (fun v : (nerve S) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ i).symm)
    (congrArg (fun v : (nerve S) _⦋0⦌ => φ.app (op ⦋0⦌) v) (h₀ j))
    (congrArg (fun v : (nerve S) _⦋1⦌ => φ.app (op ⦋1⦌) v) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))

end SatakeTheory
