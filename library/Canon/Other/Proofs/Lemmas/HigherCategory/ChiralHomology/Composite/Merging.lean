import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenTupleUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Colimit cylinders and unions

A section which sends the passage from a tuple of disjoint open subsets to its union to an
equivalence gives colimit cylinders at tuples exactly when it gives them at the unions.

## Main results

* `Canon.OpenTuple.IsActiveFamily.isColimitCylinder_united_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TopologicalSpace

universe u

namespace Canon.OpenTuple.IsActiveFamily

variable {X : Type} [TopologicalSpace X] {D : Type} [SmallCategory D] {G : D ⥤ OpenTuple X}
  {F : SegalGamma ⥤ SSet.{u}} (s : NerveSection (nerveMap (toGamma X)) F)

theorem unitedHomotopy_h_congr (hG : IsActiveFamily G) {G' : D ⥤ OpenTuple X}
    (hG' : IsActiveFamily G') (e : G = G') :
    (unitedHomotopy s hG).h = (unitedHomotopy s hG').h := by
  subst e
  rfl

/-- The homotopy to the unions is natural in the index. -/
theorem map_unitedHomotopy (hG : IsActiveFamily G) {D' : Type} [SmallCategory D'] (P : D' ⥤ D) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap P) ▷ Δ[1] ≫ (unitedHomotopy s hG).h =
      (unitedHomotopy s (hG.comp P)).h := by
  have e : (𝟭 (Fin 2)).prod P ⋙ hG.cylinder = (hG.comp P).cylinder := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => rfl
      | 0, 1 => rfl
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => rfl
  have hn : SSet.uliftFunctor.{u, 0}.map (nerveMap P) ▷ Δ[1] ≫ nerveCylinder.{u} D =
      nerveCylinder.{u} D' ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap ((𝟭 (Fin 2)).prod P)) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  show SSet.uliftFunctor.{u, 0}.map (nerveMap P) ▷ Δ[1] ≫
      nerveCylinder D ≫ foldValues s hG.isActiveFamily_cylinder = _
  rw [reassoc_of% hn, map_foldValues]
  exact congrArg (nerveCylinder D' ≫ ·) (foldValues_congr s _ _ e)

variable {J : Type} [SmallCategory J] {G : Fin 2 × J ⥤ OpenTuple X}
    [SSet.Quasicategory (F.obj (SegalGamma.mk 1))]

/-- With the passages to unions sent to equivalences, the values at a cylinder of tuples form a
colimit exactly when those at their unions do. -/
theorem isColimitCylinder_united_iff (hG : IsActiveFamily G) (d : OpenTuple X)
    (hd : Prod.sectR (1 : Fin 2) J ⋙ G = (Functor.const J).obj d)
    (hs : ∀ e : ComposableArrows (OpenTuple X) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)))
    (hd₀ : IsActiveFamily ((Functor.const (Discrete PUnit.{1})).obj d)) :
    SSet.IsColimitCylinder (nerveCylinder J ≫ foldValues s hG)
        ((foldValues s hd₀).app _ ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩) ↔
      SSet.IsColimitCylinder (nerveCylinder J ≫ foldValues s hG.isActiveFamily_united)
        ((foldValues s hd₀.isActiveFamily_united).app _ ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩) := by
  let pt : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩
  let L := unitedHomotopy s hG
  let L₀ := unitedHomotopy s hd₀
  let e := L₀.track pt
  let Φ : J ⥤ Discrete PUnit.{1} := (Functor.const J).obj ⟨⟨⟩⟩
  have hι : (SSet.ι₁ : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ _) ≫ nerveCylinder.{u} J =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Prod.sectR (1 : Fin 2) J)) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hend : SSet.ι₁ ▷ Δ[1] ≫ (L.precomp (nerveCylinder J)).h =
      snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    show SSet.ι₁ ▷ Δ[1] ≫ nerveCylinder J ▷ Δ[1] ≫ L.h = _
    rw [← comp_whiskerRight_assoc, hι, map_unitedHomotopy,
      unitedHomotopy_h_congr s (hG.comp (Prod.sectR (1 : Fin 2) J)) (hd₀.comp Φ) (hd.trans rfl),
      ← map_unitedHomotopy s hd₀ Φ]
    refine Eq.trans (congrArg (fun f ↦ f ▷ Δ[1] ≫ L₀.h) (nerveMap_toPoint_eq_const _)) ?_
    exact SSet.whiskerRight_const_comp _ _
  exact SSet.IsColimitCylinder.iff_of_homotopy (L.precomp (nerveCylinder J))
    ((isInvertible_unitedHomotopy s hG hs).precomp _) e
    (isInvertible_unitedHomotopy s hd₀ hs pt) hend

end Canon.OpenTuple.IsActiveFamily
