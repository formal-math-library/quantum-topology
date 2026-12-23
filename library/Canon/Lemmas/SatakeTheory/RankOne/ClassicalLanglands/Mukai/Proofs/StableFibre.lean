import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.Lemmas.InfinityCat.RelativeLocalization.Fibre
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Proofs.KFlatStable

/-!
# Stability of the fibres of the family of derived categories

A category over an object of an opfibration that is equivalent to K-flat complexes of
quasi-coherent sheaves, with the vertical class going to the quasi-isomorphisms, has a stable
localisation.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isStableCategory_fibre_of_kFlat`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

/-- **The fibre of a localised opfibration over an object with K-flat complexes over it is
stable.** -/
theorem isStableCategory_fibre_of_kFlat {X : Scheme.{u}} [X.IsSeparated] [CompactSpace X]
    (hA : IsStableCategory (derivedInfinityCategory (qcProp X).FullSubcategory))
    {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    {W : MorphismProperty D} (hW : IsStableVertical p W)
    {E : SSet.{u + 1}} [Quasicategory E] {L : nerve D ⟶ E} {q : E ⟶ nerve I}
    (hLq : L ≫ q = nerveMap p) (hL : IsLocalizationAt (nerveEdges W) L) (i : I)
    (F : (isKFlatQuasicoherent X).FullSubcategory ⥤ p.Fiber i) [F.IsEquivalence]
    (hF : ∀ ⦃K K' : (isKFlatQuasicoherent X).FullSubcategory⦄ (φ : K ⟶ K'),
      W (F.map φ).1 ↔ QuasiIso φ.hom) :
    IsStableCategory (fibre q (ComposableArrows.mk₀ i) : SSet.{u + 1}) := by
  obtain ⟨hq, hfib⟩ := exists_fibre_localization hp hW hLq hL
  obtain ⟨l, -, hl⟩ := hfib i
  have := hq.1
  have : Quasicategory (fibre q (ComposableArrows.mk₀ i) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  let e := F.asEquivalence
  have hiso : ∀ {a b : p.Fiber i} (f : a ⟶ b) [IsIso f], W f.1 := fun {a b} f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    obtain ⟨a, rfl⟩ := a
    exact hW.iso f.1 f.2
  refine isStableCategory_of_isLocalizationAt_kFlat hA
    (isLocalizationAt_nerveMap_comp_of_deformation hl F e.inverse
      (fun K K' φ hφ => (hF φ).2 hφ) (fun a b f hf => (hF _).1 ?_) e.unit
      (fun K => ?_) e.counitInv fun a => hiso (e.counitInv.app a))
  · change W (F.map (e.inverse.map f)).1
    rw [show F.map (e.inverse.map f) = e.counit.app a ≫ f ≫ e.counitInv.app b from
      e.fun_inv_map a b f]
    exact hW.comp _ _ (hiso (e.counit.app a)) (hW.comp f.1 _ hf (hiso (e.counitInv.app b)))
  · change QuasiIso (e.unit.app K).hom
    have : IsIso (e.unit.app K).hom :=
      inferInstanceAs (IsIso ((isKFlatQuasicoherent X).ι.map (e.unit.app K)))
    infer_instance

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
