import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.ChosenPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartMaps

/-!
# Crystals on points with a choice

When choices exist smooth locally, the crystals on the points with a choice are the crystals on all
points.

## Main results

* `SatakeTheory.isEquivalence_dmodPullback_chosenPointsι`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPoints restrictPointsι)
open LanglandsTheory (dmodPullback_comp_eq)
open SatakeTheory.OneLabel (HoldsSmoothLocally isEquivalence_dmodPullback_restrictPointsι)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {T : Type (u + 1)}
  {f : T → Y.obj} (hf : ∀ {t : T} {y : Y.obj}, (f t ⟶ y) → y ∈ Set.range f)

/-- **Crystals on the points with a choice** are the crystals on all points when choices exist
smooth locally. -/
theorem isEquivalence_dmodPullback_chosenPointsι
    (h : HoldsSmoothLocally fun y : Y.obj => y ∈ Set.range f) :
    InfinityCat.IsEquivalence (dmodPullback (chosenPointsι Y f hf)) := by
  let P : ObjectProperty Y.obj := fun y => y ∈ Set.range f
  have hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b := fun g ⟨_, ht⟩ => hf (eqToHom ht ≫ g)
  let F : (chosenPoints Y f hf).toBasedCategory ⥤ᵇ (restrictPoints Y P hP).toBasedCategory :=
    { toFunctor := P.lift (inducedFunctor f) fun t => ⟨t, rfl⟩
      w := rfl }
  have : F.toFunctor.IsEquivalence :=
    { faithful := ⟨fun h => InducedCategory.hom_ext (congrArg (·.hom) h)⟩
      full := ⟨fun g => ⟨InducedCategory.homMk g.hom, rfl⟩⟩
      essSurj := ⟨fun ⟨_, t, ht⟩ => ⟨t, ⟨P.isoMk (eqToIso ht)⟩⟩⟩ }
  rw [show chosenPointsι Y f hf = F.comp (restrictPointsι Y P hP) from rfl, dmodPullback_comp_eq]
  exact (isEquivalence_dmodPullback_restrictPointsι hP h).comp
    (isEquivalence_dmodPullback_of_isEquivalence F)

end SatakeTheory

end
