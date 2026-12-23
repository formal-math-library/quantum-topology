import Canon.ClassicalLanglands.DModule.Dimension
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.ClassicalLanglands.DModule.OpenRestriction

/-!
# D-modules determined on an open subset

Let `W` be an open subset meeting every affine open in a quasi-compact set and let the sections of
`M` over every open `V` be those over `V ⊓ W`, as for a direct image from `W`. Then `M` is
quasi-coherent as soon as it is so on `W`, and maps into `M` are maps over `W`.

## Main results

* `SheafOfModules.bijective_overFunctor_map`
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace SatakeTheory.RankOne.SheafOfModules

open _root_.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K B : SheafOfModules.{u} R} {W : Opens X}

/-- Maps into a sheaf whose sections are determined on `W` are maps over `W`. -/
theorem bijective_overFunctor_map
    (hB : ∀ V : Opens X, Function.Bijective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) :
    Function.Bijective (fun f : K ⟶ B => f.over W) := by
  refine ⟨fun f g h => ?_, fun g => exists_over_map_eq hB g⟩
  ext ⟨V⟩ s
  refine (hB V).1 ?_
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  exact congr(($h).val.app (op (Over.mk (homOfLE (inf_le_right : V ⊓ W ≤ W))))
    (K.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s))

end SatakeTheory.RankOne.SheafOfModules
