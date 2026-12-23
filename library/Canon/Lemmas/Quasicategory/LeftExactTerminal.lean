import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Left exact maps preserve terminal vertices

A terminal vertex is the limit of the diagram of empty shape.

## Main results

* `SSet.IsLeftExact.isHomTerminal_app`
-/

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- A left exact map sends terminal vertices to terminal vertices. -/
theorem IsLeftExact.isHomTerminal_app {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsLeftExact F)
    {t : X _⦋0⦌} (ht : IsHomTerminal X t) : IsHomTerminal Y (F.app _ t) := by
  let hK : IsInitial ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) := Subcomplex.isInitialBot
  obtain ⟨c, rfl⟩ := exists_coneApex_eq_of_isInitial hK (hK.to X) t
  obtain ⟨c', h, -, hc'⟩ := (isLeftExact_iff_forall_mapsToLimit F).1 hF _ _ c
    ((isHomTerminal_coneSpace_iff_of_isInitial hK _ c).2 ht)
  exact h ▸ (isHomTerminal_coneSpace_iff_of_isInitial hK _ c').1 hc'

end SSet
