import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.PlacementPoints
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.Recolour

/-!
# Placements of little disks as configurations of coloured points

The coloured centres of placements are a local map to all configurations of coloured points.  The
operators that keep some of the inputs change the colours.

## Main definitions

* `HigherTangle.placementColours o`: the placements as configurations of coloured points.

## Main results

* `HigherTangle.isLocal_placementColours`.
* `HigherTangle.map_placementColours`: naturality for the operators that keep some inputs.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord
open TangleGeneral TangleGeneral.DimensionZero

noncomputable section

namespace HigherTangle

variable {m : ℕ}

/-- The centres of the disks of placements, as points coloured by the numbers of the disks. -/
def placementColours (o : (DiskOperators m)ᵒᵖ) :
    (placements m).obj o ⟶ coloured (Fin o.unop.2) m :=
  placementPoints o ≫ (rainbow (Fin o.unop.2) m).ι

/-- **Placements of little disks have the maps into Segal spaces of coloured points.** -/
theorem isLocal_placementColours (o : (DiskOperators m)ᵒᵖ) : Local.IsLocal (placementColours o) :=
  (Local.isLocal_of_levelwise fun K => (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_placementPoints_app o K)).comp isLocal_rainbow_ι

/-- The operators that keep some inputs, with the whole disk, change the colours of placements. -/
theorem map_placementColours {a b : DiskOperators m} (f : a ⟶ b) (α : C(Fin b.2, Fin a.2))
    (h : ∀ i x, (show DiskOperators.Hom a b from f).2.part i = some x ↔
      α x.1 = i ∧ x.2 = DiskFamily.id m _) :
    (placements m).map f.op ≫ placementColours (op a) =
      placementColours (op b) ≫ recolour m α := by
  ext K L x : 6
  refine Coloured.ext (Finset.ext fun c => ?_)
  refine mem_restrict_toColoured_centres.trans (Iff.trans ?_ Coloured.mem_recolour.symm)
  constructor
  · rintro ⟨i, _, h₁, rfl⟩
    obtain ⟨_, h₂, h₃⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h₂
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h₃
    obtain ⟨rfl, hd⟩ := (h i z).1 hz
    have e : y.2.comp (z.2.restrict x.1.toOrderHom) = y.2 := by
      rw [hd]
      exact y.2.comp_id
    refine ⟨.const _ z.1, rfl, mem_restrict_toColoured_centres.2 ⟨z.1, y, hy, ?_⟩⟩
    simp only [e]
  · rintro ⟨u, hu, hc⟩
    obtain ⟨j, y, hy, e⟩ := mem_restrict_toColoured_centres.1 hc
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    have hj := (h (α j) (j, DiskFamily.id m _)).2 ⟨rfl, rfl⟩
    refine ⟨α j, (y.1, y.2.comp (DiskFamily.id m _)), Option.bind_eq_some_iff.2
      ⟨(j, DiskFamily.id m _), Option.map_eq_some_iff.2 ⟨_, hj, rfl⟩,
        Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩⟩, Prod.ext hu ?_⟩
    rw [← e]
    simp only [DiskFamily.comp_id]

end HigherTangle
