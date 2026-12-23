import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.StandardForms.AnySize.AdjunctionReindex
import Canon.StandardForms.AnySize.Noncompact

/-!
# Maps of targets and counits, in any universe

A map of complete 2-fold Segal spaces takes the counit of an adjunction to the counit of an
adjunction.  For small 2-fold Segal spaces the counits are those of
`CobordismProgram.IsCounitArrow`.

## Main results

* `StandardForms.AnySize.IsCounitArrow.map`: maps of targets.
* `StandardForms.AnySize.isCounitArrow_iff_small`: small targets.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace StandardForms.AnySize

section Map

variable {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y')

/-- A counit is one along the map that forgets the labels of some pair of objects. -/
theorem isCounitArrow_iff_exists_isCounitOver (hY : IsCompleteNFoldSegal Y)
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)} :
    IsCounitArrow Y hY t e ↔
      ∃ a : ULift.{w} (Fin 2) → Y.Obj, IsCounitOver (onObjects.forget Y a) t e :=
  ⟨fun ⟨h, a, h'⟩ => ⟨a, h, h'⟩, fun ⟨a, h, h'⟩ => ⟨h, a, h'⟩⟩

/-- The image of a counit is a counit. -/
theorem IsCounitArrow.map (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y')
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)}
    (h : IsCounitArrow Y hY t e) :
    IsCounitArrow Y' hY' ((((pairLevelsMap f).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t)
      (e.map ((pairLevelsMap f).app (op ⦋1⦌))) := by
  obtain ⟨a, h⟩ := (isCounitArrow_iff_exists_isCounitOver hY).1 h
  let b : ULift.{w} (Fin 2) → Y'.Obj := fun i => objMap f (a i)
  have hb : ∀ i, objMap f (a i) = b (id i) := fun _ => rfl
  exact (isCounitArrow_iff_exists_isCounitOver hY').2
    ⟨b, h.map (onObjects.map f id hb) _ (onObjects.map_forget f id hb)⟩

end Map

section Small

/-- For small 2-fold Segal spaces the counits are those of `CobordismProgram.IsCounitArrow`. -/
theorem isCounitArrow_iff_small {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    (t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌) (e : HoArrow (pairLevels Y _⦋1⦌)) :
    IsCounitArrow Y hY t e ↔ CobordismProgram.IsCounitArrow Y hY t e := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ω, η, ε, W, v, hadj, hW, hs, ht, hv, hε⟩
    obtain ⟨ω', η', ε', hadj', hω', -, hε'⟩ := exists_adjunctionCell_reindex
      (ULift.down : ULift.{0} (Fin 2) → Fin 2) (b := fun p => a ⟨p⟩) (fun _ => rfl) hadj
    exact ⟨_, ω', η', ε', W, v, hadj', hW, hs.trans (hω' 0 1 2).symm, ht, hv, hε' ▸ hε⟩
  · rintro ⟨a, ω, η, ε, W, v, hadj, hW, hs, ht, hv, hε⟩
    obtain ⟨ω', η', ε', hadj', hω', -, hε'⟩ := exists_adjunctionCell_reindex
      (ULift.up : Fin 2 → ULift.{0} (Fin 2)) (b := fun p => a p.down) (fun _ => rfl) hadj
    exact ⟨_, ω', η', ε', W, v, hadj', hW, hs.trans (hω' 0 1 2).symm, ht, hv, hε' ▸ hε⟩

end Small

end StandardForms.AnySize
