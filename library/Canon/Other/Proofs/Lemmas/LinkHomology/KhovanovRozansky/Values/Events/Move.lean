import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MoveTangles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.SmallValues
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Strips
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.ColumnMaps

/-!
# Maps of the columns of moves

During a small column about a cusp, tangency or triple point the tangles over the disc are joined
by moves and are at the start, up to moves, a crossingless code with crossings attached. So they
have a generator of characteristic zero.

## Main results

* `LinkCobordism.IsFine.hasColumnMaps_of_move`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {n : ℕ}

/-- About a cusp, tangency or triple point of the moving slices of a fine surface small columns
have maps. -/
theorem IsFine.hasColumnMaps_of_move (hn : 0 < n) (hT : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hev : ¬ T.IsGenericOver t univ) {a₀ b₀ s : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1) (he : a₀ + s * (b₀ - a₀) = t)
    (hkind : (∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) :
    (ColumnRule.theory (columnRule n)).HasColumnMaps T t := fun δ hδ => by
  obtain ⟨x, r, a, b, hr, h₁, h₂, h₃, h₄, hx, hel, hwin, hmoves⟩ :=
    hT.exists_moveTangleColumn ht hev hF hs he hkind hδ
  refine ⟨x, r, a, b, 0, hr, h₁, h₂, h₃, h₄, hx, hel, fun {X Y} hX hY K => ?_⟩
  obtain ⟨D₀, D, Bs, -, hcr, hfree, hBs, hchain, hmove⟩ :=
    K.exists_crossingless_presentation hwin hX
  have : IsEmpty (Fin D₀.numCrossings) := hcr ▸ Fin.isEmpty'
  have h₀ : HasGenerator n D₀ D₀ 0 := by
    simpa [hfree] using hasGenerator_of_partner_eq (n := n) hn (D := D₀) (D' := D₀) rfl rfl
  exact (K.exists_columnRule hT hel hX hY ((h₀.stripChain hn hBs hchain hchain).moveEquiv hn
    (hmove.symm _ _)
    ((hmove.symm _ _).trans _ _ _ (hmoves hX hY K)))).imp' (fun φ => φ.upToFactor) fun φ hφ =>
      ⟨φ, hφ, rfl⟩

end Canon.LinkCobordism

end
