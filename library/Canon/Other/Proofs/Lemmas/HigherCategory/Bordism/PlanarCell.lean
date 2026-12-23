import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.ProfileTurn
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TurnedCell

/-!
# The cell map of a normal cell

A normal cell at level `j + 1` gives a map from planar grids to framed bordisms: a grid goes to
the cell turned by the turn of the grid. It is natural because the turn of a grid which misses a
band in a lower direction does not differ from that of a grid meeting both bands, as far as a
normal cell can see.

## Main definitions

* `Canon.Bordism.IsNormalCell.planarVertex`: the cell at a planar grid.
* `Canon.Bordism.planarCell`: the map of multi-simplicial spaces.
-/

open CategoryTheory Opposite Set Simplicial

noncomputable section

namespace Canon.Bordism

variable {j r : ℕ} {a b : SimplexCategory} {k₀ k k' : Fin (r + 2 + j) → ℕ} {ε : ℝ}
  {σ : StructuredFamily (framingStructure (r + 2 + j)) 1 k₀ ⦋0⦌}

namespace IsNormalCell

/-- The cell turned by the turn of a planar grid. -/
def planarVertex (hσ : IsNormalCell (j + 1) σ) (hε : ε * ε = 1) (a : SimplexCategory)
    (P : PlanarGrid j r k a.len) : StructuredFamily (framingStructure (r + 2 + j)) 1 k a :=
  (hσ.reindex (a.const ⦋0⦌ 0)).turned (P.turn ε) P.grid (P.isTurnOn_turn hε)

theorem turned_cast {σ₁ σ₂ : StructuredFamily (framingStructure (r + 2 + j)) 1 k₀ a}
    (e : σ₁ = σ₂) (h₁ : IsNormalCell (j + 1) σ₁) (h₂ : IsNormalCell (j + 1) σ₂)
    (T : PlanarTurn j r a.len) (J : IntervalGrid k a.len) (hT : T.IsTurnOn J) :
    h₁.turned T J hT = h₂.turned T J hT := by
  subst e
  rfl

/-- The cell at a restricted grid is the restriction of the cell at the grid. -/
theorem planarVertex_reindex (hσ : IsNormalCell (j + 1) σ) (hε : ε * ε = 1)
    (P : PlanarGrid j r k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    hσ.planarVertex hε a (P.reindex g u) = (hσ.planarVertex hε b P).reindex some g u := by
  have e : (σ.reindex some (fun _ ↦ OrderHom.id) (b.const ⦋0⦌ 0)).reindex some
      (fun _ ↦ OrderHom.id) u = σ.reindex some (fun _ ↦ OrderHom.id) (a.const ⦋0⦌ 0) := by
    rw [StructuredFamily.reindex_reindex, Subsingleton.elim (u ≫ b.const ⦋0⦌ 0) (a.const ⦋0⦌ 0)]
    rfl
  rw [planarVertex, planarVertex, ← turned_reindex _ (P.isTurnOn_turn hε) g u,
    turned_cast e _ (hσ.reindex (a.const ⦋0⦌ 0))]
  refine turned_congr _ ((P.reindex g u).isTurnOn_turn hε)
    ((P.isTurnOn_turn hε).comap g u) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
  · refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩, fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
    · left
      rw [PlanarTurn.timeMap_of_lt hlt, PlanarTurn.timeMap_of_lt hlt]
    by_cases h : MeetsBothBands (P.reindex g u).grid
    · left
      obtain rfl : i = planarFst j r := Fin.ext heq
      rw [PlanarTurn.timeMap_planarFst, PlanarTurn.timeMap_planarFst]
      simp only [PlanarTurn.comap, PlanarGrid.turn, dif_pos h,
        dif_pos (MeetsBands.of_reindex P.banded le_rfl h)]
      rfl
    · obtain ⟨m, hm, hm'⟩ :=
        PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
      refine Or.inr ⟨m, Fin.le_def.2 (by omega), ?_⟩
      rw [PlanarTurn.timeMap_of_lt hm, PlanarTurn.timeMap_of_lt hm]
      rcases hm' with h' | h'
      · exact Or.inl ⟨bandClamp_le (by linarith), bandClamp_le (by linarith)⟩
      · exact Or.inr ⟨le_bandClamp (by linarith), le_bandClamp (by linarith)⟩
  · by_cases h : MeetsBothBands (P.reindex g u).grid
    · simp only [PlanarGrid.turn, dif_pos h, dif_pos (MeetsBands.of_reindex P.banded le_rfl h),
        PlanarTurn.comap]
      rfl
    · obtain ⟨m, hm, hm'⟩ :=
        PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
      have ha : ((P.turn ε).comap u).angle x = 0 ∧ ((P.turn ε).comap u).weight x = 0 := by
        have h0 := lowerWeight_eq_zero (x := (x.1, TopologicalSimplex.map u x.2)) hm hm'
        by_cases h' : MeetsBothBands P.grid
        · simp [PlanarTurn.comap, PlanarGrid.turn, dif_pos h', PlanarProfile.turn, h0]
        · simp [PlanarTurn.comap, PlanarGrid.turn, dif_neg h', PlanarTurn.product]
      have hb : ((P.reindex g u).turn ε).angle x = 0 ∧ ((P.reindex g u).turn ε).weight x = 0 := by
        simp [PlanarGrid.turn, dif_neg h, PlanarTurn.product]
      simp [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, ha, hb]

end IsNormalCell

/-- The map from planar grids to framed bordisms given by a normal cell and an orientation. -/
def planarCell (ε : ℝ) (hε : ε * ε = 1) (hσ : IsNormalCell (j + 1) σ) :
    planarGrids j r ⟶ (PBordFr (r + 2 + j)).level 1 where
  app _ :=
    { app := fun L ↦ ↾fun P ↦ hσ.planarVertex hε L.unop P
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun P ↦
        hσ.planarVertex_reindex hε P (fun _ ↦ OrderHom.id) f.unop }
  naturality _ _ u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    hσ.planarVertex_reindex hε P (fun i ↦ (u.unop i).toOrderHom) (𝟙 L.unop))

end Canon.Bordism
