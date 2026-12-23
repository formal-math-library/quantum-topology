import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarBlend
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarStepCells
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# The cell of a steep profile

At a profile on the grid of bands which crosses the window in the sense of the orientation, the
map of a normal cell takes the value of that cell, up to a path.

## Main results

* `Canon.Bordism.π₀_mk_planarCell_of_isCrossing`: the statement.
* `Canon.Bordism.π₀_mk_planarCell_bandStep`: it at the steep step.
-/

open CategoryTheory Opposite Set Simplicial

noncomputable section

namespace Canon.Bordism

variable {j r : ℕ} {ε : ℝ}

/-- A grid of bands meets both bands in the directions with two intervals or more. -/
theorem meetsBothBands_bandGrid {k : Fin (r + 2 + j) → ℕ}
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) < j → k i ≠ 0) (l : ℕ) :
    MeetsBothBands (bandGrid k l) := fun i hi s ↦ by
  have h := hk i hi
  have hl : Fin.last (k i) ≠ 0 := fun e ↦ h (by simpa [Fin.ext_iff] using e)
  simp [bandGrid, bandIntervals, h, hl]

/-- The planar grid of a profile on the grid of bands. -/
def PlanarGrid.ofBandProfile {k : Fin (r + 2 + j) → ℕ}
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) < j → k i ≠ 0)
    (q : PlanarProfile (bandIntervals (k (planarFst j r)) 0)
      (bandIntervals (k (planarSnd j r)) 0)) : PlanarGrid j r k 0 where
  grid := bandGrid k 0
  banded i hi _ p _ := by
    by_cases hp : p = 0
    · exact Or.inl (le_of_eq (if_pos ⟨hp, hk i hi⟩))
    · exact Or.inr (le_of_eq (if_neg hp).symm)
  profile _ := q

/-- At a crossing profile on the grid of bands the cell map gives the cell, up to a path. -/
theorem π₀_mk_planarCell_of_isCrossing {v : MultiSimplex (r + 2 + j)}
    {σ : StructuredFamily (framingStructure (r + 2 + j)) 1 (fun i ↦ (v i).len) ⦋0⦌}
    (hε : ε * ε = 1) (hσ : IsNormalCell (j + 1) σ)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → (v i).len ≠ 0)
    (q : PlanarProfile (bandIntervals (v (planarFst j r)).len 0)
      (bandIntervals (v (planarSnd j r)).len 0)) (hq : q.IsCrossing ε) :
    SSet.π₀.mk (X := ((PBordFr (r + 2 + j)).level 1).obj (op v))
        (((planarCell ε hε hσ).app (op v)).app (op ⦋0⦌)
          (PlanarGrid.ofBandProfile (k := fun i ↦ (v i).len) (fun i hi ↦ hk i hi.le) q)) =
      SSet.π₀.mk (X := ((PBordFr (r + 2 + j)).level 1).obj (op v)) σ := by
  let Q := PlanarGrid.ofBandProfile (k := fun i ↦ (v i).len) (fun i hi ↦ hk i hi.le) q
  let c : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const _ ⦋0⦌ 0
  let φ : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, unitInterval) :=
    ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
  let q₁ : PlanarProfile (bandIntervals (v (planarFst j r)).len 1)
      (bandIntervals (v (planarSnd j r)).len 1) := q.reindex OrderHom.id OrderHom.id c
  have hq₁ : q₁.IsCrossing ε := hq.reindex _ _ c
  have hT := q₁.isTurnOn_blend (j := j) (r := r) (k := fun i ↦ (v i).len) hε hq₁ φ hk
  let τ := (hσ.reindex c).turned (q₁.blend ε φ j r) (bandGrid _ 1) hT
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      (φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) =
        if i = 0 then 1 else 0 := map_δ_apply_one
  have hc : ∀ i : Fin 2, (σ.reindex some (fun _ ↦ OrderHom.id) c).reindex some
      (fun _ ↦ OrderHom.id) (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) = σ := fun i ↦ by
    rw [StructuredFamily.reindex_reindex, Subsingleton.elim (SimplexCategory.δ i ≫ c) (𝟙 _)]
    exact σ.reindex_id
  refine SSet.π₀.sound (X := ((PBordFr (r + 2 + j)).level 1).obj (op v)) (SSet.Edge.mk τ ?_ ?_)
  · change τ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 1) = _
    rw [← IsNormalCell.turned_reindex (hσ.reindex c) hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 1)]
    have e : (σ.reindex some (fun _ ↦ OrderHom.id) c).reindex some (fun _ ↦ OrderHom.id)
        (SimplexCategory.δ (1 : Fin 2)) =
        σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.const _ ⦋0⦌ 0) := by
      rw [hc, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      exact σ.reindex_id.symm
    rw [IsNormalCell.turned_cast e _ (hσ.reindex _)]
    have hturn : (q₁.blend ε φ j r).comap (SimplexCategory.δ (1 : Fin 2)) = Q.turn ε := by
      have hpt : ∀ s : TopologicalSimplex 0,
          TopologicalSimplex.map c (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) s) = s :=
        fun s ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
      rw [PlanarGrid.turn, dif_pos (show MeetsBothBands Q.grid from
        meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)]
      ext y <;>
        simp [PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, PlanarProfile.turn,
          PlanarProfile.time, PlanarProfile.across, q₁, PlanarProfile.reindex, lowerWeight, hv, hpt,
          Q, PlanarGrid.ofBandProfile, planarPair]
    refine (hσ.reindex _).turned_congr (hT.comap _ _) (Q.isTurnOn_turn hε) (fun x _ ↦ ?_)
      fun x _ v ↦ by rw [hturn]
    rw [hturn]
    exact ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩,
      fun i _ ↦ Or.inl rfl⟩
  · change τ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ 0) = _
    rw [← IsNormalCell.turned_reindex (hσ.reindex c) hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 0), IsNormalCell.turned_cast (hc 0) _ hσ]
    refine hσ.turned_eq_self (T := (q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2)))
      (hT.comap (fun _ ↦ OrderHom.id) _) (fun x hx ↦ ?_) fun x hx w ↦ ?_
    · refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, mem_box_bandGrid_iff.1 hx i⟩, fun i hi ↦ ?_⟩
      have e : ((q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2))).timeMap x i =
          bandClamp (x.1 i) := by
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
        · exact PlanarTurn.timeMap_of_lt hlt
        · obtain rfl : i = planarFst j r := Fin.ext heq
          rw [PlanarTurn.timeMap_planarFst]
          simp [PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, hv, planarPair]
      by_cases hm : x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)
      · exact Or.inl (e.trans (bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2])))
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
        refine Or.inr ⟨i, le_rfl, ?_⟩
        rw [e]
        exact hm.imp (fun h ↦ ⟨bandClamp_le h, h⟩) fun h ↦ ⟨le_bandClamp h, h⟩
    · set T := (q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2))
      set y := (x.1, TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) x.2)
      have hu : (φ y.2 : ℝ) = 1 := by simp [y, hv]
      have hang : T.angle x = 0 := by
        show (1 - (φ y.2 : ℝ)) * _ = 0
        simp [hu]
      have hs : T.slopeFst x = deriv bandClamp (x.1 (planarFst j r)) ∧ T.slopeSnd x = 0 := by
        obtain ⟨h₁, h₂⟩ := q₁.slopes_blend ε φ (j := j) (r := r) y
        exact ⟨(show T.slopeFst x = (q₁.blend ε φ j r).slopeFst y from rfl).trans
            (h₁.trans (by simp [hu, y])),
          (show T.slopeSnd x = (q₁.blend ε φ j r).slopeSnd y from rfl).trans
            (h₂.trans (by simp [hu]))⟩
      have hw : T.weight x * deriv bandClamp (x.1 (planarFst j r)) = T.weight x := by
        rcases eq_or_ne (T.weight x) 0 with h0 | h0
        · simp [h0]
        · have h1 : middleWeight (q₁.blendTime ε φ (planarPair y)) ≠ 0 := left_ne_zero_of_mul h0
          have h2 := mem_Ioo_of_middleWeight_ne_zero h1
          rw [PlanarProfile.blendTime] at h2
          simp only [planarPair, hu, sub_self, zero_mul, one_mul, zero_add] at h2
          obtain ⟨h₃, h₄⟩ := mem_middle_of_bandClamp_mem h2
          rw [deriv_bandClamp_of_mem h₃ h₄, mul_one]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, hang,
        hs.1, hs.2, hw]
      split_ifs with h₁ h₂ <;> simp_all

/-- The cell map of a normal cell sends the step falling in the sense of its orientation to the
cell, up to a path. -/
theorem π₀_mk_planarCell_bandStep {v : MultiSimplex (r + 2 + j)}
    {σ : StructuredFamily (framingStructure (r + 2 + j)) 1 (fun i ↦ (v i).len) ⦋0⦌}
    (hσ : IsNormalCell (j + 1) σ) (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → (v i).len ≠ 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hε : -e * -e = 1) :
    SSet.π₀.mk (X := ((PBordFr (r + 2 + j)).level 1).obj (op v))
        (((planarCell (-e) hε hσ).app (op v)).app (op ⦋0⦌)
          (bandStep j r (k := fun i ↦ (v i).len) hk e he)) =
      SSet.π₀.mk (X := ((PBordFr (r + 2 + j)).level 1).obj (op v)) σ := by
  let q := (bandStep j r (k := fun i ↦ (v i).len) hk e he).profile
    (meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)
  refine Eq.trans ?_ (π₀_mk_planarCell_of_isCrossing hε hσ hk q ⟨fun s t _ ↦ ?_, fun s ↦ ?_,
    fun s ↦ ?_⟩)
  · exact congrArg (fun P ↦ SSet.π₀.mk (X := ((PBordFr (r + 2 + j)).level 1).obj (op v))
      (((planarCell (-e) hε hσ).app (op v)).app (op ⦋0⦌) P))
      (PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
  · show -e * deriv (steepLine e) t ≤ 0
    rw [deriv_steepLine]
    nlinarith [mul_self_nonneg e]
  · show 0 < -e * (steepLine e 0 - 1 / 2)
    rcases he with rfl | rfl <;> norm_num [steepLine]
  · show -e * (steepLine e 1 - 1 / 2) < 0
    rcases he with rfl | rfl <;> norm_num [steepLine]

end Canon.Bordism
