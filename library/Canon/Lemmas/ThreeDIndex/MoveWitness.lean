/-
The figure-eight triangulation and a 2–3 neighbour of it on one space.
-/
import Canon.ThreeDIndex.Moves
import Canon.Lemmas.ThreeDIndex.BipyramidHomeo
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.TuraevViro.GluingExamples

/-!
# A move on the space of the figure-eight triangulation

* `figureEightThreeHere`: `figureEightThree` as a triangulation of the space of `figureEight`.
* `moveHere`: the 2–3 move to it.
* Both triangulations have a torus cusp and no obstruction to an index structure, so both are
  1-efficient.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra.IndexExamples.MoveWitness

open IdealExamples
open FigureEightCusp (ofValues)

/-- `figureEightThree` on the space of `figureEight`. -/
abbrev figureEightThreeHere :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := figureEightThreeSide
  perm := figureEightThreePerm
  perm_apex := figureEightThree.perm_apex
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Bipyramid.figureEightHomeo.symm

/-- The number of an edge. -/
@[reducible] def edgeNumber (x : Fin 3 × TetEdge) : Fin 3 :=
  (![![0, 0, 1, 2, 2, 0], ![2, 2, 0, 0, 1, 0], ![2, 0, 1, 0, 0, 2]] : Fin 3 → Fin 6 → Fin 3) x.1
    (edgeCode x.2)

/-- It has three edges. -/
def edgeEquiv : figureEightThreeHere.Edge ≃ Fin 3 :=
  quotEquiv edgeNumber (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 3}, rfl⟩), (0, ⟨{1, 2}, rfl⟩)]
    (fun x => (![![0, 4, 0, 0, 2, 3], ![1, 3, 2, 4, 1, 2], ![2, 1, 1, 1, 3, 1]] :
      Fin 3 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- It has one cusp. -/
def cuspEquiv : figureEightThreeHere.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => (0, 0))
    (fun x => (![![0, 3, 2, 3], ![2, 1, 2, 4], ![1, 1, 4, 3]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The number of a vertex of the cusp triangulation at a corner. -/
@[reducible] def vertexNumber (x : Fin 3 × Fin 4 × Fin 4) : Fin 6 :=
  (![![![0, 0, 0, 1], ![2, 0, 3, 3], ![2, 4, 0, 0], ![5, 4, 2, 0]],
    ![![0, 3, 3, 0], ![4, 0, 0, 1], ![4, 2, 0, 0], ![2, 5, 2, 0]],
    ![![0, 4, 0, 1], ![3, 0, 0, 0], ![2, 2, 0, 3], ![5, 2, 4, 0]]] :
      Fin 3 → Fin 4 → Fin 4 → Fin 6) x.1 x.2.1 x.2.2

/-- Its cusp triangulation has six vertices. -/
def vertexEquiv : figureEightThreeHere.CuspVertex ≃ Fin 6 :=
  quotEquiv (fun x => vertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 2, 1), (0, 3, 0)] v, by
      revert v; decide⟩)
    (fun x => (![![![0, 0, 4, 0], ![0, 0, 0, 2], ![4, 0, 0, 3], ![0, 2, 3, 0]],
      ![![0, 1, 3, 2], ![1, 0, 4, 1], ![3, 4, 0, 2], ![2, 1, 2, 0]],
      ![![0, 2, 1, 1], ![2, 0, 1, 3], ![1, 1, 0, 1], ![1, 3, 1, 0]]] :
        Fin 3 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The figure-eight triangulation has a torus cusp. -/
theorem isTorusCusped_figureEight : figureEight.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff figureEightVertexEquiv
    figureEightCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩

/-- Three tetrahedra after the move still give a torus cusp. -/
theorem isTorusCusped_three : figureEightThreeHere.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff vertexEquiv
    cuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩

/-- The figure-eight triangulation has no obstruction, so it is 1-efficient. -/
theorem isOneEfficient_figureEight : figureEight.IsOneEfficient := by
  classical
  refine isTorusCusped_figureEight.isOneEfficient_iff.2 ?_
  rintro ⟨k, Q, ω, h₁, h₂, ⟨j₀, h₃⟩, h₄⟩
  have hu : (Finset.univ : Finset figureEight.Edge) =
      {figureEight.edge false ⟨{0, 1}, rfl⟩, figureEight.edge false ⟨{0, 2}, rfl⟩} := by
    ext x; rcases edge_cases x with rfl | rfl <;> simp
  have hs : ∀ t j, ThreeDIndex.edgeSum figureEight.incidence k t j =
      k (figureEight.edge false ⟨{0, 1}, rfl⟩) * (if t then ![1, 0, 2] j else ![2, 1, 0] j : ℕ) +
      k (figureEight.edge false ⟨{0, 2}, rfl⟩) * (if t then ![1, 2, 0] j else ![0, 1, 2] j : ℕ) := by
    intro t j
    rw [ThreeDIndex.edgeSum, hu, Finset.sum_pair edges_figureEight_ne]
    simp only [incidence, (FigureEightCusp.edgeCount_figureEight t j).1,
      (FigureEightCusp.edgeCount_figureEight t j).2]
  rw [hu, Finset.sum_pair edges_figureEight_ne, Fintype.sum_bool] at h₄
  have hf := fun j => h₁ false j
  have ht := fun j => h₁ true j
  simp only [hs, Fin.forall_fin_succ, Fin.forall_fin_zero] at hf ht h₂ h₃
  have q₂ := h₂ false
  have q₃ := h₂ true
  generalize hqf : Q false = qf at *
  generalize hqt : Q true = qt at *
  fin_cases qf <;> fin_cases qt <;> cases j₀ <;> simp [hqf, hqt] at hf ht q₂ q₃ h₃ <;> omega

/-- The incidence numbers after the move. -/
theorem edgeCount_three : ∀ (i : Fin 3) (t : Fin 3) (j : Fin 3),
    figureEightThreeHere.edgeCount (edgeEquiv.symm i) t j =
      (![![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]], ![![0, 0, 1], ![0, 1, 0], ![0, 0, 1]],
        ![![0, 1, 1], ![1, 1, 0], ![2, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ℕ) i t j := by
  classical
  intro i t j
  have h : ∀ i t j, #{s : TetEdge | edgeNumber (t, s) = i ∧ s.parameterIndex = j} =
      (![![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]], ![![0, 0, 1], ![0, 1, 0], ![0, 0, 1]],
        ![![0, 1, 1], ![1, 1, 0], ![2, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ℕ) i t j := by
    decide +kernel
  rw [← h, edgeCount]
  refine congrArg Finset.card (Finset.filter_congr fun s _ => and_congr_left fun _ => ?_)
  rw [Equiv.eq_symm_apply]
  rfl

/-- Three tetrahedra after the move have no obstruction, so they are 1-efficient. -/
theorem isOneEfficient_three : figureEightThreeHere.IsOneEfficient := by
  classical
  refine isTorusCusped_three.isOneEfficient_iff.2 ?_
  rintro ⟨k, Q, ω, h₁, h₂, ⟨j₀, h₃⟩, h₄⟩
  have hs : ∀ t j, ThreeDIndex.edgeSum figureEightThreeHere.incidence k t j =
      ∑ i, k (edgeEquiv.symm i) * ((![![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]],
        ![![0, 0, 1], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 1], ![1, 1, 0], ![2, 0, 0]]] :
          Fin 3 → Fin 3 → Fin 3 → ℕ) i t j : ℕ) := fun t j =>
    (edgeEquiv.symm.sum_comp _).symm.trans
      (Finset.sum_congr rfl fun i _ => by simp only [incidence, edgeCount_three])
  rw [← edgeEquiv.symm.sum_comp k] at h₄
  simp only [Fin.sum_univ_three] at hs h₄
  have key : ∀ t, (∀ j, ω t ≤ ThreeDIndex.edgeSum figureEightThreeHere.incidence k t j) ∧
      2 * ω t + ThreeDIndex.edgeSum figureEightThreeHere.incidence k t (Q t) =
        ∑ j, ThreeDIndex.edgeSum figureEightThreeHere.incidence k t j := by
    intro t
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = Q t
      · exact hj ▸ h₂ t
      · exact (h₁ t j hj).ge
    · rw [← Finset.add_sum_erase _ _ (mem_univ (Q t)),
        Finset.sum_congr rfl fun j hj => h₁ t j (Finset.ne_of_mem_erase hj), Finset.sum_const,
        Finset.card_erase_of_mem (mem_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hpos : ∑ t, ω t < ∑ t, ThreeDIndex.edgeSum figureEightThreeHere.incidence k t (Q t) :=
    Finset.sum_lt_sum (fun t _ => h₂ t) ⟨j₀, mem_univ _, h₃⟩
  have k₀ := key (0 : Fin 3)
  have k₁ := key (1 : Fin 3)
  have k₂ := key (2 : Fin 3)
  rw [show (univ : Finset figureEightThreeHere.Tet) = ({0, 1, 2} : Finset (Fin 3)) from rfl] at hpos
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true] at hpos
  generalize ThreeDIndex.edgeSum figureEightThreeHere.incidence k (0 : Fin 3) (Q (0 : Fin 3)) = u₀
    at hpos k₀
  generalize ThreeDIndex.edgeSum figureEightThreeHere.incidence k (1 : Fin 3) (Q (1 : Fin 3)) = u₁
    at hpos k₁
  generalize ThreeDIndex.edgeSum figureEightThreeHere.incidence k (2 : Fin 3) (Q (2 : Fin 3)) = u₂
    at hpos k₂
  simp [hs, Fin.forall_fin_succ, Fin.sum_univ_three] at k₀ k₁ k₂
  omega

/-- The two old tetrahedra. -/
abbrev hereOld : Fin 2 → figureEight.Tet :=
  ![false, true]

/-- The three new tetrahedra. -/
abbrev hereNew : Fin 3 → figureEightThreeHere.Tet :=
  fun k => k

/-- No other tetrahedra are left. -/
abbrev hereKeep : {t : figureEight.Tet // t ∉ Set.range hereOld} ≃
    {t : figureEightThreeHere.Tet // t ∉ Set.range hereNew} :=
    { toFun := fun t => absurd (show t.1 ∈ Set.range ![false, true] from
        match t.1 with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩) t.2
      invFun := fun t => absurd ⟨t.1, rfl⟩ t.2
      left_inv := fun t => absurd (show t.1 ∈ Set.range ![false, true] from
        match t.1 with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩) t.2
      right_inv := fun t => absurd ⟨t.1, rfl⟩ t.2 }

/-- The orders of the vertices of the old tetrahedra among those of the bipyramid. -/
abbrev hereOldOrder : Fin 2 → Perm (Fin 4) :=
  ![1, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)]

/-- The orders of the vertices of the new tetrahedra among those of the bipyramid. -/
abbrev hereNewOrder : Fin 3 → Perm (Fin 4) :=
  ![1, swap 0 1, 1]

/-- The names of the vertices of the old tetrahedra. -/
abbrev hereOldLabel (j : Fin 2) (a : Fin 4) : Fin 5 :=
  (missedOld j).succAbove (hereOldOrder j a)

/-- The names of the vertices of the new tetrahedra. -/
abbrev hereNewLabel (k : Fin 3) (a : Fin 4) : Fin 5 :=
  (missedNew k).succAbove (hereNewOrder k a)

/-- The side and the map of vertices after the exchange at a side. -/
@[reducible] def afterExchange (x : Bool × Fin 4) : (Fin 3 × Fin 4) × Perm (Fin 4) :=
  if x.1 then ![((0, 0), 1), ((0, 0), ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
      ((2, 0), ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
      ((1, 1), ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide))] x.2
  else ![((0, 0), 1), ((0, 3), ofValues ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)),
      ((1, 3), ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)),
      ((2, 3), 1)] x.2

/-- An outer side is opposite to a vertex on the middle triangle and determines the new side. -/
theorem outer : ∀ (x : Bool × Fin 4) (j : Fin 2) (k : Fin 3) (b : Fin 4) (φ : Perm (Fin 4)),
    x.1 = hereOld j → hereOldLabel j x.2 = missedNew k →
    hereNewLabel k b = missedOld j → φ x.2 = b →
    (∀ v, v ≠ x.2 → hereNewLabel k (φ v) = hereOldLabel j v) →
    x.2 ≠ 0 ∧ ((k, b), φ) = afterExchange x := by
  decide +kernel

/-- The outer sides are glued as before. -/
theorem glued : ∀ x : Bool × Fin 4, x.2 ≠ 0 →
    figureEightThreeHere.neighbourSide (afterExchange x).1.1 (afterExchange x).1.2 =
        (afterExchange (figureEight.neighbourSide x.1 x.2)).1 ∧
      figureEightThreeHere.gluingPerm (afterExchange x).1.1 (afterExchange x).1.2 =
        (afterExchange (figureEight.neighbourSide x.1 x.2)).2 *
          figureEight.gluingPerm x.1 x.2 * (afterExchange x).2⁻¹ := by
  decide +kernel

/-- A 2–3 move between two triangulations of one space. -/
theorem nonempty_moveHere : Nonempty (TwoThreeMove figureEight figureEightThreeHere) := by
  refine ⟨{
      oldTet := hereOld, oldTet_injective := by decide, newTet := hereNew,
      newTet_injective := fun _ _ h => h, keep := hereKeep, oldOrder := hereOldOrder,
      sign_oldOrder := by decide, newOrder := hereNewOrder, sign_newOrder := by decide,
      glue_old := ?_, glue_new := ?_, glue_outer := ?_,
      ideal_keep := fun _ _ => Iff.rfl, ideal_bipyramid := fun _ _ _ _ _ => Iff.rfl }⟩
  · decide +kernel
  · decide +kernel
  · have key : ∀ (x : Bool × Fin 4) (j : Fin 2) (k : Fin 3) (b : Fin 4) (φ : Perm (Fin 4)),
        x.1 = hereOld j → hereOldLabel j x.2 = missedNew k →
        hereNewLabel k b = missedOld j → φ x.2 = b →
        (∀ v, v ≠ x.2 → hereNewLabel k (φ v) = hereOldLabel j v) →
        ∀ (j' : Fin 2) (k' : Fin 3) (b' : Fin 4) (ψ : Perm (Fin 4)),
          (figureEight.neighbourSide x.1 x.2).1 = hereOld j' →
          hereOldLabel j' (figureEight.neighbourSide x.1 x.2).2 = missedNew k' →
          hereNewLabel k' b' = missedOld j' →
          ψ (figureEight.neighbourSide x.1 x.2).2 = b' →
          (∀ v, v ≠ (figureEight.neighbourSide x.1 x.2).2 →
            hereNewLabel k' (ψ v) = hereOldLabel j' v) →
          figureEightThreeHere.neighbourSide k b = (k', b') ∧
            figureEightThreeHere.gluingPerm k b = ψ * figureEight.gluingPerm x.1 x.2 * φ⁻¹ := by
      intro x j k b φ h₁ h₂ h₄ h₅ h₆ j' k' b' ψ g₁ g₂ g₄ g₅ g₆
      obtain ⟨hx0, hx⟩ := outer x j k b φ h₁ h₂ h₄ h₅ h₆
      obtain ⟨-, hy⟩ := outer _ j' k' b' ψ g₁ g₂ g₄ g₅ g₆
      have h := glued x hx0
      rw [← hx, ← hy] at h
      exact h
    have none : ∀ t : Bool, t ∈ Set.range hereOld :=
      fun t => match t with | false => ⟨0, rfl⟩ | true => ⟨1, rfl⟩
    rintro x x' φ (⟨h, -⟩ | ⟨j, k, h₁, h₂, h₃, h₄, h₅, h₆⟩) y' ψ
      (⟨h', -⟩ | ⟨j', k', g₁, g₂, g₃, g₄, g₅, g₆⟩)
    · exact absurd (none _) h
    · exact absurd (none _) h
    · exact absurd (none _) h'
    · obtain ⟨t', b⟩ := x'
      obtain ⟨u, b'⟩ := y'
      simp only at h₃ g₃
      subst h₃ g₃
      exact key x j _ b φ h₁ h₂ h₄ h₅ h₆ j' _ b' ψ g₁ g₂ g₄ g₅ g₆

end TuraevViro.GluedTetrahedra.IndexExamples.MoveWitness

end
