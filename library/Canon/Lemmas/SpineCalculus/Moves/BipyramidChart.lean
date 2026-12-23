/-
The chart of two tetrahedra glued along a face.
-/
import Canon.Lemmas.SpineCalculus.Carried.CellwiseIsotopy
import Canon.Lemmas.SpineCalculus.Moves.Pieces

/-!
# The chart of two glued tetrahedra

Two tetrahedra glued along a face are the halves of one tetrahedron cut at the middle of an edge:
the middle takes the place of a vertex `c` of the face and the ends of the edge those of the two
opposite vertices. So a side of a quasi-regular triangulation gives a chart of the space by a
tetrahedron, injective inside and with open image there, whose boundary is the four remaining
sides of the two tetrahedra.

## Main definitions

* `SpineCalculus.sideChart`: the chart at a side.
* `SpineCalculus.sideHalf`, `SpineCalculus.sideFarHalf`: the two tetrahedra inside the chart.

## Main results

* `SpineCalculus.sideChart_inj`, `SpineCalculus.isOpen_image_sideChart`.
* `SpineCalculus.notMem_image_sideChart`: no point of an edge is inside the chart.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

/-- A vertex other than the given one. -/
def pivot (a : Fin 4) : Fin 4 :=
  a + 1

/-- The pivot differs from its vertex. -/
theorem pivot_ne : ∀ a : Fin 4, pivot a ≠ a := by decide

/-- The coordinates in the chart of a point of the first tetrahedron. -/
def halfCoord (a : Fin 4) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = a then y a + y (pivot a) / 2 else if i = pivot a then y (pivot a) / 2 else y i

/-- The coordinates in the first tetrahedron of a point of its half of the chart. -/
def splitCoord (a : Fin 4) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i = a then z a - z (pivot a) else if i = pivot a then 2 * z (pivot a) else z i

/-- The two coordinate changes are inverse. -/
theorem splitCoord_halfCoord (a : Fin 4) (y : Fin 4 → ℝ) : splitCoord a (halfCoord a y) = y := by
  ext i
  obtain rfl | ha := eq_or_ne i a
  · simp [splitCoord, halfCoord, pivot_ne i]
  obtain rfl | hp := eq_or_ne i (pivot a)
  · simp [splitCoord, halfCoord, pivot_ne a]
    ring
  · simp [splitCoord, halfCoord, ha, hp]

/-- The two coordinate changes are inverse. -/
theorem halfCoord_splitCoord (a : Fin 4) (z : Fin 4 → ℝ) : halfCoord a (splitCoord a z) = z := by
  ext i
  obtain rfl | ha := eq_or_ne i a
  · simp [splitCoord, halfCoord, pivot_ne i]
  obtain rfl | hp := eq_or_ne i (pivot a)
  · simp [splitCoord, halfCoord, pivot_ne a]
  · simp [splitCoord, halfCoord, ha, hp]

/-- A point of the first tetrahedron lands in the chart. -/
theorem halfCoord_mem {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (a : Fin 4) :
    halfCoord a y ∈ stdSimplex ℝ (Fin 4) := by
  have h := hy.1 a
  have h' := hy.1 (pivot a)
  refine ⟨fun i => ?_, ?_⟩
  · unfold halfCoord
    split_ifs <;> first | linarith | exact hy.1 i
  · rw [← hy.2]
    fin_cases a <;> simp [halfCoord, pivot, Fin.sum_univ_four] <;> ring

/-- A point of the first half of the chart lies in the first tetrahedron. -/
theorem splitCoord_mem {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4}
    (h : z (pivot a) ≤ z a) : splitCoord a z ∈ stdSimplex ℝ (Fin 4) := by
  have h' := hz.1 (pivot a)
  refine ⟨fun i => ?_, ?_⟩
  · unfold splitCoord
    split_ifs <;> first | linarith | exact hz.1 i
  · rw [← hz.2]
    fin_cases a <;> simp [splitCoord, pivot, Fin.sum_univ_four] <;> ring

/-- The first tetrahedron inside the chart. -/
def sideHalf (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨halfCoord a y, halfCoord_mem y.2 a⟩

/-- The second tetrahedron inside the chart, by the gluing `g` from the first. -/
def sideFarHalf (a : Fin 4) (g : Equiv.Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) :
    stdSimplex ℝ (Fin 4) :=
  renamePoint (Equiv.swap a (pivot a)) (sideHalf a (renamePoint g⁻¹ y))

/-- The first tetrahedron enters the chart continuously. -/
theorem continuous_sideHalf (a : Fin 4) : Continuous (sideHalf a) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : ∀ j : Fin 4, Continuous fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  unfold halfCoord
  split_ifs
  exacts [(h _).add ((h _).div_const _), (h _).div_const _, h i]

/-- Renaming is continuous. -/
theorem continuous_renamePoint (g : Equiv.Perm (Fin 4)) : Continuous (renamePoint g) :=
  (Continuous.subtype_mk (f := fun x : stdSimplex ℝ (Fin 4) => fun a => (x : Fin 4 → ℝ) (g.symm a))
    (continuous_pi fun a => (continuous_apply (g.symm a)).comp continuous_subtype_val) _ :)

/-- The second tetrahedron enters the chart continuously. -/
theorem continuous_sideFarHalf (a : Fin 4) (g : Equiv.Perm (Fin 4)) :
    Continuous (sideFarHalf a g) :=
  (continuous_renamePoint _).comp ((continuous_sideHalf a).comp (continuous_renamePoint _))

/-- A point of the chart has a vanishing coordinate exactly when its point of the first
tetrahedron has one off the apex. -/
theorem exists_sideHalf_eq_zero_iff (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) :
    (∃ i, (sideHalf a y : Fin 4 → ℝ) i = 0) ↔ ∃ o ≠ a, (y : Fin 4 → ℝ) o = 0 := by
  have h := pivot_ne a
  show (∃ i, halfCoord a y i = 0) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    unfold halfCoord at hi
    split_ifs at hi with h1 h2
    · have h₁ : 0 ≤ (y : Fin 4 → ℝ) a := y.2.1 a
      have h₂ : 0 ≤ (y : Fin 4 → ℝ) (pivot a) := y.2.1 _
      exact ⟨pivot a, h, by linarith⟩
    · exact ⟨pivot a, h, by linarith⟩
    · exact ⟨i, h1, hi⟩
  · rintro ⟨o, ho, hy⟩
    refine ⟨o, ?_⟩
    rcases eq_or_ne o (pivot a) with rfl | hp
    · simp [halfCoord, h, hy]
    · simp [halfCoord, ho, hp, hy]

/-- The same for the second tetrahedron. -/
theorem exists_sideFarHalf_eq_zero_iff (a : Fin 4) (g : Equiv.Perm (Fin 4))
    (y : stdSimplex ℝ (Fin 4)) :
    (∃ i, (sideFarHalf a g y : Fin 4 → ℝ) i = 0) ↔ ∃ o ≠ g a, (y : Fin 4 → ℝ) o = 0 := by
  have h : (∃ i, (sideFarHalf a g y : Fin 4 → ℝ) i = 0) ↔
      ∃ i, (sideHalf a (renamePoint g⁻¹ y) : Fin 4 → ℝ) i = 0 :=
    ⟨fun ⟨i, hi⟩ => ⟨(Equiv.swap a (pivot a)).symm i, hi⟩, fun ⟨i, hi⟩ =>
      ⟨Equiv.swap a (pivot a) i, (congrArg _ (Equiv.symm_apply_apply _ i)).trans hi⟩⟩
  rw [h, exists_sideHalf_eq_zero_iff]
  constructor
  · rintro ⟨o, ho, hy⟩
    exact ⟨g o, g.injective.ne ho, hy⟩
  · rintro ⟨o, ho, hy⟩
    refine ⟨g.symm o, fun e => ho (by rw [← e, Equiv.apply_symm_apply]), ?_⟩
    show (y : Fin 4 → ℝ) (g (g.symm o)) = 0
    rw [Equiv.apply_symm_apply, hy]

/-- On the common side the two tetrahedra enter alike. -/
theorem sideFarHalf_rename (a : Fin 4) (g : Equiv.Perm (Fin 4)) {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) a = 0) : sideFarHalf a g (renamePoint g y) = sideHalf a y := by
  have h := pivot_ne a
  rw [sideFarHalf, renamePoint_renamePoint, inv_mul_cancel, renamePoint_one]
  refine Subtype.ext (funext fun i => ?_)
  show halfCoord a y ((Equiv.swap a (pivot a)).symm i) = halfCoord a y i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> simp_all [halfCoord]

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hT : T.IsQuasiRegular)
  (s : T.Tet × Fin 4)

/-- The chart of the two tetrahedra at a side. -/
def sideChart (z : stdSimplex ℝ (Fin 4)) : M :=
  if h : (z : Fin 4 → ℝ) (pivot s.2) ≤ (z : Fin 4 → ℝ) s.2 then
    tetMap hT s.1 ⟨_, splitCoord_mem z.2 h⟩
  else tetMap hT (otherSide T s).1 (renamePoint (sideGluing T s)
    ⟨_, splitCoord_mem (renamePoint (Equiv.swap s.2 (pivot s.2)) z).2
      (show (z : Fin 4 → ℝ) ((Equiv.swap s.2 (pivot s.2)).symm (pivot s.2)) ≤
          (z : Fin 4 → ℝ) ((Equiv.swap s.2 (pivot s.2)).symm s.2) by
        simpa using le_of_not_ge h)⟩)

/-- Corresponding points of a side and its partner are one point. -/
theorem tetMap_otherSide {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) s.2 = 0) :
    tetMap hT (otherSide T s).1 (renamePoint (sideGluing T s) y) = tetMap hT s.1 y :=
  tetrahedronMap_sideGluing T s (simplexPoint hT _ y) (simplexPoint hT _ _) hy rfl

/-- The chart on the first tetrahedron. -/
theorem sideChart_sideHalf (y : stdSimplex ℝ (Fin 4)) :
    sideChart hT s (sideHalf s.2 y) = tetMap hT s.1 y := by
  have h : (sideHalf s.2 y : Fin 4 → ℝ) (pivot s.2) ≤ (sideHalf s.2 y : Fin 4 → ℝ) s.2 := by
    have : 0 ≤ y.1 s.2 := y.2.1 s.2
    show halfCoord s.2 y.1 (pivot s.2) ≤ halfCoord s.2 y.1 s.2
    simp [halfCoord, pivot_ne]
    linarith
  rw [sideChart, dif_pos h]
  exact congrArg (tetMap hT s.1) (Subtype.ext (splitCoord_halfCoord s.2 y.1))

/-- The chart on the second tetrahedron. -/
theorem sideChart_sideFarHalf (y : stdSimplex ℝ (Fin 4)) :
    sideChart hT s (sideFarHalf s.2 (sideGluing T s) y) = tetMap hT (otherSide T s).1 y := by
  set a := s.2
  set g := sideGluing T s
  have hp := pivot_ne a
  obtain ⟨y', rfl⟩ : ∃ y', renamePoint g y' = y :=
    ⟨renamePoint g⁻¹ y, by rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
  rcases (y'.2.1 a).eq_or_lt with h0 | hpos
  · rw [sideFarHalf_rename a g h0.symm, sideChart_sideHalf, tetMap_otherSide hT s h0.symm]
  · rw [sideFarHalf, renamePoint_renamePoint, inv_mul_cancel, renamePoint_one, sideChart, dif_neg]
    · refine congrArg (tetMap hT _) (congrArg (renamePoint g) (Subtype.ext ?_))
      have hh : renamePoint (Equiv.swap a (pivot a))
          (renamePoint (Equiv.swap a (pivot a)) (sideHalf a y')) = sideHalf a y' := by
        rw [renamePoint_renamePoint, Equiv.swap_mul_self, renamePoint_one]
      show splitCoord a _ = _
      rw [hh]
      exact splitCoord_halfCoord a y'.1
    · show ¬halfCoord a y'.1 ((Equiv.swap a (pivot a)).symm (pivot a)) ≤
        halfCoord a y'.1 ((Equiv.swap a (pivot a)).symm a)
      simp [halfCoord, hp]
      linarith

/-- Every point of the chart comes from one of the two tetrahedra. -/
theorem exists_sideHalf_or_sideFarHalf (z : stdSimplex ℝ (Fin 4)) :
    (∃ y, sideHalf s.2 y = z) ∨ ∃ y, sideFarHalf s.2 (sideGluing T s) y = z := by
  by_cases h : (z : Fin 4 → ℝ) (pivot s.2) ≤ (z : Fin 4 → ℝ) s.2
  · exact .inl ⟨⟨_, splitCoord_mem z.2 h⟩, Subtype.ext (halfCoord_splitCoord s.2 z.1)⟩
  · set τ := Equiv.swap s.2 (pivot s.2)
    refine .inr ⟨renamePoint (sideGluing T s) ⟨_, splitCoord_mem (renamePoint τ z).2
      (show (z : Fin 4 → ℝ) (τ.symm (pivot s.2)) ≤ (z : Fin 4 → ℝ) (τ.symm s.2) by
        simpa [τ] using le_of_not_ge h)⟩, ?_⟩
    rw [sideFarHalf, renamePoint_renamePoint, inv_mul_cancel, renamePoint_one]
    refine (congrArg (renamePoint τ) (Subtype.ext (halfCoord_splitCoord s.2 _))).trans
      (b := renamePoint τ (renamePoint τ z)) ?_
    rw [renamePoint_renamePoint, Equiv.swap_mul_self, renamePoint_one]

/-- The chart is continuous. -/
theorem continuous_sideChart : Continuous (sideChart hT s) := by
  let q : stdSimplex ℝ (Fin 4) ⊕ stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) :=
    Sum.elim (sideHalf s.2) (sideFarHalf s.2 (sideGluing T s))
  have hq : Continuous q := (continuous_sideHalf _).sumElim (continuous_sideFarHalf _ _)
  have hs : Function.Surjective q := fun z => by
    rcases exists_sideHalf_or_sideFarHalf s z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨.inl y, rfl⟩, ⟨.inr y, rfl⟩]
  rw [(hq.isClosedMap.isQuotientMap hq hs).continuous_iff]
  refine ((continuous_tetMap hT s.1).sumElim (continuous_tetMap hT (otherSide T s).1)).congr
    fun y => ?_
  rcases y with y | y
  exacts [(sideChart_sideHalf hT s y).symm, (sideChart_sideFarHalf hT s y).symm]

/-- A point inside the chart is in no other tetrahedron, and in the two only at that point. -/
theorem sideHalf_or_sideFarHalf_eq {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ o ≠ s.2, (y : Fin 4 → ℝ) o ≠ 0) {u : T.Tet} {x : stdSimplex ℝ (Fin 4)}
    (h : tetMap hT s.1 y = tetMap hT u x) :
    (u = s.1 ∧ sideHalf s.2 x = sideHalf s.2 y) ∨
      (u = (otherSide T s).1 ∧ sideFarHalf s.2 (sideGluing T s) x = sideHalf s.2 y) := by
  by_cases h0 : (y : Fin 4 → ℝ) s.2 = 0
  · have hiff : ∀ b, (y : Fin 4 → ℝ) b = 0 ↔ b = s.2 := fun b =>
      ⟨fun hb => by_contra fun hne => hy b hne hb, fun hb => hb ▸ h0⟩
    rcases eq_or_of_tetrahedronMap_eq_of_side T s (x := simplexPoint hT s.1 y) hiff
      (y := simplexPoint hT u x) h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact .inl ⟨rfl, congrArg _ (Subtype.ext hx)⟩
    · refine .inr ⟨rfl, ?_⟩
      rw [show x = renamePoint (sideGluing T s) y from Subtype.ext hx, sideFarHalf_rename _ _ h0]
  · obtain ⟨rfl, rfl⟩ := eq_of_tetMap_eq_of_forall_ne_zero hT
      (fun b => if hb : b = s.2 then hb ▸ h0 else hy b hb) h
    exact .inl ⟨rfl, rfl⟩

/-- The same from the second tetrahedron. -/
theorem sideFarHalf_or_sideHalf_eq {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ o ≠ sideGluing T s s.2, (y : Fin 4 → ℝ) o ≠ 0) {u : T.Tet}
    {x : stdSimplex ℝ (Fin 4)} (h : tetMap hT (otherSide T s).1 y = tetMap hT u x) :
    (u = s.1 ∧ sideHalf s.2 x = sideFarHalf s.2 (sideGluing T s) y) ∨
      (u = (otherSide T s).1 ∧
        sideFarHalf s.2 (sideGluing T s) x = sideFarHalf s.2 (sideGluing T s) y) := by
  obtain ⟨y', rfl⟩ : ∃ y', renamePoint (sideGluing T s) y' = y :=
    ⟨renamePoint (sideGluing T s)⁻¹ y, by
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
  have hy' : ∀ o ≠ s.2, (y' : Fin 4 → ℝ) o ≠ 0 := fun o ho h0 =>
    hy _ ((sideGluing T s).injective.ne ho)
      ((congrArg _ (Equiv.symm_apply_apply _ o)).trans h0)
  by_cases h0 : (y' : Fin 4 → ℝ) s.2 = 0
  · rw [tetMap_otherSide hT s h0] at h
    rw [sideFarHalf_rename _ _ h0]
    exact sideHalf_or_sideFarHalf_eq hT s hy' h
  · obtain ⟨rfl, rfl⟩ := eq_of_tetMap_eq_of_forall_ne_zero hT (fun b => by
      obtain ⟨c, rfl⟩ := (sideGluing T s).surjective b
      show (y' : Fin 4 → ℝ) ((sideGluing T s).symm (sideGluing T s c)) ≠ 0
      rw [Equiv.symm_apply_apply]
      exact if hc : c = s.2 then hc ▸ h0 else hy' c hc) h
    exact .inr ⟨rfl, rfl⟩

/-- A point inside the chart is met in the two tetrahedra at that point and nowhere else. -/
theorem eq_of_sideChart_eq_tetMap {z : stdSimplex ℝ (Fin 4)} (hz : ∀ i, (z : Fin 4 → ℝ) i ≠ 0)
    {u : T.Tet} {x : stdSimplex ℝ (Fin 4)} (h : sideChart hT s z = tetMap hT u x) :
    (u = s.1 ∧ sideHalf s.2 x = z) ∨
      (u = (otherSide T s).1 ∧ sideFarHalf s.2 (sideGluing T s) x = z) := by
  rcases exists_sideHalf_or_sideFarHalf s z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [sideChart_sideHalf] at h
    exact sideHalf_or_sideFarHalf_eq hT s (fun o ho h0 =>
      let ⟨i, hi⟩ := (exists_sideHalf_eq_zero_iff _ _).2 ⟨o, ho, h0⟩
      hz i hi) h
  · rw [sideChart_sideFarHalf] at h
    exact sideFarHalf_or_sideHalf_eq hT s (fun o ho h0 =>
      let ⟨i, hi⟩ := (exists_sideFarHalf_eq_zero_iff _ _ _).2 ⟨o, ho, h0⟩
      hz i hi) h

/-- Inside, the chart is injective. -/
theorem sideChart_inj {z z' : stdSimplex ℝ (Fin 4)} (hz : ∀ i, (z : Fin 4 → ℝ) i ≠ 0)
    (h : sideChart hT s z' = sideChart hT s z) : z' = z := by
  rcases exists_sideHalf_or_sideFarHalf s z' with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [sideChart_sideHalf] at h
    rcases eq_of_sideChart_eq_tetMap hT s hz h.symm with ⟨-, he⟩ | ⟨hu, -⟩
    · exact he
    · exact absurd hu.symm (otherSide_fst_ne hT s)
  · rw [sideChart_sideFarHalf] at h
    rcases eq_of_sideChart_eq_tetMap hT s hz h.symm with ⟨hu, -⟩ | ⟨-, he⟩
    · exact absurd hu (otherSide_fst_ne hT s)
    · exact he

/-- The image of the inside of the chart is open. -/
theorem isOpen_image_sideChart [T2Space M] :
    IsOpen (sideChart hT s '' {z | ∀ i, (z : Fin 4 → ℝ) i ≠ 0}) := by
  have hC : IsClosed ((⋃ u : {u : T.Tet // u ≠ s.1 ∧ u ≠ (otherSide T s).1},
      Set.range (tetMap hT u.1)) ∪
        sideChart hT s '' {z | ∃ i, (z : Fin 4 → ℝ) i = 0}) := by
    refine (isClosed_iUnion_of_finite fun u : {u : T.Tet // u ≠ s.1 ∧ u ≠ (otherSide T s).1} =>
      (isCompact_range (continuous_tetMap hT u.1)).isClosed).union ?_
    refine (IsClosed.isCompact ?_).image (continuous_sideChart hT s) |>.isClosed
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  convert hC.isOpen_compl using 1
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩ (h | ⟨z', ⟨i, hi⟩, h⟩)
    · obtain ⟨⟨u, hu⟩, x, hx⟩ := Set.mem_iUnion.1 h
      rcases eq_of_sideChart_eq_tetMap hT s hz hx.symm with ⟨he, -⟩ | ⟨he, -⟩
      exacts [hu.1 he, hu.2 he]
    · exact hz i (sideChart_inj hT s hz h ▸ hi)
  · intro hp
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hp
    obtain ⟨u, x, rfl⟩ := exists_tetMap_eq hT p
    obtain ⟨z, hz⟩ : ∃ z, sideChart hT s z = tetMap hT u x := by
      rcases eq_or_ne u s.1 with rfl | hu
      · exact ⟨_, sideChart_sideHalf hT s x⟩
      rcases eq_or_ne u (otherSide T s).1 with rfl | hu'
      · exact ⟨_, sideChart_sideFarHalf hT s x⟩
      exact absurd (Set.mem_iUnion (s := fun v : {v : T.Tet // v ≠ s.1 ∧ v ≠ (otherSide T s).1} =>
        Set.range (tetMap hT v.1)).2 ⟨⟨u, hu, hu'⟩, x, rfl⟩) hp.1
    exact ⟨z, fun i hi => hp.2 ⟨z, ⟨i, hi⟩, hz⟩, hz⟩

/-- No point of an edge is inside the chart. -/
theorem notMem_image_sideChart {p : M} {e : T.Edge} (hp : p ∈ T.edgeSet e) :
    p ∉ sideChart hT s '' {z | ∀ i, (z : Fin 4 → ℝ) i ≠ 0} := by
  obtain ⟨u, l, x, -, hx, rfl⟩ := hp
  rintro ⟨z, hz, h⟩
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 4, i ≠ j ∧ i ∉ l.1 ∧ j ∉ l.1 := by
    have h2 : (l.1ᶜ).card = 2 := by rw [Finset.card_compl, l.2]; rfl
    obtain ⟨i, j, hij, hc⟩ := Finset.card_eq_two.1 h2
    exact ⟨i, j, hij, Finset.mem_compl.1 (by simp [hc]), Finset.mem_compl.1 (by simp [hc])⟩
  set x' : stdSimplex ℝ (Fin 4) := ⟨x.1, x.2.1⟩
  have h' : sideChart hT s z = tetMap hT u x' := h
  rcases eq_of_sideChart_eq_tetMap hT s hz h' with ⟨-, he⟩ | ⟨-, he⟩
  · obtain ⟨o, hoa, ho⟩ : ∃ o ≠ s.2, (x : Fin 4 → ℝ) o = 0 :=
      if hia : i = s.2 then ⟨j, fun hja => hij (hia.trans hja.symm), hx j hj⟩
      else ⟨i, hia, hx i hi⟩
    obtain ⟨k, hk⟩ := (exists_sideHalf_eq_zero_iff s.2 x').2 ⟨o, hoa, ho⟩
    exact hz k (he ▸ hk)
  · obtain ⟨o, hoa, ho⟩ : ∃ o ≠ sideGluing T s s.2, (x : Fin 4 → ℝ) o = 0 :=
      if hia : i = sideGluing T s s.2 then
        ⟨j, fun hja => hij (hia.trans hja.symm), hx j hj⟩
      else ⟨i, hia, hx i hi⟩
    obtain ⟨k, hk⟩ :=
      (exists_sideFarHalf_eq_zero_iff s.2 (sideGluing T s) x').2 ⟨o, hoa, ho⟩
    exact hz k (he ▸ hk)

/-- Homeomorphisms to the ball read the boundary of the chart as vanishing coordinates. -/
theorem exists_ball_sideChart :
    ∃ Θ : stdSimplex ℝ (Fin 4) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ z, ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ∃ i, (z : Fin 4 → ℝ) i = 0) ∧
        {z : stdSimplex ℝ (Fin 4) | ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ < 1} =
          {z : stdSimplex ℝ (Fin 4) | ∀ i, (z : Fin 4 → ℝ) i ≠ 0} := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_closedBall_boundary 3
  refine ⟨Θ, hΘ, Set.ext fun z => ?_⟩
  have hle : ‖(Θ z : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := mem_closedBall_zero_iff.1 (Θ z).2
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_iff_le_and_ne, and_iff_right hle, ne_eq, hΘ]
  push Not
  rfl

end SpineCalculus

end
