import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Transfer
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Points
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorsePolynomials

/-!
# The maps of births, deaths and saddles transfer along marks added outside

Where marks are added outside the disc, the map on the coarser markings that belongs to a unit,
trace or saddle map is one, if the coarser replacement is made by the step.

## Main results

* `DiagramMatching.Refinement.isUnitMap_down`, `DiagramMatching.Refinement.isCounitMap_down`,
  `DiagramMatching.Refinement.isSaddleMap_down`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

namespace LinkMarking.Refinement

variable {μ ν : LinkMarking D} (R : μ.Refinement ν)

lemma lift_baseChain : R.lift μ.baseChain = ν.baseChain := by
  rw [baseChain, R.lift_single, Finset.map_empty, map_one]
  rfl

lemma project_baseChain : R.project ν.baseChain = μ.baseChain := by
  rw [← R.lift_baseChain, R.project_lift]

lemma lift_addArc (j : Fin μ.arcs.length) (u : μ.Chain) :
    R.lift (μ.addArc j u) = ν.addArc (R.arc j) (R.lift u) := by
  rw [addArc, R.lift_rowUp, R.row_natAdd]
  rfl

lemma project_addArc (j : Fin μ.arcs.length) (v : ν.Chain) :
    R.project (ν.addArc (R.arc j) v) = μ.addArc j (R.project v) := by
  rw [addArc, ← R.row_natAdd, R.project_rowUp]
  rfl

end LinkMarking.Refinement

namespace DiagramMatching.Refinement

lemma exists_innerArc {L M : DiagramMatching D D'} (R : L.Refinement M)
    {j : Fin M.marking.arcs.length} (hj : M.arcs j = none) :
    ∃ i, R.left.arc i = j ∧ L.arcs i = none := by
  obtain ⟨i, rfl⟩ : j ∈ Set.range R.left.arc := by
    by_contra h
    obtain ⟨j', -, hj'⟩ := R.exists_arc_mem j h
    exact Option.some_ne_none _ (hj'.symm.trans hj)
  refine ⟨i, rfl, ?_⟩
  rw [Option.eq_none_iff_forall_not_mem]
  exact fun i' hi => Option.some_ne_none _ ((R.arc_mem i i' hi).symm.trans hj)

lemma exists_innerArc_points {L M : DiagramMatching D D'} (R : L.Refinement M)
    {j : Fin M.marking.arcs.length} (hj : M.arcs j = none) {x y : M.marking.InternalMark}
    (h : M.marking.arcs.get j = (X x, X y)) :
    ∃ i m l, R.left.arc i = j ∧ L.arcs i = none ∧ L.marking.arcs.get i = (X m, X l) ∧
      R.left.mark m = x ∧ R.left.mark l = y := by
  obtain ⟨i, rfl, hi⟩ := R.exists_innerArc hj
  obtain ⟨m, l, e, -⟩ := L.marking.exists_arc_eq i
  rw [R.arcs_get_mark i hi, e, Prod.map_apply, rename_X, rename_X, Prod.mk.injEq] at h
  exact ⟨i, m, l, rfl, hi, e, X_injective h.1, X_injective h.2⟩

lemma exists_innerArc' {L M : DiagramMatching D D'} (R : L.Refinement M)
    {j : Fin M.marking'.arcs.length} (hj : M.arcs.symm j = none) :
    ∃ i, R.right.arc i = j ∧ L.arcs.symm i = none :=
  R.symm.exists_innerArc hj

lemma exists_innerArc_points' {L M : DiagramMatching D D'} (R : L.Refinement M)
    {j : Fin M.marking'.arcs.length} (hj : M.arcs.symm j = none) {x y : M.marking'.InternalMark}
    (h : M.marking'.arcs.get j = (X x, X y)) :
    ∃ i m l, R.right.arc i = j ∧ L.arcs.symm i = none ∧
      L.marking'.arcs.get i = (X m, X l) ∧ R.right.mark m = x ∧ R.right.mark l = y :=
  R.symm.exists_innerArc_points hj h

variable {E : LinkDiagram}

/-- The map that belongs to a unit is one. -/
theorem isUnitMap_down {L M : DiagramMatching E E.addCircle} (R : L.Refinement M)
    (hL : L.IsMadeBy (.birth E)) {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    (hg : M.IsUnitMap g) : L.IsUnitMap (R.down g) := by
  obtain ⟨-, hlin, j, hj, he⟩ := hg
  obtain ⟨i, rfl, hi⟩ := R.exists_innerArc' hj
  refine ⟨hL, R.isOutsideLinear_down hlin, i, hi, ?_⟩
  rw [R.down_apply, R.left.lift_baseChain, he,
    R.right.project_addArc, R.right.project_baseChain]

/-- The map that belongs to a trace is one. -/
theorem isCounitMap_down {n : ℕ} {L M : DiagramMatching E.addCircle E} (R : L.Refinement M)
    (hL : L.IsMadeBy (.death E)) {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
    {ζ : ℚ} (hg : M.IsCounitMap n ζ g) : L.IsCounitMap n ζ (R.down g) := by
  obtain ⟨-, hlin, hζ, j, m, hj, hm, he⟩ := hg
  obtain ⟨i, rfl, hi⟩ := R.exists_innerArc hj
  obtain ⟨m₀, rfl⟩ := R.mem_range_mark m hm
  have hm₀ : L.marks m₀ = none := Option.eq_none_iff_forall_not_mem.2 fun m' h =>
    Option.some_ne_none _ ((R.mark_mem m₀ m' h).symm.trans hm)
  refine ⟨hL, R.isOutsideLinear_down hlin, hζ, i, m₀, hi, hm₀, fun k => ?_⟩
  obtain ⟨h₁, h₂⟩ := he k
  refine ⟨?_, ?_⟩ <;> rw [R.down_apply, R.left.lift_smul, map_pow, rename_X]
  · rw [R.left.lift_baseChain, h₁, map_zero]
  · rw [R.left.lift_addArc, R.left.lift_baseChain, h₂]
    split
    · rw [map_smul, R.right.project_baseChain]
    · exact map_zero _

/-- The map that belongs to a map of a saddle is one. -/
theorem isSaddleMap_down {n : ℕ} {b : D.SaddleBand} {L M : DiagramMatching D (D.saddle b)}
    (R : L.Refinement M) (hL : L.IsMadeBy (.saddle D b))
    {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hg : M.IsSaddleMap n g) :
    L.IsSaddleMap n (R.down g) := by
  obtain ⟨-, hlin, j₁, j₂, j₁', j₂', x, y, a, ha, hj₁, hj₂, hj₁', hj₂', hxy, e₁, e₂, e₁', e₂',
    f₀, f₁₂, f₁, f₂⟩ := hg
  obtain ⟨i₁, m₀, m₃, rfl, hi₁, g₁, hm₀, hm₃⟩ := R.exists_innerArc_points hj₁ e₁
  obtain ⟨i₂, m₂, m₁, rfl, hi₂, g₂, hm₂, hm₁⟩ := R.exists_innerArc_points hj₂ e₂
  obtain ⟨i₁', l₀, l₁, rfl, hi₁', g₁', hl₀, hl₁⟩ :=
    R.exists_innerArc_points' hj₁' e₁'
  obtain ⟨i₂', l₂, l₃, rfl, hi₂', g₂', hl₂, hl₃⟩ :=
    R.exists_innerArc_points' hj₂' e₂'
  have hx : ∀ i, R.left.mark (![m₀, m₁, m₂, m₃] i) = x i := by
    intro i; fin_cases i <;> assumption
  have hy : ∀ i, R.right.retract (y i) = ![l₀, l₁, l₂, l₃] i := by
    intro i
    fin_cases i
    exacts [(congrArg _ hl₀.symm).trans (R.right.retract_mark _),
      (congrArg _ hl₁.symm).trans (R.right.retract_mark _),
      (congrArg _ hl₂.symm).trans (R.right.retract_mark _),
      (congrArg _ hl₃.symm).trans (R.right.retract_mark _)]
  have he : ∀ i j k : Fin 4, R.right.retractRing
      (halfTripleSum n (X (y i) : M.marking'.Ring) (X (y j)) (X (y k))) =
        halfTripleSum n (X (![l₀, l₁, l₂, l₃] i) : L.marking'.Ring) (X (![l₀, l₁, l₂, l₃] j))
          (X (![l₀, l₁, l₂, l₃] k)) := fun i j k => by
    rw [halfTripleSum_eq, halfTripleSum_eq]
    refine (map_rat_smul R.right.retractRing.toAddMonoidHom _ _).trans (congrArg _ ?_)
    rw [← hy i, ← hy j, ← hy k, ← R.right.retractRing_X, ← R.right.retractRing_X,
      ← R.right.retractRing_X]
    exact map_tripleSum R.right.retractRing n _ _ _
  refine ⟨hL, R.isOutsideLinear_down hlin, i₁, i₂, i₁', i₂', ![m₀, m₁, m₂, m₃],
    ![l₀, l₁, l₂, l₃], a, ha, hi₁, hi₂, hi₁', hi₂', fun i => ?_, g₁, g₂, g₁', g₂', ?_⟩
  · have := R.retract_mem _ _ (hxy i)
    rwa [hy, ← hx, R.left.retract_mark] at this
  intro e v w w₁ w₂ w₁₂
  simp only [e, v, w, w₁, w₂, w₁₂, R.down_apply, R.left.lift_addArc, R.left.lift_baseChain,
    f₀, f₁₂, f₁, f₂, map_smul, map_neg, map_add, map_sub, R.right.project_smul, he,
    R.right.project_addArc, R.right.project_baseChain,
    and_self]

end DiagramMatching.Refinement

end Canon.LinkHomology.KhovanovRozansky

end
