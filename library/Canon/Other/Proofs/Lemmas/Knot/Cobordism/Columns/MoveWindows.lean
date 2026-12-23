import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.InnerRuns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MoveTangle
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# The windows of the steps of Reidemeister moves

A little larger than the disc over which a Reidemeister move is swept out, the slices before and
after it are steadily descending tangles: the visits of the bigon and of the triangle have levels
that their sides keep, and a curl is one crossing. So the column of the move is an isotopy window.

## Main results

* `LinkHomology.ReidemeisterMove.exists_visitLevels_oldSides`,
  `LinkHomology.ReidemeisterThreeData.exists_visitLevels`;
* `LinkCobordism.IsLocalIsotopyPiece.exists_isotopyWindow_of_move`,
  `LinkCobordism.IsLocalIsotopyPiece.exists_isotopyWindow_of_unmove`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open LinkHomology

namespace LinkHomology

variable {D D' : LinkDiagram}

/-- The visit at a slot is the upper one at the odd slots. -/
private theorem visitOfSlot_eq (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) :
    D.visitOfSlot x = (x.1, decide ((x.2 : ℕ) % 2 = 1)) := by
  obtain ⟨i, k⟩ := x
  fin_cases k <;> simp [LinkDiagram.visitOfSlot]

/-- Turning a crossing by a right angle exchanges the upper and the lower visit. -/
private theorem visitOfSlot_add (D : LinkDiagram) (x : Fin D.numCrossings) (k : Fin 4) (p : Bool) :
    D.visitOfSlot (x, k + if p then 3 else 1) = (x, !decide ((k : ℕ) % 2 = 1)) := by
  rw [visitOfSlot_eq]
  have : ∀ k : Fin 4, ∀ p : Bool, decide (((k + if p then 3 else 1 : Fin 4) : ℕ) % 2 = 1) =
      !decide ((k : ℕ) % 2 = 1) := by decide
  exact congrArg (Prod.mk x) (this k p)

/-- The visits at the six ends of the sides of a triangle, before and after the slide, for a
sliding strand that is the upper one exactly when `σ`. -/
private theorem visits_of_sides (M : ReidemeisterThreeData D D') (σ : Bool)
    (hσ : σ = decide ((M.s : ℕ) % 2 = 1)) :
    let v : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Bool :=
      fun x => (x.1, decide ((x.2 : ℕ) % 2 = 1))
    let z : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x =>
      if (M.s : ℕ) % 2 = 1 then D.triangleSlide M.crossingA M.crossingB M.crossingC M.s M.t M.u x
      else D.triangleSlide M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s x
    (v (M.crossingA, M.s) = (M.crossingA, σ) ∧ v (M.crossingB, M.t) = (M.crossingB, σ) ∧
      v (M.crossingB, M.t + cornerTurn M.s) = (M.crossingB, !σ) ∧
      v (M.crossingC, M.u) = (M.crossingC, !σ) ∧
      v (M.crossingC, M.u + cornerTurn M.s) = (M.crossingC, σ) ∧
      v (M.crossingA, M.s - cornerTurn M.s) = (M.crossingA, !σ)) ∧
    v (z (M.crossingA, M.s)) = (M.crossingB, σ) ∧ v (z (M.crossingB, M.t)) = (M.crossingA, σ) ∧
      v (z (M.crossingB, M.t + cornerTurn M.s)) = (M.crossingC, !σ) ∧
      v (z (M.crossingC, M.u)) = (M.crossingB, !σ) ∧
      v (z (M.crossingC, M.u + cornerTurn M.s)) = (M.crossingA, !σ) ∧
      v (z (M.crossingA, M.s - cornerTurn M.s)) = (M.crossingC, σ) := by
  intro v z
  have hAB : M.crossingA ≠ M.crossingB := by
    simp [ReidemeisterThreeData.crossingA, ReidemeisterThreeData.crossingB, lastThreeCrossing,
      Fin.ext_iff]
  have hBC : M.crossingB ≠ M.crossingC := by
    simp [ReidemeisterThreeData.crossingB, ReidemeisterThreeData.crossingC, lastThreeCrossing,
      Fin.ext_iff]
  have hCA : M.crossingC ≠ M.crossingA := by
    simp [ReidemeisterThreeData.crossingA, ReidemeisterThreeData.crossingC, lastThreeCrossing,
      Fin.ext_iff]
  have hpar : ∀ s t u : Fin 4, (t : ℕ) % 2 = (s : ℕ) % 2 → (u : ℕ) % 2 ≠ (s : ℕ) % 2 →
      let q : Fin 4 → Bool := fun k => decide ((k : ℕ) % 2 = 1)
      q t = q s ∧ q u = !q s ∧ q (t + 2) = q s ∧ q (s + 2) = q s ∧ q (u + 2) = !q s ∧
        q (t + 1) = !q s ∧ q (t + 3) = !q s ∧ q (s + 1) = !q s ∧ q (s + 3) = !q s ∧
        q (u + 1) = q s ∧ q (u + 3) = q s := by decide
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁⟩ := hpar _ _ _ M.t_parity M.u_parity
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ :=
    D.toUnorientedDiagram.triangleSlide_apply M.s M.t M.u hAB hBC hCA
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂⟩ :=
    D.toUnorientedDiagram.triangleSlide_apply M.u (M.t + 3) M.s hBC.symm hAB.symm hCA.symm
  have hfin : ∀ t : Fin 4, t + 3 + 1 = t ∧ t + 3 + 2 = t + 1 ∧ t + 3 + 3 = t + 2 ∧
      t - 1 = t + 3 ∧ t - 3 = t + 1 := by decide
  obtain ⟨f₁, f₂, f₃, -, -⟩ := hfin M.t
  simp only [f₁, f₂, f₃] at k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀
  obtain ⟨-, -, -, g₄, g₅⟩ := hfin M.s
  by_cases hs : (M.s : ℕ) % 2 = 1
  · have hct : cornerTurn M.s = 1 := by simp [cornerTurn, hs]
    simp only [v, z, hs, if_true, hct, g₄, h₁, h₃, h₅, h₇, h₉, h₁₁, p₁, p₂, p₃, p₄, p₅, p₆, p₇,
      p₈, p₉, p₁₀, p₁₁, hσ, and_self]
  · have hct : cornerTurn M.s = 3 := by simp [cornerTurn, hs]
    simp only [v, z, hs, if_false, hct, g₅, k₁, k₃, k₅, k₇, k₉, k₁₁, p₁, p₂,
      p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, hσ, and_self]

/-- The visits of the two diagrams of a third move have levels, lower below and higher above,
which the sides of the two triangles keep. -/
theorem ReidemeisterThreeData.exists_visitLevels (M : ReidemeisterThreeData D D') :
    (∃ lev : Fin D.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
        (M.crossingC, M.u + cornerTurn M.s)],
        lev (D.visitOfSlot (D.edge y)) = lev (D.visitOfSlot y)) ∧
    ∃ lev : Fin D'.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ [(M.crossingA, M.s), (M.crossingB, M.t + cornerTurn M.s),
          (M.crossingC, M.u + cornerTurn M.s)].map
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u),
        lev (D'.visitOfSlot (D'.edge y)) = lev (D'.visitOfSlot y) := by
  let one : Bool → ℝ := fun b => if b then 1 else 0
  generalize hσ : decide ((M.s : ℕ) % 2 = 1) = σ
  obtain ⟨⟨v₁, v₂, v₃, v₄, v₅, v₆⟩, z₁, z₂, z₃, z₄, z₅, z₆⟩ := visits_of_sides M σ hσ.symm
  -- the middle strand is one above the bottom and one below the top
  let lev : Fin D.numCrossings × Bool → ℝ := fun v =>
    if v.1 = M.crossingB then 2 * one v.2
    else if v.1 = M.crossingA then one v.2 + one σ else one v.2 + one (!σ)
  have hlt : ∀ x, lev (x, false) < lev (x, true) := fun x => by
    simp only [lev, one]
    split_ifs <;> norm_num at *
  obtain ⟨e₁, e₂, e₃⟩ : lev (M.crossingB, σ) = lev (M.crossingA, σ) ∧
      lev (M.crossingC, !σ) = lev (M.crossingB, !σ) ∧
      lev (M.crossingA, !σ) = lev (M.crossingC, σ) := by
    cases σ <;> norm_num [lev, one, crossingA, crossingB, crossingC, lastThreeCrossing, Fin.ext_iff]
  let lev' : Fin D'.numCrossings × Bool → ℝ := fun v =>
    lev (Equiv.swap M.crossingA M.crossingB (Fin.cast M.numCrossings_eq.symm v.1), v.2)
  refine ⟨⟨lev, hlt, ?_⟩, lev', fun x => hlt _, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [show D.edge (M.crossingA, M.s) = (M.crossingB, M.t) from M.edge_ab,
        visitOfSlot_eq, visitOfSlot_eq]
      exact (congrArg lev v₂).trans (e₁.trans (congrArg lev v₁).symm)
    · rw [show D.edge (M.crossingB, M.t + cornerTurn M.s) = (M.crossingC, M.u) from M.edge_bc,
        visitOfSlot_eq, visitOfSlot_eq]
      exact (congrArg lev v₄).trans (e₂.trans (congrArg lev v₃).symm)
    · rw [show D.edge (M.crossingC, M.u + cornerTurn M.s) =
          (M.crossingA, M.s - cornerTurn M.s) from M.edge_ca,
        visitOfSlot_eq, visitOfSlot_eq]
      exact (congrArg lev v₆).trans (e₃.trans (congrArg lev v₅).symm)
  · simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    rw [← M.edge_eq]
    have hslid : ∀ y : Fin D.numCrossings × Fin 4,
        lev' (D'.visitOfSlot (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u y)) =
          let z := if (M.s : ℕ) % 2 = 1 then
              D.triangleSlide M.crossingA M.crossingB M.crossingC M.s M.t M.u y
            else D.triangleSlide M.crossingC M.crossingB M.crossingA M.u (M.t + 3) M.s y
          lev (z.1, decide ((z.2 : ℕ) % 2 = 1)) := fun y => by
      rw [visitOfSlot_eq]
      exact congrArg (fun i => lev (i, _)) (Equiv.swap_apply_self _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [show D.edge (M.crossingA, M.s) = (M.crossingB, M.t) from M.edge_ab, hslid, hslid]
      exact (congrArg lev z₂).trans (e₁.symm.trans (congrArg lev z₁).symm)
    · rw [show D.edge (M.crossingB, M.t + cornerTurn M.s) =
          (M.crossingC, M.u) from M.edge_bc, hslid, hslid]
      exact (congrArg lev z₄).trans (e₂.symm.trans (congrArg lev z₃).symm)
    · rw [show D.edge (M.crossingC, M.u + cornerTurn M.s) =
          (M.crossingA, M.s - cornerTurn M.s) from M.edge_ca, hslid, hslid]
      exact (congrArg lev z₆).trans (e₃.symm.trans (congrArg lev z₅).symm)

/-- Levels kept by some sides of the mirror image give levels kept by their mirror images. -/
private theorem exists_visitLevels_of_mirror {sides : List (Fin D.numCrossings × Fin 4)}
    (h : ∃ lev : Fin D.mirror.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ sides, lev (D.mirror.visitOfSlot (D.mirror.edge y)) =
        lev (D.mirror.visitOfSlot y)) :
    ∃ lev : Fin D.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ sides.map (D.rotateSlots fun c => if D.isPositive c then 3 else 1),
        lev (D.visitOfSlot (D.edge y)) = lev (D.visitOfSlot y) := by
  obtain ⟨lev, hlt, hlev⟩ := h
  refine ⟨fun v => -lev (v.1, !v.2), fun x => by simpa using hlt x, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  set R := D.rotateSlots fun c => if D.isPositive c then 3 else 1
  have hR : ∀ z : Fin D.numCrossings × Fin 4,
      D.visitOfSlot (R z) = (z.1, !decide ((z.2 : ℕ) % 2 = 1)) := fun z =>
    visitOfSlot_add D z.1 z.2 (D.isPositive z.1)
  have he : D.edge (R x) = R (D.mirror.edge x) := (R.apply_symm_apply (D.edge (R x))).symm
  have hM : ∀ z : Fin D.numCrossings × Fin 4,
      D.mirror.visitOfSlot z = (z.1, decide ((z.2 : ℕ) % 2 = 1)) :=
    fun z => visitOfSlot_eq D.mirror z
  let f : Fin D.numCrossings × Bool → ℝ := fun v => -lev (v.1, !v.2)
  have hnn : ∀ (i : Fin D.numCrossings) (q : Bool), f (i, !q) = -lev (i, q) := fun i q => by
    cases q <;> rfl
  exact (congrArg f ((congrArg D.visitOfSlot he).trans (hR _))).trans ((hnn _ _).trans
    ((congrArg Neg.neg ((congrArg lev (hM _)).symm.trans
      ((hlev x hx).trans (congrArg lev (hM _))))).trans
        ((congrArg f (hR x)).trans (hnn _ _)).symm))

/-- The visits of the diagram before a move have levels that the sides of the move keep. -/
theorem ReidemeisterMove.exists_visitLevels_oldSides (m : ReidemeisterMove D D') :
    ∃ lev : Fin D.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ m.oldSides, lev (D.visitOfSlot (D.edge y)) = lev (D.visitOfSlot y) := by
  cases m with
  | one M | two M => exact ⟨fun v => if v.2 then 1 else 0, fun _ => by simp, fun y hy => by
      simp [oldSides] at hy⟩
  | three M => exact M.exists_visitLevels.1
  | mirrorThree M => exact exists_visitLevels_of_mirror M.exists_visitLevels.1

/-- The visits of the diagram after a move have levels that the sides of the move keep, unless
the move puts in a curl. -/
theorem ReidemeisterMove.exists_visitLevels_newSides (m : ReidemeisterMove D D') :
    (∃ M, m = .one M) ∨
    ∃ lev : Fin D'.numCrossings × Bool → ℝ, (∀ x, lev (x, false) < lev (x, true)) ∧
      ∀ y ∈ m.newSides, lev (D'.visitOfSlot (D'.edge y)) = lev (D'.visitOfSlot y) := by
  cases m with
  | one M => exact .inl ⟨M, rfl⟩
  | two M =>
    refine .inr ⟨fun v => if v.2 then 1 else 0, fun _ => by simp, fun y hy => ?_⟩
    have hpar : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 →
        decide ((t : ℕ) % 2 = 1) = decide ((s : ℕ) % 2 = 1) ∧
        decide (((t + 1 : Fin 4) : ℕ) % 2 = 1) = decide (((s + 3 : Fin 4) : ℕ) % 2 = 1) := by
      decide
    obtain ⟨-, h₁, h₂, hst⟩ := M.isBigon
    simp only [newSides, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rw [show D'.edge (M.crossingA, M.s) = (M.crossingB, M.t) from h₁, visitOfSlot_eq,
        visitOfSlot_eq, (hpar _ _ hst).1]
    · rw [show D'.edge (M.crossingA, M.s + 3) = (M.crossingB, M.t + 1) from h₂, visitOfSlot_eq,
        visitOfSlot_eq, (hpar _ _ hst).2]
  | three M => exact .inr M.exists_visitLevels.2
  | mirrorThree M =>
    refine .inr ?_
    exact exists_visitLevels_of_mirror M.exists_visitLevels.2

/-- After a first move the only crossing in its region is that of the curl. -/
theorem ReidemeisterMove.IsDrawnOver.eq_crossing {L L' : Link} {M : ReidemeisterOneData D D'}
    {V : D.Drawing L} {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)}
    (h : (ReidemeisterMove.one M).IsDrawnOver V V' U) {x : Fin D'.numCrossings}
    (hx : V'.crossingPoint x ∈ U) : x = M.crossing := by
  by_contra hne
  have hlt : (x : ℕ) < D.numCrossings := by
    have h₁ := x.isLt
    have h₂ : (x : ℕ) ≠ D.numCrossings := fun e => hne (Fin.ext (by
      simp [ReidemeisterOneData.crossing, e]))
    have h₃ := M.numCrossings_eq
    omega
  obtain ⟨-, hout, heq⟩ := h.1.1 ⟨x, hlt⟩ (Finset.notMem_empty _)
  rw [show M.old ⟨x, hlt⟩ = x from rfl] at heq
  exact hout (subset_closure (heq ▸ hx))

end LinkHomology

namespace LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' : LinkDiagram}
  {V : D.Drawing L} {V' : D'.Drawing L'} {c : ℝ × ℝ} {r₀ ρ : ℝ}

/-- A point off the closure of an open disc keeps off the slightly larger closed discs. -/
private theorem eventually_notMem_roundDisc (hr₀ : r₀ ≠ 0) {x : ℝ × ℝ}
    (hx : x ∉ closure (openRoundDisc c r₀)) :
    ∀ᶠ r in 𝓝[>] |r₀|, x ∉ roundDisc c r := by
  have hlt : r₀ ^ 2 < (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 :=
    not_le.1 fun h => hx (roundDisc_subset_closure_openRoundDisc c hr₀ h)
  filter_upwards [(((continuous_pow 2).tendsto' |r₀| (r₀ ^ 2) (sq_abs r₀)).eventually
    (eventually_lt_nhds hlt)).filter_mono nhdsWithin_le_nhds] with r hr
  exact not_le.2 hr

/-- Over slightly larger discs an edge stays inside only if it is in the closed disc of the move,
and every component leaves them. -/
theorem eventually_leaves (hr₀ : r₀ ≠ 0) (W : D.Drawing L)
    (hleave : ∀ i, ∃ s, L.shadow i s ∉ closure (openRoundDisc c r₀)) :
    ∀ᶠ r in 𝓝[>] |r₀|, (∀ i, ∃ s, L.shadow i s ∉ roundDisc c r) ∧
      ∀ x, W.EdgeInside x (roundDisc c r) → W.EdgeInside x (closure (openRoundDisc c r₀)) := by
  refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun x => ?_)
  · obtain ⟨s, hs⟩ := hleave i
    exact (eventually_notMem_roundDisc hr₀ hs).mono fun r hr => ⟨s, hr⟩
  · by_cases h : W.EdgeInside x (closure (openRoundDisc c r₀))
    · exact Eventually.of_forall fun r _ => h
    simp only [LinkDiagram.Drawing.EdgeInside, not_forall] at h
    obtain ⟨p, hp, hp'⟩ := h
    exact (eventually_notMem_roundDisc hr₀ hp').mono fun r hr hin => absurd (hin p hp) hr

/-- A little larger than the disc over which a move is drawn, slices drawn as it begins and as it
ends are steadily descending tangles. -/
theorem _root_.Canon.LinkHomology.ReidemeisterMove.IsDrawnOver.eventually_isSteadilyDescendingOver
    (T : LinkCobordism L₀ L₁) {m : ReidemeisterMove D D'}
    (hm : m.IsDrawnOver V V' (openRoundDisc c r₀))
    (hleave : ∀ i, ∃ s, L.shadow i s ∉ closure (openRoundDisc c r₀))
    (hleave' : ∀ i, ∃ s, L'.shadow i s ∉ closure (openRoundDisc c r₀)) :
    ∀ᶠ r in 𝓝[>] |r₀|,
      (∀ t, T.IsSliceAt t L →
        (∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
          L.radialSpeed c i s ≠ 0) →
        (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) →
          T.IsSteadilyDescendingOver t c r 0) ∧
      ∀ t, T.IsSliceAt t L' →
        (∀ i s, ((L'.shadow i s).1 - c.1) ^ 2 + ((L'.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
          L'.radialSpeed c i s ≠ 0) →
        (∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀) →
          T.IsSteadilyDescendingOver t c r 0 := by
  have hr₀ : r₀ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hm.nonempty
    have : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (0 : ℝ) ^ 2 := hx
    nlinarith [sq_nonneg (x.1 - c.1), sq_nonneg (x.2 - c.2)]
  filter_upwards [eventually_leaves hr₀ V hleave, eventually_leaves hr₀ V' hleave'] with r hr hr'
  refine ⟨fun t ht hne hB => ?_, fun t ht hne hB => ?_⟩
  · obtain ⟨lev, hlt, hlev⟩ := m.exists_visitLevels_oldSides
    exact ht.isSteadilyDescendingOver_of_visitLevels (ht.isGenericOver_of_drawing V) V hne hr.1
      hlt hlev fun x hx hin => hm.2.2.2.1 x (hB _ hx) (hr.2 x hin)
  · rcases m.exists_visitLevels_newSides with ⟨M, rfl⟩ | ⟨lev, hlt, hlev⟩
    · exact ht.isSteadilyDescendingOver_of_subsingleton (ht.isGenericOver_of_drawing V') V' hne
        hr'.1 fun x hx y hy =>
          (hm.eq_crossing (hB x hx)).trans (hm.eq_crossing (hB y hy)).symm
    · exact ht.isSteadilyDescendingOver_of_visitLevels (ht.isGenericOver_of_drawing V') V' hne
        hr'.1 hlt hlev fun x hx hin => hm.2.2.2.2 x (hB _ hx) (hr'.2 x hin)

/-- In a local isotopy every component at the end has, as at the beginning, a point off a set that
contains the changing part. -/
theorem IsLocalIsotopyPiece.exists_shadow_notMem {U K : Set (ℝ × ℝ)}
    (h : T.IsLocalIsotopyPiece a b L L' U) (hUK : U ⊆ K)
    (hout : ∀ i, ∃ s, L.shadow i s ∉ K) (j : Fin L'.numComponents) :
    ∃ s, L'.shadow j s ∉ K := by
  obtain ⟨-, γ, hγ⟩ := h
  obtain ⟨i, rfl⟩ := γ.final.surjective j
  obtain ⟨s, hs⟩ := hout i
  obtain ⟨u, hu⟩ := (γ.mem_range_final (x := L.curve i s) (fun τ hτ => ((hγ τ hτ).superset
    (show L.curve i s ∈ L.image \ cylinderOver U from
      ⟨mem_iUnion.2 ⟨i, s, rfl⟩, fun h => hs (hUK h)⟩)).1) i).2 ⟨s, rfl⟩
  exact ⟨u, by simpa [Link.shadow, hu] using hs⟩

/-- Over an interval swept out by slices the surface has no critical point. -/
theorem Sweep.not_isCriticalPoint (γ : T.Sweep a b L L') {p : SpaceTime} (hp : p ∈ T.carrier)
    (ht : p.2 ∈ Icc a b) : ¬ T.IsCriticalPoint p := by
  obtain ⟨i, s, hs⟩ :=
    mem_iUnion.1 ((γ.isSliceAt _ ht).1.subset (show (p.1, p.2) ∈ T.carrier from hp))
  obtain ⟨w, hw, hpos⟩ := (γ.isSliceAt _ ht).2 i s
  rw [hs] at hpos
  exact fun hc => hw.ne' (hc.2 w (mem_tangentSpan_of_isPositiveFrame T hpos).1)

/-- A Reidemeister move swept out has a column a little larger than its disc that is an isotopy
window, with the crossings over it in the disc of the move. -/
theorem IsLocalIsotopyPiece.exists_isotopyWindow_of_move (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀))
    (hb : T.IsSliceAt b L') {m : ReidemeisterMove D D'}
    (hm : m.IsDrawnOver V V' (openRoundDisc c r₀)) (hρ : |r₀| < ρ) :
    ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧ T.IsIsotopyWindow c r a b ∧
      (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀ := by
  obtain ⟨γ, -⟩ := id h.2
  obtain ⟨r₁, hr₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hm.eventually_isSteadilyDescendingOver T h.1 (h.exists_shadow_notMem subset_closure h.1))
  obtain ⟨r, hr, hcol, hB, hB'⟩ := h.exists_column_of_move hab hsub hb hm (lt_min hr₁ hρ)
  obtain ⟨hdesc, hdesc'⟩ := hev ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, hcol,
    { toIsWindow := hcol.isWindow
      regular := fun p hp => γ.not_isCriticalPoint hp.1 hp.2.2
      descending_start := hdesc a γ.isSliceAt_left
        (hcol.radialSpeed_ne_zero (left_mem_Icc.2 hab.le) γ.isSliceAt_left) hB
      descending_end := hdesc' b hb
        (hcol.radialSpeed_ne_zero (right_mem_Icc.2 hab.le) hb) hB' }, hB, hB'⟩

/-- The inverse of a Reidemeister move swept out has a column a little larger than its disc that is
an isotopy window, with the crossings over it in the disc of the move. -/
theorem IsLocalIsotopyPiece.exists_isotopyWindow_of_unmove (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (h : T.IsLocalIsotopyPiece a b L L' (openRoundDisc c r₀))
    (hb : T.IsSliceAt b L') {m : ReidemeisterMove D' D}
    (hm : m.IsDrawnOver V' V (openRoundDisc c r₀)) (hρ : |r₀| < ρ) :
    ∃ r ∈ Ioo |r₀| ρ, T.IsColumn c r a b ∧ T.IsIsotopyWindow c r a b ∧
      (∀ x, V.crossingPoint x ∈ roundDisc c r → V.crossingPoint x ∈ openRoundDisc c r₀) ∧
      ∀ x, V'.crossingPoint x ∈ roundDisc c r → V'.crossingPoint x ∈ openRoundDisc c r₀ := by
  obtain ⟨γ, -⟩ := id h.2
  obtain ⟨r₁, hr₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hm.eventually_isSteadilyDescendingOver T (h.exists_shadow_notMem subset_closure h.1) h.1)
  obtain ⟨r, hr, hcol, hB, hB'⟩ := h.exists_column_of_unmove hab hsub hb hm (lt_min hr₁ hρ)
  obtain ⟨hdesc', hdesc⟩ := hev ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, hcol,
    { toIsWindow := hcol.isWindow
      regular := fun p hp => γ.not_isCriticalPoint hp.1 hp.2.2
      descending_start := hdesc a γ.isSliceAt_left
        (hcol.radialSpeed_ne_zero (left_mem_Icc.2 hab.le) γ.isSliceAt_left) hB
      descending_end := hdesc' b hb
        (hcol.radialSpeed_ne_zero (right_mem_Icc.2 hab.le) hb) hB' }, hB, hB'⟩

end LinkCobordism

end Canon
