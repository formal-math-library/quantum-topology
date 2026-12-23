import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CircleStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.SaddleStepColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.MorseTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Rule

/-!
# The maps of births, deaths and saddles as maps of their columns

A map of a birth, death or saddle in homology is induced by a unit, a trace or a map `η` of the
replacement that the column makes, which for a saddle matches the passing arcs. It is not
null-homotopic relative to what is outside the column, and the crossingless pieces over the disc
have a generator of the degree of the step. So it gives a map of the column.

## Main results

* `LinkCobordism.ColumnCut.columnRule_of_birth`, `LinkCobordism.ColumnCut.columnRule_of_death`,
  `LinkCobordism.ColumnCut.columnRule_of_saddle`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkHomology.KhovanovRozansky.DiagramMatching

/-- A chain map that is not null-homotopic and induces a multiple of a map has a multiple that
induces the map itself. -/
lemma exists_smul_of_induces {D D' : LinkDiagram}
    {L : DiagramMatching D D'} {n : ℕ} {p : ZMod 2} {q q' : ℤ}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {φ : GradedMap n D D'} {u : ℚ} (hu : u ≠ 0)
    (hf : L.IsChainMap n p q f) (hnull : ∀ q, ¬ L.IsNullHomotopic n p q f)
    (hind : L.Induces n q' f (u • φ)) :
    L.IsChainMap n p q (u⁻¹ • f) ∧ (∀ q, ¬ L.IsNullHomotopic n p q (u⁻¹ • f)) ∧
      L.Induces n q' (u⁻¹ • f) φ :=
  ⟨hf.smul _, fun q h => hnull q (by simpa [smul_smul, hu] using h.smul u),
    GradedMap.inv_smul_smul φ hu ▸ hind.smul u⁻¹⟩

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace LinkHomology.KhovanovRozansky.MarkingMatching

variable {D : LinkDiagram} {band : D.SaddleBand} {μ : LinkMarking D}
  {μ' : LinkMarking (D.saddle band)} {n : ℕ}

/-- A multiple of a map of a saddle is a chain map that is not null-homotopic also where fewer
arcs are matched, and there it induces the map of which the saddle map induces the inverse
multiple. -/
lemma exists_chainMap_of_isSaddleMap_of_le {M N : MarkingMatching μ μ'} (hle : M ≤ N)
    (hc : M.crossings = N.crossings) (hm : M.marks = N.marks) (h : ∀ k, 0 < μ.circleMarks k)
    (h' : ∀ k, 0 < μ'.circleMarks k) (hn : 0 < n) {f : μ.Chain →ₗ[ℚ] μ'.Chain}
    (hf : (N.toReplacement h h').IsSaddleMap n f) {φ : GradedMap n D (D.saddle band)} {q : ℤ}
    {u : ℚ} (hu : u ≠ 0) (hφ : (N.toReplacement h h').Induces n q f (u • φ)) :
    ∃ g, (M.toReplacement h h').IsChainMap n 1
        ((1 - (n : ℤ)) * (MovieStep.saddle D band).degree) g ∧
      (∀ q, ¬ (M.toReplacement h h').IsNullHomotopic n 1 q g) ∧
      (M.toReplacement h h').Induces n q g φ :=
  ⟨u⁻¹ • f, DiagramMatching.exists_smul_of_induces (L := M.toReplacement h h') hu
    (DiagramMatching.IsChainMap.restrict (L := N.toReplacement h h') hf.isChainMap
      (hσ := hle.1) (hslot := (M.toReplacement h h').slot_eq)
      (harc := (M.toReplacement h h').arc_eq) hle.2.1 hle.2.2)
    (fun q => hf.not_isNullHomotopic_restrict (hσ := hle.1)
      (hslot := (M.toReplacement h h').slot_eq) (harc := (M.toReplacement h h').arc_eq) hn hc hm
      hle.2.2 q) hφ⟩

end LinkHomology.KhovanovRozansky.MarkingMatching

namespace LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky BarNatan UnorientedVirtualTangleDiagram

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {D : LinkDiagram}
  {V : D.Drawing L} {n : ℕ}

/-- A map of a birth is one of the column of the birth. -/
theorem columnRule_of_birth (hn : 0 < n) {V' : D.addCircle.Drawing L'}
    (K : T.ColumnCut c r a b V V') (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a L)
    (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsCircleColumn c r a b V V') {φ : GradedMap n D D.addCircle}
    (hφ : IsStepMap n (.birth D) φ) :
    columnRule n (X := ⟨L, D, V⟩) (Y := ⟨L', D.addCircle, V'⟩) K (MovieStep.birth D).degree φ := by
  obtain ⟨M, f, -, ⟨u, hu, hf⟩, hind⟩ := hφ
  obtain ⟨g, hg, hgφ⟩ :=
    hf.exists_of_isMadeBy (K.isMadeBy_birth hcol hX hY hrest h) (hind.smul u)
  unfold columnRule
  rw [show resolutionParity D.addCircle - resolutionParity D = 1 by
    rw [resolutionParity_addCircle, add_sub_cancel_left]]
  obtain ⟨_, _, _, hf₀, hf₁⟩ := K.pieces_birth hcol hX hY hrest h
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  have hG := hasGenerator_of_partner_eq (n := n) hn (K₀.isInward_tangle_eq K₀.discHole)
    (funext fun z => isEmptyElim z)
  have hd : ((K₀.tangle K₀.discHole).numFreeCircles : ℤ) +
      (K₀.tangle' K₀.discHole).numFreeCircles = 1 := congrArg₂ (fun u v : ℕ => (u : ℤ) + v) hf₀ hf₁
  rw [hd] at hG
  obtain ⟨h₁, h₂, h₃⟩ :=
    DiagramMatching.exists_smul_of_induces hu hg.isChainMap (hg.not_isNullHomotopic hn) hgφ
  exact ⟨hG, u⁻¹ • g, h₁, h₂ _, h₃⟩

/-- A map of a death is one of the column of the death. -/
theorem columnRule_of_death (hn : 0 < n) {V' : D.addCircle.Drawing L'}
    (K : T.ColumnCut c r a b V' V) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a L')
    (hY : T.IsSliceAt b L)
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L'.image))
    (h : T.IsCircleColumn c r a b V V') {φ : GradedMap n D.addCircle D}
    (hφ : IsStepMap n (.death D) φ) :
    columnRule n (X := ⟨L', D.addCircle, V'⟩) (Y := ⟨L, D, V⟩) K (MovieStep.death D).degree φ := by
  obtain ⟨M, f, -, ⟨ζ, hf⟩, hind⟩ := hφ
  obtain ⟨g, hg, hgφ⟩ :=
    hf.exists_of_isMadeBy (K.isMadeBy_death hcol hX hY hrest h) hind
  unfold columnRule
  rw [show resolutionParity D - resolutionParity D.addCircle = 1 by
    rw [resolutionParity_addCircle, sub_add_cancel_left, CharTwo.neg_eq]]
  obtain ⟨_, _, _, hf₀, hf₁⟩ := K.pieces_death hcol hX hY hrest h
  let X : DrawnDiagram := ⟨L', D.addCircle, V'⟩
  let Y : DrawnDiagram := ⟨L, D, V⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  have hG := hasGenerator_of_partner_eq (n := n) hn (K₀.isInward_tangle_eq K₀.discHole)
    (funext fun z => isEmptyElim z)
  have hd : ((K₀.tangle K₀.discHole).numFreeCircles : ℤ) +
      (K₀.tangle' K₀.discHole).numFreeCircles = 1 := congrArg₂ (fun u v : ℕ => (u : ℤ) + v) hf₀ hf₁
  rw [hd] at hG
  exact ⟨hG, g, hg.isChainMap, hg.not_isNullHomotopic hn _, hgφ⟩

/-- The pieces over the column of a saddle have a generator of characteristic minus one. -/
theorem hasGenerator_of_saddleColumn (hn : 0 < n) {band : D.SaddleBand} {r₀ : ℝ}
    {V' : (D.saddle band).Drawing L'}
    (K : T.ColumnCut c r a b (⟨L, D, V⟩ : DrawnDiagram).drawing
      (⟨L', D.saddle band, V'⟩ : DrawnDiagram).drawing)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a L) (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsSaddleColumn c r₀ r a b band V V') :
    HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) (-1) := by
  obtain ⟨_, _⟩ := K.isEmpty_crossings_of_injOn hcol hX hY hrest h.injOn
  have hfill := K.isCutBy.isFilling_disc K.hole_discHole.1
  have hfill' := (K.isCutBy' hcol hrest).isFilling_disc K.hole_discHole.1
  have hf : (K.tangle K.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (h.descending.numFreeCircles_le hX hfill)
  have hf' : (K.tangle' K.discHole).numFreeCircles = 0 :=
    Nat.le_zero.1 (h.descending'.numFreeCircles_le hY hfill')
  have : IsEmpty (Fin (K.tangle K.discHole).numFreeCircles) := by rw [hf]; infer_instance
  have : IsEmpty (Fin (K.tangle' K.discHole).numFreeCircles) := by rw [hf']; infer_instance
  obtain ⟨-, -, -, -, himage⟩ := h.agrees
  obtain ⟨P, Q, -, -, hP, hQ, -, -, -, hcover⟩ := h.arcs
  obtain ⟨P', Q', -, -, hP', hQ', -, -, -, hcover'⟩ := h.arcs'
  have ho₀ : openRoundDisc c r₀ ⊆ roundDisc c r₀ := PlaneDiagram.openRoundDisc_subset c r₀
  obtain ⟨⟨i₀, j₀, h₀, h₁, h₂, hothers⟩, -⟩ := hfill.exists_saddle_ends hfill'
    (fun i s => hcol.radialSpeed_ne_zero (left_mem_Icc.2 hcol.lt.le) hX i s)
    (fun i s => hcol.radialSpeed_ne_zero (right_mem_Icc.2 hcol.lt.le) hY i s)
    (K.isPlanar _) (K.isPlanar' _) h.pos.le h.lt.le
    (fun x hx => ⟨fun hL => (himage.subset (show x ∈ L.image \ _ from ⟨hL, hx⟩)).1,
      fun hL => (himage.superset (show x ∈ L'.image \ _ from ⟨hL, hx⟩)).1⟩)
    (ho₀ hP) (ho₀ hQ) hcover (ho₀ hP') (ho₀ hQ') hcover' K.exists_arc_ne_of_saddle
  have e : ∀ o, boundaryPartner (K.tangle K.discHole) o =
      (stateSmoothing (K.isPlanar K.discHole) ∅).arc o := fun o =>
    Sum.inr_injective ((edge_inr _ o).symm.trans (edge_inr_eq_arc (K.isPlanar _) o))
  have e' : ∀ o, boundaryPartner (K.tangle' K.discHole) o =
      (stateSmoothing (K.isPlanar' K.discHole) ∅).arc o := fun o =>
    Sum.inr_injective ((edge_inr _ o).symm.trans (edge_inr_eq_arc (K.isPlanar' _) o))
  simp only [← e, ← e'] at h₁ h₂ hothers
  simpa [hf, hf'] using hasGenerator_of_saddle (n := n) hn (K.isInward_tangle_eq _) h₀ h₁ h₂ hothers

/-- A map of a saddle is one of the column of the saddle. -/
theorem columnRule_of_saddle (hn : 0 < n) {band : D.SaddleBand} {r₀ : ℝ}
    {V' : (D.saddle band).Drawing L'} (K : T.ColumnCut c r a b V V')
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a L) (hY : T.IsSliceAt b L')
    (hrest : ∀ t ∈ Icc a b, ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      ((z, t) ∈ T.carrier ↔ z ∈ L.image))
    (h : T.IsSaddleColumn c r₀ r a b band V V') {φ : GradedMap n D (D.saddle band)}
    (hφ : IsStepMap n (.saddle D band) φ) :
    columnRule n (X := ⟨L, D, V⟩) (Y := ⟨L', D.saddle band, V'⟩) K
      (MovieStep.saddle D band).degree φ := by
  let X : DrawnDiagram := ⟨L, D, V⟩
  let Y : DrawnDiagram := ⟨L', D.saddle band, V'⟩
  let K₀ : T.ColumnCut c r a b X.drawing Y.drawing := K
  obtain ⟨M, f, -, ⟨u, hu, hf⟩, hind⟩ := hφ
  obtain ⟨g, hg, hgφ⟩ :=
    hf.exists_of_isMadeBy (K.isMadeBy_saddle hcol hX hY hrest h) (hind.smul u)
  have hle := K₀.matchingWith_mono (Marking.minimal _) (Marking.minimal _)
    (fun _ => Nat.one_pos) (fun _ => Nat.one_pos)
    (MarkingMatching.bot_le (MarkingMatching.sameArcs _ _))
  have hrestrict := MarkingMatching.exists_chainMap_of_isSaddleMap_of_le (n := n) hle
    K₀.crossings_passingReplacement.symm K₀.marks_passingReplacement.symm
  obtain ⟨g', hgK⟩ := hrestrict K₀.passingReplacement.circleMarks_pos
    K₀.passingReplacement.circleMarks_pos' hn hg
    (q := (1 - (n : ℤ)) * (MovieStep.saddle D band).degree) (φ := φ) hu hgφ
  unfold columnRule
  rw [show resolutionParity (D.saddle band) - resolutionParity D = 1 by
    rw [resolutionParity_saddle, add_sub_cancel_left]]
  exact ⟨K₀.hasGenerator_of_saddleColumn hn hcol hX hY hrest h,
    g', hgK.1, hgK.2.1 _, hgK.2.2⟩

end LinkCobordism.ColumnCut

end Canon

end
