/-
The steps of movies that the proofs use, compared with the elementary pieces of link cobordisms.
-/
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Lemmas.Diagram.WitnessMoves
import Canon.Lemmas.Links3.Knot.KinkPieces
import Canon.Lemmas.Links3.Proofs.Knot.PlanarIsotopyPiece
import Canon.Lemmas.Links3.Proofs.Movie.CirclePieces
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie
import Canon.Published3.LinkCobordism.ElementaryPiece

/-!
# Steps of movies and elementary pieces of link cobordisms

The proofs say what a link cobordism does during one step of a movie
(`Canon.LinkHomology.MovieStep.IsSweptOut`).  An isotopy of the plane, a birth, a death and a saddle
are then elementary pieces (`Published3.LinkCobordism.IsElementaryPiece`) of the same kind.
Conversely, for suitable drawings of its two links, an elementary piece that is an isotopy of the
plane, a birth or a death is such a step.  What drawings have to satisfy for a saddle is said in
`Published3.Links.HandlePieces.isSaddlePiece_toSlab_iff`.

A Reidemeister move over a round disc is a step in the sense of the proofs, but the proofs ask for
less: the first and the last diagram differ by the move, but in between the links may run through
the move more than once. A kink that is made, undone and made again is an example.

## Main results

* `Published3.Links.ElementaryPiece.isElementaryPiece_of_isSweptOut`: steps that are no Reidemeister
  moves are elementary pieces.
* `Published3.Links.ElementaryPiece.isElementaryPiece_iff_exists_isSweptOut`: isotopies of the
  plane, births and deaths agree.
* `Published3.Links.ElementaryPiece.exists_isSweptOut_not_isElementaryPiece`: a Reidemeister move in
  the sense of the proofs need not be an elementary piece.
-/

noncomputable section

open Knot Set
open Canon.LinkHomology (MovieStep ReidemeisterMove)
open scoped Manifold ContDiff

namespace Published3.Links.ElementaryPiece

section Agreement

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {S : Knot.LinkCobordism L₀ L₁} {a b : ℝ}
  {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y} {D D' : Canon.LinkDiagram}
  {V : D.Drawing F.link.toPeriodOne} {V' : D'.Drawing G.link.toPeriodOne}

/-- A step of a movie ends at a slice. -/
theorem isSliceAt_right {M M' K K' : Canon.Link} {T : Canon.LinkCobordism M M'} {W : D.Drawing K}
    {W' : D'.Drawing K'} {step : MovieStep D D'} (h : step.IsSweptOut T a b W W') :
    T.IsSliceAt b K' := by
  have key (γ : T.Sweep a b K K') : T.IsSliceAt b K' := by
    choose g hg using γ.final_eq
    refine (γ.isSliceAt b (right_mem_Icc.2 γ.le)).of_reparam (γ.final.symm.trans (γ.component b))
      (fun i => (g (γ.final.symm i)).symm) fun i u => ?_
    rw [Equiv.trans_apply, ← hg, γ.final.apply_symm_apply]
    exact congrArg _ (Canon.CircleReparam.toFun_symm _ u).symm
  cases step with
  | relabel M => exact key h.choose
  | move m => obtain ⟨_, _, ⟨_, γ, _⟩, _⟩ := h; exact key γ
  | unmove m => obtain ⟨_, _, ⟨_, γ, _⟩, _⟩ := h; exact key γ
  | birth => exact h.1.2
  | death => exact h.1.2
  | saddle => exact h.1.2

/-- **Steps other than Reidemeister moves**: what the proofs take for an isotopy of the plane, a
birth, a death or a saddle between drawings of the links of two frames is an elementary piece of the
same kind. -/
theorem isElementaryPiece_of_isSweptOut (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {step : MovieStep D D'} (hk : step.codeKind ≠ .reidemeister)
    (h : step.IsSweptOut S.toSlab a b V V') :
    LinkCobordism.IsElementaryPiece S a b step.codeKind F G := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hG := isSliceAt_right h
  refine ⟨(isSliceAt_toPeriodOne_iff (hI (left_mem_Icc.2 hab.le))).1 h.isSliceAt_left,
    (isSliceAt_toPeriodOne_iff (hI (right_mem_Icc.2 hab.le))).1 hG, ?_⟩
  cases step with
  | relabel M =>
    obtain ⟨N, hN⟩ := Canon.LinkCobordism.exists_isPlanarIsotopyPiece_of_isGenericOver hab hI
      (fun t ht => Canon.LinkCobordism.IsPlanarIsotopyPiece.isGenericOver h ht)
      F.toDrawing G.toDrawing h.isSliceAt_left hG
    exact ⟨_, _, (PlanarIsotopyPiece.isPlanarIsotopyPiece_iff ha hab hb F G _ _).2
      ⟨N, hN, rfl, rfl⟩⟩
  | move m => exact absurd rfl hk
  | unmove m => exact absurd rfl hk
  | birth D =>
    obtain ⟨-, c, r, hc, -, hs⟩ := (HandlePieces.isCirclePiece_toSlab_iff ha hb V V').1 h.2
    refine ⟨c, r, hc, (or_iff_left fun h2 => ?_).1 hc |>.1⟩
    exact (HandlePieces.forall_shadow_notMem_iff h2.1.1 (hI (right_mem_Icc.2 hab.le)) hG).2 h2.2 _ _
      (LT.lt.le (α := ℝ) (hs 0))
  | death D =>
    obtain ⟨-, c, r, hc, -, hs⟩ := (HandlePieces.isCirclePiece_toSlab_iff ha hb V' V).1 h.2
    refine ⟨c, r, hc, (or_iff_right fun h2 => ?_).1 hc |>.1⟩
    exact (HandlePieces.forall_shadow_notMem_iff h2.1.1 (hI (left_mem_Icc.2 hab.le)) h.1.1).2 h2.2
      _ _ (LT.lt.le (α := ℝ) (hs 0))
  | saddle D band =>
    obtain ⟨-, c, r, hc, -⟩ := (HandlePieces.isSaddlePiece_toSlab_iff ha hb band V V').1 h
    exact ⟨c, r, hc⟩

/-- **Isotopies of the plane, births and deaths agree**: between the links of two frames a cobordism
is an elementary piece of one of these kinds exactly when, for some drawings of the two links, it is
a step of the same kind in a movie in the sense of the proofs. -/
theorem isElementaryPiece_iff_exists_isSweptOut (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {k : MoveKind} (hk : k = .isotopy ∨ k = .birth ∨ k = .death) :
    LinkCobordism.IsElementaryPiece S a b k F G ↔
      ∃ (D D' : Canon.LinkDiagram) (V : D.Drawing F.link.toPeriodOne)
        (V' : D'.Drawing G.link.toPeriodOne) (step : MovieStep D D'),
        step.codeKind = k ∧ step.IsSweptOut S.toSlab a b V V' := by
  refine ⟨fun ⟨hF, hG, h⟩ => ?_, fun ⟨D, D', V, V', step, hs, h⟩ => hs ▸
    isElementaryPiece_of_isSweptOut ha hab hb (by rcases hk with rfl | rfl | rfl <;> simp [hs]) h⟩
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  rw [← isSliceAt_toPeriodOne_iff (hI (left_mem_Icc.2 hab.le))] at hF
  rw [← isSliceAt_toPeriodOne_iff (hI (right_mem_Icc.2 hab.le))] at hG
  rcases hk with rfl | rfl | rfl
  · obtain ⟨d, l, h⟩ := h
    obtain ⟨M, hM, -⟩ := (PlanarIsotopyPiece.isPlanarIsotopyPiece_iff ha hab hb F G d l).1 h
    exact ⟨_, _, F.toDrawing, G.toDrawing, .relabel M, rfl, hM⟩
  · obtain ⟨c, r, hc, h⟩ := h
    have hmiss := ((or_iff_left fun h2 => by
      simpa using HandlePieces.eq_two_of_forall_notMem h h2.2).1 hc).2
    obtain ⟨V', hV', hlast⟩ := CirclePieces.exists_drawing h ha hb (.inl ⟨rfl, rfl⟩) hF hG
      G.toDrawing.generic hmiss F.toDrawing
    exact ⟨_, _, F.toDrawing, V', .birth _, rfl, ⟨hF, hG⟩,
      (HandlePieces.isCirclePiece_toSlab_iff ha hb F.toDrawing V').2
        ⟨.inl ⟨hF, hG⟩, c, r, hc, hV', hlast⟩⟩
  · obtain ⟨c, r, hc, h⟩ := h
    have hmiss := ((or_iff_right fun h2 => by
      simpa using HandlePieces.eq_zero_of_forall_notMem h h2.2).1 hc).2
    obtain ⟨V', hV', hlast⟩ := CirclePieces.exists_drawing h ha hb (.inr ⟨rfl, rfl⟩) hG hF
      F.toDrawing.generic hmiss G.toDrawing
    exact ⟨_, _, V', G.toDrawing, .death _, rfl, ⟨hF, hG⟩,
      (HandlePieces.isCirclePiece_toSlab_iff ha hb G.toDrawing V').2
        ⟨.inr ⟨hF, hG⟩, c, r, hc, hV', hlast⟩⟩

end Agreement

/-! ### A kink that is made, undone and made again -/

section Kink

open Diagram Diagram.Witness

/-- The links of the example move by an isotopy. -/
theorem isIsotopyPiece_kinkWiggleTrace :
    LinkCobordism.IsIsotopyPiece kinkWiggleTrace 0 1 fun t => kinkLink (kinkWiggle t) :=
  kinkWiggleTrace.isIsotopyPiece_of_levels
    (fun _ => contDiff_kinkSpaceCurve_comp (contDiff_kinkWiggle.comp contDiff_fst) contDiff_snd)
    (fun _ _ => Iff.rfl)
    (fun t ht i => ⟨i, fun s => by
      rw [kinkWiggle_of_le (by linarith), kinkWiggle_of_le (by norm_num)]⟩) zero_le_one

/-- At two times the projection has a cusp, so it is no link diagram. -/
theorem not_isProjectionOf {n : ℕ} {t : ℝ} (ht : t = 1 / 5 ∨ t = 1 / 2)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : LinkCobordism.IsSliceAt kinkWiggleTrace t L)
    (D : PlaneDiagram n) : ¬ D.IsProjectionOf L := by
  have h : kinkWiggle t = 1 / 2 := by
    rcases ht with rfl | rfl
    exacts [kinkWiggle_fifth, kinkWiggle_half]
  exact not_isProjectionOf_of_carrier_eq_kinkLink_half L
    (Set.ext fun x => (hL.1 x).symm.trans (h ▸ Iff.rfl)) D

/-- A kink that is made, undone and made again is no elementary piece. -/
theorem not_isElementaryPiece_kinkWiggleTrace {k : MoveKind} {X Y : Σ P : PD, P.Orientation}
    (F : Frame X) (G : Frame Y) :
    ¬ LinkCobordism.IsElementaryPiece kinkWiggleTrace 0 1 k F G := by
  have hcrit {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {m : ℕ}
      (h : LinkCobordism.IsHandlePiece kinkWiggleTrace 0 1 c r m) : False := by
    obtain ⟨-, -, -, -, p, hp, h0, h1, hm, -⟩ := h
    have hp01 : p.2 ∈ Icc (0 : ℝ) 1 := hp.2.1
    exact HandlePieces.not_isCriticalPoint ((isSliceAt_toPeriodOne_iff hp01).2
      (isIsotopyPiece_kinkWiggleTrace.2.2 p.2 hp01)) rfl (TimeIndex.isCriticalPoint_toSlab_iff.1
        (TimeIndex.isNondegenerateCriticalPoint_toSlab_iff.2 ⟨⟨h0, h1⟩, m, hm⟩).1)
  have h5 : (1 / 5 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rintro ⟨-, -, h⟩
  cases k with
  | isotopy =>
    obtain ⟨d, l, Φ, e, hΦ, -, -, hD, -⟩ := h
    obtain ⟨D, hD⟩ := hD _ h5
    exact not_isProjectionOf (.inl rfl) (hΦ.2.2 _ h5) D hD
  | reidemeister =>
    obtain ⟨Δ, n, Φ, D, D', hΦ, -, -, -, t, -, ht⟩ := h
    have e5 := ht _ ⟨h5, not_isProjectionOf (.inl rfl) (hΦ.1.2.2 _ h5)⟩
    have e2 := ht _ ⟨h2, not_isProjectionOf (.inr rfl) (hΦ.1.2.2 _ h2)⟩
    norm_num [← e2] at e5
  | birth =>
    obtain ⟨c, r, -, h⟩ := h
    exact hcrit h
  | saddle =>
    obtain ⟨c, r, h⟩ := h
    exact hcrit h
  | death =>
    obtain ⟨c, r, -, h⟩ := h
    exact hcrit h

/-- A family of links that is at rest outside a disc, and whose last diagram is the first one with a
kink added in this disc, is a Reidemeister move in the sense of the proofs, whatever happens over
the disc in between. -/
theorem exists_isSweptOut_of_addsKink {n : ℕ} {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Knot.LinkCobordism (Φ 0) (Φ 1)} (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier)
    {D₀ D₁ : PlaneDiagram n} (h₀ : D₀.IsProjectionOf (Φ 0)) (h₁ : D₁.IsProjectionOf (Φ 1))
    {c : EuclideanSpace ℝ (Fin 2)} {r a b s t : ℝ} {i : Fin n}
    (hk : PlaneDiagram.AddsKink D₀ D₁ c r i a b s t)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (Φ 0 i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = Φ 0 i θ) ∧
        (Φ 0 i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r))) :
    ∃ (D D' : Canon.LinkDiagram) (V : D.Drawing (Φ 0).toPeriodOne)
      (V' : D'.Drawing (Φ 1).toPeriodOne) (m : ReidemeisterMove D D'),
      (MovieStep.move m).IsSweptOut S.toSlab 0 1 V V' := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D₀
  obtain ⟨P', o', comp', par', hm'⟩ := PD.exists_presents D₁
  let F : Frame ⟨P, o⟩ := ⟨n, Φ 0, D₀, h₀, comp, par, hm,
    (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  let G : Frame ⟨P', o'⟩ := ⟨n, Φ 1, D₁, h₁, comp', par', hm',
    (finCongr hm'.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  have htr : IsTrace F G S Φ (Equiv.refl _) := ⟨hΦ, rfl, fun _ _ => rfl, hS⟩
  have e0 := left_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  have e1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨r', D, D', V, V', m, hsub, hout, hm, -⟩ := Canon.CurveFamily.hasMoveOver_of_addsKink
    (hσ := e0) (hτ := e1) (htr.link_curveFamily e0 ▸ h₀.isGeneric_toPeriodOne)
    (htr.link_curveFamily e1 ▸ h₁.isGeneric_toPeriodOne) (htr.draws h₀) (htr.draws h₁)
    (fun (j : Fin n) t ht => congrArg (· 2) ((hfix 1 e1 j (2 * Real.pi * t)).1 fun h =>
      ht ((congrArg (· ∈ Metric.closedBall c r) (h₀.1 j _)).mpr h))) hk ∅
  have hL := htr.curve_toPeriodOne_left
  have hR := htr.curve_toPeriodOne_right
  exact ⟨D, D', V.renumberLink (Equiv.refl (Fin F.n)) hL, V'.renumberLink (Equiv.refl (Fin F.n)) hR,
    m, _, r', htr.isLocalIsotopyPiece_toSlab hk.radius_pos.le hfix hsub fun i => by
      obtain ⟨t, ht, -⟩ := hout i
      refine ⟨t, ?_⟩
      simpa only [Canon.Link.shadow, hL i t] using ht,
    (hm.renumberLink_left (M := F.link.toPeriodOne) (Equiv.refl (Fin F.n)) hL).renumberLink_right
      (M := G.link.toPeriodOne) (Equiv.refl (Fin F.n)) hR⟩

/-- **Reidemeister moves differ**: a kink that is made, undone and made again is one Reidemeister
move in the sense of the proofs, but it is no elementary piece of any kind. -/
theorem exists_isSweptOut_not_isElementaryPiece :
    (∃ (D D' : Canon.LinkDiagram) (V : D.Drawing (kinkLink (kinkWiggle 0)).toPeriodOne)
      (V' : D'.Drawing (kinkLink (kinkWiggle 1)).toPeriodOne) (m : ReidemeisterMove D D'),
        (MovieStep.move m).IsSweptOut kinkWiggleTrace.toSlab 0 1 V V') ∧
      ∀ {X Y : Σ P : PD, P.Orientation} (F : Frame X) (G : Frame Y) (k : MoveKind),
        ¬ LinkCobordism.IsElementaryPiece kinkWiggleTrace 0 1 k F G := by
  refine ⟨?_, fun F G k => not_isElementaryPiece_kinkWiggleTrace F G⟩
  have e0 : kinkWiggle 0 = 0 := kinkWiggle_of_le (by norm_num)
  have e1 : kinkWiggle 1 = 1 := kinkWiggle_of_ge (by norm_num)
  refine exists_isSweptOut_of_addsKink (Φ := fun t => kinkLink (kinkWiggle t))
    (D₀ := kinkDiagram false false true true) (D₁ := kinkDiagram true false true true)
    (fun _ => contDiff_kinkSpaceCurve_comp (contDiff_kinkWiggle.comp contDiff_fst) contDiff_snd)
    (fun _ _ _ => Iff.rfl) ?_ ?_ ⟨kinkDiagram_changed true false true true,
      kinkDiagram_doublePoints_false_false true true, kinkDiagram_doublePoints_true_false true true⟩
    fun t _ i θ => ?_
  · rw [e0]
    exact isProjectionOf_kinkLink false kinkMix_zero
  · rw [e1]
    exact isProjectionOf_kinkLink true kinkMix_one
  · rw [e0]
    exact kinkLink_disc (kinkWiggle_mem t).1 (kinkWiggle_mem t).2 i θ

end Kink

end Published3.Links.ElementaryPiece
