import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MissedRelabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureExtension
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RenumberingInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.StepMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.TotalRenaming

/-!
# Cuts that differ by renumberings

Two drawn diagrams are cut along one arc diagram into pieces that differ by renumberings, and a map
of space carries the one picture onto the other. Then a relabelling that follows this map makes the
replacement in which the pieces are matched as renumbered, with least markings, so its step map is
induced by an equivalence relative to all that any smaller matching keeps outside.

## Main definitions

* `MarkingMatching.ofRelabelling`: the matching of a relabelling of markings.

## Main results

* `LinkDiagram.Drawing.exists_isHomotopyEquivalence_of_renumbered`.
-/

noncomputable section

open Set MvPolynomial

namespace Canon

namespace LinkHomology.KhovanovRozansky

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'}

/-- A renumbering carries the least marking to the least marking. -/
lemma Marking.CodeMatch.marking_minimal (C : Marking.CodeMatch D D') :
    C.marking (Marking.minimal D) = Marking.minimal D' := by
  simp only [Marking.minimal, Marking.onInnerEdges, Marking.CodeMatch.marking, Marking.mk.injEq]
  simp only [and_true]
  refine funext fun y => ?_
  obtain ⟨x, rfl⟩ := C.diagramEdge.surjective y
  rw [Equiv.symm_apply_apply, show (C.diagramEdge x).1 = C.place x.1 from rfl, C.edge_place]
  rcases x.1 with ⟨c, k⟩ | i <;> rcases D.edge _ with ⟨c', k'⟩ | i' <;> rfl

/-- Distinct arcs of a marking differ. -/
lemma Marking.injective_get_arcs : Function.Injective μ.arcs.get := by
  obtain ⟨item, hinj, hitem⟩ := μ.exists_arcItem
  have hnext : ∀ z z' : μ.Item, μ.itemTail z ≠ [] → μ.itemTail z = μ.itemTail z' → z = z' := by
    have hCX : ∀ i m, (C (X i) : μ.Ring) ≠ X m := fun i m h => by
      simpa [coeff_X, coeff_C, eq_comm] using congrArg (coeff (Finsupp.single m 1)) h
    rintro (⟨y | i, hx⟩ | m) (⟨y' | i', hx'⟩ | m') hne h
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd h (List.cons_ne_nil _ _)
    · obtain rfl : i = i' := X_injective (C_injective _ _ (List.singleton_injective h))
      rfl
    · exact absurd (List.singleton_injective h) (hCX i m')
    · exact absurd h (List.cons_ne_nil _ _)
    · exact absurd (List.singleton_injective h).symm (hCX i' m)
    · exact congrArg Sum.inr (X_injective (List.singleton_injective h))
  intro j j' h
  refine hinj (hnext _ _ ?_ ?_)
  · rw [(hitem j).2]
    simp
  · rw [(hitem j).2, (hitem j').2, h]

/-- A relabelling of markings carries a point to the matched point. -/
lemma Marking.Relabelling.pointsMatch (R : Marking.Relabelling μ μ') {p : μ.Ring}
    (hp : μ.IsPoint p) : PointsMatch R.mark.toPEquiv p (rename R.mark p) := by
  rcases hp with ⟨m, rfl⟩ | ⟨i, rfl⟩
  · exact .inl ⟨m, R.mark m, rfl, rfl, rename_X _ _⟩
  · exact .inr ⟨i, rfl, rename_C _ _⟩

namespace MarkingMatching

/-- The matching of a relabelling of markings: all is matched. -/
def ofRelabelling (R : Marking.Relabelling μ μ') : MarkingMatching μ μ' where
  crossings := R.crossing.toPEquiv
  marks := R.mark.toPEquiv
  arcs := R.arc.toPEquiv
  isPositive_eq c c' h := by
    obtain rfl : R.crossing c = c' := by simpa using h
    exact R.isPositive_crossing c
  slot_eq c c' h s := by
    obtain rfl : R.crossing c = c' := by simpa using h
    have key : ∀ b : Bool, (if b then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0])
        ((if b then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) s) = s := by
      intro b; fin_cases s <;> cases b <;> rfl
    have hs := R.cornerVariable_crossing c
      ((if D.isPositive c then (![2, 1, 0, 3] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) s)
    simp only [Marking.cornerVariable, R.isPositive_crossing, key] at hs
    rw [hs]
    exact R.pointsMatch (μ.isPoint_slotVariable _)
  arc_eq j j' h := by
    obtain rfl : R.arc j = j' := by simpa using h
    rw [R.get_arc]
    exact ⟨R.pointsMatch (μ.isPoint_arc j).1, R.pointsMatch (μ.isPoint_arc j).2⟩

lemma matchesAll_ofRelabelling (R : Marking.Relabelling μ μ') :
    (ofRelabelling R).MatchesAll ∧ (ofRelabelling R).symm.MatchesAll :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma cast_bot_le {ν : Marking D} {ν' : Marking D'} {μ'' : Marking D'} {N : MarkingMatching μ μ''}
    (e : ν = μ) (e' : ν' = μ') (h : MarkingMatching μ μ' = MarkingMatching ν ν')
    (h' : MarkingMatching μ μ'' = MarkingMatching ν ν') :
    cast h (⊥ : MarkingMatching μ μ') ≤ cast h' N := by
  subst e e'
  exact bot_le _

/-- On a code with at most one crossing and no free circle a renumbering is the identity. -/
lemma cast_minimal_le {T T' : VirtualTangleDiagram b} [Subsingleton (Fin T.numCrossings)]
    [IsEmpty (Fin T.numFreeCircles)] (C : Marking.CodeMatch T T') (hT : T' = T)
    {ν : Marking T} {ν' : Marking T'} (e : ν = Marking.minimal T) (e' : ν' = Marking.minimal T')
    (h : MarkingMatching (Marking.minimal T) (Marking.minimal T') = MarkingMatching ν ν')
    (h' : MarkingMatching (Marking.minimal T) (C.marking (Marking.minimal T)) =
      MarkingMatching ν ν') :
    cast h (minimal hT) ≤ cast h' (ofRelabelling (C.relabelling (Marking.minimal T))) := by
  subst hT e e'
  have hc : C.crossing = Equiv.refl _ := Equiv.ext fun x => Subsingleton.elim _ _
  have hedge : ∀ x, C.diagramEdge x = x := fun x => Subtype.ext <| by
    show C.place x.1 = x.1
    rw [C.place_apply, hc]
    rcases x.1 with _ | _ <;> rfl
  have hmark : ∀ m, HEq ((C.relabelling (Marking.minimal T')).mark m) m := by
    rintro (⟨x, k⟩ | ⟨f, k⟩)
    · show HEq (Sum.inl ⟨C.diagramEdge x, _⟩ : (C.marking (Marking.minimal T')).InternalMark)
        (Sum.inl ⟨x, k⟩ : (Marking.minimal T').InternalMark)
      have hk : ∀ {μ₁ μ₂ : Marking T'} (_ : μ₁ = μ₂) {x y : DiagramEdge T'}
          (k : Fin (μ₁.edgeMarks x)) (l : Fin (μ₂.edgeMarks y)), x = y → (k : ℕ) = l →
          HEq (Sum.inl ⟨x, k⟩ : μ₁.InternalMark) (Sum.inl ⟨y, l⟩ : μ₂.InternalMark) := by
        rintro μ₁ _ rfl x _ k l rfl hkl
        rw [Fin.ext hkl]
      exact hk C.marking_minimal _ _ (hedge x) rfl
    · exact isEmptyElim f
  have hm := C.marking_minimal
  generalize C.relabelling (Marking.minimal T') = R at hmark h' ⊢
  generalize C.marking (Marking.minimal T') = ρ at hm R hmark h' ⊢
  subst hm
  have hR : ∀ m, R.mark m = m := fun m => eq_of_heq (hmark m)
  have hren : ∀ p : (Marking.minimal T').Ring, rename R.mark p = p := fun p => by
    rw [show (R.mark : _ → _) = id from funext hR, rename_id_apply]
  refine ⟨fun x y hxy => ?_, fun m m' hmm => ?_, fun j j' hjj => ?_⟩
  · obtain rfl : x = y := Option.some.inj hxy
    exact congrArg some (Subsingleton.elim _ _)
  · obtain rfl : m = m' := Option.some.inj hmm
    exact congrArg some (hR m)
  · obtain rfl : j = j' := Option.some.inj hjj
    refine congrArg some ((Marking.minimal T').injective_get_arcs ?_)
    rw [R.get_arc]
    exact Prod.ext (hren _) (hren _)

end MarkingMatching

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {E : VirtualTangleDiagram l}
  {c : BarNatan.Cut A T E} {hdir : A.IsDirected (fun i => (T i).isInward) E.isInward}
  {ν : ∀ i, Marking (T i)}

/-- A mark on a free circle of a piece is on that circle. -/
lemma FilledMarking.circle_of_pieceCircle (F : FilledMarking c hdir ν) {i : Fin d}
    {m : Σ f, Fin ((ν i).circleMarks f)} {p : Σ f, Fin (F.marking.circleMarks f)}
    (h : F.mark (.inr (.inr ⟨i, .inr m⟩)) = .inr p) :
    c.circle (.inl (.inr ⟨i, m.1⟩)) = p.1 := by
  have hl := F.lineOf_eq _ _ h
  rcases hr : c.circle.symm p.1 with r | S
  · rw [hr] at hl
    rw [show Sum.inr ⟨i, m.1⟩ = r from Sum.inr_injective hl, ← hr, Equiv.apply_symm_apply]
  · rw [hr] at hl
    exact absurd hl Sum.inr_ne_inl

end LinkHomology.KhovanovRozansky

namespace LinkDiagram.Drawing

open LinkHomology.KhovanovRozansky BarNatan

variable {D D' : LinkDiagram} {L L' : Link} (V : D.Drawing L) (V' : D'.Drawing L') {d : ℕ}
  {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hdir' : A.IsDirected (fun i => (T' i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}

/-- **Renumbered pieces**: the step maps of a relabelling that follows a map of space are induced
by equivalences relative to what any matching below the renumbering of the pieces keeps outside. -/
theorem exists_isHomotopyEquivalence_of_renumbered
    (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
    (hin : ∀ i, (T' i).isInward = (T i).isInward)
    (C : ∀ i, Marking.CodeMatch (T i) (T' i))
    (hν : ν = fun i => Marking.minimal (T i))
    (hν' : ν' = fun i => (C i).marking (Marking.minimal (T i)))
    {M : ∀ i, MarkingMatching (ν i) (ν' i)}
    (hM : ∀ i, M i ≤ cast (congrArg₂ MarkingMatching (congrFun hν i).symm (congrFun hν' i).symm)
      (MarkingMatching.ofRelabelling ((C i).relabelling (Marking.minimal (T i)))))
    {ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
    {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
    {hole : ∀ i, Fin (k i) → PictureEnd}
    {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hinner : ∀ i q, inner' i ((C i).circle q) = ψ '' inner i q)
    (hhole : ∀ i j, ∃ r s, L.curve r s = (hole i j).1)
    (hψimg : ∀ x, x ∈ L.image → ψ x ∈ L'.image)
    (hc : ∀ z, V.circleSet (c.circle z) =
      L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z))
    (hc' : ∀ z, V'.circleSet (c'.circle z) =
      L'.filledCircle ends' (fun i j => Prod.map ψ id (hole i j)) (fun o => o.elim0)
        (fun j => ψ '' circle j) inner' (Equiv.sumAssoc _ _ _ z))
    {Rl : D.Relabelling D'} (hRl : ∀ f, V'.circleSet (Rl.circle f) = ψ '' V.circleSet f)
    (hcross : ∀ i x, Rl.crossing (c.crossing ⟨i, x⟩) = c'.crossing ⟨i, (C i).crossing x⟩)
    (h : ∀ f, 0 < F.marking.circleMarks f) (h' : ∀ f, 0 < F'.marking.circleMarks f)
    {n : ℕ} {φ : GradedMap n D D'} (hφ : IsStepMap n (.relabel Rl) φ) :
    ∃ f, ((F.lift F' hin (funext fun o => o.elim0) M).toReplacement h h').IsHomotopyEquivalence
        n 0 f ∧
      (∀ {b : ℕ} {T₀ T₁ : VirtualTangleDiagram b} {ν₀ : Marking T₀} {ν₁ : Marking T₁}
        (I : InnerTangle ((F.lift F' hin (funext fun o => o.elim0) M).toReplacement h h') ν₀ ν₁),
        I.source.IsPure I.target f) ∧
      ((F.lift F' hin (funext fun o => o.elim0) M).toReplacement h h').Induces n 0 f φ := by
  subst hν hν'
  have hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
      (VirtualTangleDiagram.ofLinkDiagram D).isInward := funext fun o => o.elim0
  let N := fun i => MarkingMatching.ofRelabelling ((C i).relabelling (Marking.minimal (T i)))
  let L₁ := (F.lift F' hin hl N).toReplacement h h'
  have hle : F.lift F' hin hl M ≤ F.lift F' hin hl N := F.lift_mono F' hin hl hM
  have hall : (F.lift F' hin hl N).symm.MatchesAll := by
    rw [FilledMarking.symm_lift]
    exact FilledMarking.matchesAll_lift _ _ _ _ fun i =>
      (MarkingMatching.matchesAll_ofRelabelling _).2
  have hT : L₁.IsTotal := MarkingMatching.isTotal_toReplacement _ _
    (FilledMarking.matchesAll_lift _ _ _ _ fun i => (MarkingMatching.matchesAll_ofRelabelling _).1)
    hall
  have hfollows : LinkMarking.Follows hT.relabelling Rl := by
    refine hT.follows (fun x => ?_) fun f j => ?_
    · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
      refine hT.mem_crossings.1 ?_
      show congrPEquiv c.crossing c'.crossing (sigmaPEquiv _) (c.crossing ⟨i, a⟩) = some _
      rw [congrPEquiv_apply, hcross]
      rfl
    · obtain ⟨p, hp⟩ := hT.exists_mark_eq_circle f j
      suffices hpf : p.1 = Rl.circle f by
        obtain ⟨g, i⟩ := p
        obtain rfl : g = Rl.circle f := hpf
        exact ⟨i, hp⟩
      have hm := hT.mem_marks.2 hp
      obtain ⟨u, hu⟩ := F.mark.surjective (.inr ⟨f, j⟩)
      have hm' : congrPEquiv F.mark F'.mark (FilledMarking.namesPEquiv N) (F.mark u) =
          some (.inr p) := by
        rw [hu]
        exact hm
      rw [congrPEquiv_apply, Option.map_eq_some_iff] at hm'
      obtain ⟨u', huu, hu'⟩ := hm'
      refine V'.circleSet_injective (Eq.trans ?_ (hRl f).symm)
      rcases u with y | a | ⟨i, m⟩
      · obtain rfl : Sum.inl y = u' := Option.some.inj huu
        obtain ⟨S, hS, hy⟩ := F.mem_loop_of_circle hu
        obtain ⟨S', hS', hy'⟩ := F'.mem_loop_of_circle hu'
        have hset := (congrArg V.circleSet hS.symm).trans (hc _)
        have hset' := (congrArg V'.circleSet hS'.symm).trans (hc' _)
        obtain ⟨r, s, hs⟩ := hhole y.1 y.2
        obtain ⟨r', s', hs'⟩ : ∃ r' s', L'.curve r' s' = ψ (L.curve r s) := by
          simpa [Link.image] using hψimg _ (mem_iUnion.2 ⟨r, mem_range_self s⟩)
        have hpt : L.curve r s ∈ V.circleSet f := by
          rw [hset]
          exact (Link.mem_loopCircle_iff _).2 ⟨r, ⟨s, rfl⟩, .inr (.inl y), by
            simpa [ArcCode.loopsEquiv, ArcCode.placeMap, Finset.mem_map_equiv] using hy, ⟨s, hs⟩⟩
        have hpt' : L'.curve r' s' ∈ V'.circleSet p.1 := by
          rw [hset']
          exact (Link.mem_loopCircle_iff _).2 ⟨r', ⟨s', rfl⟩, .inr (.inl y), by
            simpa [ArcCode.loopsEquiv, ArcCode.placeMap, Finset.mem_map_equiv] using hy',
            ⟨s', hs'.trans (congrArg ψ hs)⟩⟩
        obtain ⟨t, ht⟩ := hpt'
        obtain ⟨t', ht'⟩ := (hRl f).superset (mem_image_of_mem _ hpt)
        rw [← hRl f]
        exact congrArg (fun i => range (L'.curve i))
          (L'.eq_imp _ _ _ _ (ht.trans (hs'.trans ht'.symm))).1
      · obtain rfl : Sum.inr (Sum.inl a) = u' := Option.some.inj huu
        refine ((congrArg V'.circleSet (F'.circle_of_closedArc hu').symm).trans (hc' _)).trans ?_
        exact (congrArg (ψ '' ·)
          ((congrArg V.circleSet (F.circle_of_closedArc hu).symm).trans (hc _))).symm
      · rcases m with ⟨x, q⟩ | ⟨g, q⟩
        · have hq := q.pos
          refine absurd hu (F.piece_edge_ne_circle ?_ _)
          rcases hx : x.1 with y | o
          · rfl
          · simp [Marking.minimal, Marking.onInnerEdges, hx] at hq
        · obtain rfl : Sum.inr (Sum.inr ⟨i, (C i).mark _ (.inr ⟨g, q⟩)⟩) = u' :=
            Option.some.inj huu
          refine ((congrArg V'.circleSet (F'.circle_of_pieceCircle hu').symm).trans (hc' _)).trans
            ((hinner i g).trans ?_)
          exact (congrArg (ψ '' ·)
            ((congrArg V.circleSet (F.circle_of_pieceCircle hu).symm).trans (hc _))).symm
  have hL := hT.isMadeBy hfollows
  have hf := hT.isHomotopyEquivalence_renameChains n
  have hp : resolutionParity D + 0 = resolutionParity D' := by
    rw [resolutionParity_relabel Rl, add_zero]
  obtain ⟨χ, hχ⟩ := hf.1.exists_induces hp
  obtain ⟨r, hr, rfl⟩ := IsStepMap.exists_eq_smul_of_relabel
    ((isStepMap_relabel_iff n).2 ⟨_, _, hL, hf, hχ⟩) hφ
  let L₀ := (F.lift F' hin hl M).toReplacement h h'
  refine ⟨_, (hf.restrict (L := L₁) (hσ := hle.1) (hslot := L₀.slot_eq) (harc := L₀.arc_eq)
    hle.2.1 hle.2.2).smul hr, fun I => TangleEmbedding.IsPure.smul ?_ r, hχ.smul r⟩
  exact InnerTangle.isPure_of_le I (σ := L₁.crossings) (τ := L₁.marks) (α := L₁.arcs)
    (hσ := L₁.isPositive_eq) (hslot := L₁.slot_eq) (harc := L₁.arc_eq) hle.1 hle.2.1 hle.2.2
    (fun x => Option.isSome_iff_ne_none.1 (hT.crossings x))
    (fun x => Option.isSome_iff_ne_none.1 (hT.marks x))
    (fun x => Option.isSome_iff_ne_none.1 (hT.arcs x)) hf.1.1
    ⟨_, (LinkMarking.renameChains_baseChain hT.relabelling).trans I.target.extend_vacuum.symm⟩

end LinkDiagram.Drawing

end Canon
