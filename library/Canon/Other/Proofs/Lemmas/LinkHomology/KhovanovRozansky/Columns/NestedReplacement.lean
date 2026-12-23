import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Lift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.NestedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.OutsideCollapse

/-!
# The replacement of two levels collapses outside onto that of the composite

Two diagrams cut along the same two levels of arc diagrams, with the innermost pieces matched, are
matched along both levels and along the composite. All between the levels is outside and matched,
so the first replacement collapses outside onto the second.

## Main definitions

* `Nested.levelMatchings`: the matchings of the coarser pieces;
* `Nested.outsideCollapse`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.Nested

open ArcCode BarNatan CutMarking

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

lemma mem_sigmaPEquiv_flatEquiv {X Y : ∀ i, Fin (d' i) → Type} (f : ∀ i j, X i j ≃. Y i j)
    (u : Σ p : Fin (∑ i, d' i), X (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
    (v : Σ p : Fin (∑ i, d' i), Y (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) :
    flatEquiv Y v ∈ sigmaPEquiv (fun i => sigmaPEquiv (f i)) (flatEquiv X u) ↔
      v ∈ sigmaPEquiv (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) u := by
  obtain ⟨p, x⟩ := u
  have e : sigmaPEquiv (fun i => sigmaPEquiv (f i)) (flatEquiv X ⟨p, x⟩) =
      (sigmaPEquiv (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
        ⟨p, x⟩).map (flatEquiv Y) := by
    rw [flatEquiv_mk]
    simp only [sigmaPEquiv, PEquiv.coe_mk, Option.map_map]
    rfl
  rw [e]
  simp [Option.mem_def]

variable {A : ArcCode k 0} {E : ∀ i, ArcCode (k' i) (k i)}
  {S S' : ∀ i j, VirtualTangleDiagram (k' i j)} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {cA : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {cA' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
  {cE : ∀ i, Cut (E i) (S i) (T i)} {cE' : ∀ i, Cut (E i) (S' i) (T' i)}
  {cC : Cut (A.comp E) (flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D)}
  {cC' : Cut (A.comp E) (flatPieces S') (VirtualTangleDiagram.ofLinkDiagram D')}
  {hA : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hA' : A.IsDirected (fun i => (T' i).isInward) (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward}
  {hE' : ∀ i, (E i).IsDirected (fun j => (S' i j).isInward) (T' i).isInward}
  {hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {hC' : (A.comp E).IsDirected (fun p => (flatPieces S' p).isInward)
    (VirtualTangleDiagram.ofLinkDiagram D').isInward}
  {ρ : ∀ i j, Marking (S i j)} {ρ' : ∀ i j, Marking (S' i j)}
  (Fi : ∀ i, FilledMarking (cE i) (hE i) (ρ i))
  (Fi' : ∀ i, FilledMarking (cE' i) (hE' i) (ρ' i))
  (F : FilledMarking cA hA fun i => (Fi i).marking)
  (F' : FilledMarking cA' hA' fun i => (Fi' i).marking)
  (G : FilledMarking cC hC (flatMarkings ρ)) (G' : FilledMarking cC' hC' (flatMarkings ρ'))
  (hin : ∀ i j, (S' i j).isInward = (S i j).isInward)
  (hinT : ∀ i, (T' i).isInward = (T i).isInward)
  (Mi : ∀ i j, MarkingMatching (ρ i j) (ρ' i j))

/-- The matchings of the coarser pieces that those of the innermost give. -/
abbrev levelMatchings : ∀ i, MarkingMatching (Fi i).marking (Fi' i).marking :=
  fun i => (Fi i).lift (Fi' i) (hin i) (hinT i) (Mi i)

/-- The matchings of the innermost pieces, at the holes of the composite. -/
abbrev flatMatchings (p : Fin (∑ i, d' i)) :
    MarkingMatching (flatMarkings ρ p) (flatMarkings ρ' p) :=
  Mi (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- The matching of the two diagrams along both levels. -/
abbrev levelsMatching : MarkingMatching F.marking F'.marking :=
  F.lift F' hinT (funext fun o => o.elim0) (levelMatchings Fi Fi' hin hinT Mi)

/-- The matching of the two diagrams along the composite. -/
abbrev compositeMatching : MarkingMatching G.marking G'.marking :=
  G.lift G' (fun _ => hin _ _) (funext fun o => o.elim0) (flatMatchings Mi)

include hin hinT in
lemma leavesAt_eq (z : NestPoint k' k 0) : leavesAt S' T' D' z = leavesAt S T D z := by
  rcases z with ⟨i, y | o⟩ | y | o
  · show (!(S' i y.1).isInward y.2) = !(S i y.1).isInward y.2
    rw [hin]
  · show (T' i).isInward o = (T i).isInward o
    rw [hinT]
  · show (!(T' y.1).isInward y.2) = !(T y.1).isInward y.2
    rw [hinT]
  · exact o.elim0

include hC hC' hin hinT in
lemma pathStart_eq (z : NestPoint k' k 0) :
    pathStart A E S' T' D' z = pathStart A E S T D z := by
  rcases exists_start hC z (T := T) with ⟨a, ha, h⟩ | ⟨L, hL⟩
  · rw [pathStart_of_leaves S T D hC ha h,
      pathStart_of_leaves S' T' D' hC' ((leavesAt_eq hin hinT _).trans ha) h]
  · rw [pathStart_loop hL, pathStart_loop hL]

/-! ### The marks -/

lemma innerMark_mem {i : Fin d} {u : Name (E i) (ρ i)} {u' : Name (E i) (ρ' i)}
    (h : u' ∈ FilledMarking.namesPEquiv (Mi i) u) :
    innerMark Fi' F' i u' ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).marks
        (innerMark Fi F i u) := by
  show F'.mark _ ∈ congrPEquiv F.mark F'.mark _ (F.mark _)
  rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff]
  refine ⟨_, (FilledMarking.namesPEquiv_piece i _ _).2 ⟨(Fi' i).mark u', ?_, rfl⟩, rfl⟩
  show _ ∈ congrPEquiv (Fi i).mark (Fi' i).mark _ ((Fi i).mark u)
  rw [Option.mem_def, congrPEquiv_apply, Option.mem_def.1 h]
  rfl

lemma pointMark_mem (z : NestPoint k' k 0) :
    pointMark Fi' F' z ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).marks (pointMark Fi F z) := by
  rcases z with ⟨i, y | o⟩ | y | o
  · exact innerMark_mem Fi Fi' F F' hin hinT Mi rfl
  · show F'.mark _ ∈ congrPEquiv F.mark F'.mark _ (F.mark _)
    rw [Option.mem_def, congrPEquiv_apply]
    rfl
  · show F'.mark _ ∈ congrPEquiv F.mark F'.mark _ (F.mark _)
    rw [Option.mem_def, congrPEquiv_apply]
    rfl
  · exact o.elim0

lemma mark_mem {m : G.marking.InternalMark} {m' : G'.marking.InternalMark}
    (h : m' ∈ (compositeMatching G G' hin Mi).marks m) :
    mark Fi' F' G' m' ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).marks (mark Fi F G m) := by
  obtain ⟨n, rfl⟩ := G.mark.surjective m
  obtain ⟨n', rfl⟩ := G'.mark.surjective m'
  change G'.mark n' ∈ congrPEquiv G.mark G'.mark _ (G.mark n) at h
  rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, hvn⟩ := h
  obtain rfl := G'.mark.injective hvn
  simp only [mark, Equiv.symm_apply_apply]
  rcases n with y | q | ⟨p, w⟩
  · obtain rfl : Sum.inl y = v := Option.some.inj hv
    exact pointMark_mem Fi Fi' F F' hin hinT Mi _
  · obtain rfl : Sum.inr (Sum.inl q) = v := Option.some.inj hv
    show Sum.elim _ _ (A.compFreeEquiv E q) ∈
      (levelsMatching Fi Fi' F F' hin hinT Mi).marks (Sum.elim _ _ (A.compFreeEquiv E q))
    generalize A.compFreeEquiv E q = c
    rcases c with (a | g) | L
    · show F'.mark _ ∈ congrPEquiv F.mark F'.mark _ (F.mark _)
      rw [Option.mem_def, congrPEquiv_apply]
      rfl
    · exact innerMark_mem Fi Fi' F F' hin hinT Mi rfl
    · exact pointMark_mem Fi Fi' F F' hin hinT Mi _
  · obtain ⟨w', hw, rfl⟩ := (FilledMarking.namesPEquiv_piece p w v).1 hv
    refine innerMark_mem Fi Fi' F F' hin hinT Mi ((FilledMarking.namesPEquiv_piece
      (finSigmaFinEquiv.symm p).2 _ _).2 ⟨w', hw, rfl⟩)

include hC hC' in
lemma retract_mem {x : F.marking.InternalMark} {x' : F'.marking.InternalMark}
    (h : x' ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).marks x) :
    retract Fi' F' G' x' ∈ (compositeMatching G G' hin Mi).marks (retract Fi F G x) := by
  obtain ⟨n, rfl⟩ := F.mark.surjective x
  obtain ⟨n', rfl⟩ := F'.mark.surjective x'
  change F'.mark n' ∈ congrPEquiv F.mark F'.mark _ (F.mark n) at h
  rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at h
  obtain ⟨v, hv, hvn⟩ := h
  obtain rfl := F'.mark.injective hvn
  rw [retract_mark, retract_mark]
  show G'.mark _ ∈ congrPEquiv G.mark G'.mark _ (G.mark _)
  rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff]
  refine ⟨_, ?_, rfl⟩
  rcases n with y | a | ⟨i, m⟩
  · obtain rfl : Sum.inl y = v := Option.some.inj hv
    simp only [retractName, startName, pathStart_eq (hC := hC) (hC' := hC') hin hinT]
    rcases pathStart A E S T D (.inr (.inl y)) with (u | o) | L
    · rfl
    · exact o.elim0
    · rfl
  · obtain rfl : Sum.inr (Sum.inl a) = v := Option.some.inj hv
    rfl
  obtain ⟨m', hm, rfl⟩ := (FilledMarking.namesPEquiv_piece
    (M := levelMatchings Fi Fi' hin hinT Mi) i m v).1 hv
  obtain ⟨u, rfl⟩ := (Fi i).mark.surjective m
  change m' ∈ congrPEquiv (Fi i).mark (Fi' i).mark _ ((Fi i).mark u) at hm
  rw [Option.mem_def, congrPEquiv_apply, Option.map_eq_some_iff] at hm
  obtain ⟨u', hu, rfl⟩ := hm
  simp only [retractName, Equiv.symm_apply_apply]
  rcases u with y | g | ⟨j, w⟩
  · obtain rfl : Sum.inl y = u' := Option.some.inj hu
    rfl
  · obtain rfl : Sum.inr (Sum.inl g) = u' := Option.some.inj hu
    rfl
  · obtain ⟨w', hw, rfl⟩ := (FilledMarking.namesPEquiv_piece j w u').1 hu
    have hflat := (mem_sigmaPEquiv_flatEquiv (fun i j => (Mi i j).marks)
      ((flatEquiv fun i j => (ρ i j).InternalMark).symm ⟨i, j, w⟩)
      ((flatEquiv fun i j => (ρ' i j).InternalMark).symm ⟨i, j, w'⟩)).1 (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Option.map_eq_some_iff.2 ⟨_, Option.map_eq_some_iff.2 ⟨w', hw, rfl⟩, rfl⟩)
    simp only [innerRetract]
    exact Option.map_eq_some_iff.2 ⟨_, Option.map_eq_some_iff.2 ⟨_, hflat, rfl⟩, rfl⟩

/-- A variable of an innermost piece is a mark kept. -/
lemma exists_mark_eq {i : Fin d} {j : Fin (d' i)} {v : (ρ i j).Ring}
    (hv : (ρ i j).IsPoint v) :
    ∃ m, F.piecePoint i ((Fi i).piecePoint j v) = X (mark Fi F G m) := by
  rcases hv with ⟨w, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨⟨p, u⟩, hp⟩ := (flatEquiv fun i j => (ρ i j).InternalMark).surjective ⟨i, j, w⟩
    refine ⟨G.mark (.inr (.inr ⟨p, u⟩)), ?_⟩
    refine ((congrArg (F.piecePoint i) ((Fi i).piecePoint_X j w)).trans
      (F.piecePoint_X i _)).trans (congrArg X ?_)
    have hm : mark Fi F G (G.mark (.inr (.inr ⟨p, u⟩))) =
        innerMark Fi F _ (.inr (.inr (flatEquiv (fun i j => (ρ i j).InternalMark) ⟨p, u⟩).2)) := by
      simp only [mark, Equiv.symm_apply_apply]
    rw [hm]
    exact congrArg (fun z : Σ i, Σ j, (ρ i j).InternalMark =>
      innerMark Fi F z.1 (.inr (.inr z.2))) hp.symm
  · obtain ⟨y, hy⟩ := exists_compPoint_eq (k' := k') (k := k) (i := i) ⟨j, r⟩
    refine ⟨G.mark (.inl y), ?_⟩
    refine ((congrArg (F.piecePoint i) ((Fi i).piecePoint_C_X j r)).trans
      (F.piecePoint_X i _)).trans (congrArg X ?_)
    simp only [mark, Equiv.symm_apply_apply, hy]
    rfl

/-! ### The arcs -/

/-- The segments of the two diagrams are the same. -/
def segmentEquiv : Segment S T D ≃ Segment S' T' D' :=
  Equiv.subtypeEquivRight fun z => by rw [leavesAt_eq hin hinT]

/-- The matched arcs of the two levels. -/
def levelArcPEquiv : LevelArc A E T D ρ ≃. LevelArc A E T' D' ρ' :=
  sumPEquiv (sigmaPEquiv fun i => sigmaPEquiv fun j => (Mi i j).arcs)
    (sumPEquiv (segmentEquiv hin hinT).toPEquiv (PEquiv.refl _))

lemma arcs_levelArcEquiv (w : LevelArc A E T D ρ) :
    (levelsMatching Fi Fi' F F' hin hinT Mi).arcs (levelArcEquiv Fi F w) =
      (levelArcPEquiv hin hinT Mi w).map (levelArcEquiv Fi' F') := by
  rcases w with ⟨i, j, a⟩ | ⟨⟨i, x⟩ | z, h⟩ | a | ⟨i, g⟩
  · show congrPEquiv F.arcEquiv F'.arcEquiv _
      (F.arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inl ⟨j, a⟩)⟩)) = _
    simp only [congrPEquiv_apply, FilledMarking.arcNamesPEquiv, FilledMarking.lift, levelArcPEquiv,
      sumPEquiv, sigmaPEquiv, PEquiv.coe_mk, Sum.elim_inl, Option.map_map]
    rfl
  · show congrPEquiv F.arcEquiv F'.arcEquiv _
      (F.arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inr (.inl ⟨x, h⟩))⟩)) = _
    simp only [congrPEquiv_apply, FilledMarking.arcNamesPEquiv, FilledMarking.lift, levelArcPEquiv,
      sumPEquiv, sigmaPEquiv, PEquiv.coe_mk, Sum.elim_inl, Sum.elim_inr, Option.map_map]
    rfl
  · show congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv (.inr (.inl ⟨z, h⟩))) = _
    rw [congrPEquiv_apply]
    rfl
  · show congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv (.inr (.inr a))) = _
    rw [congrPEquiv_apply]
    rfl
  · show congrPEquiv F.arcEquiv F'.arcEquiv _
      (F.arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inr (.inr g))⟩)) = _
    simp only [congrPEquiv_apply, FilledMarking.arcNamesPEquiv, FilledMarking.lift, levelArcPEquiv,
      sumPEquiv, sigmaPEquiv, PEquiv.coe_mk, Sum.elim_inl, Sum.elim_inr, Option.map_map]
    rfl

/-- The arcs of the composite with a segment for each. -/
abbrev PathEnd (A : ArcCode k 0) (E : ∀ i, ArcCode (k' i) (k i))
    (S : ∀ i j, VirtualTangleDiagram (k' i j)) (D : LinkDiagram) : Type :=
  {z : Point (compHoles k') 0 //
      leaves (T := flatPieces S) (VirtualTangleDiagram.ofLinkDiagram D) (.inr z) = true} ⊕
    A.ArcLoop E

include hin in
/-- They are the same in the two diagrams. -/
def pathEndEquiv : PathEnd A E S D ≃ PathEnd A E S' D' :=
  (Equiv.subtypeEquivRight fun z => by
    rw [FilledMarking.leaves_code_eq (T := flatPieces S) (T' := flatPieces S')
      (D := VirtualTangleDiagram.ofLinkDiagram D) (D' := VirtualTangleDiagram.ofLinkDiagram D')
      (fun _ => hin _ _) (funext fun o => o.elim0) z]).sumCongr
    (Equiv.refl _)

lemma segmentOf_pathEndEquiv (c : PathEnd A E S D) :
    segmentOf hA' hE' hC' (pathEndEquiv (D' := D') hin c) =
      segmentEquiv (D' := D') hin hinT (segmentOf hA hE hC c) := by
  refine Subtype.ext ?_
  rcases c with z | L
  · rfl
  · show (segmentOf hA' hE' hC' (.inr L)).1 = (segmentOf hA hE hC (.inr L)).1
    simp only [segmentOf, Sum.elim_inr, leavesAt_eq (D := D) (D' := D') hin hinT]
    by_cases h : leavesAt S T D L.point = true
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]

/-- An arc of the composite among those of the two levels. -/
abbrev arcName (hA : A.IsDirected (fun i => (T i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (hE : ∀ i, (E i).IsDirected (fun j => (S i j).isInward) (T i).isInward)
    (hC : (A.comp E).IsDirected (fun p => (flatPieces S p).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (r : FilledMarking.ArcName (A.comp E) (VirtualTangleDiagram.ofLinkDiagram D) (flatMarkings ρ)) :
    LevelArc A E T D ρ :=
  Sum.map id (Sum.map (segmentOf hA hE hC) id) (compositeArcEquiv r)

lemma arcs_arc (j : Fin G.marking.arcs.length) :
    (levelsMatching Fi Fi' F F' hin hinT Mi).arcs (arc Fi F G j) =
      ((compositeMatching G G' hin Mi).arcs j).map (arc Fi' F' G') := by
  obtain ⟨r, rfl⟩ := G.arcEquiv.surjective j
  show (levelsMatching Fi Fi' F F' hin hinT Mi).arcs
      (levelArcEquiv Fi F (arcName hA hE hC (G.arcEquiv.symm (G.arcEquiv r)))) =
    (congrPEquiv G.arcEquiv G'.arcEquiv _ (G.arcEquiv r)).map (arc Fi' F' G')
  rw [Equiv.symm_apply_apply, arcs_levelArcEquiv, congrPEquiv_apply, Option.map_map]
  have hcomp : (arc Fi' F' G' ∘ G'.arcEquiv) =
      levelArcEquiv Fi' F' ∘ arcName hA' hE' hC' := funext fun r => by
    simp [arc, arcName]
  rw [hcomp, ← Option.map_map]
  refine congrArg (Option.map _) ?_
  rcases r with ⟨p, a⟩ | z | q
  · simp only [arcName, compositeArcEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      id, flatEquiv_mk, levelArcPEquiv, FilledMarking.arcNamesPEquiv, sumPEquiv, sigmaPEquiv,
      PEquiv.coe_mk, Sum.elim_inl, Option.map_map]
    rfl
  · show some (Sum.inr (Sum.inl (segmentEquiv hin hinT (segmentOf hA hE hC (.inl z))))) = _
    rw [← segmentOf_pathEndEquiv (hA' := hA') (hE' := hE') (hC' := hC')]
    rfl
  · obtain ⟨c, rfl⟩ := (A.compFreeEquiv E).symm.surjective q
    show levelArcPEquiv hin hinT Mi
      (arcName hA hE hC (.inr (.inr ((A.compFreeEquiv E).symm c)))) =
      some (arcName hA' hE' hC' (.inr (.inr ((A.compFreeEquiv E).symm c))))
    rcases c with g | L
    · simp [arcName, compositeArcEquiv, levelArcPEquiv]
      rfl
    · simp [arcName, compositeArcEquiv, levelArcPEquiv]
      exact congrArg (fun s => some (Sum.inr (Sum.inl s)))
        (segmentOf_pathEndEquiv (hA' := hA') (hE' := hE') (hC' := hC') hin hinT (.inr L)).symm

lemma levelArcEquiv_mem_range_iff (w : LevelArc A E T D ρ) :
    levelArcEquiv Fi F w ∈ Set.range (arc Fi F G) ↔
      ∀ t, w = .inr (.inl t) → t ∈ Set.range (segmentOf hA hE hC) := by
  constructor
  · rintro ⟨j, hj⟩ t rfl
    have h := (levelArcEquiv Fi F).injective hj
    simp only [Function.comp_apply] at h
    generalize compositeArcEquiv (G.arcEquiv.symm j) = r at h
    rcases r with p | c | q
    · exact absurd h Sum.inl_ne_inr
    · exact ⟨c, Sum.inl_injective (Sum.inr_injective h)⟩
    · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
  · intro h
    obtain ⟨r, hr⟩ : ∃ r, Sum.map id (Sum.map (segmentOf hA hE hC) id) r = w := by
      rcases w with p | t | q
      · exact ⟨.inl p, rfl⟩
      · obtain ⟨c, rfl⟩ := h t rfl
        exact ⟨.inr (.inl c), rfl⟩
      · exact ⟨.inr (.inr q), rfl⟩
    exact ⟨G.arcEquiv (compositeArcEquiv.symm r), by simp [arc, hr]⟩

/-- The replacement along both levels of refined cuts collapses outside onto that along the
composite. -/
def outsideCollapse (h : BarNatan.Cut.IsRefinement cA cE cC)
    (h' : BarNatan.Cut.IsRefinement cA' cE' cC') (hS : ∀ i j, (S i j).IsPlanar)
    (hS' : ∀ i j, (S' i j).IsPlanar) (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    DiagramMatching.OutsideCollapse
      ((compositeMatching G G' hin Mi).toReplacement G.circleMarks_pos G'.circleMarks_pos)
      ((levelsMatching Fi Fi' F F' hin hinT Mi).toReplacement F.circleMarks_pos
        F'.circleMarks_pos) where
  left := refinementCollapse Fi F G h hS hD
  right := refinementCollapse Fi' F' G' h' hS' hD'
  crossings_eq := by
    refine PEquiv.ext fun x => ?_
    obtain ⟨⟨p, a⟩, rfl⟩ := cC.crossing.surjective x
    show congrPEquiv cC.crossing cC'.crossing _ (cC.crossing ⟨p, a⟩) =
      congrPEquiv cA.crossing cA'.crossing _ (cC.crossing ⟨p, a⟩)
    rw [congrPEquiv_apply, h.crossing_eq, congrPEquiv_apply]
    simp only [FilledMarking.lift, sigmaPEquiv, PEquiv.coe_mk, congrPEquiv_apply, Option.map_map]
    refine congrArg (fun f => Option.map f _) (funext fun a' => ?_)
    exact h'.crossing_eq p a'
  marks_iff m m' :=
    ⟨fun hm => by
      have := retract_mem Fi Fi' F F' G G' hin hinT Mi (x := mark Fi F G m)
        (x' := mark Fi' F' G' m') hm
      exact (congrArg₂ (fun a b => b ∈ (compositeMatching G G' hin Mi).marks a)
        (retract_mark_mark Fi F G m) (retract_mark_mark Fi' F' G' m')).mp this,
      fun hm => mark_mem Fi Fi' F F' G G' hin hinT Mi hm⟩
  retract_mem x x' hx := retract_mem Fi Fi' F F' G G' hin hinT Mi hx
  isBoundary_mem x := by
    rintro ⟨e, he, hv⟩
    have key : ∀ (i : Fin d) (j : Fin (d' i)) (v : (ρ i j).Ring), (ρ i j).IsPoint v →
        F.piecePoint i ((Fi i).piecePoint j v) = X x → x ∈ Set.range (mark Fi F G) := by
      intro i j v hp hx
      obtain ⟨m, hm⟩ := exists_mark_eq Fi F G hp
      exact ⟨m, X_injective (hm.symm.trans hx)⟩
    rcases e with ⟨c, s⟩ | ⟨a, q⟩
    · obtain ⟨⟨i, b⟩, rfl⟩ := cA.crossing.surjective c
      obtain ⟨⟨j, b'⟩, rfl⟩ := (cE i).crossing.surjective b
      change F.marking.slotVariable (_, s) = X x at hv
      rw [F.slotVariable_crossing, (Fi i).slotVariable_crossing] at hv
      exact key i j _ ((ρ i j).isPoint_slotVariable _) hv
    · obtain ⟨w, rfl⟩ := (levelArcEquiv Fi F).surjective a
      change (levelsMatching Fi Fi' F F' hin hinT Mi).arcs (levelArcEquiv Fi F w) = none at he
      rw [arcs_levelArcEquiv] at he
      rcases w with ⟨i, j, b⟩ | t | g
      · change (if q then (F.marking.arcs.get _).1 else (F.marking.arcs.get _).2) = X x at hv
        rw [show F.marking.arcs.get (levelArcEquiv Fi F (.inl ⟨i, j, b⟩)) =
            Prod.map (F.piecePoint i) (F.piecePoint i)
              (Prod.map ((Fi i).piecePoint j) ((Fi i).piecePoint j) ((ρ i j).arcs.get b)) from
          (F.get_arcEquiv (.inl ⟨i, (Fi i).arcEquiv (.inl ⟨j, b⟩)⟩)).trans
            (congrArg (Prod.map _ _) ((Fi i).get_arcEquiv (.inl ⟨j, b⟩)))] at hv
        cases q
        · exact key i j _ ((ρ i j).isPoint_arc b).2 hv
        · exact key i j _ ((ρ i j).isPoint_arc b).1 hv
      · exact absurd he (by simp [levelArcPEquiv, sumPEquiv, PEquiv.coe_mk])
      · exact absurd he (by simp [levelArcPEquiv, sumPEquiv, PEquiv.coe_mk])
  arcs_iff j j' := by
    show arc Fi' F' G' j' ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).arcs (arc Fi F G j) ↔ _
    refine (Iff.of_eq (congrArg (fun o => arc Fi' F' G' j' ∈ o)
      (arcs_arc Fi Fi' F F' G G' hin hinT Mi j))).trans ?_
    rw [Option.mem_def, Option.map_eq_some_iff]
    exact ⟨fun ⟨u, hu, e⟩ => injective_arc Fi' F' G' e ▸ hu, fun hu => ⟨j', hu, rfl⟩⟩
  mem_range_arc a a' ha := by
    obtain ⟨w, rfl⟩ := (levelArcEquiv Fi F).surjective a
    change a' ∈ (levelsMatching Fi Fi' F F' hin hinT Mi).arcs _ at ha
    rw [arcs_levelArcEquiv] at ha
    obtain ⟨w', hw, rfl⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = some a' from ha)
    show _ ∈ Set.range (arc Fi F G) ↔ _ ∈ Set.range (arc Fi' F' G')
    rw [levelArcEquiv_mem_range_iff, levelArcEquiv_mem_range_iff]
    rcases w with p | t | q
    · obtain ⟨p', -, rfl⟩ := Option.map_eq_some_iff.1 hw
      simp
    · obtain rfl : Sum.inr (Sum.inl (segmentEquiv hin hinT t)) = w' := Option.some.inj hw
      simp only [Sum.inr.injEq, Sum.inl.injEq, forall_eq']
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨_, segmentOf_pathEndEquiv hin hinT c⟩
      · rintro ⟨c', hc⟩
        obtain ⟨c, rfl⟩ :=
          (pathEndEquiv (S := S) (S' := S') (D := D) (D' := D') hin).surjective c'
        rw [segmentOf_pathEndEquiv (hA := hA) (hE := hE) (hC := hC) hin hinT] at hc
        exact ⟨c, (segmentEquiv hin hinT).injective hc⟩
    · obtain rfl : Sum.inr (Sum.inr q) = w' := Option.some.inj hw
      simp
  arcs_ne_none a ha := by
    obtain ⟨w, rfl⟩ := (levelArcEquiv Fi F).surjective a
    show (levelsMatching Fi Fi' F F' hin hinT Mi).arcs _ ≠ none
    rw [arcs_levelArcEquiv]
    change levelArcEquiv Fi F w ∉ Set.range (arc Fi F G) at ha
    rw [levelArcEquiv_mem_range_iff] at ha
    simp only [not_forall] at ha
    obtain ⟨t, rfl, -⟩ := ha
    simp [levelArcPEquiv, sumPEquiv, PEquiv.coe_mk]
  arcs_symm_ne_none a' ha := by
    obtain ⟨w', rfl⟩ := (levelArcEquiv Fi' F').surjective a'
    change levelArcEquiv Fi' F' w' ∉ Set.range (arc Fi' F' G') at ha
    rw [levelArcEquiv_mem_range_iff] at ha
    simp only [not_forall] at ha
    obtain ⟨t', rfl, -⟩ := ha
    obtain ⟨t, rfl⟩ :=
      (segmentEquiv (S := S) (D := D) (D' := D') hin hinT).surjective t'
    have h : levelArcEquiv Fi' F' (.inr (.inl (segmentEquiv hin hinT t))) ∈
        (levelsMatching Fi Fi' F F' hin hinT Mi).arcs (levelArcEquiv Fi F (.inr (.inl t))) := by
      rw [arcs_levelArcEquiv]
      rfl
    exact fun hn => Option.not_mem_none _ (hn ▸ (PEquiv.mem_iff_mem _).2 h)

end Canon.LinkHomology.KhovanovRozansky.Nested

end
