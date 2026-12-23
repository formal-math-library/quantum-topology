/-
Rerouting along a sweep.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Step
import Canon.Lemmas.SpineCalculus.Moves.RerouteTwice
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Lift

/-!
# Touches along a sweep

A sweep of a free vertex keeps the link of the first triangulation. A touch of the vertex in a
tetrahedron of the first triangulation has a copy in every state: at `w` in the moved tetrahedron,
or at `v` in the untouched one. The copies lie in kept tetrahedra, so rerouting at one or at two of
them commutes with every step of the sweep.

## Main definitions

* `SpineCalculus.SweepState.IsCopy`: the copy of a touch in a state.

## Main results

* `SpineCalculus.SweepState.exists_isCopy`: copies exist.
* `SpineCalculus.SweepState.exists_next_touches`: a step and the reroutings at kept copies.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv Relation
open SpineCalculus.Flip QuantumHyperbolic

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A barycentre is no vertex. -/
theorem cornerPoint_ne_barycenter {T : GluedTetrahedra M} (hT : T.IsQuasiRegular) (t u : T.Tet)
    (a : Fin 4) : cornerPoint hT u a ≠ point T hT.1 t stdSimplex.barycenter := by
  intro h
  obtain ⟨i, hi⟩ := exists_eq_single_of_tetrahedronMap_eq hT (u := t)
    (y := simplexPoint hT _ stdSimplex.barycenter) h.symm
  obtain ⟨j, hj⟩ := exists_ne i
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    ((congrFun hi j).trans (Pi.single_eq_of_ne hj _))

/-- A barycentre is off the link. -/
theorem barycenter_notMem_carrier (X : LinkedTriangulation M) (t : X.tri.Tet) :
    point X.tri X.quasiRegular.1 t stdSimplex.barycenter ∉ X.carrier := by
  simp only [LinkedTriangulation.carrier, Set.mem_iUnion, not_exists]
  exact fun e _ => LinkedTriangulation.FlipSite.centre_notMem_edgeSet t e

namespace SweepState

variable {X₀ Y : LinkedTriangulation M} {v w : M} {X : Finset X₀.tri.Tet} {x : X₀.tri.Tet}
  {c : Fin 4}

/-- A step of a sweep of a free vertex removes and makes no edge of the link. -/
theorem isLinkFreeStep_linkNames (hv : X₀.IsFree v)
    (hc : cornerPoint X₀.quasiRegular x c = v) :
    IsLinkFreeStep X₀.tri X (linkNames X₀) x c := by
  rintro m n hmn hsub ⟨e, he, hname⟩
  obtain ⟨hm, hn⟩ : m ≠ 4 ∧ n ≠ 4 := by
    constructor <;> rintro rfl <;> simp only [fiveEdge] at hname <;> split_ifs at hname <;>
      simp at hname
  rcases hsub with hsub | hsub
  · rcases (by simpa using hsub (four_mem_stepNames (X := X)) : (4 : Fin 5) = m ∨ 4 = n) with h | h
    exacts [hm h.symm, hn h.symm]
  · obtain ⟨i, rfl⟩ := exists_castSucc hm
    obtain ⟨j, rfl⟩ := exists_castSucc hn
    have hij : i ≠ j := fun h => hmn (h ▸ rfl)
    simp [fiveEdge, castSucc_ne_four] at hname
    refine hv.2 e he ?_
    rw [hname, edgeEnds_edgeOf _ hij, Sym2.mem_iff]
    have := hsub (mem_compl.2 (castSucc_notMem_stepNames (X := X)))
    rcases (by simpa using this : c = i ∨ c = j) with rfl | rfl
    exacts [.inl hc.symm, .inr hc.symm]

/-- The touch `d` of a state is the copy of `e`: in the moved tetrahedron if `b` is true and in
the untouched one otherwise, with the same numbers of vertices. -/
structure IsCopy (S : SweepState X₀.quasiRegular v w X (linkNames X₀) Y) (e : X₀.Touch) (b : Bool)
    (d : Y.Touch) : Prop where
  name : roleName (S.role d.tet) = .inl (e.tet, b)
  fst : S.num d.tet d.fst = e.fst
  mid : S.num d.tet d.mid = e.mid
  snd : S.num d.tet d.snd = e.snd

variable {S : SweepState X₀.quasiRegular v w X (linkNames X₀) Y} {e : X₀.Touch} {b : Bool}

/-- The vertices of a touched face other than the free one are elsewhere. -/
theorem cornerPoint_ne_point (e : X₀.Touch) :
    cornerPoint X₀.quasiRegular e.tet e.fst ≠ e.point ∧
      cornerPoint X₀.quasiRegular e.tet e.snd ≠ e.point :=
  ⟨(cornerPoint_injective _ _).ne e.fst_ne_mid, (cornerPoint_injective _ _).ne e.snd_ne_mid⟩

open Classical in
/-- The free vertex of a copy is `w` in the moved tetrahedron and `v` in the untouched one. -/
theorem IsCopy.point_eq {d : Y.Touch} (h : S.IsCopy e b d) (he : e.point = v) :
    d.point = if b then w else v := by
  show cornerPoint Y.quasiRegular d.tet d.mid = _
  have hr := h.name
  rw [S.corner_eq, h.mid]
  rcases hrole : S.role d.tet with u | u | f <;> rw [hrole] at hr <;> simp [roleName] at hr
  all_goals obtain ⟨hu, rfl⟩ := hr
  · show cornerPoint X₀.quasiRegular u.1 e.mid = _
    rw [hu]
    exact he
  · show (if _ then _ else _) = _
    rw [hu, if_pos (show cornerPoint X₀.quasiRegular e.tet e.mid = v from he)]
    rfl

open Classical in
/-- A touch has a copy in each tetrahedron that is the untouched or the moved one. -/
theorem exists_isCopy (hY : Y.carrier = X₀.carrier) (hw : w ∉ X₀.carrier) (he : e.point = v)
    {t : Y.tri.Tet} (ht : roleName (S.role t) = .inl (e.tet, b)) :
    ∃ d : Y.Touch, S.IsCopy e b d := by
  set π := (S.num t).symm
  have hpoint : cornerPoint Y.quasiRegular t (π e.mid) = if b then w else v := by
    rw [S.corner_eq, Equiv.apply_symm_apply]
    rcases hrole : S.role t with u | u | f <;> rw [hrole] at ht <;> simp [roleName] at ht
    all_goals obtain ⟨hu, rfl⟩ := ht
    · show cornerPoint X₀.quasiRegular u.1 e.mid = _
      rw [hu]
      exact he
    · show (if _ then _ else _) = _
      rw [hu, if_pos (show cornerPoint X₀.quasiRegular e.tet e.mid = v from he)]
      rfl
  refine ⟨{ tet := t, fst := π e.fst, mid := π e.mid, snd := π e.snd
            fst_ne_mid := π.injective.ne e.fst_ne_mid
            snd_ne_mid := π.injective.ne e.snd_ne_mid
            fst_ne_snd := π.injective.ne e.fst_ne_snd
            free := ?_, mem := ?_ }, ht, ?_, ?_, ?_⟩
  · refine Y.isFree_iff_notMem_carrier.2 ⟨⟨_, _, rfl⟩, ?_⟩
    rw [hpoint, hY]
    cases b
    · exact he ▸ (X₀.isFree_iff_notMem_carrier.1 e.free).2
    · exact hw
  · rw [S.link_iff _ _ _ (π.injective.ne e.fst_ne_snd), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine ⟨_, e.mem, ?_⟩
    rcases hrole : S.role t with u | u | f <;> rw [hrole] at ht <;> simp [roleName] at ht
    all_goals obtain ⟨hu, rfl⟩ := ht
    · simp [roleEdge, hu]
    · have := cornerPoint_ne_point e
      rw [he] at this
      simp [roleEdge, hu, this.1, this.2]
  all_goals exact Equiv.apply_symm_apply _ _

variable [T2Space M]

omit [T2Space M] in
/-- The old edge of a copy has the points of that of the touch. -/
theorem IsCopy.edgeSet_oldEdge {d : Y.Touch} (h : S.IsCopy e b d) (he : e.point = v) :
    Y.tri.edgeSet d.oldEdge = X₀.tri.edgeSet e.oldEdge := by
  rw [LinkedTriangulation.Touch.oldEdge, LinkedTriangulation.Touch.oldEdge,
    edgeSet_edgeOf Y.quasiRegular.1 d.fst_ne_snd, edgeSet_edgeOf X₀.quasiRegular.1 e.fst_ne_snd]
  have hmap : ∀ z : stdSimplex ℝ (Fin 4),
      (∀ i, i ≠ d.fst → i ≠ d.snd → z.1 i = 0) →
        point Y.tri Y.quasiRegular.1 d.tet z =
          point X₀.tri X₀.quasiRegular.1 e.tet (renamePoint (S.num d.tet) z) := by
    intro z hz
    have hr := h.name
    rcases hrole : S.role d.tet with u | u | f <;> rw [hrole] at hr <;> simp [roleName] at hr
    all_goals
      obtain ⟨hu, -⟩ := hr
      obtain ⟨u, hmem⟩ := u
      dsimp only at hu
      subst hu
    · exact S.map_old _ _ hrole z
    · exact S.map_base _ _ hrole d.mid (by rw [h.mid]; exact he) z
        (hz _ d.fst_ne_mid.symm d.snd_ne_mid.symm)
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨renamePoint (S.num d.tet) z, fun i hif his => hz ((S.num d.tet).symm i)
      (fun h' => hif ?_) fun h' => his ?_, (hmap z hz).symm⟩
    · rw [← h.fst, ← h', Equiv.apply_symm_apply]
    · rw [← h.snd, ← h', Equiv.apply_symm_apply]
  · rintro ⟨y, hy, rfl⟩
    have hz : ∀ i, i ≠ d.fst → i ≠ d.snd → (renamePoint (S.num d.tet)⁻¹ y).1 i = 0 :=
      fun i hif his => hy _ (fun h' => hif ((S.num d.tet).injective (h'.trans h.fst.symm)))
        fun h' => his ((S.num d.tet).injective (h'.trans h.snd.symm))
    refine ⟨_, hz, ?_⟩
    rw [hmap _ hz, renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]

omit [T2Space M] in
/-- Copies at different old edges touch at different edges. -/
theorem IsCopy.oldEdge_ne {d d' : Y.Touch} {e' : X₀.Touch} {b' : Bool} (h : S.IsCopy e b d)
    (h' : S.IsCopy e' b' d') (he : e.point = v) (he' : e'.point = v)
    (hne : e'.oldEdge ≠ e.oldEdge) : d'.oldEdge ≠ d.oldEdge := fun heq =>
  hne (edgeSet_injective X₀.quasiRegular.1
    ((h'.edgeSet_oldEdge he').symm.trans ((congrArg _ heq).trans (h.edgeSet_oldEdge he))))

variable (S) (hc : cornerPoint X₀.quasiRegular x c = v) (hx : x ∉ X)
  (hdeg : ∀ g : X₀.tri.Edge,
    (@Finset.filter _ (IsEdgeOfCut X₀.quasiRegular v X g) (Classical.decPred _) univ).card ≤ 2)
  (hw : ∀ u a, cornerPoint X₀.quasiRegular u a ≠ w)
  (hL : IsLinkFreeStep X₀.tri X (linkNames X₀) x c)
  (hcentre : stepNames X₀.tri X x c = {4} →
    point X₀.tri X₀.quasiRegular.1 x stdSimplex.barycenter = w)

omit [T2Space M] in
/-- A copy outside the tetrahedron of the step lies in a kept tetrahedron. -/
theorem IsCopy.notMem_range {d : Y.Touch} (h : S.IsCopy e b d) (hne : (e.tet, b) ≠ (x, false)) :
    d.tet ∉ Set.range (S.stepSite hc hx hdeg (hw x) hL).tet := by
  rintro ⟨p, hp⟩
  have hp' := congrArg (fun t => roleName (S.role t)) hp
  simp only [h.name] at hp'
  change roleName (S.role (S.stepTet hc hx p)) = _ at hp'
  rw [stepTet, Equiv.apply_symm_apply] at hp'
  rcases roleName_stepRole ((stepNames_spec (hT := X₀.quasiRegular) hc hx p.1).1 p.2) with
    ⟨h', -⟩ | ⟨-, h'⟩ | ⟨i, h', -⟩
  · rw [h'] at hp'
    exact hne (Sum.inl_injective hp').symm
  · exact castSucc_notMem_stepNames (X := X) (h' ▸ p.2)
  · rw [h'] at hp'
    exact Sum.inr_ne_inl hp'

open Classical in
/-- The kept touch of a copy is a copy in the next state. -/
theorem IsCopy.keptTouch {d : Y.Touch} (h : S.IsCopy e b d)
    (hd : d.tet ∉ Set.range (S.stepSite hc hx hdeg (hw x) hL).tet) :
    (S.next hc hx hdeg (hw x) hL hcentre).IsCopy e b
      ((S.stepSite hc hx hdeg (hw x) hL).keptTouch (stepOrd X₀.tri X x c) d hd) := by
  refine ⟨?_, h.fst, h.mid, h.snd⟩
  show roleName (S.newRole hc hx hdeg (.inl ⟨d.tet, hd⟩)) = _
  simp only [newRole, roleName_keepRole]
  exact h.name

open Classical in
/-- Rerouting at a copy at `w`, and at a second copy at `v`, commutes with a step; the reroutings
are joined by flip steps when the step removes two or three tetrahedra. -/
theorem exists_next_touches (he : e.point = v)
    (hcard : (stepNames X₀.tri X x c).card = 2 ∨ (stepNames X₀.tri X x c).card = 3)
    {dw : Y.Touch} (hdw : S.IsCopy e true dw) :
    ∃ dw' : (S.stepResult hc hx hdeg (hw x) hL).Touch,
      (S.next hc hx hdeg (hw x) hL hcentre).IsCopy e true dw' ∧
      EqvGen LinkedTriangulation.IsFlipStep dw.reroute dw'.reroute ∧
      ∀ (e' : X₀.Touch) (dv : Y.Touch), e'.point = v → S.IsCopy e' false dv → e'.tet ≠ x →
        ∀ (hp : dv.point ≠ dw.point) (ho : dv.oldEdge ≠ dw.oldEdge),
          e'.oldEdge ≠ e.oldEdge →
          ∃ (dv' : (S.stepResult hc hx hdeg (hw x) hL).Touch) (hp' : dv'.point ≠ dw'.point)
            (ho' : dv'.oldEdge ≠ dw'.oldEdge),
            (S.next hc hx hdeg (hw x) hL hcentre).IsCopy e' false dv' ∧
              EqvGen LinkedTriangulation.IsFlipStep (dw.after dv hp ho).reroute
                (dw'.after dv' hp' ho').reroute := by
  set s := S.stepSite hc hx hdeg (hw x) hL
  set ord := stepOrd X₀.tri X x c
  have join : ∀ {A : LinkedTriangulation M} (σ : A.FlipSite (stepNames X₀.tri X x c)),
      EqvGen LinkedTriangulation.IsFlipStep A (σ.flip ord) := fun σ =>
    hcard.elim (fun h => .rel _ _ (σ.isFlipStep h ord))
      fun h => .symm _ _ (.rel _ _ (σ.isFlipStep_back h ord))
  have hd : dw.tet ∉ Set.range s.tet :=
    IsCopy.notMem_range S hc hx hdeg hw hL hdw (by simp)
  set dw' := s.keptTouch ord dw hd
  have hdw' := IsCopy.keptTouch S hc hx hdeg hw hL hcentre hdw hd
  refine ⟨dw', hdw', ?_, fun e' dv he' hdv hne' hp ho hee => ?_⟩
  · rw [← s.flip_rerouteSite_kept ord dw hd]
    exact join _
  have hdv0 : dv.tet ∉ Set.range s.tet :=
    IsCopy.notMem_range S hc hx hdeg hw hL hdv (by simpa using hne')
  set dv' := s.keptTouch ord dv hdv0
  have hdv' := IsCopy.keptTouch S hc hx hdeg hw hL hcentre hdv hdv0
  have hp' : dv'.point ≠ dw'.point := hp
  have ho' : dv'.oldEdge ≠ dw'.oldEdge := hdw'.oldEdge_ne hdv' he he' hee
  refine ⟨dv', hp', ho', hdv', ?_⟩
  set s₁ := s.keptSite dw hd
  have hd₁ : (dw.after dv hp ho).tet ∉ Set.range s₁.tet := hdv0
  have h2 := s₁.flip_rerouteSite_kept ord (dw.after dv hp ho) hd₁
  have hL₁ : (s₁.flip ord).linkEdges = dw'.reroute.linkEdges :=
    eq_of_heq (congr_arg_heq LinkedTriangulation.linkEdges (s.flip_rerouteSite_kept ord dw hd))
  have heq : (s₁.keptTouch ord (dw.after dv hp ho) hd₁).reroute =
      (dw'.after dv' hp' ho').reroute := by
    refine LinkedTriangulation.eq_of_linkEdges rfl (heq_of_eq ?_)
    show insert dv'.fstEdge (insert dv'.sndEdge ((s₁.flip ord).linkEdges \ {dv'.oldEdge})) =
      insert dv'.fstEdge (insert dv'.sndEdge (dw'.reroute.linkEdges \ {dv'.oldEdge}))
    exact congrArg (fun L => insert dv'.fstEdge (insert dv'.sndEdge (L \ {dv'.oldEdge}))) hL₁
  rw [← heq, ← h2]
  exact join _

end SweepState

end SpineCalculus
