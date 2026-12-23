import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateLinks

/-!
# The boundary curves of a surface between two states, as classes of points

Points lie on one boundary curve when strands of either state and sides of seams lead from one to
the other. So the degree of a region, and the Euler characteristic, are counts of classes of
points.

## Main results

* `isPointSurface_stateSurface_endPoint`, `four_mul_eulerChar_stateSurface`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan Function LinkHomology Sum DisorientedSurface Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The two points lie on one strand or circle at one end, or are the sides with the same fringe
of a mark and of the other end of its seam. -/
def CurveLink (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B') :
    EndPoint D D' → EndPoint D D' → Prop
  | .inl P, .inl Q => cutSetoid D (IsDisorientedAt D B) P Q ∨
      ∃ m m' : StateMark D B, ∃ b, mate (.inl m) = .inl m' ∧
        P = .inl (markSlot D B m b) ∧ Q = .inl (markSlot D B m' b)
  | .inr P, .inr Q => cutSetoid D' (IsDisorientedAt D' B') P Q ∨
      ∃ m m' : StateMark D' B', ∃ b, mate (.inr m) = .inr m' ∧
        P = .inl (markSlot D' B' m b) ∧ Q = .inl (markSlot D' B' m' b)
  | .inl P, .inr Q => ∃ m : StateMark D B, ∃ m' : StateMark D' B', ∃ b, mate (.inl m) = .inr m' ∧
      P = .inl (markSlot D B m b) ∧ Q = .inl (markSlot D' B' m' b)
  | .inr _, .inl _ => False

/-- The points on one boundary curve. -/
def curvePoints (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B') :
    Setoid (EndPoint D D') :=
  EqvGen.setoid (CurveLink B B' mate)

/-- The point, if it is one at the lower end. -/
abbrev lowerEnd : EndPoint D D' → Option (MarkedPoint D.toUnorientedDiagram) :=
  Sum.getLeft?

/-- The point, if it is one at the upper end. -/
abbrev upperEnd : EndPoint D D' → Option (MarkedPoint D'.toUnorientedDiagram) :=
  Sum.getRight?

/-- The classes of the points that strands of both states and the links generate. -/
abbrev regionPoints (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))
    (join : EndPoint D D' → EndPoint D D' → Prop) : Setoid (EndPoint D D') :=
  linkedPoints B B' lowerEnd upperEnd join

theorem isEndAt_iff {e z : EndPoint D D'} : IsEndAt lowerEnd upperEnd e z ↔ e = z := by
  rcases e with P | P <;> rcases z with Q | Q <;> simp [IsEndAt, lowerEnd, upperEnd]

variable {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)

/-- The cell of a side of a mark at either end. -/
def sideCell (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool) :=
  Sum.map (fun m => inr (m, x.2)) (fun m => inr (m, x.2)) x.1

theorem endAtom_sideCell
    (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    endAtom B B' h.seamOf (sideCell x) = sideAtom h.seamOf x := by
  rcases x with ⟨m | m, b⟩ <;> rfl

include h

/-- The two sides with the same fringe at the ends of a seam are on one curve. -/
theorem curvePoints_mate
    (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    curvePoints B B' mate (sidePoint x) (sidePoint (mate x.1, x.2)) := by
  obtain ⟨x, b⟩ := x
  rcases x with m | m
  · show curvePoints B B' mate (sidePoint (inl m, b)) (sidePoint (mate (inl m), b))
    rcases e : mate (inl m) with m' | m'
    · exact .rel _ _ (show CurveLink B B' mate (inl _) (inl _) from
        Or.inr ⟨m, m', b, e, rfl, rfl⟩)
    · exact .rel _ _ (show CurveLink B B' mate (inl _) (inr _) from ⟨m, m', b, e, rfl, rfl⟩)
  · show curvePoints B B' mate (sidePoint (inr m, b)) (sidePoint (mate (inr m), b))
    rcases e : mate (inr m) with m' | m'
    · exact .symm _ _ (.rel _ _ (show CurveLink B B' mate (inl _) (inr _) from
        ⟨m', m, b, (congrArg mate e).symm.trans (h.1 _), rfl, rfl⟩))
    · exact .rel _ _ (show CurveLink B B' mate (inr _) (inr _) from
        Or.inr ⟨m, m', b, e, rfl, rfl⟩)

omit h in
/-- Points on one cell are on one curve. -/
theorem curvePoints_of_endLiesOn {z z' c}
    (hz : EndLiesOn B B' z c) (hz' : EndLiesOn B B' z' c) : curvePoints B B' mate z z' := by
  rcases z with P | P <;> rcases z' with P' | P' <;> rcases c with c | c <;>
    first | exact hz.elim | exact hz'.elim | exact .rel _ _ (.inl (cutSetoid_of_liesOn hz hz'))

/-- Points on cells at one atom are on one curve. -/
theorem curvePoints_of_endAtom_eq {z z' c c'} (hz : EndLiesOn B B' z c)
    (hz' : EndLiesOn B B' z' c') (he : endAtom B B' h.seamOf c = endAtom B B' h.seamOf c') :
    curvePoints B B' mate z z' := by
  have hcell : ∀ c, (∃ x, c = sideCell (B := B) (B' := B') x) ∨ (∃ s, c = inl (inl s)) ∨
      ∃ t, c = inr (inl t) := by
    rintro ((s | ⟨m, b⟩) | (t | ⟨m, b⟩))
    exacts [.inr (.inl ⟨s, rfl⟩), .inl ⟨(inl m, b), rfl⟩, .inr (.inr ⟨t, rfl⟩),
      .inl ⟨(inr m, b), rfl⟩]
  rcases hcell c with ⟨x, rfl⟩ | ⟨s, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases hcell c' with ⟨x', rfl⟩ | ⟨s', rfl⟩ | ⟨t', rfl⟩
  · rw [endAtom_sideCell, endAtom_sideCell] at he
    simp only [sideAtom, inr.injEq, Prod.mk.injEq] at he
    obtain ⟨he, hb⟩ := he
    have hmm : x'.1 = x.1 ∨ x'.1 = mate x.1 := by
      rcases (h.seamOf_eq_iff x.1 _).1 he with hm | hm <;>
        rcases (h.seamOf_eq_iff x'.1 (h.seamOf x'.1)).1 rfl with hm' | hm'
      · exact .inl (hm'.trans hm.symm)
      · exact .inr (hm'.trans (congrArg mate hm.symm))
      · exact .inr ((hm'.trans (h.1 _).symm).trans (congrArg mate hm.symm))
      · exact .inl (hm'.trans hm.symm)
    have hx : curvePoints B B' mate z (sidePoint x) :=
      curvePoints_of_endLiesOn hz (sidePoint_liesOn x)
    have hx' : curvePoints B B' mate (sidePoint x') z' :=
      curvePoints_of_endLiesOn (sidePoint_liesOn x') hz'
    rcases hmm with hmm | hmm
    · rw [show x' = x from Prod.ext hmm hb.symm] at hx'
      exact .trans _ _ _ hx hx'
    · rw [show x' = (mate x.1, x.2) from Prod.ext hmm hb.symm] at hx'
      exact .trans _ _ _ hx (.trans _ _ _ (curvePoints_mate h x) hx')
  · rw [endAtom_sideCell] at he
    simp [sideAtom, endAtom] at he
  · rw [endAtom_sideCell] at he
    simp [sideAtom, endAtom] at he
  · rw [endAtom_sideCell] at he
    simp [sideAtom, endAtom] at he
  · obtain rfl : s = s' := by simpa [endAtom] using he
    exact curvePoints_of_endLiesOn hz hz'
  · simp [endAtom] at he
  · rw [endAtom_sideCell] at he
    simp [sideAtom, endAtom] at he
  · simp [endAtom] at he
  · obtain rfl : t = t' := by simpa [endAtom] using he
    exact curvePoints_of_endLiesOn hz hz'

/-- Points lie on one curve exactly if their atoms do. -/
theorem curvePoints_iff {z z' c c'} (hz : EndLiesOn B B' z c) (hz' : EndLiesOn B B' z' c') :
    curvePoints B B' mate z z' ↔
      EqvGen (IntervalStep h.seamOf) (endAtom B B' h.seamOf c) (endAtom B B' h.seamOf c') := by
  have hlow : ∀ {P P' a a'}, cutSetoid D (IsDisorientedAt D B) P P' → LiesOn D B P a →
      LiesOn D B P' a' → EqvGen (IntervalStep h.seamOf) (endAtom B B' h.seamOf (inl a))
        (endAtom B B' h.seamOf (inl a')) := fun hP ha ha' => by
    rcases eq_or_interval_of_cutSetoid hP ha ha' with rfl | ⟨y, rfl, rfl⟩
    exacts [.refl _, .rel _ _ ⟨(inl y.1, y.2), rfl, rfl⟩]
  have hupp : ∀ {P P' a a'}, cutSetoid D' (IsDisorientedAt D' B') P P' → LiesOn D' B' P a →
      LiesOn D' B' P' a' → EqvGen (IntervalStep h.seamOf) (endAtom B B' h.seamOf (inr a))
        (endAtom B B' h.seamOf (inr a')) := fun hP ha ha' => by
    rcases eq_or_interval_of_cutSetoid hP ha ha' with rfl | ⟨y, rfl, rfl⟩
    exacts [.refl _, .rel _ _ ⟨(inr y.1, y.2), rfl, rfl⟩]
  have hside : ∀ {z c} (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')),
      z = sidePoint x → EndLiesOn B B' z c →
      EqvGen (IntervalStep h.seamOf) (endAtom B B' h.seamOf c) (sideAtom h.seamOf x) := by
    rintro z (c | c) ⟨m | m, b⟩ rfl hc <;> first | exact hc.elim | skip
    exacts [hlow (Setoid.refl' _ _) hc (liesOn_markSlot (m, b)),
      hupp (Setoid.refl' _ _) hc (liesOn_markSlot (m, b))]
  refine ⟨fun hzz => ?_, fun hcc => ?_⟩
  ·     induction hzz generalizing c c' with
    | rel z z' hzz =>
      have hseam : ∀ (x : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B'))
          (z z' : EndPoint D D') (c c' : _), z = sidePoint x → z' = sidePoint (mate x.1, x.2) →
          EndLiesOn B B' z c → EndLiesOn B B' z' c' → EqvGen (IntervalStep h.seamOf)
            (endAtom B B' h.seamOf c) (endAtom B B' h.seamOf c') :=
          fun x z z' c c' e e' hz hz' => by
        refine .trans _ _ _ (hside x e hz) (.symm _ _ ?_)
        have := hside _ e' hz'
        rwa [show sideAtom h.seamOf ((mate x.1, x.2) :
            BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) =
          sideAtom h.seamOf x from congrArg (fun z => inr (inr (z, x.2)))
            ((h.seamOf_eq_iff _ _).2 ((h.seamOf_eq_iff x.1 (h.seamOf x.1)).1 rfl |>.elim
              (fun e => .inr (congrArg mate e))
              fun e => .inl ((congrArg mate e).trans (h.1 _))))] at this
      rcases z with P | P <;> rcases z' with P' | P'
      · rcases c with c | c <;> rcases c' with c' | c' <;>
          first | exact hz.elim | exact hz'.elim | skip
        rcases hzz with hP | ⟨m, m', b, e, rfl, rfl⟩
        · exact hlow hP hz hz'
        · exact hseam (inl m, b) _ _ _ _ rfl
            (by show _ = sidePoint (mate (inl m), b); rw [e]; rfl) hz hz'
      · obtain ⟨m, m', b, e, rfl, rfl⟩ := hzz
        exact hseam (inl m, b) _ _ _ _ rfl
          (by show _ = sidePoint (mate (inl m), b); rw [e]; rfl) hz hz'
      · exact hzz.elim
      · rcases c with c | c <;> rcases c' with c' | c' <;>
          first | exact hz.elim | exact hz'.elim | skip
        rcases hzz with hP | ⟨m, m', b, e, rfl, rfl⟩
        · exact hupp hP hz hz'
        · exact hseam (inr m, b) _ _ _ _ rfl
            (by show _ = sidePoint (mate (inr m), b); rw [e]; rfl) hz hz'
    | refl z =>
      rcases z with P | P <;> rcases c with c | c <;> rcases c' with c' | c' <;>
        first | exact hz.elim | exact hz'.elim | skip
      exacts [hlow (Setoid.refl' _ _) hz hz', hupp (Setoid.refl' _ _) hz hz']
    | symm z z' _ ih => exact .symm _ _ (ih hz' hz)
    | trans z y z' _ _ ih ih' =>
      obtain ⟨a, ha⟩ : ∃ a, EndLiesOn B B' y a := by
        rcases y with P | P
        · exact (exists_liesOn B P).elim fun a ha => ⟨inl a, ha⟩
        · exact (exists_liesOn B' P).elim fun a ha => ⟨inr a, ha⟩
      exact .trans _ _ _ (ih hz ha) (ih' ha hz')
  · have hcov : ∀ u : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
        (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')),
        ∃ z c, EndLiesOn B B' z c ∧ endAtom B B' h.seamOf c = u := by
      rintro (a | a | ⟨s, b⟩)
      · exact (exists_point (inl a)).elim fun P hP => ⟨inl P, inl (inl a), hP, rfl⟩
      · exact (exists_point (inl a)).elim fun P hP => ⟨inr P, inr (inl a), hP, rfl⟩
      · refine ⟨sidePoint (s.1, b), sideCell (s.1, b), sidePoint_liesOn _, ?_⟩
        rw [endAtom_sideCell]
        exact congrArg (fun z => inr (inr (z, b))) ((h.seamOf_eq_iff _ _).2 (.inl rfl))
    suffices H : ∀ u v, EqvGen (IntervalStep h.seamOf) u v → ∀ z c z' c', EndLiesOn B B' z c →
        EndLiesOn B B' z' c' → endAtom B B' h.seamOf c = u → endAtom B B' h.seamOf c' = v →
        curvePoints B B' mate z z' from H _ _ hcc z c z' c' hz hz' rfl rfl
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨x, rfl, rfl⟩ := huv
      intro z c z' c' hz hz' hu hv
      refine .trans _ _ _ (curvePoints_of_endAtom_eq h hz (sidePoint_liesOn x)
        (hu.trans (endAtom_sideCell h x).symm)) (.trans _ _ _ ?_
          (curvePoints_of_endAtom_eq h (sidePoint_liesOn _) hz'
            ((endAtom_sideCell h _).trans hv.symm)))
      obtain ⟨m | m, b⟩ := x <;> exact .rel _ _ (.inl (cutSetoid_interval (m, b)))
    | refl u =>
      exact fun z c z' c' hz hz' hu hv => curvePoints_of_endAtom_eq h hz hz' (hu.trans hv.symm)
    | symm u v _ ih =>
      exact fun z c z' c' hz hz' hu hv => .symm _ _ (ih z' c' z c hz' hz hv hu)
    | trans u y v _ _ ih ih' =>
      intro z c z' c' hz hz' hu hv
      obtain ⟨w, a, hw, hwy⟩ := hcov y
      exact .trans _ _ _ (ih z c w a hz hw hu hwy) (ih' w a z' c' hw hz' hwy hv)

variable (join : EndPoint D D' → EndPoint D D' → Prop)

omit join in
/-- The curves and the sides of marks over one label, read on points. -/
theorem card_boundaryCurve_eq {κ : Type} [DecidableEq κ] (Λ : EndPoint D D' → κ)
    (L : SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B')
      (PairingSeam (disorientedSmoothing D B) (disorientedSmoothing D' B')) → κ)
    (hLz : ∀ {z e}, EndLiesOn B B' z e → L (endAtom B B' h.seamOf e) = Λ z) (K : κ) :
    ((Finset.univ.filter fun c => L c = K).image (boundaryCurve h.seamOf)).card =
        ((Finset.univ.filter fun z => Λ z = K).image
          (Quotient.mk (curvePoints B B' mate))).card ∧
      (Finset.univ.filter fun x => L (sideAtom h.seamOf x) = K).card =
        (Finset.univ.filter fun x : BoundarySide (disorientedSmoothing D B)
          (disorientedSmoothing D' B') => Λ (sidePoint x) = K).card := by
  have hpt : ∀ c, ∃ z e, EndLiesOn B B' z e ∧ endAtom B B' h.seamOf e = c := by
    rintro (s | s | ⟨s, b⟩)
    · exact (exists_point (inl s)).elim fun P hP => ⟨inl P, inl (inl s), hP, rfl⟩
    · exact (exists_point (inl s)).elim fun P hP => ⟨inr P, inr (inl s), hP, rfl⟩
    · refine ⟨sidePoint (s.1, b), sideCell (s.1, b), sidePoint_liesOn _, ?_⟩
      rw [endAtom_sideCell]
      exact congrArg (fun z => inr (inr (z, b))) ((h.seamOf_eq_iff _ _).2 (.inl rfl))
  choose pt cell hlies hcell using hpt
  have hcurve : ∀ c c', boundaryCurve h.seamOf c = boundaryCurve h.seamOf c' ↔
      Quotient.mk (curvePoints B B' mate) (pt c) = Quotient.mk _ (pt c') := fun c c' => by
    rw [boundaryCurve_eq_iff, Quotient.eq, curvePoints_iff h (hlies c) (hlies c'), hcell, hcell]
  have hz : ∀ z, ∃ e, EndLiesOn B B' z e := by
    rintro (P | P)
    · exact (exists_liesOn B P).elim fun e he => ⟨inl e, he⟩
    · exact (exists_liesOn B' P).elim fun e he => ⟨inr e, he⟩
  refine ⟨?_, congrArg Finset.card ?_⟩
  · refine Finset.card_bij (fun C hC => Quotient.mk _ (pt (Finset.mem_image.1 hC).choose))
      (fun C hC => ?_) (fun C hC C' hC' e => ?_) fun K hK => ?_
    · obtain ⟨hmem, -⟩ := (Finset.mem_image.1 hC).choose_spec
      refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have := hLz (hlies (Finset.mem_image.1 hC).choose)
      rw [hcell] at this
      exact this.symm.trans (Finset.mem_filter.1 hmem).2
    · rw [← (Finset.mem_image.1 hC).choose_spec.2, ← (Finset.mem_image.1 hC').choose_spec.2]
      exact (hcurve _ _).2 e
    · obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨e, he⟩ := hz z
      refine ⟨boundaryCurve h.seamOf (endAtom B B' h.seamOf e), Finset.mem_image.2
        ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hLz he).trans (Finset.mem_filter.1 hzK).2⟩, rfl⟩, ?_⟩
      generalize_proofs hex
      have h₀ := hex.choose_spec.2
      rw [boundaryCurve_eq_iff, ← hcell hex.choose, ← curvePoints_iff h (hlies _) he] at h₀
      exact Quotient.sound h₀
  · refine Finset.filter_congr fun x _ => ?_
    rw [← endAtom_sideCell h x, hLz (e := sideCell x) (sidePoint_liesOn x)]

/-- The degree of the region of a class: by its boundary curves and its sides of marks. -/
def regionDegree
    (K : Quotient (regionPoints B B' join)) : ℤ :=
  4 * (2 - ((Finset.univ.filter fun z => Quotient.mk _ z = K).image
      (Quotient.mk (curvePoints B B' mate))).card) -
    (Finset.univ.filter fun x : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' B') => Quotient.mk _ (sidePoint x) = K).card

/-- When seam sides stay within classes, the surface between two states is a point surface on its
own points, for any weights that give each class its degree. -/
theorem isPointSurface_stateSurface_endPoint {w : EndPoint D D' → ℤ}
    (hseam : ∀ x, regionPoints B B' join (sidePoint x) (sidePoint (mate x.1, x.2)))
    (hw : ∀ K, classWeight (regionPoints B B' join) w K = regionDegree (mate := mate) join K) :
    IsPointSurface (stateSurface h join) lowerEnd upperEnd (regionPoints B B' join) w := by
  refine isPointSurface_stateSurface h join (fun P => ⟨inl P, rfl⟩) (fun Q => ⟨inr Q, rfl⟩) rfl
    (fun e P Q hP hQ => by rcases e with e | e <;> simp [lowerEnd, upperEnd] at hP hQ)
    (fun x e e' he he' => by
      rw [isEndAt_iff] at he he'
      subst he he'
      exact hseam x)
    (fun e he he' => by rcases e with e | e <;> simp [lowerEnd, upperEnd] at he he')
    fun L hL a => ?_
  rw [hw]
  obtain ⟨h₁, h₂⟩ := card_boundaryCurve_eq h (Quotient.mk _) L
    (fun {z e} hze => hL z _ ⟨z, e, isEndAt_iff.2 rfl, hze, rfl⟩) (L a)
  exact congrArg₂ (fun m n : ℕ => 4 * (2 - (m : ℤ)) - n) h₁ h₂

/-- Four times the Euler characteristic of the surface between two states: eight for each region,
less four for each boundary curve and one for each side of a mark. -/
theorem four_mul_eulerChar_stateSurface
    (hseam : ∀ x, regionPoints B B' join (sidePoint x) (sidePoint (mate x.1, x.2))) :
    4 * (stateSurface h join).eulerChar =
      8 * (Fintype.card (Quotient (regionPoints B B' join)) : ℤ) -
        4 * Fintype.card (Quotient (curvePoints B B' mate)) -
        Fintype.card (BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) := by
  set j := regionPoints B B' join
  let w : EndPoint D D' → ℤ := fun z =>
    if z = (Quotient.mk j z).out then regionDegree (mate := mate) join (Quotient.mk j z) else 0
  have hw : ∀ K, classWeight j w K = regionDegree (mate := mate) join K := fun K => by
    rw [classWeight, Finset.sum_eq_single K.out (fun z hz hne => ?_) fun hn => ?_]
    · simp only [w, Quotient.out_eq, if_true]
    · rw [Finset.mem_filter] at hz
      simp only [w, hz.2]
      exact if_neg hne
    · exact absurd (show K.out ∈ _ from Finset.mem_filter.2 ⟨Finset.mem_univ _, K.out_eq⟩) hn
  have hj : curvePoints B B' mate ≤ j := fun z z' hzz => by
    induction hzz with
    | rel z z' hzz =>
      rcases z with P | P <;> rcases z' with P' | P'
      · rcases hzz with hP | ⟨m, m', b, e, rfl, rfl⟩
        · exact .rel _ _ (.inl ⟨P, P', rfl, rfl, hP⟩)
        · have := hseam (inl m, b)
          exact j.trans this
            (Quotient.exact (congrArg (fun k => Quotient.mk j (sidePoint (k, b))) e))
      · obtain ⟨m, m', b, e, rfl, rfl⟩ := hzz
        have := hseam (inl m, b)
        exact j.trans this (Quotient.exact (congrArg (fun k => Quotient.mk j (sidePoint (k, b))) e))
      · exact hzz.elim
      · rcases hzz with hP | ⟨m, m', b, e, rfl, rfl⟩
        · exact .rel _ _ (.inr (.inl ⟨P, P', rfl, rfl, hP⟩))
        · have := hseam (inr m, b)
          exact j.trans this
            (Quotient.exact (congrArg (fun k => Quotient.mk j (sidePoint (k, b))) e))
    | refl z => exact j.refl z
    | symm z z' _ ih => exact j.symm ih
    | trans z y z' _ _ ih ih' => exact j.trans ih ih'
  rw [(isPointSurface_stateSurface_endPoint h join hseam hw).four_mul_eulerChar,
    ← Finset.sum_fiberwise Finset.univ (Quotient.mk j) w]
  refine (Finset.sum_congr rfl fun K _ => hw K).trans ?_
  have hC : ∑ K : Quotient j, ((Finset.univ.filter fun z => Quotient.mk j z = K).image
      (Quotient.mk (curvePoints B B' mate))).card =
      Fintype.card (Quotient (curvePoints B B' mate)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Quotient.map' id fun _ _ hzz => hj hzz) (t := Finset.univ)
        fun x _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun K _ => congrArg Finset.card (Finset.ext fun C => ?_)
    induction C using Quotient.ind with | _ z => ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨z', hz', e⟩ => ?_, fun e => ⟨z, e, rfl⟩⟩
    rw [← hz']
    exact Quotient.sound (j.symm (hj (Quotient.exact e)))
  unfold regionDegree
  refine (Finset.sum_sub_distrib _ _).trans ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_sum, hC,
    ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ _,
    Finset.card_univ, Finset.card_univ, nsmul_eq_mul]
  ring

end Canon.ClarkMorrisonWalker

end
