import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Joining
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Names
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Graft

/-!
# Pairing legged graphs leg by leg

Two legged graphs with the same legs are paired by joining each leg to its namesake, circles being
worth a fixed scalar. Putting two legs of one factor on a new vertex is adjoint to attaching a new
leg next to one of the other.
-/

namespace Canon.FiniteType

/-- Maps of the points of two systems of arcs that respect components, are inverse to each other up
to components and keep unglued points give the same number of circles. -/
theorem numCircles_eq_of_maps {α β : Type*} {ι g : Equiv.Perm α} {ι' g' : Equiv.Perm β}
    (F : α → β) (G : β → α)
    (hF : ∀ x y, ArcStep ι g x y → Quot.mk (ArcStep ι' g') (F x) = Quot.mk _ (F y))
    (hG : ∀ x y, ArcStep ι' g' x y → Quot.mk (ArcStep ι g) (G x) = Quot.mk _ (G y))
    (hGF : ∀ x, Quot.mk (ArcStep ι g) (G (F x)) = Quot.mk _ x)
    (hFG : ∀ y, Quot.mk (ArcStep ι' g') (F (G y)) = Quot.mk _ y)
    (hfix : ∀ x, g x = x → g' (F x) = F x) (hfix' : ∀ y, g' y = y → g (G y) = G y) :
    numCircles ι g = numCircles ι' g' := by
  let E : ArcComponent ι g ≃ ArcComponent ι' g' :=
    { toFun := Quot.lift (fun x => Quot.mk _ (F x)) hF
      invFun := Quot.lift (fun y => Quot.mk _ (G y)) hG
      left_inv := fun c => Quot.inductionOn c hGF
      right_inv := fun c => Quot.inductionOn c hFG }
  refine Nat.card_congr (E.subtypeEquiv fun c => ?_)
  induction c using Quot.ind with
  | _ x =>
    refine ⟨fun h q hq hfq => h (G q) ?_ (hfix' q hfq), fun h p hp hfp => h (F p) ?_ (hfix p hfp)⟩
    · exact E.injective ((hFG q).trans hq)
    · exact congrArg E hp

namespace LeggedGraph

section Classes

variable {J J' : Type} [Fintype J] [Fintype J'] {R : Type} [CommRing R]

omit [Fintype J] in
/-- Exchanging two copies is an involution. -/
theorem sumComm_involutive : Function.Involutive (Equiv.sumComm J J) := Sum.swap_swap

omit [Fintype J] in
/-- Exchanging two copies moves every element. -/
theorem sumComm_ne (j : J ⊕ J) : Equiv.sumComm J J j ≠ j := by rcases j with j | j <;> simp

/-- Two legged graphs with the same legs, each leg of one joined to its namesake in the other, a
circle being worth `c`. -/
noncomputable def pairCls (c : R) :
    LeggedSpace R J →ₗ[R] LeggedSpace R J →ₗ[R] LeggedSpace R Empty :=
  ((unionCls R).compr₂ (mapLegsCls R (Equiv.sumEmpty (J ⊕ J) Empty).symm)).compr₂
    (joinLegsCls R c sumComm_involutive sumComm_ne)

/-- Renaming the legs of both factors does not change the pairing. -/
theorem pairCls_mapLegsCls (c : R) (π : J ≃ J') (u v : LeggedSpace R J) :
    pairCls c (mapLegsCls R π u) (mapLegsCls R π v) = pairCls c u v := by
  simp only [pairCls, LinearMap.compr₂_apply, unionCls_mapLegsCls, mapLegsCls_trans]
  rw [show (π.sumCongr π).trans (Equiv.sumEmpty (J' ⊕ J') Empty).symm =
    (Equiv.sumEmpty (J ⊕ J) Empty).symm.trans ((π.sumCongr π).sumCongr (Equiv.refl Empty)) from
    Equiv.ext fun x => rfl, ← mapLegsCls_trans,
    joinLegsCls_mapLegsCls c sumComm_involutive sumComm_ne sumComm_involutive sumComm_ne
      (π.sumCongr π) (Equiv.refl Empty) (by rintro (j | j) <;> rfl), mapLegsCls_refl]

/-- Renaming the legs of the first factor is renaming those of the second backwards. -/
theorem pairCls_mapLegsCls_left (c : R) (π : J ≃ J') (u : LeggedSpace R J)
    (v : LeggedSpace R J') :
    pairCls c (mapLegsCls R π u) v = pairCls c u (mapLegsCls R π.symm v) := by
  rw [← pairCls_mapLegsCls c π u (mapLegsCls R π.symm v), mapLegsCls_trans, π.symm_trans_self,
    mapLegsCls_refl]

end Classes

section Adjoint

variable {V W L : Type}

/-- The graph whose joining is the pairing. -/
def pairGraph (G : LeggedGraph V L) (P : LeggedGraph W L) :
    LeggedGraph (V ⊕ W) ((L ⊕ L) ⊕ Empty) :=
  (G.union P).mapLegs (Equiv.sumEmpty (L ⊕ L) Empty).symm

/-- The ports of the two factors among those of the pairing. -/
def pairPorts : LeggedPort V L ⊕ LeggedPort W L ≃ LeggedPort (V ⊕ W) ((L ⊕ L) ⊕ Empty) :=
  unionPorts.trans ((Equiv.refl _).sumCongr (Equiv.sumEmpty (L ⊕ L) Empty).symm)

/-- The other ends in the pairing of two graphs. -/
theorem pairGraph_mate (G : LeggedGraph V L) (P : LeggedGraph W L)
    (x : LeggedPort V L ⊕ LeggedPort W L) :
    (pairGraph G P).mate (pairPorts x) = pairPorts (x.map G.mate P.mate) := by
  rw [pairGraph, mapLegs, pairPorts, Equiv.trans_apply, Equiv.trans_apply, map_mate]
  rcases x with x | x <;> simp [union_mate_inl, union_mate_inr]

variable [DecidableEq L] {a c : L}

/-- The legs left after a leg is removed, with that leg added again. -/
def addBack (a : L) : {l : L // l ≠ a} ⊕ Fin 1 ≃ L where
  toFun := Sum.elim Subtype.val fun _ => a
  invFun l := if h : l = a then .inr 0 else .inl ⟨l, h⟩
  left_inv := by
    rintro (l | i)
    · simp [l.2]
    · simp [Subsingleton.elim i 0]
  right_inv l := by
    by_cases h : l = a <;> simp [h]

/-- The kept legs keep their names. -/
@[simp] theorem addBack_inl (l : {l : L // l ≠ a}) : addBack a (.inl l) = (l : L) := rfl

/-- The added leg is the one removed. -/
@[simp] theorem addBack_inr (i : Fin 1) : addBack a (.inr i) = a := rfl

variable [DecidableEq W] [Fintype V] [Fintype W] [Fintype L]

/-- Pairing with two legs put on a new vertex is pairing with a leg attached, circles included. -/
theorem joinLegs_pairGraph_fuseLegs (G : LeggedGraph V L) (h : a ≠ c)
    (P : LeggedGraph W {l : L // l ≠ a}) :
    (joinLegs (pairGraph (G.fuseLegs h) P) (Equiv.sumComm _ _) sumComm_involutive
        sumComm_ne).mapVertices ((Equiv.sumAssoc V (Fin 1) W).trans
          ((Equiv.refl V).sumCongr (Equiv.sumComm (Fin 1) W))) =
      joinLegs (pairGraph G ((attach P (.inr ⟨c, h.symm⟩)).mapLegs (addBack a)))
        (Equiv.sumComm _ _) sumComm_involutive sumComm_ne ∧
    numJoinCircles (pairGraph (G.fuseLegs h) P) (Equiv.sumComm _ _) =
      numJoinCircles (pairGraph G ((attach P (.inr ⟨c, h.symm⟩)).mapLegs (addBack a)))
        (Equiv.sumComm _ _) := by
  classical
  set σA : Equiv.Perm ({l : L // l ≠ a} ⊕ {l : L // l ≠ a}) := Equiv.sumComm _ _
  set σB : Equiv.Perm (L ⊕ L) := Equiv.sumComm _ _
  set A := pairGraph (G.fuseLegs h) P
  set P' := (attach P (.inr ⟨c, h.symm⟩)).mapLegs (addBack a)
  set B := pairGraph G P'
  set e := (Equiv.sumAssoc V (Fin 1) W).trans
    ((Equiv.refl V).sumCongr (Equiv.sumComm (Fin 1) W))
  obtain ⟨n0, n1, n2, n3⟩ := attach_mate_newEnd P ⟨c, h.symm⟩
  -- the ports of the attached graph
  set old : LeggedPort W {l : L // l ≠ a} → LeggedPort (W ⊕ Fin 1) L :=
    fun q => (Equiv.refl _).sumCongr (addBack a) (oldEnd q)
  set new : Fin 3 → LeggedPort (W ⊕ Fin 1) L := fun i => .inl (.inr 0, i)
  have mate' : ∀ x, P'.mate ((Equiv.refl _).sumCongr (addBack a) x) =
      (Equiv.refl _).sumCongr (addBack a) ((attach P (.inr ⟨c, h.symm⟩)).mate x) :=
    fun x => map_mate _ _ x
  have hnew : ∀ i, (Equiv.refl _).sumCongr (addBack a) (newEnd i) = new i := fun i => rfl
  -- their images
  set ρ : LeggedPort W {l : L // l ≠ a} → LeggedPort (W ⊕ Fin 1) L :=
    fun q => if q = .inr ⟨c, h.symm⟩ then new 0 else old q
  have hρ : ∀ q, P'.mate (ρ q) = ρ (P.mate q) := by
    intro q
    by_cases hq : q = .inr ⟨c, h.symm⟩
    · subst hq
      rw [show ρ (.inr ⟨c, h.symm⟩) = new 0 from if_pos rfl, ← hnew, mate', n0]
      exact (if_neg (P.mate_ne _)).symm
    · rw [show ρ q = old q from if_neg hq, mate', attach_mate_oldEnd, if_neg hq]
      by_cases hq' : P.mate q = .inr ⟨c, h.symm⟩
      · rw [if_pos hq', show ρ (P.mate q) = new 0 from if_pos hq', hnew]
      · rw [if_neg hq', show ρ (P.mate q) = old (P.mate q) from if_neg hq']
  -- the maps
  set F : LeggedPort ((V ⊕ Fin 1) ⊕ W) (({l : L // l ≠ a} ⊕ {l : L // l ≠ a}) ⊕ Empty) →
      LeggedPort (V ⊕ (W ⊕ Fin 1)) ((L ⊕ L) ⊕ Empty) := Sum.elim (fun x => .inl (e x.1, x.2))
    (Sum.elim
      (Sum.elim (fun l => if (l : L) = c then pairPorts (.inr (new 0)) else .inr (.inl (.inl l)))
        fun l => if (l : L) = c then pairPorts (.inr (new 0)) else .inr (.inl (.inr l)))
      Empty.elim)
  set back : LeggedPort (V ⊕ (W ⊕ Fin 1)) ((L ⊕ L) ⊕ Empty) →
      LeggedPort ((V ⊕ Fin 1) ⊕ W) (({l : L // l ≠ a} ⊕ {l : L // l ≠ a}) ⊕ Empty) :=
    Sum.elim (fun x => .inl (e.symm x.1, x.2))
    (Sum.elim
      (Sum.elim
        (fun l => if ha : l = a then .inl (.inl (.inr 0), 2)
          else if l = c then .inl (.inl (.inr 0), 1) else .inr (.inl (.inl ⟨l, ha⟩)))
        fun l => if ha : l = a then .inl (.inl (.inr 0), 2)
          else if l = c then .inl (.inl (.inr 0), 1) else .inr (.inl (.inr ⟨l, ha⟩)))
      Empty.elim)
  -- the images of the ports of the factors
  have Fleft : ∀ x, F (pairPorts (.inl (joinPorts h (keptPort x)))) =
      match x with
      | .inl p => pairPorts (.inl (.inl p))
      | .inr l => if l = a then pairPorts (.inr (new 2))
          else if l = c then pairPorts (.inr (new 1)) else pairPorts (.inl (.inr l)) := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · by_cases ha : l = a
      · simp [F, ha, joinPorts, keptPort, pairPorts, unionPorts, e, new]
      · by_cases hc : l = c
        · simp [F, hc, h.symm, joinPorts, keptPort, pairPorts, unionPorts, e, new]
        · simp [F, ha, hc, joinPorts, keptPort, pairPorts, unionPorts]
  have Fnew : ∀ k, F (pairPorts (.inl (joinPorts h (.inr (.inr k))))) =
      pairPorts (.inr (new 0)) := by
    intro k
    fin_cases k <;> simp [F, joinPorts, pairPorts, unionPorts, e, new]
  have Fright : ∀ q, F (pairPorts (.inr q)) = pairPorts (.inr (ρ q)) := by
    rintro (⟨w, i⟩ | ⟨l, hl⟩)
    · rfl
    · by_cases hc : l = c <;>
        simp [F, ρ, old, hc, oldEnd, pairPorts, unionPorts, new]
  have Bl : ∀ x, back (pairPorts (.inl x)) = pairPorts (.inl (joinPorts h (keptPort x))) := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · by_cases ha : l = a
      · simp [back, ha, joinPorts, keptPort, pairPorts, unionPorts]
      · by_cases hc : l = c
        · simp [back, hc, h.symm, joinPorts, keptPort, pairPorts, unionPorts]
        · simp [back, ha, hc, joinPorts, keptPort, pairPorts, unionPorts]
  have Bnew : ∀ i, back (pairPorts (.inr (new i))) = .inl (.inl (.inr 0), i) := fun i => rfl
  have Bold : ∀ q, back (pairPorts (.inr (old q))) =
      if q = .inr ⟨c, h.symm⟩ then .inl (.inl (.inr 0), 1) else pairPorts (.inr q) := by
    rintro (⟨w, i⟩ | ⟨l, hl⟩)
    · rfl
    · by_cases hc : l = c <;> simp [back, old, hl, hc, h.symm, oldEnd, pairPorts, unionPorts]
  have sA : ∀ x, Quot.mk (ArcStep A.mate (legGluing σA)) (A.mate x) = Quot.mk _ x := mk_arc
  have sB : ∀ x, Quot.mk (ArcStep B.mate (legGluing σB)) (B.mate x) = Quot.mk _ x := mk_arc
  -- a leg and its namesake lie on one path
  have gB : ∀ l : L, Quot.mk (ArcStep B.mate (legGluing σB)) (pairPorts (.inl (.inr l))) =
      Quot.mk _ (pairPorts (.inr (.inr l))) := fun l =>
    (mk_glue (pairPorts (.inr (.inr l)))).symm ▸ rfl
  have gA : ∀ l : {l : L // l ≠ a}, Quot.mk (ArcStep A.mate (legGluing σA))
      (pairPorts (.inl (.inr l))) = Quot.mk _ (pairPorts (.inr (.inr l))) := fun l =>
    (mk_glue (pairPorts (.inr (.inr l)))).symm ▸ rfl
  have Ba : P'.mate (new 2) = .inr a := by
    rw [← hnew, mate', n2]; simp
  have Bc : P'.mate (new 1) = .inr c := by
    rw [← hnew, mate', n1]; simp [oldEnd, unionPorts]
  have hend : ∀ x, Quot.mk (ArcStep B.mate (legGluing σB))
      (F (pairPorts (.inl (joinPorts h (keptPort x))))) = Quot.mk _ (pairPorts (.inl x)) := by
    rintro (p | l)
    · rw [Fleft]
    · rw [Fleft]
      dsimp only
      split_ifs with ha hc
      · subst ha
        rw [gB, ← sB (pairPorts (.inr (new 2))), pairGraph_mate, Sum.map_inr, Ba]
      · subst hc
        rw [gB, ← sB (pairPorts (.inr (new 1))), pairGraph_mate, Sum.map_inr, Bc]
      · rfl
  have hFm : ∀ x, Quot.mk (ArcStep B.mate (legGluing σB)) (F (A.mate x)) =
      Quot.mk _ (F x) := by
    intro x
    obtain ⟨x | q, rfl⟩ := pairPorts.surjective x
    · rw [pairGraph_mate, Sum.map_inl]
      obtain ⟨y, rfl⟩ := (joinPorts h).surjective x
      rw [fuseLegs, map_mate]
      rcases y with p | l | k
      · rw [show (Sum.inl p : LeggedPort V (L ⊕ Fin 2)) = keptPort (.inl p) from rfl,
          addEdge_mate_kept, hend, hend, ← sB (pairPorts (.inl (.inl p))), pairGraph_mate,
          Sum.map_inl]
      · rw [show (Sum.inr (Sum.inl l) : LeggedPort V (L ⊕ Fin 2)) = keptPort (.inr l) from rfl,
          addEdge_mate_kept, hend, hend, ← sB (pairPorts (.inl (.inr l))), pairGraph_mate,
          Sum.map_inl]
      · rw [addEdge_mate_new, Fnew, Fnew]
    · rw [pairGraph_mate, Sum.map_inr, Fright, Fright, ← hρ, ← sB (pairPorts (.inr (ρ q))),
        pairGraph_mate, Sum.map_inr]
  have hFg : ∀ x, Quot.mk (ArcStep B.mate (legGluing σB)) (F (legGluing σA x)) =
      Quot.mk _ (F x) := by
    rintro (p | (l | l) | l)
    · rfl
    · by_cases hc : (l : L) = c
      · simp [F, legGluing, σA, hc]
      · simpa [F, legGluing, σA, hc, pairPorts, unionPorts] using (gB (l : L)).symm
    · by_cases hc : (l : L) = c
      · simp [F, legGluing, σA, hc]
      · simpa [F, legGluing, σA, hc, pairPorts, unionPorts] using gB (l : L)
    · exact l.elim
  have hold : ∀ y, Quot.mk (ArcStep A.mate (legGluing σA)) (back (B.mate y)) =
      Quot.mk _ (back y) := by
    intro y
    obtain ⟨x | r, rfl⟩ := pairPorts.surjective y
    · rw [pairGraph_mate, Sum.map_inl, Bl, Bl,
        ← sA (pairPorts (.inl (joinPorts h (keptPort x)))), pairGraph_mate, Sum.map_inl, fuseLegs,
        map_mate, addEdge_mate_kept]
    · obtain ⟨r, rfl⟩ := ((Equiv.refl _).sumCongr (addBack a)).surjective r
      rw [pairGraph_mate, Sum.map_inr, mate']
      have step : ∀ q, q ≠ .inr ⟨c, h.symm⟩ →
          Quot.mk (ArcStep A.mate (legGluing σA)) (pairPorts (.inr q)) =
            Quot.mk _ (pairPorts (.inr (P.mate q))) := fun q _ => by
        rw [← sA (pairPorts (.inr q)), pairGraph_mate, Sum.map_inr]
      have end0 : Quot.mk (ArcStep A.mate (legGluing σA)) (.inl (.inl (.inr 0), 0)) =
          Quot.mk _ (pairPorts (.inr (P.mate (.inr ⟨c, h.symm⟩)))) := by
        rw [← sA (.inl (.inl (.inr 0), 0)),
          show (Sum.inl (Sum.inl (Sum.inr 0), 0) : LeggedPort ((V ⊕ Fin 1) ⊕ W)
            (({l : L // l ≠ a} ⊕ {l : L // l ≠ a}) ⊕ Empty)) =
            pairPorts (.inl (joinPorts h (.inr (.inr 0)))) from rfl,
          pairGraph_mate, Sum.map_inl, fuseLegs, map_mate, addEdge_mate_new,
          show joinPorts h (Sum.inr (Sum.inr (Fin.rev 0))) =
            (Sum.inr ⟨c, h.symm⟩ : LeggedPort (V ⊕ Fin 1) {l : L // l ≠ a}) from rfl, gA,
          ← sA (pairPorts (.inr (.inr ⟨c, h.symm⟩))), pairGraph_mate, Sum.map_inr]
      induction r using oldEnd_cases with
      | old q =>
        rw [show (Equiv.refl _).sumCongr (addBack a) (oldEnd q) = old q from rfl, Bold,
          attach_mate_oldEnd]
        split_ifs with h1 h2
        · rfl
        · rw [hnew, Bnew, end0, ← h2, P.mate_mate]
        · rw [show (Equiv.refl _).sumCongr (addBack a) (oldEnd (P.mate q)) = old (P.mate q) from
            rfl, Bold, if_neg h2, step q h1]
      | new i =>
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        · rw [n0, show (Equiv.refl _).sumCongr (addBack a)
            (oldEnd (P.mate (.inr ⟨c, h.symm⟩))) = old _ from rfl, Bold,
            if_neg (P.mate_ne _), hnew, Bnew, end0]
        · rw [n1, show (Equiv.refl _).sumCongr (addBack a)
            (oldEnd (.inr ⟨c, h.symm⟩)) = old _ from rfl, Bold, if_pos rfl, hnew, Bnew]
        · rw [n2, hnew, Bnew]
          simp [back, pairPorts, unionPorts]
      | leg =>
        rw [n3, hnew, Bnew]
        simp [back, pairPorts, unionPorts]
  have hBg : ∀ y, Quot.mk (ArcStep A.mate (legGluing σA)) (back (legGluing σB y)) =
      Quot.mk _ (back y) := by
    rintro (p | (l | l) | l)
    · rfl
    · by_cases ha : l = a
      · simp [back, legGluing, σB, ha]
      by_cases hc : l = c
      · simp [back, legGluing, σB, hc, h.symm]
      · simpa [back, legGluing, σB, ha, hc, pairPorts, unionPorts] using (gA ⟨l, ha⟩).symm
    · by_cases ha : l = a
      · simp [back, legGluing, σB, ha]
      by_cases hc : l = c
      · simp [back, legGluing, σB, hc, h.symm]
      · simpa [back, legGluing, σB, ha, hc, pairPorts, unionPorts] using gA ⟨l, ha⟩
    · exact l.elim
  have hF : ∀ x y, ArcStep A.mate (legGluing σA) x y →
      Quot.mk (ArcStep B.mate (legGluing σB)) (F x) = Quot.mk _ (F y) := by
    rintro x y (rfl | rfl)
    · exact (hFm x).symm
    · exact (hFg x).symm
  refine ⟨eq_of_mate fun p => ?_, numCircles_eq_of_maps F back hF ?_ ?_ ?_ ?_ ?_⟩
  · obtain ⟨p, rfl⟩ := ((e.prodCongr (Equiv.refl (Fin 3))).sumCongr
      (Equiv.refl Empty)).surjective p
    rw [mapVertices, rewire, map_mate]
    refine (joinLegs_mate_eq _ _ _ _ ?_ (((e.prodCongr (Equiv.refl (Fin 3))).sumCongr
      (Equiv.refl Empty)).injective.ne ((joinLegs A σA _ _).mate_ne p))).symm
    have hfree : ∀ q : LeggedPort ((V ⊕ Fin 1) ⊕ W) Empty, F (freePort q) =
        freePort ((e.prodCongr (Equiv.refl (Fin 3))).sumCongr (Equiv.refl Empty) q) := by
      rintro (q | q)
      · rfl
      · exact q.elim
    rw [← hfree, ← hfree]
    exact congrArg (Quot.lift (fun x => Quot.mk _ (F x)) hF)
      (mk_joinLegs_mate A σA sumComm_involutive sumComm_ne p)
  · rintro x y (rfl | rfl)
    · exact (hold x).symm
    · exact (hBg x).symm
  · intro x
    obtain ⟨x | q, rfl⟩ := pairPorts.surjective x
    · obtain ⟨y, rfl⟩ := (joinPorts h).surjective x
      have hnewleg : ∀ k, Quot.mk (ArcStep A.mate (legGluing σA))
          (.inl (.inl (.inr 0), 0)) = Quot.mk _ (pairPorts (.inl (joinPorts h (.inr (.inr k))))) :=
              by
        intro k
        fin_cases k
        · rfl
        · refine (sA _).symm.trans (congrArg _ ?_)
          exact (pairGraph_mate (G.fuseLegs h) P (.inl (joinPorts h (.inr (.inr 0))))).trans
            (by rw [Sum.map_inl, fuseLegs, map_mate, addEdge_mate_new]; rfl)
      rcases y with p | l | k
      · rfl
      · rw [show (Sum.inr (Sum.inl l) : LeggedPort V (L ⊕ Fin 2)) = keptPort (.inr l) from rfl,
          Fleft]
        dsimp only
        split_ifs with ha hc
        · subst ha; rw [Bnew]; simp [joinPorts, keptPort, pairPorts, unionPorts]
        · subst hc; rw [Bnew]; simp [h.symm, joinPorts, keptPort, pairPorts, unionPorts]
        · rw [Bl]
      · rw [Fnew, Bnew, hnewleg]
    · rw [Fright]
      by_cases hq : q = .inr ⟨c, h.symm⟩
      · subst hq
        rw [show ρ (.inr ⟨c, h.symm⟩) = new 0 from if_pos rfl, Bnew]
        exact (sA _).symm.trans ((congrArg _ ((pairGraph_mate (G.fuseLegs h) P
          (.inl (joinPorts h (.inr (.inr 0))))).trans
          (by rw [Sum.map_inl, fuseLegs, map_mate, addEdge_mate_new]; rfl))).trans
          (gA ⟨c, h.symm⟩))
      · rw [show ρ q = old q from if_neg hq, Bold, if_neg hq]
  · intro y
    obtain ⟨x | r, rfl⟩ := pairPorts.surjective y
    · rw [Bl, hend]
    · obtain ⟨r, rfl⟩ := ((Equiv.refl _).sumCongr (addBack a)).surjective r
      induction r using oldEnd_cases with
      | old q =>
        rw [show (Equiv.refl _).sumCongr (addBack a) (oldEnd q) = old q from rfl, Bold]
        split_ifs with hq
        · subst hq
          rw [show (Sum.inl (Sum.inl (Sum.inr 0), 1) : LeggedPort ((V ⊕ Fin 1) ⊕ W)
            (({l : L // l ≠ a} ⊕ {l : L // l ≠ a}) ⊕ Empty)) =
            pairPorts (.inl (joinPorts h (keptPort (.inr c)))) from by
              simp [joinPorts, keptPort, pairPorts, unionPorts, h.symm], hend, gB]
          simp [old, oldEnd, unionPorts, σB]
        · rw [Fright, show ρ q = old q from if_neg hq]
      | new i => rw [hnew, Bnew]; rfl
      | leg =>
        refine Eq.trans ?_ (?_ : Quot.mk (ArcStep B.mate (legGluing σB))
          (pairPorts (.inr (new 2))) = Quot.mk _ (pairPorts (.inr (.inr a))))
        · simp [F, back, pairPorts, unionPorts, e, new, σB]
        · rw [← sB (pairPorts (.inr (new 2))), pairGraph_mate, Sum.map_inr, Ba]
  · rintro (p | (l | l) | l) hx
    · rfl
    · simp [legGluing] at hx
    · simp [legGluing] at hx
    · exact l.elim
  · rintro (p | (l | l) | l) hy
    · rfl
    · simp [legGluing] at hy
    · simp [legGluing] at hy
    · exact l.elim

variable {R : Type} [CommRing R]

omit [DecidableEq W] [DecidableEq L] in
/-- The pairing of two graphs. -/
theorem pairCls_cls (c : R) (G : LeggedGraph V L) (P : LeggedGraph W L) :
    pairCls c (cls R G) (cls R P) =
      joinValue c (pairGraph G P) (Equiv.sumComm L L) sumComm_involutive sumComm_ne := by
  simp only [pairCls, LinearMap.compr₂_apply, unionCls_cls, mapLegsCls_cls, joinLegsCls_cls,
    pairGraph]

omit [DecidableEq W] [Fintype V] [Fintype W] in
/-- Pairing with two legs put on a new vertex is pairing with a leg attached. -/
theorem pairCls_fuseLegsCls (r : R) (h : a ≠ c) (u : LeggedSpace R L)
    (v : LeggedSpace R {l : L // l ≠ a}) :
    pairCls r (fuseLegsCls R h u) v =
      pairCls r u (mapLegsCls R (addBack a) (attachCls R ⟨c, h.symm⟩ v)) := by
  refine LinearMap.congr_fun₂ (f := (pairCls r).comp (fuseLegsCls R h))
    (g := (pairCls r).compl₂ (mapLegsCls R (addBack a) ∘ₗ attachCls R ⟨c, h.symm⟩))
    (hom_ext fun n G => hom_ext fun m P => ?_) u v
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, fuseLegsCls_cls, attachCls_cls,
    attachValue, mapLegsCls_cls, pairCls_cls, joinValue]
  obtain ⟨h₁, h₂⟩ := joinLegs_pairGraph_fuseLegs G h P
  rw [← h₁, h₂]
  exact congrArg _ (cls_mapVertices _ _).symm

end Adjoint

end LeggedGraph

end Canon.FiniteType
