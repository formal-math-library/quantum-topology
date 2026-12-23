import Canon.Lemmas.BarNatan.TangleSpaceAct
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.ArcCode
import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.HoleGluing
import Canon.Lemmas.Links3.Proofs.Tangle.CrossingDirections
import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillMoves

/-!
# Tangle diagrams in the holes of an arc diagram

A tangle diagram has a code: its crossings, its arcs and its circles without crossings, the slots
of a crossing being numbered from a dart on the strand underneath. The codes of tangle diagrams are
the planar codes `Canon.UnorientedVirtualTangleDiagram` and `Canon.VirtualTangleDiagram`. On codes
the operation of a planar arc diagram on the official tangle diagrams,
`BarNatan.TangleSpace.act`, is `Canon.ArcCode.fill`, and that of an oriented one, given on records
by `BarNatan.OrientedPlanarArcCode.composite`, is `Canon.ArcCode.orientedFill`.

## Main results

* `Published3.Links.isCodeOf_act`: the operation on diagrams without directions.
* `Published3.Links.orientedCode_composite`, `Published3.Links.isOrientedCodeOf_act`: the operation
  on oriented diagrams, on records and up to planar isotopy.
* `Published3.Links.exists_unorientedCode_eq_iff`, `Published3.Links.exists_orientedCode_eq_iff`:
  the codes of tangle diagrams are the planar ones.
-/

namespace Published3.Links

open BarNatan BarNatan.ArcDiagram Canon Function

section Codes

variable {n b : ℕ}

/-- The slots of `n` crossings as the marked points round them, the slot `0` of the crossing `c`
being the dart `r c`. -/
def crossingSlot (r : Fin n → Fin 4) : Fin n × Fin 4 ≃ Σ _ : Fin n, Fin 4 :=
  (Equiv.prodShear (Equiv.refl _) fun c => Equiv.addRight (r c)).trans
    (Equiv.sigmaEquivProd _ _).symm

/-- The places of a code with `n` crossings as the marked points of its arcs, the slot `0` of the
crossing `c` being the dart `r c`. -/
abbrev codePoint (b : ℕ) (r : Fin n → Fin 4) :
    (Fin n × Fin 4) ⊕ Fin b ≃ ArcEnd (Fin n) (fun _ => 4) b :=
  HoleGluing.piecePoint b (crossingSlot r)

/-- The arcs `F` outside small discs round `n` crossings, as edges between the slots. -/
def crossingEdge (F : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4) :
    Equiv.Perm ((Fin n × Fin 4) ⊕ Fin b) :=
  (codePoint b r).symm.permCongr F.pairPerm

/-- The edges of the code are the arcs. -/
theorem codePoint_crossingEdge (F : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4)
    (x : (Fin n × Fin 4) ⊕ Fin b) :
    codePoint b r (crossingEdge F r x) = F.pair (codePoint b r x) :=
  Equiv.apply_symm_apply _ _

/-- The code of a diagram with `n` crossings whose arcs outside small discs round the crossings
are `F`, the slot `0` of the crossing `c` being the dart `r c`. -/
def arcCrossingCode (F : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4) :
    UnorientedVirtualTangleDiagram b where
  numCrossings := n
  numFreeCircles := F.loops
  edge := crossingEdge F r
  edge_edge x := (codePoint b r).injective (by
    rw [codePoint_crossingEdge, codePoint_crossingEdge, F.pair_pair])
  edge_ne x h := F.pair_ne (codePoint b r x) (by rw [← codePoint_crossingEdge, h])

/-- The code is planar exactly when its arcs can be drawn in the disc. -/
theorem isPlanar_arcCrossingCode_iff (F : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4) :
    (arcCrossingCode F r).IsPlanar ↔ F.IsDrawable := by
  let q := Canon.ArcCode.crossingPointEquiv n b
  let p : Equiv.Perm (Canon.ArcCode.Point (fun _ : Fin n => 4) b) :=
    q.symm.permCongr (crossingEdge F r)
  let ρ := (q.trans (codePoint b r)).trans (Equiv.sumComm _ _)
  have hturn : ∀ x, ρ (Canon.ArcCode.turn (fun _ => 4) b x) =
      Canon.ArcCode.turn (fun _ => 4) b (ρ x) := by
    have h : ∀ i j : Fin 4, finRotate 4 i + j = finRotate 4 (i + j) := by decide
    rintro (⟨c, i⟩ | o)
    · exact congrArg (fun i : Fin 4 => (Sum.inl ⟨c, i⟩ : Canon.ArcCode.Point (fun _ => 4) b))
        (h i (r c))
    · rfl
  have hpair : ∀ x, ρ (p x) = (F.pair (ρ x).swap).swap := fun x => by
    show ((codePoint b r) (q (q.symm (crossingEdge F r (q x))))).swap =
      (F.pair ((codePoint b r (q x)).swap).swap).swap
    rw [Equiv.apply_symm_apply, codePoint_crossingEdge, Sum.swap_swap]
  have hpieces := numClassesUnder_congr (f' := fun x => (F.pair x.swap).swap) ρ hpair hturn
  have hfaces := numClassesUnder_congr (g := id) (g' := id)
    (f' := fun x => Canon.ArcCode.turn (fun _ => 4) b (F.pair x.swap).swap) ρ
    (fun x => (hturn (p x)).trans (congrArg _ (hpair x))) fun _ => rfl
  rw [← Canon.ArcCode.isPlanarPairing_iff (arcCrossingCode F r) (p := p) fun x =>
    (Equiv.apply_symm_apply q _).symm, ← ArcCode.isPlanarPairing_iff F]
  exact Iff.of_eq (congrArg₂ (fun f m => 2 * f + 2 * Canon.ArcCode.numVertices (fun _ => 4) b =
    Fintype.card (Canon.ArcCode.Point (fun _ : Fin n => 4) b) + 4 * m) hfaces hpieces)

end Codes

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- Codes with the same crossings, circles and edges are equal. -/
theorem virtualTangleCode_ext {b n f f' : ℕ} {e e' : Equiv.Perm ((Fin n × Fin 4) ⊕ Fin b)}
    {h₁ h₂ h₁' h₂'} (hf : f = f') (he : e = e') :
    UnorientedVirtualTangleDiagram.mk n f e h₁ h₂ =
      UnorientedVirtualTangleDiagram.mk n f' e' h₁' h₂' := by
  subst hf he
  rfl

/-- The places of a filled code are the marked points of the official composition. -/
theorem codePoint_fillPlaceEquiv {n : Fin d → ℕ} (r : ∀ i, Fin (n i) → Fin 4)
    (x : Canon.ArcCode.Remaining k fun i => Fin (n i) × Fin 4) :
    codePoint k (fun c => r (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
        (Canon.ArcCode.fillPlaceEquiv n k x) =
      reindexEnd (ks := fun _ => 4) finSigmaFinEquiv
        (HoleGluing.remainingEquiv k (fun i => crossingSlot (r i)) x) := by
  rcases x with ⟨i, c, p⟩ | o
  · have key : ∀ q : Σ i, Fin (n i), q = ⟨i, c⟩ → r q.1 q.2 = r i c := by
      rintro _ rfl
      rfl
    have h := key _ (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)
    exact congrArg (fun q : Fin 4 => (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, q⟩ :
      ArcEnd (Fin (∑ i, n i)) (fun _ => 4) k)) (congrArg (p + ·) h)
  · rfl

/-- **Filling the holes.** The official composition of arcs, read as a code, is the filling of the
holes with the codes. -/
theorem arcCrossingCode_subst (D : Canon.ArcCode ks k) {n : Fin d → ℕ}
    (F : ∀ i, ArcDiagram (Fin (n i)) (fun _ => 4) (ks i)) (r : ∀ i, Fin (n i) → Fin 4) :
    arcCrossingCode (((ArcCode.toArcDiagram D).subst F).reindex finSigmaFinEquiv)
        (fun c => r (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      D.fill fun i => arcCrossingCode (F i) (r i) := by
  have hF : ∀ i x, (F i).pair (codePoint (ks i) (r i) x) =
      codePoint (ks i) (r i) (crossingEdge (F i) (r i) x) :=
    fun i x => (codePoint_crossingEdge (F i) (r i) x).symm
  have hD : ∀ x, (ArcCode.toArcDiagram D).pair x.swap = (D.arc x).swap := fun x =>
    congrArg (fun y => (D.arc y).swap) (Sum.swap_swap x)
  have he := fun i => (arcCrossingCode (F i) (r i)).edge_edge
  have hne := fun i => (arcCrossingCode (F i) (r i)).edge_ne
  refine virtualTangleCode_ext (n := ∑ i, n i) ?_ (Equiv.ext fun x => ?_)
  · exact congrArg (D.numFreeCircles + ∑ i, (F i).loops + ·) (HoleGluing.card_substLoop hD hF he)
  · obtain ⟨y, rfl⟩ := (Canon.ArcCode.fillPlaceEquiv n k).surjective x
    refine (codePoint k _).injective ((codePoint_crossingEdge _ _ _).trans ?_)
    rw [codePoint_fillPlaceEquiv]
    refine Eq.trans ?_ (congrArg _ (D.fillEdge_apply (fun i => arcCrossingCode (F i) (r i)) y)).symm
    refine Eq.trans ?_ (codePoint_fillPlaceEquiv r _).symm
    refine congrArg (reindexEnd (ks := fun _ => 4) finSigmaFinEquiv) ?_
    refine (congrArg ((ArcCode.toArcDiagram D).subst F).pair
      (reindexEndSymm_reindexEnd _ _)).trans ?_
    exact HoleGluing.subst_pair_remainingEquiv hD hF he hne y

/-! ### Diagrams without directions -/

section Unoriented

/-- The first dart on the strand underneath at a crossing. -/
def lowerDart {b : ℕ} (T : TangleDiagram b) (c : Fin T.numCrossings) : Fin 4 :=
  if T.oddOver c then 0 else 1

/-- The code of a tangle diagram: its crossings, numbered as they are, its arcs and its circles
without crossings, the slot `0` of a crossing lying on the strand underneath. -/
def unorientedCode {b : ℕ} (T : TangleDiagram b) : UnorientedVirtualTangleDiagram b :=
  arcCrossingCode T.arcs (lowerDart T)

/-- Two records of one diagram have isomorphic codes. -/
theorem isIso_unorientedCode {b : ℕ} {T T' : TangleDiagram b} (h : T.Iso T') :
    (unorientedCode T).IsIso (unorientedCode T') := by
  obtain ⟨e, r, eL, -, hpair, hover, -⟩ := h
  have hr : ∀ c, ∃ f : Bool, ∀ p : Fin 4, p + (if f then 2 else 0) + lowerDart T' (e c) =
      p + lowerDart T c + r c := by
    intro c
    have h := hover c
    unfold lowerDart
    generalize T'.oddOver (e c) = o' at h ⊢
    generalize T.oddOver c = o at h ⊢
    generalize r c = q at h ⊢
    revert o o' q
    decide
  choose f hf using hr
  have key : ∀ x, codePoint b (lowerDart T')
      (UnorientedVirtualTangleDiagram.placeEquiv (D := unorientedCode T) (D' := unorientedCode T')
        e f x) = TangleDiagram.relabel e r (codePoint b (lowerDart T) x) := by
    rintro (⟨c, p⟩ | j)
    · exact congrArg (fun q : Fin 4 => (Sum.inr ⟨e c, q⟩ : ArcEnd _ (fun _ => 4) b)) (hf c p)
    · rfl
  refine UnorientedVirtualTangleDiagram.isIso_iff.2
    ⟨show T.arcs.loops = T'.arcs.loops by simpa using Fintype.card_congr eL, e, f,
      fun x => (codePoint b (lowerDart T')).injective ?_⟩
  refine (key _).trans ((congrArg _ (codePoint_crossingEdge _ _ x)).trans ?_)
  exact (hpair _).symm.trans ((congrArg T'.arcs.pair (key x).symm).trans
    (codePoint_crossingEdge _ _ _).symm)

/-- The code `t` is a code of the tangle diagram `x`, taken up to planar isotopy. -/
def IsCodeOf {b : ℕ} (t : UnorientedVirtualTangleDiagram b) (x : TangleSpace false (Sum.inl b)) :
    Prop :=
  ∃ T, TangleSpace.mk false T = x ∧ (unorientedCode T).IsIso t

/-- The codes of a diagram are those isomorphic to the code of any of its records. -/
theorem isCodeOf_mk {b : ℕ} {t : UnorientedVirtualTangleDiagram b} {T : TangleDiagram b} :
    IsCodeOf t (TangleSpace.mk false T) ↔ (unorientedCode T).IsIso t :=
  ⟨fun ⟨_, h, h'⟩ => (isIso_unorientedCode (TangleSpace.mk_false_eq_mk_iff.1 h)).symm.trans h',
    fun h => ⟨T, rfl, h⟩⟩

/-- A planar code is drawn by a planar arc diagram with a hole for each crossing, the slots being
the darts. -/
theorem exists_planarArcCode_arcCrossingCode_eq {b : ℕ} {t : UnorientedVirtualTangleDiagram b}
    (ht : t.IsPlanar) : ∃ (n : ℕ) (P : PlanarArcCode (Fin n) (fun _ => 4) b),
      arcCrossingCode P.toArcDiagram (fun _ => 0) = t := by
  let q := codePoint b fun _ : Fin t.numCrossings => 0
  let F : ArcDiagram (Fin t.numCrossings) (fun _ => 4) b :=
    { pair := fun x => q (t.edge (q.symm x))
      pair_pair := fun x => by rw [q.symm_apply_apply, t.edge_edge, q.apply_symm_apply]
      pair_ne := fun x h => t.edge_ne _ (q.eq_symm_apply.2 h)
      loops := t.numFreeCircles }
  have hF : arcCrossingCode F (fun _ => 0) = t := by
    refine virtualTangleCode_ext (n := t.numCrossings) rfl (Equiv.ext fun x => q.injective ?_)
    refine (codePoint_crossingEdge F _ x).trans ?_
    exact congrArg (fun y => q (t.edge y)) (q.symm_apply_apply x)
  obtain ⟨P, hP⟩ := ((isPlanar_arcCrossingCode_iff F _).1 (hF ▸ ht)).exists_planarArcCode
  exact ⟨_, P, (congrArg (fun F => arcCrossingCode F _) hP).trans hF⟩

/-- The codes of tangle diagrams are the planar codes. -/
theorem exists_unorientedCode_eq_iff {b : ℕ} {t : UnorientedVirtualTangleDiagram b} :
    (∃ T, unorientedCode T = t) ↔ t.IsPlanar := by
  constructor
  · rintro ⟨T, rfl⟩
    exact (isPlanar_arcCrossingCode_iff _ _).2 T.isRegions.1
  · intro ht
    obtain ⟨n, P, hP⟩ := exists_planarArcCode_arcCrossingCode_eq ht
    exact ⟨.ofOutside P fun _ => true, hP⟩

variable {D : Canon.ArcCode ks k}

/-- **Placing diagrams into holes.** The record of the diagram got by placing tangle diagrams into
the holes of a planar arc diagram has as its code the filling of the holes with their codes. -/
theorem unorientedCode_of_isPlacement {D' : PlanarArcCode (Fin d) ks k}
    (hD : D'.toArcDiagram = ArcCode.toArcDiagram D) {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D'.IsPlacement T U) :
    unorientedCode U = D.fill fun i => unorientedCode (T i) := by
  obtain ⟨F, ⟨hF, -⟩, rfl⟩ := h
  rw [hD] at hF
  exact (congrArg (fun F => arcCrossingCode F _) hF).trans
    (arcCrossingCode_subst D (fun i => (T i).arcs) fun i => lowerDart (T i))

/-- **The operation of a planar arc diagram on tangle diagrams.** On codes the official operation
is the filling of the holes. -/
theorem isCodeOf_act {D' : BarNatan.PlanarArcDiagram (Fin d) ks k}
    (hD : D'.toArcDiagram = ArcCode.toArcDiagram D)
    {t : ∀ i, UnorientedVirtualTangleDiagram (ks i)} {x : ∀ i, TangleSpace false (Sum.inl (ks i))}
    (h : ∀ i, IsCodeOf (t i) (x i)) :
    IsCodeOf (D.fill t) (TangleSpace.act false (Sum.inl ⟨ks, k, D'⟩) x) := by
  choose T hT ht using h
  obtain rfl : (fun i => TangleSpace.mk false (T i)) = x := funext hT
  obtain ⟨D', rfl⟩ := D'.exists_mk
  obtain ⟨U, hU⟩ := D'.exists_isPlacement T
  refine ⟨U, (TangleSpace.act_inl_mk hU).symm, ?_⟩
  rw [unorientedCode_of_isPlacement hD hU]
  exact D.fill_isIso ht

end Unoriented

/-! ### Oriented diagrams -/

section Oriented

variable {s : List Bool}

/-- The dart at which the strand underneath enters a crossing. -/
def entryDart (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) : Fin 4 :=
  (if T.oddOver c then 0 else 1) +
    if T.start (Sum.inr ⟨c, if T.oddOver c then 0 else 1⟩) then 2 else 0

/-- Whether a crossing is positive. -/
def isPositive (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) : Bool :=
  (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != T.oddOver c

/-- The positive crossings are those with the sign `1`. -/
theorem isPositive_iff (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) :
    isPositive T c = true ↔ T.sign c = 1 := by
  unfold OrientedTangleDiagram.sign isPositive
  split_ifs with h
  exacts [iff_of_true h rfl, iff_of_false h (by decide)]

/-- The code of an oriented tangle diagram: its crossings, numbered as they are, with their signs,
its arcs and its circles without crossings, the slot `0` of a crossing being the dart at which the
strand underneath enters. -/
def orientedCode (T : OrientedTangleDiagram s) : VirtualTangleDiagram s.length where
  toUnorientedVirtualTangleDiagram := arcCrossingCode T.arcs (entryDart T)
  isPositive := isPositive T
  isInward := s.get
  edge_outgoing x := by
    have key : ∀ x : (Fin T.numCrossings × Fin 4) ⊕ Fin s.length,
        Sum.elim (fun y => ![false, isPositive T y.1, true, !isPositive T y.1] y.2) s.get x =
          T.start (codePoint _ (entryDart T) x) := by
      rintro (⟨c, p⟩ | j)
      · exact (apply_add_entry (T.oddOver c) (fun p => T.start (Sum.inr ⟨c, p⟩))
          (T.start_opp c) p).symm
      · exact (T.start_outer j).symm
    refine (key _).trans ?_
    exact (congrArg T.start (codePoint_crossingEdge T.arcs _ x)).trans
      ((T.start_pair _).trans (congrArg _ (key x).symm))

/-- Two records of one oriented diagram have isomorphic codes. -/
theorem isIso_orientedCode {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    (orientedCode T).IsIso (orientedCode T') := by
  obtain ⟨e, r, eL, -, hpair, hover, hstart, -⟩ := h
  have hr := fun c => entry_add (T.oddOver c) (T'.oddOver (e c)) (fun p => T.start (Sum.inr ⟨c, p⟩))
    (fun p => T'.start (Sum.inr ⟨e c, p⟩)) (T.start_opp c) (r c)
    (fun p => hstart (Sum.inr ⟨c, p⟩)) (hover c)
  have key : ∀ x, codePoint s.length (entryDart T') (Sum.map (Prod.map e id) id x) =
      TangleDiagram.relabel e r (codePoint s.length (entryDart T) x) := by
    rintro (⟨c, p⟩ | j)
    · exact congrArg (fun q : Fin 4 => (Sum.inr ⟨e c, q⟩ : ArcEnd _ (fun _ => 4) s.length))
        ((congrArg (p + ·) (hr c).1).trans (add_assoc _ _ _).symm)
    · rfl
  refine ⟨show T.arcs.loops = T'.arcs.loops by simpa using Fintype.card_congr eL, rfl, e,
    fun c => (hr c).2, fun x => (codePoint _ (entryDart T')).injective ?_⟩
  refine (key _).trans ((congrArg _ (codePoint_crossingEdge _ _ x)).trans ?_)
  exact (hpair _).symm.trans ((congrArg T'.arcs.pair (key x).symm).trans
    (codePoint_crossingEdge _ _ _).symm)

/-- Oriented codes with the same arcs, signs and directions of the ends are equal. -/
theorem virtualTangleDiagram_ext {b : ℕ} {U U' : UnorientedVirtualTangleDiagram b} (h : U = U')
    {p : Fin U.numCrossings → Bool} {p' : Fin U'.numCrossings → Bool} {t t' : Fin b → Bool}
    {h₁ h₂} (hp : ∀ c, p' (Fin.cast (congrArg (·.numCrossings) h) c) = p c) (ht : t = t') :
    VirtualTangleDiagram.mk U p t h₁ = VirtualTangleDiagram.mk U' p' t' h₂ := by
  subst h ht
  obtain rfl : p' = p := funext hp
  rfl

/-- The codes of the oriented tangle diagrams with the string `s` of in and out symbols are the
planar codes whose ends have these directions. -/
theorem exists_orientedCode_eq_iff {t : VirtualTangleDiagram s.length} :
    (∃ T : OrientedTangleDiagram s, orientedCode T = t) ↔ t.IsPlanar ∧ t.isInward = s.get := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨(isPlanar_arcCrossingCode_iff _ _).2 T.isRegions.1, rfl⟩
  · obtain ⟨t, pos, inw, hout⟩ := t
    rintro ⟨ht, rfl⟩
    obtain ⟨n, P, rfl⟩ := exists_planarArcCode_arcCrossingCode_eq ht
    let start : ArcEnd (Fin n) (fun _ => 4) s.length → Bool :=
      Sum.elim s.get fun y => ![false, pos y.1, true, !pos y.1] y.2
    have hstart : ∀ x, start (codePoint s.length (fun _ => 0) x) =
        Sum.elim (fun y => ![false, pos y.1, true, !pos y.1] y.2) s.get x := by
      rintro (⟨c, p⟩ | j)
      · exact congrArg (![false, pos c, true, !pos c] ·) (add_zero p)
      · rfl
    let T : OrientedTangleDiagram s :=
      { TangleDiagram.ofOutside P fun _ => true with
        start := start
        start_pair := fun x => by
          obtain ⟨y, rfl⟩ := (codePoint s.length fun _ : Fin n => 0).surjective x
          exact ((congrArg start (codePoint_crossingEdge P.toArcDiagram _ y)).symm.trans
            (hstart _)).trans ((hout y).trans (congrArg _ (hstart y).symm))
        start_opp := fun c p => by
          show ![false, pos c, true, !pos c] (p + 2) = !(![false, pos c, true, !pos c] p)
          generalize pos c = b
          revert b p
          decide
        start_outer := fun _ => rfl
        left := fun l => (Quot.out (P.sides l)).1
        left_mem := fun l => Sym2.out_fst_mem _ }
    refine ⟨T, virtualTangleDiagram_ext rfl (fun c => ?_) rfl⟩
    show pos c = ((false == pos c) != true)
    cases pos c <;> rfl

variable {ss : Fin d → List Bool} {D : Canon.ArcCode (fun i => (ss i).length) s.length}

/-- **Placing oriented diagrams into holes.** The official composite of oriented tangle diagrams in
the holes of an oriented planar arc diagram has as its code the filling of the holes with their
codes, with the same crossings in the same order. -/
theorem orientedCode_composite (hD : D.IsDirected (fun i => (ss i).get) s.get)
    {D' : OrientedPlanarArcCode (Fin d) ss s}
    (h : D'.toPlanarArcCode.toArcDiagram = ArcCode.toArcDiagram D)
    {T : ∀ i, OrientedTangleDiagram (ss i)} {m : ℕ} {J : D'.PieceRegion T → Fin m}
    (hJ : D'.IsRegionGluing T J) (ν : Fin (Fintype.card (D'.SeamLoop T)) ≃ D'.SeamLoop T) :
    orientedCode (D'.composite T J ν hJ) =
      D.orientedFill hD (fun i => orientedCode (T i)) fun _ => rfl := by
  have hF : (D'.composite T J ν hJ).arcs =
      ((ArcCode.toArcDiagram D).subst fun i => (T i).arcs).reindex finSigmaFinEquiv :=
    congrArg (fun F : ArcDiagram _ _ _ => (F.subst fun i => (T i).arcs).reindex finSigmaFinEquiv) h
  exact virtualTangleDiagram_ext ((congrArg (fun F => arcCrossingCode F _) hF).trans
    (arcCrossingCode_subst D (fun i => (T i).arcs) fun i => entryDart (T i))) (fun _ => rfl) rfl

/-- The code `t` is a code of the oriented tangle diagram `x`, taken up to planar isotopy. -/
def IsOrientedCodeOf (t : VirtualTangleDiagram s.length) (x : TangleSpace false (Sum.inr s)) :
    Prop :=
  ∃ T, TangleSpace.mkOriented false T = x ∧ (orientedCode T).IsIso t

/-- **The operation of an oriented planar arc diagram on oriented tangle diagrams.** On codes the
official operation is the filling of the holes. -/
theorem isOrientedCodeOf_act (hD : D.IsDirected (fun i => (ss i).get) s.get)
    {D' : BarNatan.OrientedPlanarArcDiagram (Fin d) ss s}
    (h : D'.toArcDiagram = ArcCode.toArcDiagram D)
    {t : ∀ i, VirtualTangleDiagram (ss i).length} (ht : ∀ i, (t i).isInward = (ss i).get)
    {x : ∀ i, TangleSpace false (Sum.inr (ss i))} (hx : ∀ i, IsOrientedCodeOf (t i) (x i)) :
    IsOrientedCodeOf (D.orientedFill hD t ht) (TangleSpace.act false (Sum.inr ⟨ss, s, D'⟩) x) := by
  choose T hT hTt using hx
  obtain rfl : (fun i => TangleSpace.mkOriented false (T i)) = x := funext hT
  obtain ⟨D', rfl⟩ := D'.exists_mk
  obtain ⟨m, J, hJ⟩ := D'.exists_isRegionGluing T
  refine ⟨D'.composite T J (Fintype.equivFin _).symm hJ,
    (TangleSpace.act_inr_mk (OrientedPlanarArcCode.isActOriented_composite hJ _)).symm, ?_⟩
  rw [orientedCode_composite hD h hJ]
  exact D.orientedFill_isIso hD _ ht hTt

end Oriented

end Published3.Links
