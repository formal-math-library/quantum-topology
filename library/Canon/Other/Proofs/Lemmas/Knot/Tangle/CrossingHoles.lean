import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillingIso

/-!
# Tangle codes as arc diagrams with a hole at each crossing

Every planar tangle code is that of an arc diagram with a hole at each crossing, filling such
diagrams into holes is filling the codes that they give, and single crossings put into the holes
give the code back.
-/

namespace Canon.ArcCode

open Function Sum

variable {c n : ℕ}

/-- Every planar tangle code comes from an arc diagram with a hole at each crossing. -/
theorem exists_toTangleCode_eq {T : UnorientedVirtualTangleDiagram n} (hT : T.IsPlanar) :
    ∃ D : ArcCode (fun _ : Fin T.numCrossings => 4) n, D.toTangleCode = T := by
  let q := crossingPointEquiv T.numCrossings n
  refine ⟨.mk T.numFreeCircles (q.symm.permCongr T.edge) (fun x => ?_) (fun x => ?_)
    ((isPlanarPairing_iff T (fun x => ?_)).2 hT), ?_⟩
  · simp [Equiv.permCongr_apply, T.edge_edge]
  · simpa [Equiv.permCongr_apply, q.symm_apply_eq] using T.edge_ne (q x)
  · simp [Equiv.permCongr_apply, q]
  · show UnorientedVirtualTangleDiagram.mk _ _ _ _ _ = _
    congr 1
    refine Equiv.ext fun x => ?_
    show q (q.symm (T.edge (q (q.symm x)))) = _
    simp [q]

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ}

/-- Filling the holes with arc diagrams and then a crossing into each new hole is filling the
holes with the tangle codes, crossings numbered hole by hole. -/
theorem toTangleCode_comp (D : ArcCode k l)
    (E : ∀ i, ArcCode (fun _ : Fin (d' i) => 4) (k i)) :
    toTangleCode (c := ∑ i, d' i) (D.comp E) = D.fill fun i => (E i).toTangleCode := by
  have hf : ∀ i x, (E i).toTangleCode.edge
      (((Equiv.sigmaEquivProd (Fin (d' i)) (Fin 4))).sumCongr (Equiv.refl _) x) =
      ((Equiv.sigmaEquivProd (Fin (d' i)) (Fin 4))).sumCongr (Equiv.refl _) ((E i).arc x) :=
    fun i x => toTangleCode_edge (E i) x
  have hcard : (D.comp E).numFreeCircles =
      (D.fill fun i => (E i).toTangleCode).numFreeCircles :=
    congrArg (D.numFreeCircles + ∑ i, (E i).numFreeCircles + ·)
      (D.card_loops_placeMap (fun i => Equiv.sigmaEquivProd (Fin (d' i)) (Fin 4))
        (fun i => (E i).arc_arc) (fun i => (E i).toTangleCode.edge_edge) hf).symm
  have hedge : (crossingPointEquiv (∑ i, d' i) l).permCongr (D.comp E).arc =
      D.fillEdge fun i => (E i).toTangleCode := by
    refine Equiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (crossingPointEquiv (∑ i, d' i) l).surjective x
    obtain ⟨z, rfl⟩ := (compPointEquiv (fun i (_ : Fin (d' i)) => 4) l).surjective y
    have key : ∀ w, crossingPointEquiv (∑ i, d' i) l
        (compPointEquiv (fun i (_ : Fin (d' i)) => 4) l w) = fillPlaceEquiv d' l
          (remainingMap (fun i => Equiv.sigmaEquivProd (Fin (d' i)) (Fin 4)) l w) := by
      rintro (⟨i, j, r⟩ | o)
      · simp [crossingPointEquiv, compPointEquiv, fillPlaceEquiv, remainingMap,
          Equiv.sigmaCongrLeft', Equiv.sigmaCongrLeft, Equiv.sigmaAssoc]
      · rfl
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    refine (congrArg (crossingPointEquiv _ l) (D.compArc_apply E z)).trans ?_
    rw [key, key]
    refine Eq.trans ?_ (D.fillEdge_apply (fun i => (E i).toTangleCode) _).symm
    exact congrArg (fillPlaceEquiv d' l)
      (D.pathPartner_remainingMap (fun i => Equiv.sigmaEquivProd (Fin (d' i)) (Fin 4))
        (fun i => (E i).arc_arc) (fun i => (E i).toTangleCode.edge_edge) hf
        (fun i => (E i).arc_ne) (fun i => (E i).toTangleCode.edge_ne) z).symm
  show UnorientedVirtualTangleDiagram.mk _ _ _ _ _ =
    UnorientedVirtualTangleDiagram.mk _ _ _ _ _
  congr 1

/-- The code of one crossing in a disc, slot `j` joined to end `j`. -/
abbrev oneCrossingCode : UnorientedVirtualTangleDiagram 4 := (radial 4).toTangleCode

variable (D : ArcCode (fun _ : Fin c => 4) n)

/-- The number of a crossing put into its hole. -/
def oneCrossingEquiv (c : ℕ) : Fin (∑ _ : Fin c, 1) ≃ Fin c :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique (Fin c) fun _ => Fin 1)

theorem oneCrossing_loops :
    (D.loops fun _ : Fin c => oneCrossingCode.edge).card = 0 := by
  let T : Fin c → Equiv.Perm ((Fin 1 × Fin 4) ⊕ Fin 4) := fun _ => oneCrossingCode.edge
  show (D.loops T).card = 0
  rw [D.card_loops_eq (e := T) fun _ => oneCrossingCode.edge_edge, Nat.card_eq_zero]
  refine .inl ⟨fun q => ?_⟩
  obtain ⟨q, hq⟩ := q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hhole : ∀ i (j : Fin 4), D.glueSetoid T
      (remainingIncl (fun _ : Fin c => 4) (inl ⟨i, ((0 : Fin 1), j)⟩)) (inl ⟨i, inr j⟩) :=
    fun i j => .rel _ _ (.inl rfl)
  rcases x with ⟨i, ⟨u, j⟩ | j⟩ | ⟨i, j⟩ | o
  · exact hq (inl ⟨i, (u, j)⟩) (Quotient.sound (.refl _))
  · exact hq (inl ⟨i, (0, j)⟩) (Quotient.sound (hhole i j))
  · exact hq (inl ⟨i, (0, j)⟩)
      (Quotient.sound (.trans _ _ _ (hhole i j) (.rel _ _ (.inr rfl))))
  · exact hq (inr o) (Quotient.sound (.refl _))

/-- Crossings put into the holes are joined as the arcs join the holes. -/
theorem fill_oneCrossing_edge (x : (Fin (∑ _ : Fin c, 1) × Fin 4) ⊕ Fin n) :
    Sum.map (Prod.map (oneCrossingEquiv c) id) id
        (D.fillEdge (fun _ => oneCrossingCode) x) =
      D.toTangleCode.edge (Sum.map (Prod.map (oneCrossingEquiv c) id) id x) := by
  let T : Fin c → Equiv.Perm ((Fin 1 × Fin 4) ⊕ Fin 4) := fun _ => oneCrossingCode.edge
  let lift : Point (fun _ : Fin c => 4) n → Remaining n fun _ : Fin c => Fin 1 × Fin 4 :=
    Sum.map (fun y => ⟨y.1, ((0 : Fin 1), y.2)⟩) id
  let back : Point (fun _ : Fin c => 4) n → (Fin c × Fin 4) ⊕ Fin n := crossingPointEquiv c n
  have hlift : ∀ z, Sum.map (Prod.map (oneCrossingEquiv c) id) id
      (fillPlaceEquiv (fun _ : Fin c => 1) n (lift z)) = back z := by
    rintro (⟨i, j⟩ | o)
    · simp [lift, back, fillPlaceEquiv, crossingPointEquiv, oneCrossingEquiv]
    · rfl
  have hto : ∀ z, D.glueSetoid T (remainingIncl (fun _ : Fin c => 4) (lift z)) (inr z) := by
    rintro (⟨i, j⟩ | o)
    · exact .trans _ _ _ (.rel _ (inl ⟨i, inr j⟩) (.inl rfl)) (.rel _ _ (.inr rfl))
    · exact .refl _
  obtain ⟨y, rfl⟩ := (fillPlaceEquiv (fun _ : Fin c => 1) n).surjective x
  obtain ⟨z, rfl⟩ : ∃ z, lift z = y := by
    rcases y with ⟨i, u, j⟩ | o
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨inl ⟨i, j⟩, rfl⟩
    · exact ⟨inr o, rfl⟩
  have hinj : Injective lift := fun a b h => (crossingPointEquiv c n).injective <|
    (hlift a).symm.trans ((congrArg (fun w => Sum.map (Prod.map (oneCrossingEquiv c) id) id
      (fillPlaceEquiv (fun _ : Fin c => 1) n w)) h).trans (hlift b))
  have hpath : D.pathPartner (e := T) (fun _ => oneCrossingCode.edge_edge)
      (fun _ => oneCrossingCode.edge_ne) (lift z) = lift (D.arc z) := by
    refine (D.pathPartner_eq_iff _ _).2 ⟨fun h => D.arc_ne z (hinj h).symm, ?_⟩
    refine (D.mem_glueClass_iff fun _ => oneCrossingCode.edge_edge).2 ?_
    exact .trans _ _ _ (hto z)
      (.trans _ _ _ (.rel _ (inr (D.arc z)) (.inl rfl)) (.symm _ _ (hto (D.arc z))))
  refine ((congrArg (Sum.map (Prod.map (oneCrossingEquiv c) id) id)
    ((D.fillEdge_apply (fun _ => oneCrossingCode) (lift z)).trans
      (congrArg (fillPlaceEquiv (fun _ : Fin c => 1) n) hpath))).trans (hlift _)).trans ?_
  exact ((congrArg D.toTangleCode.edge (hlift z)).trans (toTangleCode_edge D z)).symm

/-- Filling the holes with signed diagrams whose holes are crossings is filling them with the
oriented codes. -/
theorem orientedTangleCode_comp {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ}
    {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} (D : ArcCode k l) (hD : D.IsDirected s t)
    (ε : ∀ i, Fin (d' i) → Bool) (E : ∀ i, ArcCode (fun _ : Fin (d' i) => 4) (k i))
    (hE : ∀ i, (E i).IsDirected (crossingString (ε i)) (s i))
    (C : ArcCode (fun _ : Fin (∑ i, d' i) => 4) l) (hC : C = D.comp E)
    (hC' : C.IsDirected (crossingString
      fun p => ε (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t) :
    C.orientedTangleCode _ t hC' =
      D.orientedFill hD (fun i => (E i).orientedTangleCode (ε i) (s i) (hE i)) fun _ => rfl := by
  have h : C.toTangleCode = D.fill fun i => (E i).toTangleCode :=
    (congrArg toTangleCode hC).trans (D.toTangleCode_comp E)
  show VirtualTangleDiagram.mk _ _ _ _ = VirtualTangleDiagram.mk _ _ _ _
  congr 1
  exact proof_irrel_heq _ _

/-- A crossing of the given sign in a disc, slot `j` joined to end `j`. -/
abbrev oneCrossing (p : Bool) : VirtualTangleDiagram 4 :=
  (radial 4).orientedTangleCode (fun _ => p) (crossingString (fun _ : Fin 1 => p) 0)
    (by revert p; decide)

/-- An oriented code is its arc diagram with crossings in the holes. -/
theorem fill_oneCrossing_isIso {ε : Fin c → Bool} {t : Fin n → Bool}
    (D : ArcCode (fun _ : Fin c => 4) n) (hD : D.IsDirected (crossingString ε) t) :
    (D.orientedFill hD (fun i => oneCrossing (ε i)) fun _ => rfl).IsIso
      (D.orientedTangleCode ε t hD) := by
  refine ⟨?_, rfl, oneCrossingEquiv c, fun p => rfl, D.fill_oneCrossing_edge⟩
  show _ + ∑ _i : Fin c, (radial 4).numFreeCircles +
    (D.loops fun _ : Fin c => oneCrossingCode.edge).card = _
  rw [D.oneCrossing_loops]
  simp [radial]
  rfl

end Canon.ArcCode
