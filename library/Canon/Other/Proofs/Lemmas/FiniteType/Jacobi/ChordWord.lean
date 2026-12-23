import Canon.Other.Proofs.FiniteType.ChordAlgebra
import Canon.Other.Proofs.FiniteType.ChordClosure
import Canon.Other.Proofs.FiniteType.Jacobi.ChordInclusion
import Canon.Other.Proofs.FiniteType.Jacobi.ConnectedSum

/-!
# Chord words, closing, stacking and connected sum

Diagrams of chords are recognised by the names of the chords at their ends. Reading chord diagrams
as closed Jacobi diagrams takes closing to closing, stacking to stacking and connected sum to
connected sum.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {X : Skeleton} {α β : Type*} [DecidableEq α] [DecidableEq β]

namespace ChordWord

/-- The name of the chord at an end, read off a family of words and the numbers of the end. -/
def valLabel (w : X.Component → List α) : (ℕ × Fin 3) ⊕ (X.Component × ℕ) ⊕ ℕ → Option α :=
  Sum.elim (fun _ => none) (Sum.elim (fun q => (w q.1)[q.2]?) fun _ => none)

omit [DecidableEq α] in
theorem wordLabel_eq_valLabel (w : X.Component → List α) {v : ℕ} {k : X.Component → ℕ}
    (a : End v k 0) : wordLabel w a = valLabel w (endVal a) := by
  rcases a with a | a | a
  · rfl
  · rfl
  · exact a.elim0

/-- A diagram without internal vertices whose edges join the places of equal names in a chord word
is the diagram of that word. -/
theorem nonempty_iso_toJacobiDiagram (w : ChordWord X α) (D : JacobiDiagram X Empty)
    (hv : D.numVertices = 0) (hk : D.numPoints = fun c => (w.word c).length)
    (h : ∀ a, valLabel w.word (endVal (D.mate a)) = valLabel w.word (endVal a)) :
    Nonempty (D.Iso w.toJacobiDiagram) := by
  have : IsEmpty (Fin D.numVertices) := by rw [hv]; infer_instance
  have : IsEmpty (Fin D.numLegs) := ⟨fun j => (D.colour j).elim⟩
  let σ : Fin D.numVertices ≃ Fin w.toJacobiDiagram.numVertices := finCongr hv
  let τ : Fin D.numLegs ≃ Fin w.toJacobiDiagram.numLegs := finCongr D.numLegs_eq_zero
  refine JacobiDiagram.nonempty_iso_of_labelling w.isEdgeLabelling_toJacobiDiagram σ (fun _ => 0)
    hk (fun _ => 1) X.isRenumbering_one τ (fun j => isEmptyElim j) fun a => ?_
  have key : ∀ b : D.Ends, wordLabel w.word (relabelEnd σ (fun _ => (0 : Fin 3)) hk
      (fun c => ⇑(1 : Equiv.Perm (Fin (D.numPoints c)))) τ b : w.toJacobiDiagram.Ends) =
      valLabel w.word (endVal b) := by
    rintro (⟨u, i⟩ | q | j)
    · exact isEmptyElim u
    · rfl
    · exact isEmptyElim j
  rw [key, key, h]

theorem valLabel_mate (w : ChordWord X α) (a : w.toJacobiDiagram.Ends) :
    valLabel w.word (endVal (w.toJacobiDiagram.mate a)) = valLabel w.word (endVal a) :=
  (wordLabel_eq_valLabel w.word _).symm.trans
    ((w.isEdgeLabelling_toJacobiDiagram.1 a).trans (wordLabel_eq_valLabel w.word a))

theorem nonempty_iso_mapSkeleton_closeUp (w : ChordWord Skeleton.interval α) :
    Nonempty ((w.toJacobiDiagram.mapSkeleton intervalToCircle).Iso w.closeUp.toJacobiDiagram) := by
  refine w.closeUp.nonempty_iso_toJacobiDiagram _ rfl (funext fun c => ?_) fun a => ?_
  · rcases c with c | c
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      rfl
    · exact c.elim0
  · obtain ⟨b, rfl⟩ := (Function.bijective_id.sumMap
      (mapSkeletonEnd_bijective w.toJacobiDiagram.numPoints intervalToCircle)).2 a
    have key : ∀ b : w.toJacobiDiagram.Ends, valLabel w.closeUp.word (endVal
        (Sum.map id (mapSkeletonEnd w.toJacobiDiagram.numPoints intervalToCircle) b :
          (w.toJacobiDiagram.mapSkeleton intervalToCircle).Ends)) =
        valLabel w.word (endVal b) := by
      rintro (⟨u, i⟩ | ⟨c | c, p⟩ | j)
      · exact u.elim0
      · exact c.elim0
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        rfl
      · exact j.elim0
    exact ((congrArg (fun x => valLabel w.closeUp.word (endVal x))
      (w.toJacobiDiagram.mate_mapSkeleton intervalToCircle b)).trans (key _)).trans
        ((w.valLabel_mate b).trans (key b).symm)

theorem nonempty_iso_stack_toJacobiDiagram {m : ℕ} (w : ChordWord (Skeleton.strands m) α)
    (w' : ChordWord (Skeleton.strands m) β) :
    Nonempty ((w.toJacobiDiagram.stack w'.toJacobiDiagram).Iso (w.stack w').toJacobiDiagram) := by
  refine (w.stack w').nonempty_iso_toJacobiDiagram _ rfl (funext fun c => ?_) fun a => ?_
  · show (w'.word c).length + (w.word c).length = _
    simp [ChordWord.stack]
  · obtain ⟨e, rfl⟩ := (w.toJacobiDiagram.stackEnd_bijective w'.toJacobiDiagram).2 a
    let L : w.toJacobiDiagram.Ends ⊕ w'.toJacobiDiagram.Ends → Option (α ⊕ β) :=
      Sum.elim (fun b => (valLabel w.word (endVal b)).map .inl)
        fun b => (valLabel w'.word (endVal b)).map .inr
    have key : ∀ e, valLabel (w.stack w').word (endVal
        (w.toJacobiDiagram.stackEnd w'.toJacobiDiagram e :
          (w.toJacobiDiagram.stack w'.toJacobiDiagram).Ends)) = L e := by
      rintro ((⟨u, i⟩ | ⟨c, p⟩ | j) | (⟨u, i⟩ | ⟨c, p⟩ | j))
      · exact u.elim0
      · show ((w'.word c).map Sum.inr ++ (w.word c).map Sum.inl)[(w'.word c).length + (p : ℕ)]? =
          Option.map Sum.inl (w.word c)[(p : ℕ)]?
        rw [List.getElem?_append_right (by simp)]
        simp
      · exact j.elim0
      · exact u.elim0
      · show ((w'.word c).map Sum.inr ++ (w.word c).map Sum.inl)[(p : ℕ)]? =
          Option.map Sum.inr (w'.word c)[(p : ℕ)]?
        have hp : (p : ℕ) < ((w'.word c).map (Sum.inr : β → α ⊕ β)).length := by
          rw [List.length_map]; exact p.isLt
        rw [List.getElem?_append_left hp]
        simp
      · exact j.elim0
    refine ((congrArg (fun x => valLabel (w.stack w').word (endVal x))
      (w.toJacobiDiagram.mate_stack w'.toJacobiDiagram e)).trans (key _)).trans
        (Eq.trans ?_ (key e).symm)
    rcases e with b | b
    · exact congrArg (Option.map Sum.inl) (w.valLabel_mate b)
    · exact congrArg (Option.map Sum.inr) (w'.valLabel_mate b)

end ChordWord

namespace FramedChordSpace

variable {R : Type*} [CommRing R]

theorem toClosedJacobiSpace_mk {n : ℕ} (w : ChordWord X (Fin n)) :
    toClosedJacobiSpace R (ofDiagram R (ChordDiagram.mk w)) = cls R w.toJacobiDiagram :=
  (lift_ofDiagram _ _ _).trans (ChordDiagram.toClosedJacobiSpace_mk w)

/-- Reading chord diagrams as Jacobi diagrams takes stacking to the product. -/
theorem toClosedJacobiSpace_stack {m i j : ℕ} (a : FramedChordSpace R (Skeleton.strands m) i)
    (b : FramedChordSpace R (Skeleton.strands m) j) :
    toClosedJacobiSpace R (stack a b) = toClosedJacobiSpace R a * toClosedJacobiSpace R b := by
  refine LinearMap.congr_fun₂
    (f := (stack (R := R) (m := m) (i := i) (j := j)).compr₂ (toClosedJacobiSpace R))
    (g := stackProduct.compl₁₂ (toClosedJacobiSpace R) (toClosedJacobiSpace R))
    (linearMap_ext fun D => linearMap_ext fun D' => ?_) a b
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := ChordDiagram.mk_surjective D'
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, stack_ofDiagram,
    ChordDiagram.stack_mk, toClosedJacobiSpace_mk]
  rw [cls_of w.hasNoClosedComponent_toJacobiDiagram, cls_of w'.hasNoClosedComponent_toJacobiDiagram,
    stackProduct_mk, ← cls_of]
  refine (toClosedJacobiSpace_mk _).trans ?_
  have h := cls_eq_of_iso (R := R) (Classical.choice (w.nonempty_iso_stack_toJacobiDiagram w'))
  refine Eq.trans ?_ h.symm
  exact (cls_eq_of_iso (Classical.choice (ChordWord.Equivalent.nonempty_iso
    ⟨Fintype.equivFinOfCardEq (by simp), fun c => .refl _⟩))).symm

/-- Chord diagrams without chords are the bare strands. -/
theorem toClosedJacobiSpace_one {m : ℕ} :
    toClosedJacobiSpace R (one : FramedChordSpace R (Skeleton.strands m) 0) = 1 := by
  rw [one, ChordDiagram.empty, toClosedJacobiSpace_mk,
    JacobiSpace.cls_of (ChordWord.empty _).hasNoClosedComponent_toJacobiDiagram]
  refine JacobiModule.mk_eq_of_iso _ JacobiSpace.hasNoClosedComponent_bare
    { vertexEquiv := Equiv.refl (Fin 0)
      rotation := fun w => Fin.elim0 w
      numPoints_eq := rfl
      pointPerm := fun _ => 1
      isRenumbering := Skeleton.isRenumbering_one _
      legEquiv := Equiv.refl (Fin 0)
      colour_comp := fun j => Fin.elim0 j
      mate_comm := ?_ }
  rintro (⟨w, i⟩ | ⟨c, p⟩ | j)
  · exact Fin.elim0 w
  · exact Fin.elim0 p
  · exact Fin.elim0 j

variable [Invertible (2 : R)]

/-- Reading chord diagrams as Jacobi diagrams takes closing to closing. -/
theorem toClosedJacobiSpace_closeUpEquiv {n : ℕ} (a : FramedChordSpace R Skeleton.interval n) :
    toClosedJacobiSpace R (closeUpEquiv a) = closingEquiv R (toClosedJacobiSpace R a) := by
  refine LinearMap.congr_fun (f := toClosedJacobiSpace R ∘ₗ (closeUpEquiv (R := R)).toLinearMap)
    (g := (closingEquiv R).toLinearMap ∘ₗ toClosedJacobiSpace R) (linearMap_ext fun D => ?_) a
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, closeUpEquiv_ofDiagram,
    ChordDiagram.closeUp_mk, toClosedJacobiSpace_mk]
  rw [cls_of w.hasNoClosedComponent_toJacobiDiagram, closingEquiv_mk]
  exact (cls_eq_of_iso (Classical.choice w.nonempty_iso_mapSkeleton_closeUp)).symm

/-- Reading chord diagrams as Jacobi diagrams takes connected sum to connected sum. -/
theorem toClosedJacobiSpace_connectSum {i j : ℕ} (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    toClosedJacobiSpace R (connectSum a b) =
      Canon.FiniteType.connectedSum R (toClosedJacobiSpace R a) (toClosedJacobiSpace R b) := by
  obtain ⟨a, rfl⟩ := closeUpEquiv.surjective a
  obtain ⟨b, rfl⟩ := closeUpEquiv.surjective b
  rw [toClosedJacobiSpace_closeUpEquiv, toClosedJacobiSpace_closeUpEquiv,
    connectedSum_closingEquiv, ← toClosedJacobiSpace_stack, ← toClosedJacobiSpace_closeUpEquiv]
  congr 1
  simp [connectSum]

end FramedChordSpace

end Canon.FiniteType
