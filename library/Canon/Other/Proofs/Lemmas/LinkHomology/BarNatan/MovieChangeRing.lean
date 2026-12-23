import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# Formal maps of movies with their coefficients changed

The entries asked of the formal maps of steps are signed surfaces, which a ring homomorphism
carries to themselves. So a formal map of a step, or of a movie, stays one after the coefficients
are changed.

## Main results

* `Canon.LinkHomology.Movie.IsFormalMovieMap.changeRing`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan CategoryTheory VirtualTangleDiagram

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {D D' D'' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {hD'' : (ofLinkDiagram D'').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The surface of some links stays itself. -/
theorem changeRing_pointSurface
    (Q : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (H : Finset (MarkedPoint D'.toUnorientedDiagram)) :
    (UndottedCob.changeRing f 0).map (pointSurface R hD hD' B B' Q H) =
      pointSurface S hD hD' B B' Q H :=
  UndottedCob.changeRing_map_ofCobordism f _ _

/-- The entry of some links stays itself. -/
theorem changeRing_linkEntry
    (l : Option (MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)) :
    (UndottedCob.changeRing f 0).map (linkEntry R hD hD' B B' l) = linkEntry S hD hD' B B' l := by
  cases l with
  | none => exact Functor.map_zero _ _ _
  | some Q => exact changeRing_pointSurface f Q ∅

/-- The transposed entry stays itself. -/
theorem changeRing_mirrorEntry
    (l : Option (MarkedPoint D'.mirror.toUnorientedDiagram →
      MarkedPoint D.mirror.toUnorientedDiagram → Prop)) :
    (UndottedCob.changeRing f 0).map (mirrorEntry R hD hD' B B' l) =
      mirrorEntry S hD hD' B B' l := by
  refine (UndottedCob.changeRing_map_smul f _ _).trans ?_
  exact congrArg₂ (· • ·) (by rw [map_pow, map_neg, map_one]) (changeRing_linkEntry f _)

/-- The entry of a first move stays itself. -/
theorem changeRing_formalEntry_one (M : ReidemeisterOneData D D') :
    (UndottedCob.changeRing f 0).map (M.formalEntry R hD hD' B B') =
      M.formalEntry S hD hD' B B' := by
  simp only [ReidemeisterOneData.formalEntry]
  split_ifs
  · exact ((UndottedCob.changeRing f 0).map_sub).trans
      (congrArg₂ (· - ·) (changeRing_pointSurface f _ _) (changeRing_pointSurface f _ _))
  · exact Functor.map_zero _ _ _
  · exact changeRing_pointSurface f _ _
  · exact Functor.map_zero _ _ _

/-- The entry of a second move stays itself. -/
theorem changeRing_formalEntry_two (M : ReidemeisterTwoData D D') :
    (UndottedCob.changeRing f 0).map (M.formalEntry R hD hD' B B') =
      M.formalEntry S hD hD' B B' := by
  simp only [ReidemeisterTwoData.formalEntry]
  split_ifs
  · exact changeRing_pointSurface f _ _
  · exact changeRing_pointSurface f _ _
  · exact Functor.map_zero _ _ _

/-- The entry back of a first move stays itself. -/
theorem changeRing_retractEntry_one (M : ReidemeisterOneData D D') :
    (UndottedCob.changeRing f 0).map (M.retractEntry R hD hD' B' B) =
      M.retractEntry S hD hD' B' B := by
  simp only [ReidemeisterOneData.retractEntry]
  split_ifs
  · exact changeRing_pointSurface f _ _
  · exact Functor.map_zero _ _ _
  · exact ((UndottedCob.changeRing f 0).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (((UndottedCob.changeRing f 0).map_sub).trans
        (congrArg₂ (· - ·) (changeRing_pointSurface f _ _) (changeRing_pointSurface f _ _)))
      (changeRing_pointSurface f _ _))
  · exact Functor.map_zero _ _ _

/-- The entry back of a second move stays itself. -/
theorem changeRing_retractEntry_two (M : ReidemeisterTwoData D D') :
    (UndottedCob.changeRing f 0).map (M.retractEntry R hD hD' B' B) =
      M.retractEntry S hD hD' B' B := by
  simp only [ReidemeisterTwoData.retractEntry]
  split_ifs
  · exact changeRing_pointSurface f _ _
  · exact ((UndottedCob.changeRing f 0).map_neg).trans
      (congrArg Neg.neg (changeRing_pointSurface f _ _))
  · exact Functor.map_zero _ _ _

/-- The entries of a chain map with changed coefficients. -/
theorem chainEntry_changeRingHom
    (φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD') (r : ℤ)
    (B : (ofLinkDiagram D).Layer r) (B' : (ofLinkDiagram D').Layer r) :
    chainEntry S hD hD' (changeRingHom f φ) r B B' =
      (UndottedCob.changeRing f 0).map (chainEntry R hD hD' φ r B B') :=
  changeRingHom_apply f φ r B B'

/-- A product with an entry, its coefficients changed. -/
theorem changeRing_entry_comp {B'' : Finset (Fin D''.numCrossings)}
    {x : StateHom R hD hD' B B'} {y : StateHom R hD' hD'' B' B''}
    {x' : StateHom S hD hD' B B'} {y' : StateHom S hD' hD'' B' B''}
    (hx : (UndottedCob.changeRing f 0).map x = x') (hy : (UndottedCob.changeRing f 0).map y = y') :
    (UndottedCob.changeRing f 0).map (x ≫ y) = x' ≫ y' :=
  ((UndottedCob.changeRing f 0).map_comp x y).trans (congrArg₂ (· ≫ ·) hx hy)

namespace ReidemeisterMove

/-- A map of a move stays one. -/
theorem IsFormalMoveMap.changeRing {m : ReidemeisterMove D D'} {φ : _}
    (h : m.IsFormalMoveMap R hD hD' φ) :
    m.IsFormalMoveMap S hD hD' (changeRingHom f φ) := by
  cases m with
  | one M =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
      ((congrArg _ (h r B B')).trans (changeRing_formalEntry_one f M))
  | two M =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
      ((congrArg _ (h r B B')).trans (changeRing_formalEntry_two f M))
  | three M =>
    exact fun r B B' hB => Eq.trans (Eq.trans (Finset.sum_congr rfl fun A _ =>
      (changeRing_entry_comp f (changeRing_linkEntry f _)
        (chainEntry_changeRingHom f φ r A B').symm).symm)
      ((UndottedCob.changeRing f 0).map_sum _ _).symm)
      ((congrArg _ (h r B B' hB)).trans (changeRing_linkEntry f _))
  | mirrorThree M =>
    exact fun r B J hJ => Eq.trans (Eq.trans (Finset.sum_congr rfl fun A _ =>
      (changeRing_entry_comp f (chainEntry_changeRingHom f φ r B A).symm
        (changeRing_mirrorEntry f _)).symm)
      ((UndottedCob.changeRing f 0).map_sum _ _).symm)
      ((congrArg _ (h r B J hJ)).trans (changeRing_mirrorEntry f _))

/-- A map of the inverse of a move stays one. -/
theorem IsFormalInverseMoveMap.changeRing {m : ReidemeisterMove D D'} {φ : _}
    (h : m.IsFormalInverseMoveMap R hD hD' φ) :
    m.IsFormalInverseMoveMap S hD hD' (changeRingHom f φ) := by
  cases m with
  | one M =>
    exact fun r B' B => (chainEntry_changeRingHom f φ r B' B).trans
      ((congrArg _ (h r B' B)).trans (changeRing_retractEntry_one f M))
  | two M =>
    exact fun r B' B => (chainEntry_changeRingHom f φ r B' B).trans
      ((congrArg _ (h r B' B)).trans (changeRing_retractEntry_two f M))
  | three M =>
    exact fun r B B₁ hB => Eq.trans (Eq.trans (Finset.sum_congr rfl fun A _ =>
      (changeRing_entry_comp f (changeRing_linkEntry f _)
        (chainEntry_changeRingHom f φ r A B₁).symm).symm)
      ((UndottedCob.changeRing f 0).map_sum _ _).symm)
      ((congrArg _ (h r B B₁ hB)).trans (changeRing_linkEntry f _))
  | mirrorThree M =>
    exact fun r B' J hJ => Eq.trans (Eq.trans (Finset.sum_congr rfl fun A _ =>
      (changeRing_entry_comp f (chainEntry_changeRingHom f φ r B' A).symm
        (changeRing_mirrorEntry f _)).symm)
      ((UndottedCob.changeRing f 0).map_sum _ _).symm)
      ((congrArg _ (h r B' J hJ)).trans (changeRing_mirrorEntry f _))

end ReidemeisterMove

/-- A map of a step stays one. -/
theorem MovieStep.IsFormalStepMap.changeRing {step : MovieStep D D'} {φ : _}
    (h : step.IsFormalStepMap R hD hD' φ) :
    step.IsFormalStepMap S hD hD' (changeRingHom f φ) := by
  cases step with
  | relabel M =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
        ((congrArg _ (h r B B')).trans (by
      unfold MovieStep.relabelEntry
      split_ifs
      · exact (UndottedCob.changeRing_map_smul f _ _).trans (congrArg₂ (· • ·)
          (by rw [map_pow, map_neg, map_one]) (changeRing_pointSurface f _ _))
      · exact Functor.map_zero _ _ _))
  | move m => exact ReidemeisterMove.IsFormalMoveMap.changeRing f h
  | unmove m => exact ReidemeisterMove.IsFormalInverseMoveMap.changeRing f h
  | birth =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
        ((congrArg _ (h r B B')).trans (by
      unfold MovieStep.birthEntry
      split_ifs
      exacts [changeRing_pointSurface f _ _, Functor.map_zero _ _ _]))
  | death =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
        ((congrArg _ (h r B B')).trans (by
      unfold MovieStep.deathEntry
      split_ifs
      exacts [changeRing_pointSurface f _ _, Functor.map_zero _ _ _]))
  | saddle _ band =>
    exact fun r B B' => (chainEntry_changeRingHom f φ r B B').trans
        ((congrArg _ (h r B B')).trans (by
      unfold MovieStep.saddleEntry
      split_ifs
      exacts [changeRing_pointSurface f _ _, Functor.map_zero _ _ _]))

namespace Movie

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {V : D.Drawing L}
  {V' : D'.Drawing L'}

/-- A formal map of a movie stays one. -/
theorem IsFormalMovieMap.changeRing {J : Movie T a V b V'} {φ : _}
    (h : J.IsFormalMovieMap R hD hD' φ) :
    J.IsFormalMovieMap S hD hD' (changeRingHom f φ) := by
  induction J with
  | nil =>
    simp only [IsFormalMovieMap] at h ⊢
    rw [h, changeRingHom_id]
  | cons init step _ _ _ ih =>
    simp only [IsFormalMovieMap] at h ⊢
    obtain ⟨hE, ψ, χ, hψ, hχ, rfl⟩ := h
    exact ⟨hE, changeRingHom f ψ, changeRingHom f χ, ih hψ, hχ.changeRing f,
      changeRingHom_comp f ψ χ⟩

end Movie

end Canon.LinkHomology

end
