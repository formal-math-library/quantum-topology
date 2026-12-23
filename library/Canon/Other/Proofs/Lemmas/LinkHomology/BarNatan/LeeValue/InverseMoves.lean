import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Inverse
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.SecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseEquivalence

/-!
# Values of the inverses of first and second moves at canonical colourings

A formal map of the inverse of a first or second move is a homotopy inverse of one of the move, so
it too has value zero unless the colours agree, and then a unit.

## Main results

* `ReidemeisterOneData.colour_eq_of_inverse`, `ReidemeisterOneData.isUnit_colourEntry_inverse`;
* `ReidemeisterTwoData.AgreesOffBigon`, `ReidemeisterTwoData.colour_eq_of_inverse`,
  `ReidemeisterTwoData.isUnit_colourEntry_inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD} {r : ℤ}
  {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
  {k' : PointColouring D'}

namespace ReidemeisterOneData

variable (M : ReidemeisterOneData D D')
  (hψ : (ReidemeisterMove.one M).IsFormalInverseMoveMap ℤ hD hD' ψ)
  (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include hψ hk hk'

theorem colour_eq_of_inverse (h : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) (p) :
    k' (M.curlPoint p) = k p := by
  obtain ⟨⟨φ, hφ, -⟩, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  obtain ⟨h₂⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_one hφ hψ
  exact colour_rel_of_inverse h₁ h₂ (A := fun k k' => ∀ p, k' (M.curlPoint p) = k p)
    (fun {B B' _ _} hk hk' hne => M.colour_eq_of_formalEntry hk.toIsColoured hk'.toIsColoured
      (fun e => hne ((congrArg _ (hφ r B B')).trans e)))
    (fun {B B' _ _} hk hk' e => (congrArg (fun x => IsUnit (colourEntry _ _ x)) (hφ r B B')).mpr <|
      M.isUnit_colourEntry_formalEntry hk hk' e)
    (fun _ _ e e' => funext fun p => (e p).symm.trans (e' p)) hk hk' h p

theorem isUnit_colourEntry_inverse (e : ∀ p, k' (M.curlPoint p) = k p) :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  obtain ⟨⟨φ, hφ, -⟩, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  exact LinkHomology.isUnit_colourEntry_inverse h₁
    (A := fun k k' => ∀ p, k' (M.curlPoint p) = k p)
    (fun {B B' _ _} hk hk' hne => M.colour_eq_of_formalEntry hk.toIsColoured hk'.toIsColoured
      (fun e => hne ((congrArg _ (hφ r B B')).trans e)))
    (fun hk hl e e' => M.colour_unique hD' hk hl fun p => (e p).trans (e' p).symm) hk hk' e

end ReidemeisterOneData

namespace ReidemeisterTwoData

variable (M : ReidemeisterTwoData D D')

/-- The colours agree off the bigon, at the circles of the straight resolution. -/
def AgreesOffBigon (k : PointColouring D) (k' : PointColouring D') : Prop :=
  ∀ S, IsColoured D S k → ∀ p q, ¬ M.IsInnerPoint q →
    markedCircle (M.identify p) (M.liftState S) = markedCircle q (M.liftState S) → k' q = k p

variable {M}

theorem AgreesOffBigon.hold (h : M.AgreesOffBigon k k') {S : Finset (Fin D.numCrossings)}
    (hS : IsColoured D S k) (x) : k' (inl (M.old x.1, x.2)) = k (inl x) :=
  h S hS (inl x) _ (fun ⟨_, hy, hy'⟩ => M.not_isInner_old x.1 x.2 (inl_injective hy ▸ hy')) rfl

theorem AgreesOffBigon.hfree (h : M.AgreesOffBigon k k') {S : Finset (Fin D.numCrossings)}
    (hS : IsColoured D S k) (i) :
    ∃ q, ¬ M.IsInnerPoint q ∧ markedCircle (M.freeCircle i) (M.liftState S) =
      markedCircle q (M.liftState S) ∧ k' q = k (inr i) := by
  obtain ⟨q, hq, hc⟩ := M.exists_not_inner_of_mem (M.freeCircle i)
  exact ⟨q, hq, (hc _ (M.crossingB_mem_liftState S)).symm,
    h S hS (inr i) q hq (hc _ (M.crossingB_mem_liftState S)).symm⟩

theorem AgreesOffBigon.eq_right (h : M.AgreesOffBigon k k') {l' : PointColouring D'}
    (h' : M.AgreesOffBigon k l') {S : Finset (Fin D.numCrossings)} (hS : IsColoured D S k)
    {C C' : Finset (Fin D'.numCrossings)} (hk' : IsCanonicalColour D' C k')
    (hl' : IsCanonicalColour D' C' l') : k' = l' :=
  M.colour_unique hk' hl' fun q hq => by
    obtain ⟨p, hp⟩ := M.exists_identify_state S q
    rw [h S hS p q hq hp.symm, h' S hS p q hq hp.symm]

theorem AgreesOffBigon.eq_left (h : M.AgreesOffBigon k k') {l : PointColouring D}
    (h' : M.AgreesOffBigon l k') {S S' : Finset (Fin D.numCrossings)} (hS : IsColoured D S k)
    (hS' : IsColoured D S' l) : k = l := by
  funext p
  obtain ⟨q, hq, hc⟩ := M.exists_not_inner_of_mem (M.identify p)
  rw [← h S hS p q hq (hc _ (M.crossingB_mem_liftState S)).symm,
    ← h' S' hS' p q hq (hc _ (M.crossingB_mem_liftState S')).symm]

theorem agreesOffBigon_of_formalEntry {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (hk : IsCanonicalColour D B k)
    (hk' : IsCanonicalColour D' B' k')
    (h : colourEntry k k' (M.formalEntry ℤ hD hD' B B') ≠ 0) : M.AgreesOffBigon k k' :=
  fun _ hS _ _ hq hpq => M.colour_eq_of_formalEntry hk.toIsColoured hk'.toIsColoured h hq
    (hk.eq_of_isColoured hS ▸ hpq)

theorem AgreesOffBigon.isUnit_colourEntry_formalEntry (h : M.AgreesOffBigon k k')
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k') :
    IsUnit (colourEntry k k' (M.formalEntry ℤ hD hD' B B')) :=
  M.isUnit_colourEntry_formalEntry hk hk' (h.hold hk.toIsColoured) (h.hfree hk.toIsColoured)

variable (M) (hψ : (ReidemeisterMove.two M).IsFormalInverseMoveMap ℤ hD hD' ψ)
  (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include hψ hk hk'

theorem colour_eq_of_inverse (h : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) :
    M.AgreesOffBigon k k' := by
  obtain ⟨⟨φ, hφ, -⟩, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  obtain ⟨h₂⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_two hφ hψ
  exact colour_rel_of_inverse h₁ h₂ (A := M.AgreesOffBigon)
    (fun {B B' _ _} hk hk' hne => agreesOffBigon_of_formalEntry hk hk'
      (fun e => hne ((congrArg _ (hφ r B B')).trans e)))
    (fun {B B' _ _} hk hk' e => (congrArg (fun x => IsUnit (colourEntry _ _ x)) (hφ r B B')).mpr <|
      e.isUnit_colourEntry_formalEntry hk hk')
    (fun hk hl e e' => e.eq_left e' hk.toIsColoured hl.toIsColoured) hk hk' h

theorem isUnit_colourEntry_inverse (e : M.AgreesOffBigon k k') :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  obtain ⟨⟨φ, hφ, -⟩, -⟩ := M.exists_isFormalMoveMap ℤ hD hD'
  obtain ⟨h₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp hφ hψ
  refine LinkHomology.isUnit_colourEntry_inverse h₁ (A := fun l l' =>
      M.AgreesOffBigon l l' ∧ ∃ S, IsColoured D S l)
    (fun {B B' _ _} hl hl' hne => ⟨agreesOffBigon_of_formalEntry hl hl'
      (fun e => hne ((congrArg _ (hφ r B B')).trans e)), ⟨_, hl.toIsColoured⟩⟩)
    (fun hl hl' e e' => ?_) hk hk' ⟨e, _, hk.toIsColoured⟩
  obtain ⟨e, S, hS⟩ := e
  exact e.eq_right e'.1 hS hl hl'

end ReidemeisterTwoData

end Canon.LinkHomology
