import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Cycle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.InverseMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MirrorThirdMoveValues

/-!
# Values of the formal maps of steps at canonical colourings

Each step of a movie carries the points outside its support along. A formal map of a step has value
zero between canonical colourings unless they agree at the points carried along, and then a unit.
So between colour cycles of canonical colourings that a step keeps its pairing is a unit.

## Main definitions

* `MovieStep.KeepsColours`: the colourings before and after agree where the step carries points.

## Main results

* `MovieStep.IsFormalStepMap.keepsColours`, `MovieStep.IsFormalStepMap.isUnit_colourEntry`,
  `MovieStep.IsFormalStepMap.isUnit_colourPairing`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- The colours before and after a Reidemeister move agree off its disc. -/
def ReidemeisterMove.KeepsColours (m : ReidemeisterMove D D') (k : PointColouring D)
    (k' : PointColouring D') : Prop :=
  match m with
  | .one M => ∀ p, k' (M.curlPoint p) = k p
  | .two M => M.AgreesOffBigon k k'
  | .three M => M.AgreesOffTriangle k k'
  | .mirrorThree M => M.AgreesOffTriangle (k ∘ mirrorPoint D) (k' ∘ mirrorPoint D')

/-- The colours before and after a step agree at the points that it carries along. -/
def MovieStep.KeepsColours : ∀ {D D' : LinkDiagram}, MovieStep D D' → PointColouring D →
    PointColouring D' → Prop
  | _, _, .relabel M, k, k' => ∀ p, k' (M.point p) = k p
  | _, _, .move m, k, k' => m.KeepsColours k k'
  | _, _, .unmove m, k, k' => m.KeepsColours k' k
  | _, _, .birth D, k, k' => ∀ p, k' (keptPoint D p) = k p
  | _, _, .death D, k, k' => ∀ p, k (keptPoint D p) = k' p
  | _, _, .saddle _ band, k, k' => ∀ p q, (q = band.point p ∨
      ((p = band.ends.1 ∨ p = band.ends.2) ∧ (q = band.newEnds.1 ∨ q = band.newEnds.2))) →
        k' q = k p

variable {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar} {r : ℤ}
  {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
  {k' : PointColouring D'}

theorem ReidemeisterMove.IsFormalMoveMap.keepsColours {m : ReidemeisterMove D D'}
    {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (hφ : m.IsFormalMoveMap ℤ hD hD' φ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k')
    (h : colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0) : m.KeepsColours k k' := by
  cases m with
  | one M =>
    exact fun p => M.colour_eq_of_formalEntry hk.toIsColoured hk'.toIsColoured
      (fun e => h ((congrArg _ (hφ r B B')).trans e)) p
  | two M =>
    exact M.agreesOffBigon_of_formalEntry hk hk' fun e => h ((congrArg _ (hφ r B B')).trans e)
  | three M => exact M.colour_eq_of_chainEntry hφ hk hk' h
  | mirrorThree M => exact M.colour_eq_of_mirrorMove hφ hk hk' h

theorem ReidemeisterMove.IsFormalMoveMap.isUnit_colourEntry {m : ReidemeisterMove D D'}
    {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
    (hφ : m.IsFormalMoveMap ℤ hD hD' φ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') (h : m.KeepsColours k k') :
    IsUnit (colourEntry k k' (chainEntry ℤ hD hD' φ r B B')) := by
  cases m with
  | one M =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (M.isUnit_colourEntry_formalEntry hk hk' h)
  | two M =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (ReidemeisterTwoData.AgreesOffBigon.isUnit_colourEntry_formalEntry h hk hk')
  | three M => exact M.isUnit_colourEntry_chainEntry hφ hk hk' h
  | mirrorThree M => exact M.isUnit_colourEntry_mirrorMove hφ hk hk' h

theorem ReidemeisterMove.IsFormalInverseMoveMap.keepsColours {m : ReidemeisterMove D D'}
    {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
    (hψ : m.IsFormalInverseMoveMap ℤ hD hD' ψ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k')
    (h : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) : m.KeepsColours k k' := by
  cases m with
  | one M => exact M.colour_eq_of_inverse hψ hk hk' h
  | two M => exact M.colour_eq_of_inverse hψ hk hk' h
  | three M => exact M.colour_eq_of_inverse hψ hk hk' h
  | mirrorThree M => exact M.colour_eq_of_mirrorInverse hψ hk hk' h

theorem ReidemeisterMove.IsFormalInverseMoveMap.isUnit_colourEntry {m : ReidemeisterMove D D'}
    {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
    (hψ : m.IsFormalInverseMoveMap ℤ hD hD' ψ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') (h : m.KeepsColours k k') :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  cases m with
  | one M => exact M.isUnit_colourEntry_inverse hψ hk hk' h
  | two M => exact M.isUnit_colourEntry_inverse hψ hk hk' h
  | three M => exact M.isUnit_colourEntry_inverse hψ hk hk' h
  | mirrorThree M => exact M.isUnit_colourEntry_mirrorInverse hψ hk hk' h

namespace MovieStep.IsFormalStepMap

variable {s : MovieStep D D'}
  {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}

/-- A map of a step has value zero unless the colours agree at the points carried along. -/
theorem keepsColours (hφ : s.IsFormalStepMap ℤ hD hD' φ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k')
    (h : colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0) : s.KeepsColours k k' := by
  cases s with
  | relabel M =>
    exact fun p => colour_eq_of_relabelEntry M hk.toIsColoured hk'.toIsColoured
      (fun e => h ((congrArg _ (hφ r B B')).trans e)) p
  | move m => exact ReidemeisterMove.IsFormalMoveMap.keepsColours hφ hk hk' h
  | unmove m => exact ReidemeisterMove.IsFormalInverseMoveMap.keepsColours hφ hk' hk h
  | birth =>
    exact fun p => colour_eq_of_birthEntry hk.toIsColoured hk'.toIsColoured
      (fun e => h ((congrArg _ (hφ r B B')).trans e)) p
  | death =>
    exact fun p => colour_eq_of_deathEntry hk'.toIsColoured hk.toIsColoured
      (fun e => h ((congrArg _ (hφ r B B')).trans e)) p
  | saddle _ band =>
    exact fun p q hpq => colour_eq_of_saddleEntry band hk.toIsColoured hk'.toIsColoured
      (fun e => h ((congrArg _ (hφ r B B')).trans e)) hpq

/-- Where they agree a map of a step has a unit as value. -/
theorem isUnit_colourEntry (hφ : s.IsFormalStepMap ℤ hD hD' φ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') (h : s.KeepsColours k k') :
    IsUnit (colourEntry k k' (chainEntry ℤ hD hD' φ r B B')) := by
  cases s with
  | relabel M =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (isUnit_colourEntry_relabelEntry M hk hk' h)
  | move m => exact ReidemeisterMove.IsFormalMoveMap.isUnit_colourEntry hφ hk hk' h
  | unmove m => exact ReidemeisterMove.IsFormalInverseMoveMap.isUnit_colourEntry hφ hk' hk h
  | birth =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (isUnit_colourEntry_birthEntry hk hk' h)
  | death =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (isUnit_colourEntry_deathEntry hk' hk h)
  | saddle _ band =>
    exact (congrArg (fun x => IsUnit (colourEntry k k' x)) (hφ r B B')).mpr
      (isUnit_colourEntry_saddleEntry band hk hk' (fun p => h p _ (.inl rfl))
        fun p q hp hq => h p q (.inr ⟨hp, hq⟩))

/-- Between colour cycles of canonical colourings that a step keeps, the pairing is a unit. -/
theorem isUnit_colourPairing {B : (ofLinkDiagram D).Layer 0} {B' : (ofLinkDiagram D').Layer 0}
    (hφ : s.IsFormalStepMap ℤ hD hD' φ) (hk : IsCanonicalColour D B.1 k)
    (hk' : IsCanonicalColour D' B'.1 k') (h : s.KeepsColours k k') :
    IsUnit (colourPairing (hk.colourCycle hD) (hk'.colourCycle hD') φ) :=
  (hk.colourPairing_eq hk' φ).symm ▸ isUnit_colourEntry hφ hk hk' h

end MovieStep.IsFormalStepMap

end Canon.LinkHomology
