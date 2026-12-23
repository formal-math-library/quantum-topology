/-
The theory of circles of the signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.GuardedExchanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TurnComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TurnExchanges

/-!
# The theory of circles with signs

The signed groups of the paths of two families of circles on a surface form a theory of circles for
the flavour hat: their identifications, the changes of lower and upper circles and the exchanges of
upper circles have all properties from which the naturality of Floer homology follows.  The signs
are twisted by any map from the surface to the circle.

## Main definitions

* `RefinedNotions.SignedNaturality.circleMaps`: the groups and their morphisms.
* `RefinedNotions.SignedNaturality.circleTheory`: the theory.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (W : C(E.Surface, Circle)) (m : Fin E.k)

section Four

variable {S : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
  {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
  {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d}
  {hbc : CurveFamily.Crosses b c} {hbd : CurveFamily.Crosses b d} {hcd : CurveFamily.Crosses c d}
  {Z : MarkedSurface E.Surface}

/-- Two changes of the upper circles of four families. -/
theorem circleUpperHom_comp_of_isSided (h : IsSided m .hat S ![a, b, c, d] {0} {1, 2, 3})
    (h₁ : IsSided m .hat S ![a, b, c] {0} {1, 2}) (h₂ : IsSided m .hat S ![a, c, d] {0} {1, 2})
    (h₃ : IsSided m .hat S ![a, b, d] {0} {1, 2}) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S ha hd had Z) :
    circleUpperHom W m h₁ r q ≫ circleUpperHom W m h₂ q t = circleUpperHom W m h₃ r t :=
  circleUpperHom_comp W m h.choose h.choose_spec (i := 0) (j := 1) (l := 2) (o := 3) (by simp)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h₁ h₂ h₃ r q t

/-- Two changes of the lower circles of four families. -/
theorem circleLowerHom_comp_of_isSided (h : IsSided m .hat S ![a, b, c, d] {0, 1, 2} {3})
    (h₁ : IsSided m .hat S ![b, c, d] {0, 1} {2}) (h₂ : IsSided m .hat S ![a, b, d] {0, 1} {2})
    (h₃ : IsSided m .hat S ![a, c, d] {0, 1} {2}) (r : CirclePath S hc hd hcd Z)
    (q : CirclePath S hb hd hbd Z) (t : CirclePath S ha hd had Z) :
    circleLowerHom W m h₁ r q ≫ circleLowerHom W m h₂ q t = circleLowerHom W m h₃ r t :=
  circleLowerHom_comp W m h.choose h.choose_spec (i := 0) (j := 1) (l := 2) (o := 3) (by simp)
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h₁ h₂ h₃ r q t

/-- A change of the lower and a change of the upper circles of four families. -/
theorem circleLowerHom_comp_circleUpperHom_of_isSided
    (h : IsSided m .hat S ![a, b, c, d] {0, 1} {2, 3})
    (h₁ : IsSided m .hat S ![a, b, c] {0, 1} {2}) (h₂ : IsSided m .hat S ![a, c, d] {0} {1, 2})
    (h₃ : IsSided m .hat S ![b, c, d] {0} {1, 2}) (h₄ : IsSided m .hat S ![a, b, d] {0, 1} {2})
    (r : CirclePath S hb hc hbc Z) (q : CirclePath S ha hc hac Z) (q' : CirclePath S hb hd hbd Z)
    (t : CirclePath S ha hd had Z) :
    circleLowerHom W m h₁ r q ≫ circleUpperHom W m h₂ q t =
      circleUpperHom W m h₃ r q' ≫ circleLowerHom W m h₄ q' t :=
  circleLowerHom_comp_circleUpperHom W m h.choose h.choose_spec (i := 0) (j := 1) (l := 2)
    (o := 3) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ h₃ h₄ r q q' t

variable {S' : TupleSystem E}

/-- A change of the first upper circles and an exchange of four families. -/
theorem circleUpperHom_comp_circleTurnHom_of_areTurned
    (h : AreTurned W m S S' ![a, b, d, c] ![0, 1, 2, 1])
    (h₁ : IsSided m .hat S ![a, b, c] {0} {1, 2}) (h₂ : AreTurned W m S S' ![a, c, d] ![0, 1, 2])
    (h₃ : AreTurned W m S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    circleUpperHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t :=
  circleUpperHom_comp_circleTurnHom h (i := 0) (j := 1) (j' := 3) (l := 2) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁ h₂ h₃ r q t

/-- An exchange and a change of the second upper circles of four families. -/
theorem circleTurnHom_comp_circleUpperHom_of_areTurned
    (h : AreTurned W m S S' ![a, b, c, d] ![0, 1, 2, 2])
    (h₁ : AreTurned W m S S' ![a, b, c] ![0, 1, 2]) (h₂ : IsSided m .hat S' ![a, c, d] {0} {1, 2})
    (h₃ : AreTurned W m S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    circleTurnHom W m h₁ r q ≫ circleUpperHom W m h₂ q t = circleTurnHom W m h₃ r t :=
  circleTurnHom_comp_circleUpperHom h (i := 0) (j := 1) (l := 2) (l' := 3) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁ h₂ h₃ r q t

/-- A change of the lower circles and an exchange of four families. -/
theorem circleLowerHom_comp_circleTurnHom_of_areTurned
    (h : AreTurned W m S S' ![b, c, d, a] ![0, 1, 2, 0])
    (h₁ : IsSided m .hat S ![a, b, c] {0, 1} {2}) (h₂ : AreTurned W m S S' ![a, c, d] ![0, 1, 2])
    (h₃ : AreTurned W m S S' ![b, c, d] ![0, 1, 2]) (h₄ : IsSided m .hat S' ![a, b, d] {0, 1} {2})
    (r : CirclePath S hb hc hbc Z) (q : CirclePath S ha hc hac Z) (q' : CirclePath S' hb hd hbd Z)
    (t : CirclePath S' ha hd had Z) :
    circleLowerHom W m h₁ r q ≫ circleTurnHom W m h₂ q t =
      circleTurnHom W m h₃ r q' ≫ circleLowerHom W m h₄ q' t :=
  circleLowerHom_comp_circleTurnHom h (i := 3) (i' := 0) (j := 1) (l := 2) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁ h₂ h₃ h₄ r q q' t

/-- Two exchanges of four families. -/
theorem circleTurnHom_comp_of_isDoubleExchange {S'' : TupleSystem E} {f : Flavour}
    (hf : AreFamilies E ![a, b, c, d])
    (H : IsDoubleExchange hf.multi m f {0} {1} {2} {3} fun i j =>
      {x | x.1 ∈ (![S, S, S', S''] : Fin 4 → TupleSystem E) j (![a, b, c, d] i) (![a, b, c, d] j)})
    (h : IsIntegralTriple m ![b, c, d] Z) (h₁ : AreTurned W m S S' ![a, b, c] ![0, 1, 2])
    (h₂ : AreTurned W m S' S'' ![a, c, d] ![0, 1, 2])
    (h₃ : AreTurned W m S S'' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hc hac Z) (t : CirclePath S'' ha hd had Z) :
    circleTurnHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = circleTurnHom W m h₃ r t :=
  circleTurnHom_comp_double hf (τ := ![S, S, S', S'']) H (i := 0) (j := 1) (l := 2) (o := 3) rfl
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h h₁ h₂ h₃ r
    q t

end Four

/-- The signed groups of the paths of two families of circles and their morphisms. -/
def circleMaps : CircleMaps .hat m SignedGroup where
  obj r := (circleComplex W m r).group
  transport hk hS hord := fun r q => circleTransport W m hk hS hord r q
  pathIso hk hS := fun r q => circlePathIso W m hk hS r q
  upperHom := circleUpperHom W m
  lowerHom := circleLowerHom W m
  Exchanged S S' _ c σ := ∀ W, AreTurned W m S S' c σ
  turnHom h := circleTurnHom W m (h W)
  TopTriple := IsIntegralTriple m

/-- **The theory of circles** of the signed groups. -/
def circleTheory : CircleTheory .hat m SignedGroup where
  toCircleMaps := circleMaps W m
  transport_trans := circleTransport_trans W m _
  transport_eq_pathIso := circleTransport_eq_pathIso W m _
  pathIso_comp_upperHom h := circlePathIso_comp_circleUpperHom W m h
  upperHom_comp_pathIso h := circleUpperHom_comp_circlePathIso W m h
  isIso_upperHom := isIso_circleUpperHom W m
  transport_comp_upperHom h := circleTransport_comp_circleUpperHom W m (h.of_minus .hat)
  pathIso_comp_lowerHom h := circlePathIso_comp_circleLowerHom W m h
  lowerHom_comp_pathIso h := circleLowerHom_comp_circlePathIso W m h
  isIso_lowerHom := isIso_circleLowerHom W m
  transport_comp_lowerHom h := circleTransport_comp_circleLowerHom W m (h.of_minus .hat)
  upperHom_comp := circleUpperHom_comp_of_isSided W m
  lowerHom_comp := circleLowerHom_comp_of_isSided W m
  lowerHom_comp_upperHom := circleLowerHom_comp_circleUpperHom_of_isSided W m
  exchanged_of h _ := h.areTurned
  transport_comp_turnHom h := circleTransport_comp_circleTurnHom W m (h W)
  upperHom_comp_turnHom h h₁ h₂ h₃ :=
    circleUpperHom_comp_circleTurnHom_of_areTurned W m (h W) h₁ (h₂ W) (h₃ W)
  turnHom_comp_upperHom h h₁ h₂ h₃ :=
    circleTurnHom_comp_circleUpperHom_of_areTurned W m (h W) (h₁ W) h₂ (h₃ W)
  lowerHom_comp_turnHom h h₁ h₂ h₃ :=
    circleLowerHom_comp_circleTurnHom_of_areTurned W m (h W) h₁ (h₂ W) (h₃ W)
  turnHom_eq_upperHom h := circleTurnHom_eq_circleUpperHom W m (h W)
  turnHom_comp hf H h h₁ h₂ h₃ :=
    circleTurnHom_comp_of_isDoubleExchange W m hf H h (h₁ W) (h₂ W) (h₃ W)
  hasTopTriple hk _ _ hd _ _ _ _ _ _ _ hx e :=
    have h := hx.hasTriple isKeptByHandles_hasIntegralTop isMadeByHandles_hasTopProduct e
      hk hd
    ⟨exists_isIntegralTriple_of_hasTriple h.1, exists_isIntegralTriple_of_hasTriple h.2⟩

end RefinedNotions.SignedNaturality
