/-
Kauffman skein modules of directed bands, whatever their contact with the boundary.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Skein.Kauffman

/-!
# Kauffman skein modules of directed bands

The Kauffman quadruples, the framing twists and the Kauffman skein modules of the systems of bands
of `Skein.Directed.IsRelLink`, whose rectangles may be tangent to the boundary in their ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Directed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- The relative framed links `Lp`, `Lm`, `L0`, `Li` in the region `N` of the oriented manifold
`W`, with the framed points `ξ`, form a Kauffman quadruple `(L₊, L₋, L₀, L∞)`: there is an
oriented coordinate ball `φ` of `W` whose image lies in the interior of `N`, such that the four
links coincide outside the image of the standard ball, and inside it they are the images of the
standard crossing, of the crossing with the other strand on top, of the `0`-smoothing and of the
`∞`-smoothing.  Moreover each of the two bands of either crossing is a piece cut across a band of
the link, an annulus or a rectangle, for some parametrisation of its bands: the crossing is a
crossing of the link and not of a side lobe of one of its bands. -/
def IsRelKauffmanQuadruple (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (Lp Lm L0 Li : Set W) : Prop :=
  IsRelLink I N ξ L0 ∧ IsRelLink I N ξ Li ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ Lp = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ Lm = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ oppositeOverStrip ∨ IsArcCrossStrip a φ oppositeOverStrip) ∧
      (IsCrossStrip b φ oppositeUnderStrip ∨ IsArcCrossStrip a φ oppositeUnderStrip)) ∧
    Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall) ∧
    L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp \ φ '' standardBall = Lm \ φ '' standardBall ∧
    Lp \ φ '' standardBall = L0 \ φ '' standardBall ∧
    Lp \ φ '' standardBall = Li \ φ '' standardBall

/-- The relative framed link `L'` is obtained from the relative framed link `L`, in the region
`N` of the oriented manifold `W` with the framed points `ξ`, by one positive twist of the
framing: there is an oriented coordinate ball `φ` of `W` whose image lies in the interior of `N`,
such that the two links coincide outside the image of the standard ball, inside it `L` is the
image of the flat strip and `L'` the image of the twisted strip, and the flat strip is a piece
cut across a band of `L`, an annulus or a rectangle, for some parametrisation of its bands. -/
def IsRelFramingTwist (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (L L' : Set W) : Prop :=
  IsRelLink I N ξ L' ∧
  ∃ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ ∧ φ '' standardBall ⊆ interior N ∧
    (∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b a ∧ L = bandSet b ∪ arcSet a ∧
      (IsCrossStrip b φ flatStrip ∨ IsArcCrossStrip a φ flatStrip)) ∧
    L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) ∧
    L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall) ∧
    L \ φ '' standardBall = L' \ φ '' standardBall

/-- The generators of the submodule of Kauffman skein relations in the free module on isotopy
classes of relative framed links: the elements `L₊ + L₋ - x (L₀ + L∞)` for Kauffman quadruples,
the elements `L⁽¹⁾ - a L` for a relative framed link `L` and the link `L⁽¹⁾` obtained from
it by a positive twist of the framing, and the elements `(a + a⁻¹ - x) ∅ - x T₁` for the empty
link `∅`, if it is a relative framed link, and a trivial framed knot `T₁`, the union of the empty
link with the image of the standard flat annulus in an oriented coordinate ball. -/
def relKauffmanRelators (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (R : Type*) [CommRing R] (a x : Rˣ) : Set (RelLinkClass I N ξ →₀ R) :=
  {r | ∃ Lp Lm L0 Li : RelLink I N ξ, IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 ∧
      r = Finsupp.single (Quot.mk _ Lp) 1 + Finsupp.single (Quot.mk _ Lm) 1 -
        (x : R) • (Finsupp.single (Quot.mk _ L0) 1 + Finsupp.single (Quot.mk _ Li) 1)} ∪
    ({r | ∃ L L' : RelLink I N ξ, IsRelFramingTwist o N ξ L.1 L'.1 ∧
      r = Finsupp.single (Quot.mk _ L') 1 - (a : R) • Finsupp.single (Quot.mk _ L) 1} ∪
    {r | ∃ L T : RelLink I N ξ, L.1 = ∅ ∧ IsRelTrivialUnion o N ξ L.1 T.1 ∧
      r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (Quot.mk _ L) 1 -
        (x : R) • Finsupp.single (Quot.mk _ T) 1})

/-- The relative Kauffman skein module of the region `N` of the oriented manifold `W` with the
framed points `ξ` on its boundary, over the commutative ring `R` at the units `a` and `x`: the
free `R`-module on the isotopy classes of relative framed links, divided by the submodule
generated by three families of elements: `L₊ + L₋ - x (L₀ + L∞)`, one for each Kauffman quadruple
of relative framed links; `L⁽¹⁾ - a L`, one for each relative framed link `L` and each link
`L⁽¹⁾` obtained from it by a positive twist of the framing; and `(a + a⁻¹ - x) ∅ - x T₁`, one
for each trivial framed knot `T₁`, when the empty link `∅` is a relative framed link, that is,
when there are no framed points. -/
def RelKauffmanSkeinModule (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ) : Type _ :=
  (RelLinkClass I N ξ →₀ R) ⧸ Submodule.span R (relKauffmanRelators o N ξ R a x)
deriving AddCommGroup, Module R

namespace RelKauffmanSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- The class of a relative framed link in the relative Kauffman skein module. -/
def mk (L : RelLink I N ξ) : RelKauffmanSkeinModule o N ξ R a x :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

/-- The relations removing a trivial component, in the relative Kauffman skein module: the
submodule spanned by the elements `[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]`, one for each relative
framed link `L` and each union `L ⊔ T₁` of `L` with a trivial framed knot.  In the quotient of
the relative Kauffman skein module by this submodule a trivial component may be removed at the
cost of the factor `(a + a⁻¹) x⁻¹ - 1`. -/
def trivialComponentRelations : Submodule R (RelKauffmanSkeinModule o N ξ R a x) :=
  Submodule.span R {r | ∃ L L' : RelLink I N ξ, IsRelTrivialUnion o N ξ L.1 L'.1 ∧
    r = mk o N ξ R a x L' - (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
      mk o N ξ R a x L}

end RelKauffmanSkeinModule

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- The reduced relative Kauffman skein module of the region `N` of the oriented manifold `W`
with the framed points `ξ` on its boundary, over the commutative ring `R` at the units `a` and
`x`: the quotient of the relative Kauffman skein module by the submodule spanned by the elements
`[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]`, one for each relative framed link `L` and each union
`L ⊔ T₁` of `L` with a trivial framed knot.  It is the module of the isotopy classes of relative
framed links modulo three relations: the Kauffman skein relation `L₊ + L₋ = x (L₀ + L∞)`, the
framing relation `L⁽¹⁾ = a L`, and the relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a
trivial component. -/
def ReducedRelKauffmanSkeinModule : Type _ :=
  RelKauffmanSkeinModule o N ξ R a x ⧸
    Submodule.span R {r | ∃ L L' : RelLink I N ξ, IsRelTrivialUnion o N ξ L.1 L'.1 ∧
      r = RelKauffmanSkeinModule.mk o N ξ R a x L' -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
          RelKauffmanSkeinModule.mk o N ξ R a x L}
deriving AddCommGroup, Module R

/-- The class `[L]` of the relative framed link `L` in the reduced relative Kauffman skein
module: the image of its class in the relative Kauffman skein module. -/
def ReducedRelKauffmanSkeinModule.mk (L : RelLink I N ξ) :
    ReducedRelKauffmanSkeinModule o N ξ R a x :=
  Submodule.Quotient.mk (RelKauffmanSkeinModule.mk o N ξ R a x L)

end Skein.Directed
