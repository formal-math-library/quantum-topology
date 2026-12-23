/-
Theories of the complexes of pairs of families of circles, with values in a category.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ExchangedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DoubleExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.TripleHoms

/-!
# Theories of circles

The naturality of Floer homology uses few properties of the complexes of two families of circles on
a surface.  A theory of circles with values in a category has an object for each path of two
families, morphisms for changes of the path, of the complex structure and of the circles, and the
relations between them.

## Main definitions

* `RefinedNotions.SignedNaturality.CircleMaps`: the objects and morphisms.
* `RefinedNotions.SignedNaturality.CircleTheory`: the relations between them.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- On the surface of the diagram `E`: objects of a category for the paths of two families of
circles, with morphisms for changes of the path, of the complex structure and of the circles. -/
structure CircleMaps (f : Flavour) {E : PointedDiagram} (m : Fin E.k) (C : Type u)
    [Category.{v} C] where
  /-- The object of a path for two families of circles. -/
  obj {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Z) : C
  /-- The identification of two paths over any marked surfaces, for strong settings. -/
  transport {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} (hk : E.k = 1)
    (hS : IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b})
    (hord : HasDomainOrder (withCircles ha hb hx) {x | x.1 ∈ S a b}) {Y Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Y) (q : CirclePath S ha hb hx Z) : obj r ≅ obj q
  /-- The identification of two paths over one marked surface. -/
  pathIso {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} (hk : E.k = 1)
    (hS : IsDiscSetting (withCircles ha hb hx) f {x | x.1 ∈ S a b}) {Z : MarkedSurface E.Surface}
    (r q : CirclePath S ha hb hx Z) : obj r ≅ obj q
  /-- A change of the upper circles. -/
  upperHom {S : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, b'] {0} {1, 2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hb' hx' Z) : obj r ⟶ obj q
  /-- A change of the lower circles. -/
  lowerHom {S : TupleSystem E} {a a' b : CircleFamily E} {ha : IsDiagramFamily E a}
    {ha' : IsDiagramFamily E a'} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a' b} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a', a, b] {0, 1} {2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha' hb hx' Z) : obj r ⟶ obj q
  /-- The families `c` with `σ a = 0` are lower circles, those with `σ a = 1` and with `σ a = 2` are
  upper circles of two handlebodies, and the exchanges of upper circles have morphisms. -/
  Exchanged (S S' : TupleSystem E) {N : ℕ} (c : Fin N → CircleFamily E) (σ : Fin N → Fin 3) : Prop
  /-- An exchange of upper circles. -/
  turnHom {S S' : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (h : Exchanged S S' ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) : obj r ⟶ obj q
  /-- Over the marked surface `Z` the product of the top generators of the first two of the families
  and of the last two is the top generator of the first one and the last one. -/
  TopTriple (c : Fin 3 → CircleFamily E) (Z : MarkedSurface E.Surface) : Prop

/-- On the surface of the diagram `E`, read by `d`, the three handlebodies have complete systems for
which over some marked surface the product of the two top generators is the top generator. -/
def CircleMaps.HasTopTriple {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
    [Category.{v} C] (K : CircleMaps f m C) {F : BasedSurface}
    (d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (X Y Z : Body F) : Prop :=
  ∃ (c : Fin 3 → CircleFamily E) (h : AreFamilies E c), h.multi.IsAdmissible ∧
    X.IsReadBy d (c 0) ∧ Y.IsReadBy d (c 1) ∧ Z.IsReadBy d (c 2) ∧ ∃ S, K.TopTriple c S

/-- A *theory of circles* for the flavour `f` with values in the category `C`: changes of circles
and exchanges of upper circles commute with the identifications of paths and with each other, they
compose, and changes of circles are isomorphisms. -/
structure CircleTheory (f : Flavour) {E : PointedDiagram} (m : Fin E.k) (C : Type u)
    [Category.{v} C] extends CircleMaps f m C where
  transport_trans {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hk : E.k = 1} {hS hord}
    {X Y Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx X) (q : CirclePath S ha hb hx Y)
    (p : CirclePath S ha hb hx Z) :
    transport hk hS hord r q ≪≫ transport hk hS hord q p = transport hk hS hord r p
  transport_eq_pathIso {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hk : E.k = 1} {hS hord hS'}
    {Z : MarkedSurface E.Surface} (r q : CirclePath S ha hb hx Z) :
    transport hk hS hord r q = pathIso hk hS' r q
  pathIso_comp_upperHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a c} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, c] {0} {1, 2}) {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hc hx' Z) :
    (pathIso hk hS r r').hom ≫ upperHom h r' q = upperHom h r q
  upperHom_comp_pathIso {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a c} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, c] {0} {1, 2}) {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S ha hc hx' Z) :
    upperHom h r q ≫ (pathIso hk hS q q').hom = upperHom h r q'
  isIso_upperHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a c} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, c] {0} {1, 2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hc hx' Z) : IsIso (upperHom h r q)
  transport_comp_upperHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a c} {Y Z : MarkedSurface E.Surface}
    (h : IsSided m .minus S ![a, b, c] {0} {1, 2}) {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S ha hc hx' Y)
    (q' : CirclePath S ha hc hx' Z) :
    (transport hk hS hord r r').hom ≫ upperHom (h.of_minus f) r' q' =
      upperHom (h.of_minus f) r q ≫ (transport hk hS' hord' q q').hom
  pathIso_comp_lowerHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses c b} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![c, a, b] {0, 1} {2}) {hk hS} (r r' : CirclePath S ha hb hx Z)
    (q : CirclePath S hc hb hx' Z) :
    (pathIso hk hS r r').hom ≫ lowerHom h r' q = lowerHom h r q
  lowerHom_comp_pathIso {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses c b} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![c, a, b] {0, 1} {2}) {hk hS} (r : CirclePath S ha hb hx Z)
    (q q' : CirclePath S hc hb hx' Z) :
    lowerHom h r q ≫ (pathIso hk hS q q').hom = lowerHom h r q'
  isIso_lowerHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses c b} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![c, a, b] {0, 1} {2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S hc hb hx' Z) : IsIso (lowerHom h r q)
  transport_comp_lowerHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses c b} {Y Z : MarkedSurface E.Surface}
    (h : IsSided m .minus S ![c, a, b] {0, 1} {2}) {hk hS hord hS' hord'}
    (r : CirclePath S ha hb hx Y) (r' : CirclePath S ha hb hx Z) (q : CirclePath S hc hb hx' Y)
    (q' : CirclePath S hc hb hx' Z) :
    (transport hk hS hord r r').hom ≫ lowerHom (h.of_minus f) r' q' =
      lowerHom (h.of_minus f) r q ≫ (transport hk hS' hord' q q').hom
  upperHom_comp {S : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d}
    {Z : MarkedSurface E.Surface} (h : IsSided m f S ![a, b, c, d] {0} {1, 2, 3})
    (h₁ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₂ : IsSided m f S ![a, c, d] {0} {1, 2})
    (h₃ : IsSided m f S ![a, b, d] {0} {1, 2}) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S ha hd had Z) :
    upperHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r t
  lowerHom_comp {S : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hcd : CurveFamily.Crosses c d} {hbd : CurveFamily.Crosses b d} {had : CurveFamily.Crosses a d}
    {Z : MarkedSurface E.Surface} (h : IsSided m f S ![a, b, c, d] {0, 1, 2} {3})
    (h₁ : IsSided m f S ![b, c, d] {0, 1} {2}) (h₂ : IsSided m f S ![a, b, d] {0, 1} {2})
    (h₃ : IsSided m f S ![a, c, d] {0, 1} {2}) (r : CirclePath S hc hd hcd Z)
    (q : CirclePath S hb hd hbd Z) (t : CirclePath S ha hd had Z) :
    lowerHom h₁ r q ≫ lowerHom h₂ q t = lowerHom h₃ r t
  lowerHom_comp_upperHom {S : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hbc : CurveFamily.Crosses b c} {hac : CurveFamily.Crosses a c} {hbd : CurveFamily.Crosses b d}
    {had : CurveFamily.Crosses a d} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, c, d] {0, 1} {2, 3}) (h₁ : IsSided m f S ![a, b, c] {0, 1} {2})
    (h₂ : IsSided m f S ![a, c, d] {0} {1, 2}) (h₃ : IsSided m f S ![b, c, d] {0} {1, 2})
    (h₄ : IsSided m f S ![a, b, d] {0, 1} {2}) (r : CirclePath S hb hc hbc Z)
    (q : CirclePath S ha hc hac Z) (q' : CirclePath S hb hd hbd Z) (t : CirclePath S ha hd had Z) :
    lowerHom h₁ r q ≫ upperHom h₂ q t = upperHom h₃ r q' ≫ lowerHom h₄ q' t
  exchanged_of {S S' : TupleSystem E} {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} :
    AreExchanged m S S' c σ → Exchanged S S' c σ
  transport_comp_turnHom {S S' : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hab : CurveFamily.Crosses a b}
    {hac : CurveFamily.Crosses a c} {Y Z : MarkedSurface E.Surface}
    (h : Exchanged S S' ![a, b, c] ![0, 1, 2]) {hk hS hord hS' hord'} (r : CirclePath S ha hb hab Y)
    (r' : CirclePath S ha hb hab Z) (q : CirclePath S' ha hc hac Y)
    (q' : CirclePath S' ha hc hac Z) :
    (transport hk hS hord r r').hom ≫ turnHom h r' q' =
      turnHom h r q ≫ (transport hk hS' hord' q q').hom
  upperHom_comp_turnHom {S S' : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d}
    {Z : MarkedSurface E.Surface} (h : Exchanged S S' ![a, b, d, c] ![0, 1, 2, 1])
    (h₁ : IsSided m f S ![a, b, c] {0} {1, 2}) (h₂ : Exchanged S S' ![a, c, d] ![0, 1, 2])
    (h₃ : Exchanged S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    upperHom h₁ r q ≫ turnHom h₂ q t = turnHom h₃ r t
  turnHom_comp_upperHom {S S' : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d}
    {Z : MarkedSurface E.Surface} (h : Exchanged S S' ![a, b, c, d] ![0, 1, 2, 2])
    (h₁ : Exchanged S S' ![a, b, c] ![0, 1, 2]) (h₂ : IsSided m f S' ![a, c, d] {0} {1, 2})
    (h₃ : Exchanged S S' ![a, b, d] ![0, 1, 2]) (r : CirclePath S ha hb hab Z)
    (q : CirclePath S' ha hc hac Z) (t : CirclePath S' ha hd had Z) :
    turnHom h₁ r q ≫ upperHom h₂ q t = turnHom h₃ r t
  lowerHom_comp_turnHom {S S' : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hbc : CurveFamily.Crosses b c} {hac : CurveFamily.Crosses a c} {hbd : CurveFamily.Crosses b d}
    {had : CurveFamily.Crosses a d} {Z : MarkedSurface E.Surface}
    (h : Exchanged S S' ![b, c, d, a] ![0, 1, 2, 0]) (h₁ : IsSided m f S ![a, b, c] {0, 1} {2})
    (h₂ : Exchanged S S' ![a, c, d] ![0, 1, 2]) (h₃ : Exchanged S S' ![b, c, d] ![0, 1, 2])
    (h₄ : IsSided m f S' ![a, b, d] {0, 1} {2}) (r : CirclePath S hb hc hbc Z)
    (q : CirclePath S ha hc hac Z) (q' : CirclePath S' hb hd hbd Z)
    (t : CirclePath S' ha hd had Z) :
    lowerHom h₁ r q ≫ turnHom h₂ q t = turnHom h₃ r q' ≫ lowerHom h₄ q' t
  turnHom_eq_upperHom {S : TupleSystem E} {a b c : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hab : CurveFamily.Crosses a b}
    {hac : CurveFamily.Crosses a c} {Z : MarkedSurface E.Surface}
    (h : Exchanged S S ![a, b, c] ![0, 1, 2]) (h' : IsSided m f S ![a, b, c] {0} {1, 2})
    (r : CirclePath S ha hb hab Z) (q : CirclePath S ha hc hac Z) :
    turnHom h r q = upperHom h' r q
  turnHom_comp {S S' S'' : TupleSystem E} {a b c d : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hc : IsDiagramFamily E c} {hd : IsDiagramFamily E d}
    {hab : CurveFamily.Crosses a b} {hac : CurveFamily.Crosses a c} {had : CurveFamily.Crosses a d}
    {Z : MarkedSurface E.Surface} (hf : AreFamilies E ![a, b, c, d])
    (H : IsDoubleExchange hf.multi m f {0} {1} {2} {3} fun i j =>
      {x | x.1 ∈ (![S, S, S', S''] : Fin 4 → TupleSystem E) j (![a, b, c, d] i) (![a, b, c, d] j)})
    (hT : TopTriple ![b, c, d] Z) (h₁ : Exchanged S S' ![a, b, c] ![0, 1, 2])
    (h₂ : Exchanged S' S'' ![a, c, d] ![0, 1, 2]) (h₃ : Exchanged S S'' ![a, b, d] ![0, 1, 2])
    (r : CirclePath S ha hb hab Z) (q : CirclePath S' ha hc hac Z)
    (t : CirclePath S'' ha hd had Z) : turnHom h₁ r q ≫ turnHom h₂ q t = turnHom h₃ r t
  hasTopTriple (hk : E.k = 1) {F : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (hd : F.IsReadOn (E.w m) d) {L : Cut F} {n : ℕ} {V X Y : Body L.base}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) L.base} (hx : IsExchangeSystem V X Y x y) (e : L.Dual) :
    toCircleMaps.HasTopTriple d (L.addDual e X) (L.addDual e Y) (L.addCut Y) ∧
      toCircleMaps.HasTopTriple d (L.addDual e X) (L.addCut X) (L.addCut Y)

end RefinedNotions.SignedNaturality
