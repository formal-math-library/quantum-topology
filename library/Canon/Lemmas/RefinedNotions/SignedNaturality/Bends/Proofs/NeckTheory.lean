/-
Theories of circles on a surface and on the surface with a torus in the place of a disc.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.LowerBends

/-!
# Theories of necks

A surface has a disc off the circles, and another surface has a torus in its place.  Two theories of
circles on the two surfaces are joined by maps `x ↦ x × {p}` for the points `p` in which two circles
of the torus cross.  A theory of necks has a relation for these morphisms and their properties over
short necks.

## Main definitions

* `RefinedNotions.SignedNaturality.CircleTheory.IsTurn`: changes and exchanges of upper circles.
* `RefinedNotions.SignedNaturality.NeckTheory`: theories of necks.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {E : PointedDiagram} {m : Fin E.k} {C : Type u}
  [Category.{v} C]

/-- The morphism is a change or an exchange of the upper circles. -/
inductive CircleTheory.IsTurn (K : CircleTheory f m C) {S : TupleSystem E}
    {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx Z) :
    ∀ {S' : TupleSystem E} (q : CirclePath S' ha hb' hx' Z), (K.obj r ⟶ K.obj q) → Prop
  /-- Changes of the upper circles. -/
  | upper (h : IsSided m f S ![a, b, b'] {0} {1, 2}) (q : CirclePath S ha hb' hx' Z) :
      K.IsTurn r q (K.upperHom h r q)
  /-- Exchanges of the upper circles. -/
  | exchange {S' : TupleSystem E} (h : K.Exchanged S S' ![a, b, b'] ![0, 1, 2])
      (q : CirclePath S' ha hb' hx' Z) : K.IsTurn r q (K.turnHom h r q)

/-- The path of the datum `P`, as a path of structures on a symmetric product. -/
abbrev datumPath {D : PointedDiagram} {T : Set D.Generator} (P : PositiveDatum T) :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace P.surface.Carrier D.d) := P.path

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K : CircleTheory f m C}
  {K' : CircleTheory (E := N.model hc) f m C}

/-- The maps `x ↦ x × {p}` from the objects of a theory of circles on a surface to those of a theory
on the surface with a torus in the place of a disc, as a relation. -/
structure NeckMaps (hc : IsShrunkCoordinate c N.coord (1 / 2)) (K : CircleTheory f m C)
    (K' : CircleTheory (E := N.model hc) f m C) where
  /-- The morphism is the map `x ↦ x × {p}`. -/
  IsNeck (p : AngleTorus) {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Z) {S' : TupleSystem (N.model hc)}
    {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
    {hb' : IsDiagramFamily (N.model hc) b'} {hx' : CurveFamily.Crosses a' b'}
    {X : MarkedSurface (N.model hc).Surface} (q : CirclePath (E := N.model hc) S' ha' hb' hx' X)
    (g : K.obj r ⟶ K'.obj q) : Prop

/-- For the coordinate circles of the torus there are data with the path `P`, and arbitrarily near
`P` there are maps `x ↦ x × {p}` for their crossing `p`. -/
def NeckMaps.HasNecks (B : NeckMaps hc K K') {S : TupleSystem E} {a b : CircleFamily E}
    (hNa : N.Misses a) (hNb : N.Misses b) {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx Z)
    {X : MarkedSurface (N.model hc).Surface} (P : EndomorphismPath
      𝓘(ℝ, Fin (N.model hc).d → ℂ) (SymmetricProductSpace X.Carrier (N.model hc).d)) : Prop :=
  have H := N.isDiagramFamily_addCircle hc ha hb hx hNa hNb
  ∃ A : AnalyticData (withCircles H.1 H.2.1 H.2.2),
    (markedData (D := withCircles H.1 H.2.1 H.2.2) X A).IsPath P ∧
    ∀ S' : TupleSystem (N.model hc), (∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      gluePoint (oldMap c) (x, newMap c (AngleTorus.mk 1 1)) ∈
        S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper) ↔ x ∈ S a b) →
      ∀ O ∈ 𝓝 P, ∃ q : LowPath (D := withCircles H.1 H.2.1 H.2.2) A 3
        {x | x.1 ∈ S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)} X, q.1 ∈ O ∧
          ∃ g, B.IsNeck (AngleTorus.mk 1 1) r
            (⟨A, q⟩ : CirclePath (E := N.model hc) S' H.1 H.2.1 H.2.2 X) g

section Squares

variable (B : NeckMaps hc K K') {a : Fin 3 → CircleFamily E} (H : AreFamilies E a)
  (ha : ∀ i, N.Misses (a i)) {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
  {S S₂ : TupleSystem E} {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
  {h₂ : IsDiagramFamily E (a 2)} {h₀₁ : CurveFamily.Crosses (a 0) (a 1)}
  {h₀₂ : CurveFamily.Crosses (a 0) (a 2)} {h₁₂ : CurveFamily.Crosses (a 1) (a 2)}
  {Z : MarkedSurface E.Surface} {X : MarkedSurface (N.model hc).Surface}
  (Δ : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
  (P Q : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X) (p p' : AngleTorus)

/-- The tuples in `S'` for the families `i` and `j`, with one more circle on the torus each, are
those over the tuples in `S`. -/
def AreTuplesAbove (i j : Fin 3) (S : TupleSystem E) (S' : TupleSystem (N.model hc)) : Prop :=
  AreAbove (D := H.multi) (i := i) (j := j) hc.target
    (disjoint_source_of_shrunk hc (N.ofFamilies H ha).disjoint) hδ {x | x.1 ∈ S (a i) (a j)}
    {x | x.1 ∈ S' (N.addCircle hc (a i) (δ i)) (N.addCircle hc (a j) (δ j))}

/-- Near the paths `P` and `Q` changes and exchanges of the upper circles commute with the maps
`x ↦ x × {p}` and `x ↦ x × {p'}`. -/
def NeckMaps.HasUpperSquare {r : CirclePath S h₀ h₁ h₀₁ Z} {q : CirclePath S₂ h₀ h₂ h₀₂ Z}
    (t : K.obj r ⟶ K.obj q) : Prop :=
  ∀ S' S₂' : TupleSystem (N.model hc), AreTuplesAbove H ha hδ 0 1 S S' →
    AreTuplesAbove H ha hδ 0 2 S₂ S₂' → ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 Q,
    ∀ (r' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
        ((H.addCircle N hc ha hδ).isDiagramFamily 1)
        ((H.addCircle N hc ha hδ).crosses 0 1 (by decide)) X)
      (q' : CirclePath (E := N.model hc) S₂' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
        ((H.addCircle N hc ha hδ).isDiagramFamily 2)
        ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X),
      r'.1 = Δ.pairData 0 1 (by decide) → q'.1 = Δ.pairData 0 2 (by decide) → r'.2.1 ∈ O →
      q'.2.1 ∈ O' →
      (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 1 (by decide)
        r'.2.1 →
      (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 2 (by decide)
        q'.2.1 → ∀ {g g' t'}, B.IsNeck p r r' g → B.IsNeck p' q q' g' → K'.IsTurn r' q' t' →
          t ≫ g' = g ≫ t'

/-- Near the paths `P` and `Q` changes of the lower circles commute with the maps `x ↦ x × {p}` and
`x ↦ x × {p'}`. -/
def NeckMaps.HasLowerSquare {r : CirclePath S h₁ h₂ h₁₂ Z} {q : CirclePath S h₀ h₂ h₀₂ Z}
    (t : K.obj r ⟶ K.obj q) : Prop :=
  ∀ S' : TupleSystem (N.model hc), AreTuplesAbove H ha hδ 1 2 S S' →
    AreTuplesAbove H ha hδ 0 2 S S' → ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 Q,
    ∀ (r' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 1)
        ((H.addCircle N hc ha hδ).isDiagramFamily 2)
        ((H.addCircle N hc ha hδ).crosses 1 2 (by decide)) X)
      (q' : CirclePath (E := N.model hc) S' ((H.addCircle N hc ha hδ).isDiagramFamily 0)
        ((H.addCircle N hc ha hδ).isDiagramFamily 2)
        ((H.addCircle N hc ha hδ).crosses 0 2 (by decide)) X),
      r'.1 = Δ.pairData 1 2 (by decide) → q'.1 = Δ.pairData 0 2 (by decide) → r'.2.1 ∈ O →
      q'.2.1 ∈ O' →
      (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 1 2 (by decide)
        r'.2.1 →
      (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ).IsRegularPath 3 0 2 (by decide)
        q'.2.1 → ∀ {g g'} (h : IsSided (E := N.model hc) m f S' ![N.addCircle hc (a 0) (δ 0),
          N.addCircle hc (a 1) (δ 1), N.addCircle hc (a 2) (δ 2)] {0, 1} {2}),
          B.IsNeck p r r' g → B.IsNeck p' q q' g' → t ≫ g' = g ≫ K'.lowerHom h r' q'

end Squares

/-- A *theory of necks* between a theory of circles on a surface and one on the surface with a torus
in the place of a disc: the maps `x ↦ x × {p}` and their properties. -/
structure NeckTheory (hc : IsShrunkCoordinate c N.coord (1 / 2)) (K : CircleTheory f m C)
    (K' : CircleTheory (E := N.model hc) f m C) extends NeckMaps hc K K' where
  /-- There is only one such morphism. -/
  eq {p : AngleTorus} {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    {r : CirclePath S ha hb hx Z} {S' : TupleSystem (N.model hc)}
    {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
    {hb' : IsDiagramFamily (N.model hc) b'} {hx' : CurveFamily.Crosses a' b'}
    {X : MarkedSurface (N.model hc).Surface} {q : CirclePath (E := N.model hc) S' ha' hb' hx' X}
    {g g' : K.obj r ⟶ K'.obj q} : IsNeck p r q g → IsNeck p r q g' → g = g'
  /-- It is an isomorphism. -/
  isIso {p : AngleTorus} {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    {r : CirclePath S ha hb hx Z} {S' : TupleSystem (N.model hc)}
    {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
    {hb' : IsDiagramFamily (N.model hc) b'} {hx' : CurveFamily.Crosses a' b'}
    {X : MarkedSurface (N.model hc).Surface} {q : CirclePath (E := N.model hc) S' ha' hb' hx' X}
    {g : K.obj r ⟶ K'.obj q} : IsNeck p r q g → IsIso g
  /-- Small changes of the complex structure of the surface. -/
  transport_comp {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {S' : TupleSystem (N.model hc)}
    {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
    {hb' : IsDiagramFamily (N.model hc) b'} {hx' : CurveFamily.Crosses a' b'}
    {X : MarkedSurface (N.model hc).Surface} (q : CirclePath (E := N.model hc) S' ha' hb' hx' X)
    {P P' : PositiveDatum (D := withCircles ha hb hx) {x | x.1 ∈ S a b}} (h : P.IsStep P') {hk hS}
    {hord} : ∃ O ∈ 𝓝 (datumPath P), ∃ O' ∈ 𝓝 (datumPath P'),
      ∀ (r : LowPath (D := withCircles ha hb hx) P.data 3 {x | x.1 ∈ S a b} P.surface)
        (r' : LowPath (D := withCircles ha hb hx) P'.data 3 {x | x.1 ∈ S a b} P'.surface),
        r.1 ∈ O → r'.1 ∈ O' → ∀ {p : AngleTorus} {g},
          IsNeck p (⟨_, r'⟩ : CirclePath S ha hb hx _) q g → IsNeck p ⟨_, r⟩ q
            ((K.transport hk hS hord (⟨_, r⟩ : CirclePath S ha hb hx _) ⟨_, r'⟩).hom ≫ g)
  /-- Small changes of the complex structure of the surface with the torus. -/
  comp_transport {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Z) {S' : TupleSystem (N.model hc)}
    {a' b' : CircleFamily (N.model hc)} {ha' : IsDiagramFamily (N.model hc) a'}
    {hb' : IsDiagramFamily (N.model hc) b'} {hx' : CurveFamily.Crosses a' b'}
    {P P' : PositiveDatum (D := withCircles ha' hb' hx') {x | x.1 ∈ S' a' b'}} (h : P.IsStep P')
    {hk hS hord} : ∃ O ∈ 𝓝 (datumPath P), ∃ O' ∈ 𝓝 (datumPath P'),
      ∀ (q : LowPath (D := withCircles ha' hb' hx') P.data 3 {x | x.1 ∈ S' a' b'} P.surface)
        (q' : LowPath (D := withCircles ha' hb' hx') P'.data 3 {x | x.1 ∈ S' a' b'} P'.surface),
        q.1 ∈ O → q'.1 ∈ O' → ∀ {p : AngleTorus} {g},
          IsNeck p r (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) g →
            IsNeck p r ⟨_, q'⟩ (g ≫ (K'.transport hk hS hord
              (⟨_, q⟩ : CirclePath (E := N.model hc) S' ha' hb' hx' _) ⟨_, q'⟩).hom)
  /-- Other circles on the torus, to which an isotopy carries the coordinate circles. -/
  turned {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Z) (hNa : N.Misses a) (hNb : N.Misses b)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    {α β : Circle → AngleTorus} (hα : range α = σ '' range torusLower)
    (hβ : range β = σ '' range torusUpper) {S' : TupleSystem (N.model hc)}
    {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
      Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ' : IsSidedClass (E := N.model hc) m S' Q')
    (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {X : MarkedSurface (N.model hc).Surface}
    {h₀ : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
    {h₁ : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
    {h₀₁ : CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
    {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc a α)}
    {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc b β)}
    {h₀₁' : CurveFamily.Crosses (N.addCircle hc a α) (N.addCircle hc b β)} {ra rb hs ra' rb' hs'}
    (q : CirclePath (E := N.model hc) S' h₀ h₁ h₀₁ ((N.torusMotion hc hσ).marked X))
    (q' : CirclePath (E := N.model hc) S' h₀' h₁' h₀₁' X) (hq : q.2.1 = q'.2.1) {g}
    (hg : IsNeck (AngleTorus.mk 1 1) r q g) :
    IsNeck (σ (AngleTorus.mk 1 1)) r q' (g ≫ (K'.vertexIso hQ' hR'
      ⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, _, q⟩ ⟨_, _, h₀', h₁', h₀₁', ra', rb', hs', X, q'⟩).hom)
  /-- Over short necks they exist, and they commute with changes and exchanges of upper circles. -/
  upper {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    {M : NeckPlace E} (haM : ∀ i, M.Misses (a i)) (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {S S₂ : TupleSystem E} {n : ℕ} (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {Z : MarkedSurface E.Surface}
    (hZ : M.IsKeptBy Z) {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
    {h₂ : IsDiagramFamily E (a 2)} {h₀₁ : CurveFamily.Crosses (a 0) (a 1)}
    {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData 0 1 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 1)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S₂ (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1) {t}
    (ht : K.IsTurn (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z) (⟨_, q⟩ : CirclePath S₂ h₀ h₂ h₀₂ Z) t) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : IsTorusMotion σ) (δ : Fin 3 → Circle → AngleTorus) (hδ : IsTorusSystem δ),
      σ '' range torusLower = range torusLower ∧
      range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] ∧ IsThinSystem δ ![1, 2, 0] ∧
      ∀ (τ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ κ : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc).Surface)
            (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
            (P' Q' : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) r.1 U κ l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) q.1 U κ l S₀ b hσ.eq_self X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric Q' ∧
            toNeckMaps.HasNecks (ha 0) (ha 1) (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z) P' ∧
            toNeckMaps.HasUpperSquare H ha hδ Δ' P' Q' (AngleTorus.mk 1 1) (σ (AngleTorus.mk 1 1)) t
  /-- Over short necks they commute with changes of lower circles. -/
  lower {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    {M : NeckPlace E} (haM : ∀ i, M.Misses (a i)) (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {S : TupleSystem E} {n : ℕ} (hn : HasLowTriangleBound H.multi (H.lowTurnGens m S S) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.lowTurnGens m S S i j) n)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {Z : MarkedSurface E.Surface}
    (hZ : M.IsKeptBy Z) {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
    {h₂ : IsDiagramFamily E (a 2)} {h₁₂ : CurveFamily.Crosses (a 1) (a 2)}
    {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {r : LowPath (D := withCircles h₁ h₂ h₁₂) (Δ.pairData 1 2 (by decide)) 3
      {x | x.1 ∈ S (a 1) (a 2)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 1 2 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1)
    (h : IsSided m f S ![a 0, a 1, a 2] {0, 1} {2}) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : IsTorusMotion σ) (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper]),
      σ '' range torusUpper = range torusUpper ∧
      IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id ∧
      ∀ (τ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ κ : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc).Surface)
            (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
            (P' Q' : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (1 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) r.1 U κ l S₁ b hσ.eq_self X P' ∧
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) q.1 U κ l S₀ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric Q' ∧
            toNeckMaps.HasLowerSquare H ha hδ Δ' P' Q' (σ (AngleTorus.mk 1 1)) (AngleTorus.mk 1 1)
              (K.lowerHom h (⟨_, r⟩ : CirclePath S h₁ h₂ h₁₂ Z) (⟨_, q⟩ : CirclePath S h₀ h₂ h₀₂ Z))
  /-- **Births**: the exchange of the upper circle of the torus for a circle near the lower one is a
  monomorphism. -/
  birth {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    {S : TupleSystem E} (hS : IsSideSetting H.multi m .minus {1} {0, 2} (H.gens S)) :
    ∃ T : MarkedCircles, T.IsThinTriple ∧ ∀ {S' S₂' : TupleSystem (N.model hc)},
      AreTuplesAbove H ha T.isTorusSystem 1 2 S S' → AreTuplesAbove H ha T.isTorusSystem 1 0 S S₂' →
      ∀ h : K'.Exchanged S' S₂' ![N.addCircle hc (a 1) (T.circle 1),
        N.addCircle hc (a 2) (T.circle 2), N.addCircle hc (a 0) (T.circle 0)] ![0, 1, 2],
        have H' := H.addCircle N hc ha T.isTorusSystem
        ∃ (X : MarkedSurface (N.model hc).Surface)
          (r : CirclePath (E := N.model hc) S' (H'.isDiagramFamily 1) (H'.isDiagramFamily 2)
            (H'.crosses 1 2 (by decide)) X)
          (q : CirclePath (E := N.model hc) S₂' (H'.isDiagramFamily 1) (H'.isDiagramFamily 0)
            (H'.crosses 1 0 (by decide)) X), Mono (K'.turnHom h r q)

end RefinedNotions.SignedNaturality
