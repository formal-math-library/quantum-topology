import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# A level at which a pattern is cut

A pattern is cut by sheets into two patterns with corners, the cut piece and the collar, whose
sides meet exactly in the sheets; the rims of the sheets are the seams. Off the seams the new
sutures are the old ones, and on a seam off them exactly one of the two has the seam for a suture.
The level is a sphere that crosses everything in sight, its essential curves cross least, no
bigon free of filled sutures is cut off by it and a seam, and no suture of a new pattern is
trivial, save on a sphere
with one suture. These are the hypotheses of the step lemma, free of any smooth structure.

Original definition: the step lemma in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.IsBorderedRegion`
* `Canon.Sutured.sheet`, `Canon.Sutured.seam`, `Canon.Sutured.sheetCurves`
* `Canon.Sutured.IsCutLevel`
* `Canon.Sutured.linkCircles`, `Canon.Sutured.freeChords`, `Canon.Sutured.carriedChords`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Sutured

/-- A compact part `X` of a surface `L`, with border `B`: inside it is open in `L`, and about each
point of the border it is a half plane. -/
structure IsBorderedRegion {N : Type*} [TopologicalSpace N] (L X B : Set N) : Prop where
  isCompact : IsCompact X
  subset : X ⊆ L
  border_subset : B ⊆ X
  eventually_mem : ∀ x ∈ X \ B, ∀ᶠ y in 𝓝[L] x, y ∈ X
  chart : ∀ x ∈ B, ∃ (g : ℂ → N) (O : Set N), IsEmbedding g ∧ IsOpen O ∧ range g = L ∩ O ∧
    g 0 = x ∧ ∀ w, (g w ∈ X ↔ 0 ≤ w.im) ∧ (g w ∈ B ↔ w.im = 0)

variable {N : Type*}

/-- The sheets of a cut into two patterns: the common part of their sides. -/
def sheet (q : Bool → Pattern N) : Set N := (q false).side ∩ (q true).side

/-- The seams of a cut: the rims of the sheets. -/
def seam (p : Pattern N) (q : Bool → Pattern N) : Set N := p.edge ∩ sheet q

/-- The arcs and circles in which the sheets meet the level. -/
def sheetCurves [TopologicalSpace N] (q : Bool → Pattern N) (L : Set N) : Set (Set N) :=
  connectedComponentIn (sheet q ∩ L) '' (sheet q ∩ L)

/-- The pattern `p` is cut by sheets into `q false` and `q true`, and `L` is a level in position
for it. -/
structure IsCutLevel [TopologicalSpace N] (p : Pattern N) (q : Bool → Pattern N)
    (L : Set N) : Prop where
  isClosed_side : ∀ b, IsClosed (q b).side
  union_side : (q false).side ∪ (q true).side = p.side
  edge_subset : p.edge ⊆ p.side
  isClosed_edge : IsClosed p.edge
  edge_eq : ∀ b, (q b).edge = p.edge ∩ (q b).side ∪ sheet q
  hasPlaneCharts_edge : ∀ b, HasPlaneCharts (q b).edge
  isCompact_seam : IsCompact (seam p q)
  hasArcs_seam : HasArcs ↥(seam p q)
  -- sutures
  sutures_subset : ∀ b, (q b).sutures ⊆ p.edge ∩ (q b).side
  sutures_iff : ∀ b, ∀ x ∈ p.edge ∩ (q b).side, x ∉ (q !b).side →
    (x ∈ (q b).sutures ↔ x ∈ p.sutures)
  sutures_seam : ∀ x ∈ seam p q,
    (x ∈ p.sutures → ∀ b, x ∈ (q b).sutures) ∧
      (x ∉ p.sutures → (x ∈ (q false).sutures ↔ x ∉ (q true).sutures))
  sutures_preconnected : ∀ b,
    ∀ C, C ⊆ seam p q \ p.sutures → IsPreconnected C →
      (C ∩ (q b).sutures).Nonempty → C ⊆ (q b).sutures
  sutures_circle : ∀ b, ∀ x ∈ (q b).sutures, ∃ γ : C(Circle, N), Injective γ ∧
    range γ = connectedComponentIn (q b).sutures x
  -- filled sutures
  filled_subset : ∀ b, (q b).filled ⊆ (q b).sutures
  isClosed_filled : ∀ b, IsClosed (q b).filled
  filled_components : ∀ b, ∀ x ∈ (q b).filled, connectedComponentIn (q b).sutures x ⊆ (q b).filled
  filled_iff : ∀ b, ∀ x ∈ p.edge ∩ (q b).side, x ∉ (q !b).side →
    (x ∈ (q b).filled ↔ x ∈ p.filled)
  disjoint_filled_seam : Disjoint p.filled (sheet q)
  filled_seam : ∀ b, ∀ x ∈ (q b).filled, x ∈ p.sutures → x ∉ (q !b).side
  filled_preconnected : ∀ b,
    ∀ C, C ⊆ seam p q \ p.sutures → IsPreconnected C →
      (C ∩ (q b).filled).Nonempty → C ⊆ (q b).filled
  -- the level
  sphere : Nonempty (L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  not_subset : ¬ L ⊆ p.side
  bordered : IsBorderedRegion L (p.side ∩ L) (p.edge ∩ L)
  bordered_side : ∀ b, IsBorderedRegion L ((q b).side ∩ L) ((q b).edge ∩ L)
  finite_sutures : (p.sutures ∩ L).Finite
  finite_seam : (seam p q ∩ L).Finite
  seam_notMem_sutures : ∀ x ∈ seam p q ∩ L, x ∉ p.sutures
  sheet_components : (sheetCurves q L).Finite
  sheet_arc_or_circle : ∀ x ∈ sheet q ∩ L,
    (∃ γ : C(Circle, N), Injective γ ∧
      range γ = connectedComponentIn (sheet q ∩ L) x ∧
      ∀ t, γ t ∉ p.edge) ∨
    ∃ γ : ℝ → N, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = connectedComponentIn (sheet q ∩ L) x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ p.edge ↔ t = 0 ∨ t = 1)
  seam_chart : ∀ b, ∀ x ∈ seam p q ∩ L,
    ∃ (g : ℂ → N) (O : Set N), IsEmbedding g ∧ IsOpen O ∧ range g = (q b).edge ∩ O ∧ g 0 = x ∧
      ∀ w, (g w ∈ L ↔ w.re = 0) ∧ (g w ∈ p.edge ↔ 0 ≤ w.im) ∧
        (g w ∈ (q !b).side ↔ w.im ≤ 0) ∧ g w ∉ p.sutures
  collar : ∀ b, ∃ g : N × ℝ → N,
    ContinuousOn g ((seam p q) ×ˢ Icc 0 1) ∧
    InjOn g ((seam p q) ×ˢ Icc 0 1) ∧
    ∀ x ∈ seam p q, g (x, 0) = x ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      g (x, t) ∈ p.edge ∩ (q b).side ∧ g (x, t) ∉ (q !b).side ∧ g (x, t) ∉ p.filled ∧
      (g (x, t) ∈ p.sutures ↔ x ∈ p.sutures) ∧ (g (x, t) ∈ L ↔ x ∈ L)
  even_crossing : ∀ b, ∀ c ∈ (q b).curves L, Even (c ∩ (q b).sutures).ncard
  -- the position
  crossing_eq : ∀ c ∈ p.essential L, p.minCrossing c = (c ∩ p.sutures).ncard
  trivial_clean : ∀ c ∈ p.curves L, p.IsTrivial c → ∃ f : ℂ → N, IsDiscMap f ∧
    MapsTo f (closedBall 0 1)
      (p.edge \ (p.sutures ∪ seam p q)) ∧
    f '' Metric.sphere 0 1 = c
  no_bigon : ∀ b, ¬ HasBigon ((p.edge ∩ (q b).side) \ (q b).filled) (p.edge ∩ L) (seam p q)
  no_trivial_seam : NoTrivialCircle (p.edge \ p.filled)
    (seam p q)
  sheet_disc : ∀ f : ℂ → N, IsDiscMap f →
    MapsTo f (closedBall 0 1) (sheet q) →
    MapsTo f (Metric.sphere 0 1) p.edge → ∃ w ∈ Metric.sphere (0 : ℂ) 1, f w ∈ p.sutures
  band : ∀ b b', ∀ x ∈ seam p q ∩ L, x ∈ (q b').filled →
    (connectedComponentIn ((q b).edge ∩ L) x ∩ (q b).filled).Nonempty
  suture_of_disc : ∀ b, ∀ f : ℂ → N, IsDiscMap f →
    MapsTo f (closedBall 0 1) ((q b).edge \ (q b).filled) → ∀ x ∈ (q b).sutures,
    connectedComponentIn (q b).sutures x ⊆ f '' closedBall 0 1 →
      Nonempty (connectedComponentIn (q b).edge x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      connectedComponentIn (q b).edge x ∩ (q b).sutures = connectedComponentIn (q b).sutures x ∧
      Disjoint (connectedComponentIn (q b).edge x) (q b).filled

variable [TopologicalSpace N]

/-- A trivial curve of the uncut pattern: it stays trivial and is left out of all counts. -/
def Pattern.IsClean (p : Pattern N) (L c : Set N) : Prop := c ∈ p.curves L ∧ p.IsTrivial c

/-- The circles of the sheets on the level both of whose copies are trivial. -/
def linkCircles (p : Pattern N) (q : Bool → Pattern N) (L : Set N) : Set (Set N) :=
  {γ ∈ sheetCurves q L | Disjoint γ p.edge ∧ ∀ b, (q b).IsTrivial γ}

/-- The arcs of the sheets on the level that cut off a disc of the sheet with a seam segment free
of sutures and filled sutures. -/
def freeChords (p : Pattern N) (q : Bool → Pattern N) (L : Set N) : Set (Set N) :=
  {γ ∈ sheetCurves q L | ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) (sheet q) ∧
    f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = γ ∧
    MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0}
      (seam p q \ (p.sutures ∪ (q false).filled ∪ (q true).filled))}

/-- The free chords on a curve that carry its crossings with the seam. -/
def carriedChords (p : Pattern N) (q : Bool → Pattern N) (L : Set N) (b : Bool) (c : Set N) :
    Set (Set N) :=
  {γ ∈ freeChords p q L | γ ⊆ c ∧ (γ ∩ (q b).sutures).Nonempty}

end Canon.Sutured

end
