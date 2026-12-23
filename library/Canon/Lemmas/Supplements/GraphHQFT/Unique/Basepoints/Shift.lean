/-
Coloured graphs with other base points.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Colours

/-!
# Coloured graphs with other base points

A coloured `G`-graph has one base point in each closed component that meets the graph.  Other base
points are given, which the map to `X` sends to the base point, too.

## Main definitions

* `Supplements.GraphHQFT.Basing`: other base points for a `G`-graph with a map.
* `Supplements.GraphHQFT.Shift`: a colouring for these base points that agrees with the given one.
* `Supplements.GraphHQFT.Shift.part`: parts of the graph are parts for the other base points.

## Main results

* `Supplements.GraphHQFT.Basing.exists_shift`: there is such a colouring.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Differ

variable {P Q R : GGraph X x} {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {l : R.mapClass.Rep} {p : P.Point} {q : Q.Point}
  {r : R.Point} {w : ↥P.graph.supportᶜ} {w' : ↥Q.graph.supportᶜ} {w'' : ↥R.graph.supportᶜ}
  {γ : Path.Homotopic.Quotient p.1 w} {γ' : Path.Homotopic.Quotient q.1 w'}
  {γ'' : Path.Homotopic.Quotient r.1 w''} {a b : G}

/-- The elements by which classes of paths differ are multiplied. -/
theorem DiffersBy.comp (H : GGraph.DiffersBy φ l h γ'' γ' a) (H' : GGraph.DiffersBy φ h g γ' γ b) :
    GGraph.DiffersBy φ l g γ'' γ (a * b) := by
  have aux : ∀ {y y' y'' : X} (e : y = y') (e' : y' = y'') (α'' : Path.Homotopic.Quotient x y'')
      (α' : Path.Homotopic.Quotient x y') (α : Path.Homotopic.Quotient x y),
      φ (.op (FundamentalGroup.fromPath (α''.trans (α.symm.cast (e.trans e').symm rfl)))) =
        φ (.op (FundamentalGroup.fromPath (α''.trans (α'.symm.cast e'.symm rfl)))) *
          φ (.op (FundamentalGroup.fromPath (α'.trans (α.symm.cast e.symm rfl)))) := by
    rintro y _ _ rfl rfl α'' α' α
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact (quot_mul φ α'' α' α).symm
  obtain ⟨e', rfl⟩ := H
  obtain ⟨e, rfl⟩ := H'
  exact ⟨e.trans e', aux e e' _ _ _⟩

/-- Classes of paths with the same end in the target differ by some element. -/
theorem exists_elem_differsBy (g : P.mapClass.Rep) (h : Q.mapClass.Rep)
    (γ' : Path.Homotopic.Quotient q.1 w') (γ : Path.Homotopic.Quotient p.1 w)
    (e : g.1.1 w = h.1.1 w') : ∃ a, GGraph.DiffersBy φ h g γ' γ a :=
  ⟨_, e, rfl⟩

theorem DiffersBy.elem_eq {p q : P.Point} {w : ↥P.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient p.1 w} {γ : Path.Homotopic.Quotient q.1 w}
    (H : GGraph.DiffersBy φ g g γ' γ a) :
    GGraph.elem φ (p := p) (q := q) (γ'.trans γ.symm) = a := by
  obtain ⟨e, rfl⟩ := H
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact MappedGraph.elem_trans_symm
    (P := { P with map := g.1.1, map_basepoint := g.1.2, mk_map := g.2 }) φ γ' γ

theorem DiffersBy.of_trans_eq (g : P.mapClass.Rep) {p q : P.Point} {w : ↥P.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient p.1 w} {γ : Path.Homotopic.Quotient q.1 w} {β : P.Detour p q}
    (hβ : β.trans γ = γ') (ha : GGraph.elem φ β = a) : GGraph.DiffersBy φ g g γ' γ a := by
  obtain ⟨b, hb⟩ := exists_elem_differsBy (φ := φ) g g γ' γ rfl
  have h := DiffersBy.elem_eq hb
  rw [← hβ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, ha] at h
  rwa [h]

end Differ

/-- Other base points for the `G`-graph `Q` with the map `h` in its class. -/
structure Basing (Q : GGraph X x) (h : Q.mapClass.Rep) where
  /-- The base points of the closed components that meet the graph. -/
  points : Set Q.space.W
  point_mem : ∀ p ∈ points, p ∉ Q.graph.support ∧
    Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary Q.space.W) ∧
      (connectedComponent p ∩ Q.graph.support).Nonempty
  existsUnique_point : ∀ w ∈ Q.graph.support,
    Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary Q.space.W) →
      ∃! p, p ∈ points ∧ p ∈ connectedComponent w
  map_eq : ∀ p : ↥Q.graph.supportᶜ, (p : Q.space.W) ∈ boundaryPoints Q.space ∪ points →
    h.1.1 p = x

/-- The `G`-graph with these base points. -/
abbrev Basing.graph {Q : GGraph X x} {h : Q.mapClass.Rep} (B : Basing Q h) : MappedGraph X x :=
  .ofMap Q.graph B.points B.point_mem B.existsUnique_point h.1.1 B.map_eq

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A colouring `v` for other base points that agrees with the given one: the colours of tracks
`γ'` and `γ` of an arc whose images differ by the element `a` differ by the action of `a`. -/
structure Shift (Q : ColouredXGraph S φ) {h : Q.mapClass.Rep} (B : Basing Q.toXGraph h)
    (v : Colouring S φ B.graph.toGGraph) where
  /-- The isomorphism of the colours. -/
  iso {q' : B.graph.Point} {r' : Fin Q.graph.arcs} (γ' : B.graph.Track q' (.inl r')) {q : Q.Point}
    {r : Fin Q.graph.arcs} (γ : Q.Track q (.inl r)) (hr : r' = r) (a : G)
    (ha : GGraph.DiffersBy φ B.graph.rep h γ' γ a) :
    v.colour γ' ≅ (S.action.F a).obj (Q.colouring.colour γ)
  iso_left {q₁ q₂ : B.graph.Point} {r' : Fin Q.graph.arcs} (β : B.graph.Detour q₁ q₂)
    (γ₂ : B.graph.Track q₂ (.inl r')) (γ₁ : B.graph.Track q₁ (.inl r')) (hγ : β.trans γ₂ = γ₁)
    {q : Q.Point} {r : Fin Q.graph.arcs} (γ : Q.Track q (.inl r)) (hr : r' = r) {a b c : G}
    (hb : GGraph.elem φ β = b) (ha hc) (h : b * a = c) :
    S.action.compIso h (v.iso β γ₂ γ₁ hγ b hb) (iso γ₂ γ hr a ha) = iso γ₁ γ hr c hc
  iso_right {q' : B.graph.Point} {r' : Fin Q.graph.arcs} (γ' : B.graph.Track q' (.inl r'))
    {q₁ q₂ : Q.Point} {r : Fin Q.graph.arcs} (β : Q.Detour q₁ q₂) (γ₂ : Q.Track q₂ (.inl r))
    (γ₁ : Q.Track q₁ (.inl r)) (hγ : β.trans γ₂ = γ₁) (hr : r' = r) {a b c : G}
    (hb : GGraph.elem φ β = b) (ha hc) (h : a * b = c) :
    S.action.compIso h (iso γ' γ₁ hr a ha) (Q.colouring.iso β γ₂ γ₁ hγ b hb) = iso γ' γ₂ hr c hc
  hom_eq {q' : B.graph.Point} {q : Q.Point} {c : Fin Q.graph.coupons}
    (γ' : B.graph.Track q' (.inr c)) (γ : Q.Track q (.inr c)) (a : G)
    (ha : GGraph.DiffersBy φ B.graph.rep h γ' γ a)
    (hl : ∀ top i, GGraph.DiffersBy φ B.graph.rep h (GGraph.leg γ' top i) (GGraph.leg γ top i) a) :
    let E (top : Bool) : v.base γ' top ≅ (S.action.F a).obj (Q.colouring.base γ top) :=
      tensorIso _ rfl fun i => signedIso _ (iso _ _ rfl a (hl top i)) rfl
    v.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (Q.colouring.hom γ)

variable {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} (B : Basing Q.toXGraph h)

/-- The `G`-graph with its base points is embedded in that with the other ones. -/
def Basing.embedding : (Q.withMap h).toMappedGraph.Embedding B.graph id where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := Q.space.orientation.isPreserving_id
  arc := id
  coupon := id
  legs_eq c top := .symm <|
    (congrArg (List.map · (Q.graph.legs c top)) Prod.map_id).trans (List.map_id _)
  arc_eq _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  map_eq _ _ e := congrArg h.1.1 (Subtype.ext e)

/-- **Colourings for other base points exist.** -/
theorem Basing.exists_shift : ∃ v : Colouring S φ B.graph.toGGraph, Nonempty (Shift Q B v) := by
  have hs : ∀ e, B.embedding.stratum e = e := congrFun Sum.map_id_id
  obtain ⟨v, hv⟩ := MappedGraph.exists_colouring B.graph (fun _ : Unit => Q.withMap h)
    (fun _ => id) (fun _ => B.embedding)
    ⟨fun e e' h => congrArg (Sigma.mk ()) ((hs e.2).symm.trans (h.trans (hs e'.2))),
      fun e => ⟨⟨(), e⟩, hs e⟩⟩
  obtain ⟨⟨F, iso, hl, hr, hn⟩, hF⟩ := hv ()
  obtain rfl : F = B.embedding := hF
  refine ⟨v, ⟨{
    iso := iso
    iso_left := ?_
    iso_right := ?_
    hom_eq := ?_ }⟩⟩
  · rintro q₁ q₂ r' β γ₂ γ₁ hγ q r γ e a b _ hb ha hc rfl
    exact (S.action.compIso_rfl _ _).trans (hl β γ₂ γ₁ hγ γ e a b hb ha hc).symm
  · rintro q' r' γ' q₁ q₂ r β γ₂ γ₁ hγ e a b _ hb ha hc rfl
    exact (S.action.compIso_rfl _ _).trans (hr γ' β γ₂ γ₁ hγ e a b hb ha hc).symm
  · intro q' q c γ' γ a ha hl
    exact hn γ' γ a ha

namespace Shift

variable {B} {v : Colouring S φ B.graph.toGGraph} (s : Shift Q B v) {P : ColouredXGraph S φ}
  {j : P.space.W → Q.space.W} (F : P.Part Q h j)

section Part

variable {q' : B.graph.Point} {r' : Fin Q.graph.arcs} (γ' : B.graph.Track q' (.inl r'))
  {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = F.arc r) (a : G)
  (ha : GGraph.DiffersBy φ B.graph.rep F.map γ' γ a)

/-- A track of `Q` with the elements by which it differs from two others. -/
structure Via where
  /-- The base point. -/
  point : Q.Point
  /-- The track. -/
  track : Q.Track point (.inl r')
  /-- The first element. -/
  left : G
  /-- The second element. -/
  right : G
  differsBy_left : GGraph.DiffersBy φ B.graph.rep h γ' track left
  differsBy_right : GGraph.DiffersBy φ h F.map track γ right
  mul_eq : left * right = a

include ha in
theorem nonempty_via : Nonempty (Via F γ' γ a) := by
  obtain ⟨q, ⟨ρ⟩⟩ := Q.toXGraph.exists_track (.inl r')
  obtain ⟨b, hb⟩ := exists_elem_differsBy (φ := φ) h B.graph.rep γ' ρ rfl
  obtain ⟨c, hc⟩ := exists_elem_differsBy (φ := φ) F.map h ρ γ ha.1
  exact ⟨⟨q, ρ, b, c, hb, hc, differsBy_unique (DiffersBy.comp hb hc) ha⟩⟩

variable {F γ' γ a}

/-- The colours of a part through a track of `Q`. -/
def Via.iso (V : Via F γ' γ a) : v.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ) :=
  S.action.compIso V.mul_eq (s.iso γ' V.track rfl V.left V.differsBy_left)
    (F.colourIso V.track γ hr V.right V.differsBy_right)

theorem Via.iso_eq (V W : Via F γ' γ a) : V.iso s hr = W.iso s hr := by
  obtain ⟨q₁, ρ₁, l₁, r₁, hl₁, hr₁, rfl⟩ := V
  obtain ⟨q₂, ρ₂, l₂, r₂, hl₂, hr₂, hw⟩ := W
  obtain ⟨e, he⟩ := exists_elem_differsBy (φ := φ) h h ρ₁ ρ₂ rfl
  have hβ : (ρ₁.trans ρ₂.symm).trans ρ₂ = ρ₁ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain rfl := differsBy_unique hr₁ (DiffersBy.comp he hr₂)
  obtain rfl := differsBy_unique hl₂ (DiffersBy.comp hl₁ he)
  unfold Via.iso
  dsimp only
  rw [F.colourIso_detour _ ρ₂ ρ₁ hβ γ hr r₂ e (DiffersBy.elem_eq he) hr₂ hr₁,
    ← S.action.compIso_rfl, ← s.iso_right γ' _ ρ₂ ρ₁ hβ rfl (DiffersBy.elem_eq he) hl₁ hl₂ rfl,
    S.action.compIso_assoc]

end Part

/-- The part, with the other base points and colours. -/
def part (hj : MapsTo j P.points B.points) : P.Part ⟨B.graph.toGGraph, v⟩ B.graph.rep j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  keepsBoundary := F.keepsBoundary
  mapsTo_points := hj
  map := F.map
  arc := F.arc
  coupon := F.coupon
  isPart := F.isPart
  colourIso {_ _} γ' {_ _} γ hr a ha := (nonempty_via F γ' γ a ha).some.iso s hr
  colourIso_detour := by
    intro q q' r' β γ' γ'' hγ p r γ hr a b hb ha hba
    obtain ⟨V⟩ := nonempty_via F γ' γ a ha
    obtain ⟨q₁, ρ, l, r₁, hl, hr₁, rfl⟩ := V
    have hl' : GGraph.DiffersBy φ B.graph.rep h γ'' ρ (b * l) :=
      DiffersBy.comp (DiffersBy.of_trans_eq _ hγ hb) hl
    rw [← S.action.compIso_rfl, Via.iso_eq s hr _ ⟨q₁, ρ, l, r₁, hl, hr₁, rfl⟩,
      Via.iso_eq s hr _ ⟨q₁, ρ, b * l, r₁, hl', hr₁, mul_assoc _ _ _⟩]
    unfold Via.iso
    dsimp only
    rw [← S.action.compIso_assoc _ _ _ rfl (mul_assoc _ _ _),
      s.iso_left β γ' γ'' hγ ρ rfl hb hl hl' rfl]
  colourIso_detour' := by
    intro q r' γ' p p' r β γ γ'' hγ hr a b hb ha hab
    obtain ⟨V⟩ := nonempty_via F γ' γ'' a ha
    obtain ⟨q₁, ρ, l, r₁, hl, hr₁, rfl⟩ := V
    have hr' : GGraph.DiffersBy φ h F.map ρ γ (r₁ * b) :=
      DiffersBy.comp hr₁ (DiffersBy.of_trans_eq _ hγ hb)
    rw [← S.action.compIso_rfl, Via.iso_eq s hr _ ⟨q₁, ρ, l, r₁, hl, hr₁, rfl⟩,
      Via.iso_eq s hr _ ⟨q₁, ρ, l, r₁ * b, hl, hr', (mul_assoc _ _ _).symm⟩]
    unfold Via.iso
    dsimp only
    rw [F.colourIso_detour' ρ β γ γ'' hγ hr r₁ b hb hr₁ hr', ← S.action.compIso_rfl,
      S.action.compIso_assoc]
  hom_eq := by
    intro q p c γ' γ a ha
    obtain ⟨o, ⟨ρ⟩⟩ := Q.toXGraph.exists_track (.inr (F.coupon c))
    obtain ⟨b, hb⟩ := exists_elem_differsBy (φ := φ) h B.graph.rep γ' ρ rfl
    obtain ⟨d, hd⟩ := exists_elem_differsBy (φ := φ) F.map h ρ γ ha.1
    obtain rfl := differsBy_unique (DiffersBy.comp hb hd) ha
    have hl : ∀ top i, GGraph.DiffersBy φ B.graph.rep h (GGraph.leg γ' top i)
        (GGraph.leg ρ top i) b := fun top i => hb.trans_mk _ _ fun _ => rfl
    have h₁ := s.hom_eq γ' ρ b hb hl
    have h₂ := F.hom_eq ρ γ d hd
    extract_lets E₁ at h₁
    extract_lets E₂ at h₂
    intro E
    have key : ∀ top, E top = S.action.compIso rfl (E₁ top) (E₂ top) := by
      intro top
      refine Eq.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
        (tensorIso_transIso (S.action.mulIso rfl) rfl _ _ _ _)
      refine Eq.trans (congrArg (signedIso _ · _) ?_)
        (signedIso_transIso (S.action.mulIso rfl) _ _ rfl _ _)
      exact Via.iso_eq s _ _
        ⟨o, GGraph.leg ρ top i, b, d, hl top i, F.isPart.differsBy_leg hd top i, rfl⟩
    rw [key, key]
    exact comp_transIso_hom _ h₁ h₂

/-- The colours can be compared through any track. -/
theorem part_colourIso (hj : MapsTo j P.points B.points) {q' : B.graph.Point}
    {r' : Fin Q.graph.arcs} (γ' : B.graph.Track q' (.inl r')) {q : Q.Point}
    {r'' : Fin Q.graph.arcs} (ρ : Q.Track q (.inl r'')) {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (hr) (hr' : r' = r'') (hr'' : r'' = F.arc r) {a b c : G}
    (h : a * b = c) (ha hb hc) :
    (s.part F hj).colourIso γ' γ hr c hc =
      S.action.compIso h (s.iso γ' ρ hr' a ha) (F.colourIso ρ γ hr'' b hb) := by
  subst hr'
  exact Via.iso_eq s hr _ ⟨q, ρ, a, b, ha, hb, h⟩

end Shift

end Supplements.GraphHQFT

end
