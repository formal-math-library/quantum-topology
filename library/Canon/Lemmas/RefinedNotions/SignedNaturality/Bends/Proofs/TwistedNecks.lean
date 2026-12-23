/-
Theories of necks along natural isomorphisms of theories of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceSquares

/-!
# Natural isomorphisms of theories of circles

Two theories of circles on one surface may have isomorphic objects, such that the changes of the
complex structure and of the circles correspond to each other.  Then theories of necks for the one
are theories of necks for the other one.

## Main definitions

* `RefinedNotions.SignedNaturality.CircleTheory.NaturalIso`: natural isomorphisms.
* `RefinedNotions.SignedNaturality.NeckTheory.twist`: the theory of necks along them.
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

/-- A *natural isomorphism* of two theories of circles on one surface. -/
structure CircleTheory.NaturalIso (K L : CircleTheory f m C) where
  /-- The isomorphism of the objects of a path. -/
  iso {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
    (r : CirclePath S ha hb hx Z) : K.obj r ≅ L.obj r
  /-- Changes of the complex structure. -/
  transport {S : TupleSystem E} {a b : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b} {hk hS hord}
    {Y Z : MarkedSurface E.Surface} (r : CirclePath S ha hb hx Y) (q : CirclePath S ha hb hx Z) :
    (K.transport hk hS hord r q).hom ≫ (iso q).hom =
      (iso r).hom ≫ (L.transport hk hS hord r q).hom
  /-- Changes of the upper circles. -/
  upperHom {S : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a, b, b'] {0} {1, 2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha hb' hx' Z) :
    K.upperHom h r q ≫ (iso q).hom = (iso r).hom ≫ L.upperHom h r q
  /-- Changes of the lower circles. -/
  lowerHom {S : TupleSystem E} {a a' b : CircleFamily E} {ha : IsDiagramFamily E a}
    {ha' : IsDiagramFamily E a'} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a' b} {Z : MarkedSurface E.Surface}
    (h : IsSided m f S ![a', a, b] {0, 1} {2}) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S ha' hb hx' Z) :
    K.lowerHom h r q ≫ (iso q).hom = (iso r).hom ≫ L.lowerHom h r q
  /-- The same families are exchanged. -/
  exchanged {S S' : TupleSystem E} {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} :
    K.Exchanged S S' c σ → L.Exchanged S S' c σ
  /-- Exchanges of the upper circles. -/
  turnHom {S S' : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface}
    (h : K.Exchanged S S' ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) :
    K.turnHom h r q ≫ (iso q).hom = (iso r).hom ≫ L.turnHom (exchanged h) r q

namespace CircleTheory.NaturalIso

variable {K L : CircleTheory f m C} (e : K.NaturalIso L)

/-- Changes and exchanges of the upper circles. -/
theorem exists_isTurn {S S' : TupleSystem E} {a b b' : CircleFamily E} {ha : IsDiagramFamily E a}
    {hb : IsDiagramFamily E b} {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b}
    {hx' : CurveFamily.Crosses a b'} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    {q : CirclePath S' ha hb' hx' Z} {t : K.obj r ⟶ K.obj q} (h : K.IsTurn r q t) :
    ∃ t', L.IsTurn r q t' ∧ t ≫ (e.iso q).hom = (e.iso r).hom ≫ t' := by
  obtain ⟨h, -⟩ | ⟨h, -⟩ := h
  · exact ⟨_, .upper h _, e.upperHom h r _⟩
  · exact ⟨_, .exchange (e.exchanged h) _, e.turnHom h r _⟩

/-- The identifications of the objects of related families of circles. -/
theorem vertexIso_comp {S : TupleSystem E}
    {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (v v' : CircleVertex m f S Q a₀ b₀) :
    (K.vertexIso hQ hR v v').hom ≫ (e.iso v'.path).hom =
      (e.iso v.path).hom ≫ (L.vertexIso hQ hR v v').hom := by
  have h := L.isEdgeRelation_vertexIso (f := f) (S := S) hQ hR
  have key : K.IsEdgeRelation fun v v' : CircleVertex m f S Q a₀ b₀ =>
      fun g : K.complex v ⟶ K.complex v' =>
        g ≫ (e.iso v'.path).hom = (e.iso v.path).hom ≫ (L.vertexIso hQ hR v v').hom :=
    { upper := fun v c hc hx hc₀ hs q h' h'' => by
        rw [h.upper v q h' h'']
        exact e.upperHom h' v.path q
      lower := fun v c hc hx hc₀ hs q h' h'' => by
        rw [h.lower v q h' h'']
        exact e.lowerHom h' v.path q
      transport := fun v Z q hk hS hord h' => by
        rw [h.transport v q h']
        exact e.transport v.path q
      comp := fun {v v' v'' g g'} hg hg' => by
        rw [Category.assoc, hg', reassoc_of% hg, L.vertexIso_comp]
      inv := fun {v v' g} hg => by
        rw [Iso.inv_comp_eq, ← Category.assoc, hg, Category.assoc, L.vertexIso_comp,
          L.vertexIso_self]
        exact (Category.comp_id _).symm }
  exact key.vertexIso hQ hR v v'

end CircleTheory.NaturalIso

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {K L : CircleTheory f m C}
  {K' L' : CircleTheory (E := N.model hc) f m C}

/-- The maps `x ↦ x × {p}` along natural isomorphisms. -/
def NeckMaps.twist (B : NeckMaps hc L L') (e : K.NaturalIso L)
    (e' : CircleTheory.NaturalIso (E := N.model hc) K' L') : NeckMaps hc K K' where
  IsNeck p _ _ _ _ _ _ _ r _ _ _ _ _ _ _ q g :=
    B.IsNeck p r q ((e.iso r).inv ≫ g ≫ (e'.iso q).hom)

variable {B : NeckMaps hc L L'} {e : K.NaturalIso L}
  {e' : CircleTheory.NaturalIso (E := N.model hc) K' L'}

/-- Maps for the coordinate circles of the torus. -/
theorem NeckMaps.HasNecks.twist {B : NeckMaps hc L L'} {S : TupleSystem E} {a b : CircleFamily E}
    {hNa : N.Misses a} {hNb : N.Misses b} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    {X : MarkedSurface (N.model hc).Surface} {P : EndomorphismPath
      𝓘(ℝ, Fin (N.model hc).d → ℂ) (SymmetricProductSpace X.Carrier (N.model hc).d)}
    (h : B.HasNecks hNa hNb r P) (e : K.NaturalIso L)
    (e' : CircleTheory.NaturalIso (E := N.model hc) K' L') :
    (B.twist e e').HasNecks hNa hNb r P := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, fun S' hS O hO => ?_⟩
  obtain ⟨q, hq, g, hg⟩ := h S' hS O hO
  refine ⟨q, hq, (e.iso r).hom ≫ g ≫ (e'.iso ⟨A, q⟩).inv, ?_⟩
  change B.IsNeck _ _ _ _
  simpa using hg

section Squares

variable {a : Fin 3 → CircleFamily E} {H : AreFamilies E a} {ha : ∀ i, N.Misses (a i)}
  {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {S S₂ : TupleSystem E}
  {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)} {h₂ : IsDiagramFamily E (a 2)}
  {h₀₁ : CurveFamily.Crosses (a 0) (a 1)} {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
  {h₁₂ : CurveFamily.Crosses (a 1) (a 2)} {Z : MarkedSurface E.Surface}
  {X : MarkedSurface (N.model hc).Surface} {Δ : MultiAnalyticData (H.addCircle N hc ha hδ).multi}
  {P Q : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X} {p p' : AngleTorus}

/-- Squares of changes and exchanges of upper circles. -/
theorem NeckMaps.HasUpperSquare.twist {r : CirclePath S h₀ h₁ h₀₁ Z} {q : CirclePath S₂ h₀ h₂ h₀₂ Z}
    {t : K.obj r ⟶ K.obj q} {s : L.obj r ⟶ L.obj q}
    (hs : t ≫ (e.iso q).hom = (e.iso r).hom ≫ s)
    (h : B.HasUpperSquare H ha hδ Δ P Q p p' s) :
    (B.twist e e').HasUpperSquare H ha hδ Δ P Q p p' t := fun S' S₂' hS hS₂ => by
  obtain ⟨O, hO, O', hO', h⟩ := h S' S₂' hS hS₂
  refine ⟨O, hO, O', hO', fun r' q' hr hq hr' hq' hP hQ g g' t' hg hg' ht => ?_⟩
  obtain ⟨s', hs', e₁⟩ := e'.exists_isTurn ht
  exact comp_eq_comp_of_over (h r' q' hr hq hr' hq' hP hQ hg hg' hs') hs e₁
    (Iso.hom_inv_id_assoc _ _) (Iso.hom_inv_id_assoc _ _)

/-- Squares of changes of lower circles. -/
theorem NeckMaps.HasLowerSquare.twist {r : CirclePath S h₁ h₂ h₁₂ Z} {q : CirclePath S h₀ h₂ h₀₂ Z}
    {t : K.obj r ⟶ K.obj q} {s : L.obj r ⟶ L.obj q}
    (hs : t ≫ (e.iso q).hom = (e.iso r).hom ≫ s)
    (h : B.HasLowerSquare H ha hδ Δ P Q p p' s) :
    (B.twist e e').HasLowerSquare H ha hδ Δ P Q p p' t := fun S' hS hS₂ => by
  obtain ⟨O, hO, O', hO', h⟩ := h S' hS hS₂
  exact ⟨O, hO, O', hO', fun r' q' hr hq hr' hq' hP hQ g g' k hg hg' => comp_eq_comp_of_over
    (h r' q' hr hq hr' hq' hP hQ k hg hg') hs (e'.lowerHom k r' q') (Iso.hom_inv_id_assoc _ _)
      (Iso.hom_inv_id_assoc _ _)⟩

end Squares

/-- **The theory of necks** along natural isomorphisms. -/
def NeckTheory.twist (B : NeckTheory hc L L') (e : K.NaturalIso L)
    (e' : CircleTheory.NaturalIso (E := N.model hc) K' L') : NeckTheory hc K K' where
  toNeckMaps := B.toNeckMaps.twist e e'
  eq {p S a b ha hb hx Z r S' a' b' ha' hb' hx' X q g g'} h h' := by
    have := B.eq h h'
    rwa [cancel_epi, cancel_mono] at this
  isIso {p S a b ha hb hx Z r S' a' b' ha' hb' hx' X q g} h := by
    have := B.isIso h
    have e₁ : g = (e.iso r).hom ≫ ((e.iso r).inv ≫ g ≫ (e'.iso q).hom) ≫ (e'.iso q).inv := by simp
    rw [e₁]
    infer_instance
  transport_comp {S a b ha hb hx S' a' b' ha' hb' hx' X} q P P' h hk hS hord := by
    obtain ⟨O, hO, O', hO', h⟩ := B.transport_comp q h (hk := hk) (hS := hS) (hord := hord)
    refine ⟨O, hO, O', hO', fun r r' hr hr' p g hg => ?_⟩
    have := h r r' hr hr' hg
    change B.IsNeck _ _ _ _
    convert this using 1
    rw [Iso.inv_comp_eq, ← reassoc_of% e.transport, Iso.hom_inv_id_assoc, Category.assoc]
  comp_transport {S a b ha hb hx Z} r {S' a' b' ha' hb' hx' P P'} h {hk hS hord} := by
    obtain ⟨O, hO, O', hO', h⟩ := B.comp_transport r h (hk := hk) (hS := hS) (hord := hord)
    refine ⟨O, hO, O', hO', fun q q' hq hq' p g hg => ?_⟩
    have := h q q' hq hq' hg
    change B.IsNeck _ _ _ _
    convert this using 1
    rw [Category.assoc, Category.assoc, Category.assoc, e'.transport]
  turned {S a b ha hb hx Z} r hNa hNb σ hσ α β hα hβ S' Q' a₀' b₀' hQ' hR' hS' hX' X h₀ h₁ h₀₁ h₀'
      h₁' h₀₁' ra rb hs ra' rb' hs' q q' hq g hg := by
    have := B.turned r hNa hNb hσ hα hβ hQ' hR' hS' hX' q q' hq (ra := ra) (rb := rb) (hs := hs)
      (ra' := ra') (rb' := rb') (hs' := hs') hg
    change B.IsNeck _ _ _ _
    convert this using 1
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ g ≫ ·) (e'.vertexIso_comp hQ' hR' ⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, _, q⟩
      ⟨_, _, h₀', h₁', h₀₁', ra', rb', hs', X, q'⟩)
  upper {a} H ha M haM hM S S₂ n hn hn' Δ hΔ Z hZ h₀ h₁ h₂ h₀₁ h₀₂ r q hr hq t ht := by
    obtain ⟨s, hs, e₁⟩ := e.exists_isTurn ht
    refine (B.upper H ha haM hM hn hn' hΔ hZ hr hq hs).mono fun p ⟨σ, hσ, δ, hδ, h, h', h'', k⟩ =>
      ⟨σ, hσ, δ, hδ, h, h', h'', fun τ hτ => ?_⟩
    obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, k⟩ := k τ hτ
    exact ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, k.mono
      fun b ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, k₅, k₆⟩ =>
        ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, k₅.twist e e', k₆.twist e₁⟩⟩
  lower {a} H ha M haM hM S n hn hn' Δ hΔ Z hZ h₀ h₁ h₂ h₁₂ h₀₂ r q hr hq h := by
    refine (B.lower H ha haM hM hn hn' hΔ hZ hr hq h).mono fun p ⟨σ, hσ, hδ, h, h', k⟩ =>
      ⟨σ, hσ, hδ, h, h', fun τ hτ => ?_⟩
    obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, k⟩ := k τ hτ
    exact ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, k.mono fun b ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, k₅⟩ =>
      ⟨X, Δ', P', Q', k₁, k₂, k₃, k₄, k₅.twist (e.lowerHom _ _ _)⟩⟩
  birth {a} H ha S hS := by
    obtain ⟨T, hT, h⟩ := B.birth H ha hS
    refine ⟨T, hT, fun {S' S₂'} h₁ h₂ k => ?_⟩
    obtain ⟨X, r, q, h⟩ := h h₁ h₂ (e'.exchanged k)
    refine ⟨X, r, q, ?_⟩
    have : Mono (K'.turnHom k r q ≫ (e'.iso q).hom) := by
      rw [e'.turnHom]
      infer_instance
    exact mono_of_mono _ (e'.iso q).hom

end RefinedNotions.SignedNaturality
