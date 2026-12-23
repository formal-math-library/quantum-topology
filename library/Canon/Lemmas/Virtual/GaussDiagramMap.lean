/-
The Gauss diagram of a link in a thickened surface: existence, uniqueness, and invariance under
maps of the surface.
-/
import Canon.Virtual.GaussDiagramOf
import Canon.GaussDiagram.Reidemeister
import Canon.Lemmas.Virtual.SurfaceMap
import Canon.Lemmas.Virtual.Pairs
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The Gauss diagram of a link in a thickened surface  It collects the basic facts on the relation
`Virtual.SurfaceLink.HasGaussDiagram`:

* `Virtual.SurfaceLink.IsRegular.exists_hasGaussDiagram`: a link with regular projection has a
  Gauss diagram;
* `Virtual.SurfaceLink.HasGaussDiagram.exists_equiv`, `Virtual.SurfaceLink.HasGaussDiagram.iso`,
  `Virtual.SurfaceLink.HasGaussDiagram.virtualEquiv`,
  `Virtual.SurfaceLink.HasGaussDiagram.writhe_eq`: two Gauss diagrams of the same link differ by a
  renumbering of the arrows, so they give the same virtual link and have the same writhe;
* `Virtual.SurfaceLink.HasGaussDiagram.of_map`: if `g × id` carries the link of `P` to the link of
  `Q`, where `g` is injective on the projection of the link of `P` and preserves orientation at its
  points, then a Gauss diagram of `P` is a Gauss diagram of `Q`;
* `Virtual.SurfaceLink.HasGaussDiagram.of_flip`: if `g` carries the projection of the link of `P`
  to that of `Q` as before and the order of the heights over every double point is reversed, then
  the mirror image of a Gauss diagram of `P` is a Gauss diagram of `Q`;
* `Virtual.SurfaceLink.HasGaussDiagram.of_diffeomorph`,
  `Virtual.SurfaceLink.HasGaussDiagram.of_partialDiffeomorph`: the cases of an
  orientation-preserving diffeomorphism of the surfaces, and of an orientation-preserving
  diffeomorphism between open subsets of the surfaces, the first of which contains the projection
  of the link.  These are the moves of a diffeomorphism of product form and of a destabilisation
  along a vertical annulus.

The sign of a crossing is read off with the orientation of the surface, so it changes when that
orientation is reversed:

* `GaussDiagramB.changeSigns`: the Gauss diagram with the sign of every arrow changed; its writhe
  is the opposite one (`GaussDiagramB.writhe_changeSigns`);
* `Virtual.SurfaceLink.reverseSurface`: the same link in the same thickened surface, with the
  orientation of the surface reversed.  A Gauss diagram of the given pair, with all signs
  changed, is a Gauss diagram of it (`Virtual.SurfaceLink.HasGaussDiagram.reverseSurface`), and
  conversely (`Virtual.SurfaceLink.HasGaussDiagram.of_reverseSurface`);
* `Virtual.SurfaceLink.HasGaussDiagram.of_reversing_map`: if `g × id` carries the link of `P` to
  the link of `Q`, where `g` is injective on the projection of the link of `P` and reverses
  orientation at its points, then a Gauss diagram of `P`, with all signs changed, is a Gauss
  diagram of `Q`.  The cases of a diffeomorphism of the surfaces and of a diffeomorphism between
  open subsets are `Virtual.SurfaceLink.HasGaussDiagram.of_reversing_diffeomorph` and
  `Virtual.SurfaceLink.HasGaussDiagram.of_reversing_partialDiffeomorph`; the writhe changes its
  sign (`Virtual.SurfaceLink.HasGaussDiagram.writhe_eq_neg_of_reverses`);
* `Virtual.SurfaceLink.HasGaussDiagram.writhe_eq_zero_of_changeSigns`: a diagram which is a Gauss
  diagram of one pair both as it is and with all signs changed has writhe zero.  So a pair whose
  Gauss diagram has nonzero writhe is not related to its image under an orientation-reversing
  map of product form by a map of product form which preserves orientation;
* `Virtual.Witnesses.hopfPair_hasGaussDiagram`,
  `Virtual.Witnesses.hopfPair_reverseSurface_hasGaussDiagram`: the virtual Hopf link has one
  positive arrow, and in the torus with the reversed orientation the arrow is negative.
-/

open scoped Manifold ContDiff

namespace Virtual.SurfaceLink

variable {P Q : SurfaceLink}

/-- A link in a thickened surface whose projection to the surface is regular has a Gauss
diagram. -/
theorem IsRegular.exists_hasGaussDiagram (h : P.IsRegular) :
    ∃ G : GaussDiagramB P.n, P.HasGaussDiagram G := by
  obtain ⟨G, hG⟩ := exists_gaussDiagram_of_link P.link
    (fun i t h0 => h.1 i t (by
      have h1 : mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) t = 0 := h0
      show mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) t (1 : ℝ) = 0
      rw [h1]
      rfl))
    h.2.1 h.2.2
    (fun i s j t =>
      IsPositivePair (P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t))
  exact ⟨G, h, hG⟩

/-- Two Gauss diagrams of the same link in a thickened surface differ by a renumbering of the
arrows: a bijection between their arrows carries the cyclic word of each circle of the first to
the cyclic word of the same circle of the second, and keeps the signs. -/
theorem HasGaussDiagram.exists_equiv {G G' : GaussDiagramB P.n} (h : P.HasGaussDiagram G)
    (h' : P.HasGaussDiagram G') :
    ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) :=
  GaussDiagramB.exists_equiv_of_crossings
    (cross := fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
    (pos := fun i s j t =>
      IsPositivePair (P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t))
    h.2 h'.2

/-- Two Gauss diagrams of the same link in a thickened surface differ by a renumbering. -/
theorem HasGaussDiagram.iso {G G' : GaussDiagramB P.n} (h : P.HasGaussDiagram G)
    (h' : P.HasGaussDiagram G') : G.Iso G' := by
  obtain ⟨σ, h1, h2⟩ := h.exists_equiv h'
  exact ⟨1, σ, h1, h2⟩

/-- Two Gauss diagrams of the same link in a thickened surface give the same virtual link. -/
theorem HasGaussDiagram.virtualEquiv {G G' : GaussDiagramB P.n} (h : P.HasGaussDiagram G)
    (h' : P.HasGaussDiagram G') : G.VirtualEquiv G' :=
  Relation.EqvGen.rel _ _ (Or.inl (h.iso h'))

/-- Two Gauss diagrams of the same link in a thickened surface have the same number of arrows and
the same writhe. -/
theorem HasGaussDiagram.writhe_eq {G G' : GaussDiagramB P.n} (h : P.HasGaussDiagram G)
    (h' : P.HasGaussDiagram G') : G.arrows = G'.arrows ∧ G.writhe = G'.writhe := by
  obtain ⟨σ, -, h2⟩ := h.exists_equiv h'
  refine ⟨by simpa using Fintype.card_congr σ, ?_⟩
  unfold GaussDiagramB.writhe
  exact Fintype.sum_equiv σ _ _ fun a => by rw [h2 a]

/-- Let `g` be a map from the surface of `P` to the surface of `Q` such that `g × id` carries each
component of the link of `P` to the component of the link of `Q` with the same label.  If `g` is
injective on the projection of the link of `P` and preserves orientation at its points, then every
Gauss diagram of `P` is a Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_map (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) : Q.HasGaussDiagram (h ▸ G) :=
  gaussDiagram_of_map h g hinj ho hl G hG

/-- Exchanging the heights mirrors the Gauss diagram.  Let `g` be a map from the surface of `P` to
the surface of `Q` which carries the projection of each component of the link of `P` to the
projection of the component of the link of `Q` with the same label, is injective on the projection
of the link of `P` and preserves orientation at its points.  If the order of the heights is
reversed, that is, of two points of the link of `P` over the same point of the surface the first
is below the second exactly when the corresponding first point of the link of `Q` is above the
second, then the mirror image of every Gauss diagram of `P`, with every arrow reversed and every
sign changed, is a Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_flip (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (hflip : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s ↔ P.height i s < P.height j t))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) : Q.HasGaussDiagram (h ▸ G.mirror) :=
  gaussDiagram_of_flip h g hinj ho hproj hflip G hG

/-- A diffeomorphism of product form keeps the Gauss diagram: if `f` is an orientation-preserving
diffeomorphism from the surface of `P` onto the surface of `Q` and `f × id` carries each component
of the link of `P` to the component of the link of `Q` with the same label, then every Gauss
diagram of `P` is a Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_diffeomorph (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S) (h : P.n = Q.n)
    (hf : P.orientation.Preserves Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) : Q.HasGaussDiagram (h ▸ G) :=
  hG.of_map h f (fun _ _ _ _ hst => f.injective hst) (fun i t => hf (P.proj i t)) hl

/-- A destabilisation along a vertical annulus keeps the Gauss diagram: if `g` is a diffeomorphism
from an open subset of the surface of `P` that contains the projection of the link of `P` onto an
open subset of the surface of `Q`, which preserves orientation, and `g × id` carries each
component of the link of `P` to the component of the link of `Q` with the same label, then every
Gauss diagram of `P` is a Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_partialDiffeomorph
    (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n)
    (hsrc : ∀ i t, (P.link i t).1 ∈ g.source)
    (ho : ∀ x ∈ g.source, P.orientation.PreservesAt Q.orientation g x)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) : Q.HasGaussDiagram (h ▸ G) :=
  hG.of_map h g (fun i j s t hst => g.injOn (hsrc i s) (hsrc j t) hst)
    (fun i t => ho _ (hsrc i t)) hl

end Virtual.SurfaceLink

/-! ### Reversing the orientation of the surface -/

namespace GaussDiagramB

variable {n : ℕ}

/-- The Gauss diagram with the sign of every arrow changed; the arrows stay where they are. -/
def changeSigns (G : GaussDiagramB n) : GaussDiagramB n where
  arrows := G.arrows
  circle := G.circle
  nodup := G.nodup
  mem_iff := G.mem_iff
  sign a := -G.sign a

/-- Changing the sign of every arrow changes the sign of the writhe. -/
theorem writhe_changeSigns (G : GaussDiagramB n) : G.changeSigns.writhe = -G.writhe := by
  show ∑ a : Fin G.arrows, ((-G.sign a : ℤˣ) : ℤ) = -∑ a : Fin G.arrows, (G.sign a : ℤ)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Units.val_neg _

/-- Changing the signs commutes with the transport of a Gauss diagram along an equality of the
numbers of circles. -/
theorem changeSigns_cast {m : ℕ} (h : n = m) (G : GaussDiagramB n) :
    (h ▸ G).changeSigns = h ▸ G.changeSigns := by
  subst h
  rfl

/-- Changing the sign of every crossing changes the signs of the Gauss diagram.  If the Gauss
diagram `G` records the crossings `cross` with the signs `pos`, and `pos'` holds at a crossing
exactly when `pos` fails there, then `G` with all signs changed records the crossings `cross`
with the signs `pos'`. -/
theorem isGaussDiagramOfCrossings_changeSigns {cross pos pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    (hp : ∀ i s j t, cross i s j t → (pos' i s j t ↔ ¬ pos i s j t)) {G : GaussDiagramB n}
    (hG : Virtual.IsGaussDiagramOfCrossings cross pos G) :
    Virtual.IsGaussDiagramOfCrossings cross pos' G.changeSigns := by
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := hG
  refine ⟨ends, θ, h1, h2, h3, fun a i j hi hj => ?_, h5⟩
  obtain ⟨hcr, hsg⟩ := h4 a i j hi hj
  refine ⟨hcr, ?_⟩
  show -G.sign a = 1 ↔ pos' i (θ (a, false)) j (θ (a, true))
  rw [hp _ _ _ _ hcr, ← hsg]
  rcases Int.units_eq_one_or (G.sign a) with h | h <;> rw [h] <;> decide

end GaussDiagramB

namespace Virtual.SurfaceLink

variable {P Q : SurfaceLink}

/-- The same link in the same thickened surface, with the orientation of the surface reversed. -/
noncomputable def reverseSurface (P : SurfaceLink) : SurfaceLink :=
  { P with orientation := -P.orientation }

/-- The identity is an orientation-reversing diffeomorphism from the surface onto the surface
with the reversed orientation. -/
theorem reverses_refl_reverseSurface (P : SurfaceLink) :
    P.orientation.Reverses P.reverseSurface.orientation
      (Diffeomorph.refl P.model P.S ∞ : P.S → P.S) :=
  Manifold.Orientation.reverses_neg_iff.mpr (Manifold.Orientation.preserves_diffeomorph_refl _)

/-- At a crossing of a regular projection, the pair of projected tangent vectors, upper branch
first, is positive for the reversed orientation of the surface exactly when it is not positive for
the orientation of the surface. -/
theorem isPositivePair_neg_iff (hP : P.IsRegular) {i j : Fin P.n} {s t : ℝ}
    (hx : P.proj i s = P.proj j t) (hne : P.height i s ≠ P.height j t) :
    IsPositivePair (-P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t) ↔
      ¬ IsPositivePair (P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t) := by
  have hli := hP.2.2 i j s t hx hne
  constructor
  · intro h hpos
    exact not_positivePair_swap P.finrank_eq _ _ _ hpos
      ((positivePair_neg_iff P.finrank_eq _ _ _).mp h)
  · intro hn
    exact (positivePair_neg_iff P.finrank_eq _ _ _).mpr
      ((positivePair_or_swap P.finrank_eq P.finrank_eq _ _ _ hli).resolve_left hn)

/-- Reversing the orientation of the surface changes the sign of every crossing: if `G` is a Gauss
diagram of `P`, then `G` with all signs changed is a Gauss diagram of `P` with the orientation of
the surface reversed. -/
theorem HasGaussDiagram.reverseSurface {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    P.reverseSurface.HasGaussDiagram G.changeSigns :=
  ⟨hG.1, GaussDiagramB.isGaussDiagramOfCrossings_changeSigns
    (fun _ _ _ _ hc => isPositivePair_neg_iff hG.1 hc.1 (ne_of_gt hc.2)) hG.2⟩

/-- If `G` is a Gauss diagram of `P` with the orientation of the surface reversed, then `G` with
all signs changed is a Gauss diagram of `P`. -/
theorem HasGaussDiagram.of_reverseSurface {G : GaussDiagramB P.n}
    (hG : P.reverseSurface.HasGaussDiagram G) : P.HasGaussDiagram G.changeSigns := by
  have hreg : P.IsRegular := hG.1
  refine ⟨hreg, GaussDiagramB.isGaussDiagramOfCrossings_changeSigns (fun i s j t hc => ?_) hG.2⟩
  exact iff_not_comm.mp (isPositivePair_neg_iff hreg hc.1 (ne_of_gt hc.2))

/-- An orientation-reversing map of the surfaces changes the sign of every crossing.  Let `g` be
a map from the surface of `P` to the surface of `Q` such that `g × id` carries each component of
the link of `P` to the component of the link of `Q` with the same label.  If `g` is injective on
the projection of the link of `P` and reverses orientation at its points, that is, preserves
orientation there into the surface of `Q` with the reversed orientation, then every Gauss diagram
of `P`, with all signs changed, is a Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_reversing_map (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt (-Q.orientation) g (P.proj i t))
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    Q.HasGaussDiagram (h ▸ G.changeSigns) := by
  have h1 : Q.reverseSurface.HasGaussDiagram (h ▸ G) :=
    hG.of_map (Q := Q.reverseSurface) h g hinj ho hl
  have h2 := h1.of_reverseSurface
  rwa [GaussDiagramB.changeSigns_cast] at h2

/-- An orientation-reversing diffeomorphism of product form changes the sign of every crossing:
if `f` is an orientation-reversing diffeomorphism from the surface of `P` onto the surface of `Q`
and `f × id` carries each component of the link of `P` to the component of the link of `Q` with
the same label, then every Gauss diagram of `P`, with all signs changed, is a Gauss diagram of
`Q`. -/
theorem HasGaussDiagram.of_reversing_diffeomorph (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S)
    (h : P.n = Q.n) (hf : P.orientation.Reverses Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    Q.HasGaussDiagram (h ▸ G.changeSigns) :=
  hG.of_reversing_map h f (fun _ _ _ _ hst => f.injective hst) (fun i t => hf (P.proj i t)) hl

/-- An orientation-reversing diffeomorphism between open subsets of the surfaces changes the sign
of every crossing: if `g` is a diffeomorphism from an open subset of the surface of `P` that
contains the projection of the link of `P` onto an open subset of the surface of `Q`, which
reverses orientation, and `g × id` carries each component of the link of `P` to the component of
the link of `Q` with the same label, then every Gauss diagram of `P`, with all signs changed, is a
Gauss diagram of `Q`. -/
theorem HasGaussDiagram.of_reversing_partialDiffeomorph
    (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n)
    (hsrc : ∀ i t, (P.link i t).1 ∈ g.source)
    (ho : ∀ x ∈ g.source, P.orientation.PreservesAt (-Q.orientation) g x)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    Q.HasGaussDiagram (h ▸ G.changeSigns) :=
  hG.of_reversing_map h g (fun i j s t hst => g.injOn (hsrc i s) (hsrc j t) hst)
    (fun i t => ho _ (hsrc i t)) hl

/-- An orientation-reversing diffeomorphism of product form keeps the number of crossings and
changes the sign of the writhe. -/
theorem HasGaussDiagram.writhe_eq_neg_of_reverses (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S)
    (h : P.n = Q.n) (hf : P.orientation.Reverses Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} {G' : GaussDiagramB Q.n} (hG : P.HasGaussDiagram G)
    (hG' : Q.HasGaussDiagram G') : G'.arrows = G.arrows ∧ G'.writhe = -G.writhe := by
  obtain ⟨h1, h2⟩ := hG'.writhe_eq (hG.of_reversing_diffeomorph f h hf hl)
  obtain ⟨h3, h4⟩ := GaussDiagramB.arrows_cast_and_writhe_cast h G.changeSigns
  exact ⟨h1.trans h3, by rw [h2, h4, GaussDiagramB.writhe_changeSigns]⟩

/-- A Gauss diagram which is a Gauss diagram of `Q` both as it is and with all signs changed, up
to transport along equalities of the numbers of circles, has writhe zero. -/
theorem HasGaussDiagram.writhe_eq_zero_of_changeSigns {m : ℕ} {G : GaussDiagramB m}
    (h h' : m = Q.n) (h1 : Q.HasGaussDiagram (h ▸ G))
    (h2 : Q.HasGaussDiagram (h' ▸ G.changeSigns)) : G.writhe = 0 := by
  have h3 := (h1.writhe_eq h2).2
  rw [(GaussDiagramB.arrows_cast_and_writhe_cast h G).2,
    (GaussDiagramB.arrows_cast_and_writhe_cast h' G.changeSigns).2,
    GaussDiagramB.writhe_changeSigns] at h3
  omega

end Virtual.SurfaceLink

/-! ### The virtual Hopf link -/

namespace Virtual.Witnesses

open Virtual.SurfaceLink

/-- Two circles joined by one arrow of sign `s`, from the first circle to the second. -/
abbrev hopfGauss (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(↑[((0 : Fin 1), false)] : Cycle (Fin 1 × Bool)), ↑[((0 : Fin 1), true)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => s

/-- The Gauss diagram of the virtual Hopf link, the meridian of the torus at level two thirds over
the longitude at level one third: one arrow from the circle of the meridian to the circle of the
longitude, of sign `1` for the standard orientation of the torus. -/
theorem hopfPair_hasGaussDiagram : hopfPair.HasGaussDiagram (hopfGauss 1) := by
  have hlt : ((third : unitInterval) : ℝ) < ((twoThirds : unitInterval) : ℝ) := by
    norm_num [third, twoThirds]
  have hpi := Real.pi_pos
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  refine ⟨hopfPairAt_isRegular _ _ _ _ _, fun i => ![[((0 : Fin 1), false)], [(0, true)]] i,
    fun _ => 0, fun i => ?_, fun i => ?_, fun _ => ⟨le_rfl, by positivity⟩,
    fun (a : Fin 1) (i : Fin 2) (j : Fin 2) hi hj => ?_, fun i s j t hs hs' ht ht' hc => ?_⟩
  · rcases h2 i with rfl | rfl <;> rfl
  · rcases h2 i with rfl | rfl <;> simp
  · have hi0 : i = 0 := by
      rcases h2 i with rfl | rfl
      · rfl
      · simp at hi
    have hj1 : j = 1 := by
      rcases h2 j with rfl | rfl
      · simp at hj
      · rfl
    subst hi0 hj1
    exact ⟨(hopfPairAt_cross_iff_of_lt _ _ _ _ _ hlt 0 1 le_rfl (by positivity) le_rfl
      (by positivity)).2 ⟨rfl, rfl, rfl, rfl⟩, iff_of_true rfl (hopfPairAt_pos _ _ _ _ _)⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (hopfPairAt_cross_iff_of_lt _ _ _ _ _ hlt i j hs hs' ht ht').1 hc
    exact ⟨0, by simp, by simp, rfl, rfl⟩

/-- With the orientation of the torus reversed, the arrow of the virtual Hopf link is negative. -/
theorem hopfPair_reverseSurface_hasGaussDiagram :
    hopfPair.reverseSurface.HasGaussDiagram (hopfGauss (-1)) :=
  hopfPair_hasGaussDiagram.reverseSurface

end Virtual.Witnesses
