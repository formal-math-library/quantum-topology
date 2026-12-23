/-
Isotopic ideal triangulations of a marked surface and of its punctured surface.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.SharedLemmasB.PunctureIsotopy
import Canon.Surface.IdealTriangulation.Moves

/-!
# The two relations of isotopy between ideal triangulations agree

An ideal triangulation lives on a punctured surface, or on the surface with its marked points put
back.  In the first form two of them are isotopic through homeomorphisms of the punctured surface,
in the second through a level-preserving homeomorphism of the cylinder over the compact surface that
fixes the marked points.  For triangulations with the same edges the two relations are the same,
because an isotopy of the punctured surface extends over the marked points; and every smooth
positively oriented triangulation of the first kind has the edges of one of the second.

## Main results

* `SharedLemmasB.TriangulationIsotopy.isReindexing_iff`: the relations with a renumbering of the
  edges.
* `SharedLemmasB.TriangulationIsotopy.isIsotopic_iff`: the relation for numbered edges.
* `SharedLemmasB.TriangulationIsotopy.exists_isReindexing_iff`: smooth triangulations are compared in
  this way.
-/

open Set
open scoped Manifold

namespace SharedLemmasB.TriangulationIsotopy

variable {M : Canon.MarkedSurface} {F E F' E' : Type*}

/-- A homeomorphism of the punctured surface is isotopic to the identity exactly when it restricts
one of the surface that is isotopic to the identity relative to the marked points. -/
theorem isotopicB_refl_iff {h : M.punctured ≃ₜ M.punctured} :
    (Homeomorph.refl M.punctured).IsotopicB h ↔
      ∃ φ : M.carrier ≃ₜ M.carrier, Canon.MarkedSurface.IsIsotopicToId φ ∧
        ∀ x : M.punctured, φ x = h x := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hfin : (M.punctured : Set M.carrier)ᶜ.Finite := by
    rw [show (M.punctured : Set M.carrier) = (M.marked : Set M.carrier)ᶜ from rfl, compl_compl]
    exact M.marked.finite_toSet
  have hmem : ∀ x, x ∉ M.punctured ↔ x ∈ M.marked := fun x => not_not
  rw [PunctureIsotopy.isotopicB_refl_iff hfin]
  constructor
  · rintro ⟨φ, G, hφ, hlev, h0, h1, hfix⟩
    exact ⟨φ, ⟨G, hlev, h0, h1, fun t p hp => hfix t p ((hmem p).2 hp)⟩, hφ⟩
  · rintro ⟨φ, ⟨G, hlev, h0, h1, hfix⟩, hφ⟩
    exact ⟨φ, G, hφ, hlev, h0, h1, fun t p hp => hfix t p ((hmem p).1 hp)⟩

/-- A homeomorphism of the surface that is isotopic to the identity relative to the marked points
restricts to the punctured surface. -/
theorem exists_restrict {φ : M.carrier ≃ₜ M.carrier} (hφ : Canon.MarkedSurface.IsIsotopicToId φ) :
    ∃ h : M.punctured ≃ₜ M.punctured, ∀ x : M.punctured, φ x = h x := by
  refine ⟨φ.subtype fun x => not_congr ⟨fun hx => ?_, fun hx => ?_⟩, fun x => rfl⟩
  · rwa [hφ.apply_marked hx]
  · rwa [φ.injective (hφ.apply_marked hx)] at hx

variable {T : Surface.IdealTriangulation M.punctured F E}
  {T' : Surface.IdealTriangulation M.punctured F' E'} {U U' : Canon.IdealTriangulation M}
  {e : Fin U.numEdges ≃ E} {e' : Fin U'.numEdges ≃ E'}

/-- **The two relations agree.**  For triangulations of the marked surface and of the punctured
surface with the same edges, a renumbering of the edges comes from an isotopy of the one kind
exactly when it comes from one of the other. -/
theorem isReindexing_iff (hU : ∀ i, (U.edge i).inner = Subtype.val '' T.edgeSet (e i))
    (hU' : ∀ i, (U'.edge i).inner = Subtype.val '' T'.edgeSet (e' i))
    (σ : Fin U.numEdges ≃ Fin U'.numEdges) :
    Canon.IdealTriangulation.IsReindexing U' U σ ↔
      T.IsIsotopic T' (e.symm.trans (σ.trans e')) := by
  have key : ∀ (φ : M.carrier ≃ₜ M.carrier) (h : M.punctured ≃ₜ M.punctured),
      (∀ x : M.punctured, φ x = h x) → ((∀ i, φ '' (U.edge i).inner = (U'.edge (σ i)).inner) ↔
        ∀ a, h '' T.edgeSet a = T'.edgeSet (e.symm.trans (σ.trans e') a)) := fun φ h hφ => by
    have himage : ∀ A : Set M.punctured, φ '' (Subtype.val '' A) = Subtype.val '' (h '' A) :=
      fun A => by simp only [image_image, hφ]
    rw [← e.forall_congr_right (q := fun a => h '' T.edgeSet a = _)]
    refine forall_congr' fun i => ?_
    rw [hU, hU', himage, Subtype.val_injective.image_injective.eq_iff]
    simp
  constructor
  · rintro ⟨φ, hφ, hi⟩
    obtain ⟨h, hh⟩ := exists_restrict hφ
    exact ⟨h, isotopicB_refl_iff.2 ⟨φ, hφ, hh⟩, (key φ h hh).1 hi⟩
  · rintro ⟨h, hh, hi⟩
    obtain ⟨φ, hφ, hφh⟩ := isotopicB_refl_iff.1 hh
    exact ⟨φ, hφ, (key φ h hφh).2 hi⟩

/-- For numbered edges: one isotopy carries every edge of the first triangulation to the edge of
the second with the same number. -/
theorem isIsotopic_iff (hU : ∀ i, (U.edge i).inner = Subtype.val '' T.edgeSet (e i))
    (hU' : ∀ i, (U'.edge i).inner = Subtype.val '' T'.edgeSet (e' i)) :
    U'.IsIsotopic U ↔ ∃ h : U.numEdges = U'.numEdges,
      T.IsIsotopic T' (e.symm.trans ((finCongr h).trans e')) :=
  exists_congr fun h => isReindexing_iff hU hU' (finCongr h)

/-- Smooth positively oriented triangulations of the punctured surface have the edges of
triangulations of the marked surface, and are isotopic along a bijection of their edges exactly when
these are, with their edges renumbered accordingly. -/
theorem exists_isReindexing_iff [Fintype F] [Fintype E] [Fintype F'] [Fintype E']
    {o : Manifold.Orientation (𝓡∂ 2) M.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther M.orientation) Subtype.val)
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) :
    ∃ (U U' : Canon.IdealTriangulation M) (e : Fin U.numEdges ≃ E) (e' : Fin U'.numEdges ≃ E'),
      (∀ i, (U.edge i).inner = Subtype.val '' T.edgeSet (e i)) ∧
      (∀ i, (U'.edge i).inner = Subtype.val '' T'.edgeSet (e' i)) ∧
      ∀ τ : E ≃ E', T.IsIsotopic T' τ ↔
        Canon.IdealTriangulation.IsReindexing U' U (e.trans (τ.trans e'.symm)) := by
  obtain ⟨U, e, -, -, -, hU⟩ := T.exists_other ho hT
  obtain ⟨U', e', -, -, -, hU'⟩ := T'.exists_other ho hT'
  refine ⟨U, U', e, e', hU, hU', fun τ => ?_⟩
  rw [isReindexing_iff hU hU']
  refine iff_of_eq (congrArg (T.IsIsotopic T') (Equiv.ext fun a => ?_))
  simp

end SharedLemmasB.TriangulationIsotopy
