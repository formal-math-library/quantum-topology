/-
The lifted presentation of a surface in the mirror double by the polygons of its pieces.
-/
import Canon.Lemmas.NormalSurfaces.Counting.Components
import Canon.Lemmas.NormalSurfaces.Surface.LiftedPresentation
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler

/-!
# The polygons of the pieces in the mirror double

The surface lifts to the mirror double of the gluing, where each piece gives a polygon in either
copy.  The polygons of a class of pieces in the first copy cover a copy of the union of the class.

## Main results

* `NormalSurfaces.exists_classLift`: the lifted presentation.
* `NormalSurfaces.nonempty_homeomorph_carrier`: the union of a class as the union of its polygons.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

open OrbitCount

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 10 → ℕ}

/-- The union in the glued space of the images of the pieces in the class of `p`. -/
def pieceUnion (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ)
    (D : Piece n → Set (stdSimplex ℝ (Fin 4))) (p : Piece n) : Set G.space :=
  {w | ∃ q ∈ allPieces x, SameComponent G x p q ∧ ∃ y ∈ D q, Quot.mk G.Glued ⟨q.1, y⟩ = w}

variable {D : Piece n → Set (stdSimplex ℝ (Fin 4))}

/-- **The lifted presentation** of a surface made of numbered pieces. -/
theorem exists_classLift {S : Set G.space}
    (hd : ∀ p q : Piece n, p.1 = q.1 → p ≠ q → Disjoint (D p) (D q))
    (hU : ∀ t y, Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ ∃ p : Piece n, p.1 = t ∧ y ∈ D p)
    (hD : ∀ p ∈ allPieces x, IsPieceOfType p.2.1 (D p))
    (hemp : ∀ p ∉ allPieces x, D p = ∅) :
    ∃ (P : PolygonPresentation (foldMap G ⁻¹' S) ({q // q ∈ allPieces x} × Bool))
      (φ : ({q // q ∈ allPieces x} × Bool) → ℂ → stdSimplex ℝ (Fin 4)) (face : P.Side → Fin 4),
      PresentationLift P (fun i => (i.1.1.1, i.2)) (fun i => D i.1.1) φ face := by
  have := (mirrorDouble G).t2Space_space
  let tet : {q // q ∈ allPieces x} × Bool → Fin n × Bool := fun i => (i.1.1.1, i.2)
  have hmem : ∀ {q : Piece n} {y : stdSimplex ℝ (Fin 4)}, y ∈ D q → q ∈ allPieces x :=
    fun {q y} hy => by_contra fun hq => by rw [hemp q hq] at hy; exact hy
  have hpart : ∀ (t : Fin n × Bool) y, y ∈ (mirrorDouble G).tetrahedronPart t (foldMap G ⁻¹' S) ↔
      ∃ i, tet i = t ∧ y ∈ D i.1.1 := by
    rintro ⟨t, s⟩ y
    change Quot.mk G.Glued ⟨t, y⟩ ∈ S ↔ _
    rw [hU]
    constructor
    · rintro ⟨q, rfl, hy⟩
      exact ⟨(⟨q, hmem hy⟩, s), rfl, hy⟩
    · rintro ⟨i, hi, hy⟩
      exact ⟨i.1.1, congrArg Prod.fst hi, hy⟩
  have hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i.1.1) (D j.1.1) := fun i j hne he => by
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 he
    exact hd _ _ ht fun e => hne (Prod.ext (Subtype.ext e) hs)
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := foldMap G ⁻¹' S) tet
    (fun i => i.1.1.2.1) (fun i => D i.1.1) (fun i => hD _ i.1.2) hdisj hpart
  exact ⟨P, φ, face, hlift⟩

variable {S : Set (mirrorDouble G).space}
  {P : PolygonPresentation S ({q // q ∈ allPieces x} × Bool)}
  {φ : ({q // q ∈ allPieces x} × Bool) → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}
  (hlift : PresentationLift P (fun i => (i.1.1.1, i.2)) (fun i => D i.1.1) φ face)

/-- The faces of the sides of a polygon. -/
abbrev polygonFace (face : P.Side → Fin 4) (i : {q // q ∈ allPieces x} × Bool)
    (l : Fin (P.sides i)) : Fin 4 :=
  face ⟨i, l⟩

include hlift in
/-- The lift of a polygon reads it as a piece. -/
theorem isPolygonPiece_lift (i : {q // q ∈ allPieces x} × Bool) [NeZero (P.sides i)] :
    IsPolygonPiece (D i.1.1) (φ i) (polygonFace face i) := by
  have hnext : ∀ l : Fin (P.sides i), P.next ⟨i, l⟩ = ⟨i, l + 1⟩ := fun l =>
    Sigma.ext rfl (heq_of_eq (Fin.ext (by
      simp only [PolygonPresentation.next, Fin.val_add, Fin.val_one', Nat.add_mod_mod])))
  exact
    { continuousOn := hlift.continuousOn i
      injOn := hlift.injOn i
      image_eq := hlift.image_eq i
      interior := hlift.interior i
      side := fun l => hlift.side ⟨i, l⟩
      corner := fun l a => by simp only [polygonFace]; rw [← hnext l]; exact hlift.corner ⟨i, l⟩ a
      face_ne := fun l => by simp only [polygonFace]; rw [← hnext l]; exact hlift.face_ne ⟨i, l⟩ }

include hlift in
/-- The union of a class of pieces is homeomorphic to the union of its polygons in the first
copy. -/
theorem nonempty_homeomorph_carrier (p : Piece n) :
    Nonempty (pieceUnion G x D p ≃ₜ carrier P {i | i.2 = false ∧ SameComponent G x p i.1.1}) := by
  set κ : Set ({q // q ∈ allPieces x} × Bool) := {i | i.2 = false ∧ SameComponent G x p i.1.1}
  have himage : Subtype.val '' carrier P κ = mirrorInclusion G false '' pieceUnion G x D p := by
    ext w
    constructor
    · rintro ⟨_, ⟨i, hi, z, hz, rfl⟩, rfl⟩
      refine ⟨_, ⟨i.1.1, i.1.2, hi.2, φ i z, hlift.image_eq i ▸ mem_image_of_mem _ hz, rfl⟩, ?_⟩
      rw [hlift.map_eq i z hz, mirrorInclusion_mk]
      simp only [hi.1]
    · rintro ⟨_, ⟨q, hq, hpq, y, hy, rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (hlift.image_eq (⟨q, hq⟩, false)).symm.subset hy
      exact ⟨_, ⟨(⟨q, hq⟩, false), ⟨rfl, hpq⟩, z, hz, rfl⟩, hlift.map_eq _ z hz⟩
  exact ⟨(((isClosedEmbedding_mirrorInclusion G false).isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr himage.symm)).trans
        (IsEmbedding.subtypeVal.homeomorphImage (carrier P κ)).symm⟩

end NormalSurfaces
