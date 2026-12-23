/-
The two sides of the triangles of a complex glued from its tetrahedra.
-/
import Canon.Lemmas.TuraevViro.Contraction
import Canon.Lemmas.TuraevViro.Simplicial.Letters
import Canon.Lemmas.TuraevViro.Simplicial.Links

/-!
# The triangles of a complex glued from its tetrahedra

Every triangle of the complex is a free face of one tetrahedron, or it is a face of two tetrahedra,
which read it in opposite directions.

## Main definitions

* `PreAbstractSimplicialComplex.splitSides`: a choice between the two sides of every inner triangle.

## Main results

* `PreAbstractSimplicialComplex.bijective_sumElim_faceTriangle`: the triangles of the complex are
  the chosen sides and the free faces.
-/

open TuraevViro

namespace PreAbstractSimplicialComplex

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}
  {hP : K.IsOrientation P} (hL : ∀ v, ((cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 2) ∧ (¬ (cellGluing hP).IsBoundaryVertex v →
    (cellGluing hP).twiceLinkEulerChar v = 4)) {c : K.OrdTriangle → Fin m}
  (hc : ∀ t, c t ∈ t.verts)

/-- The sides of the two tetrahedra at an inner triangle. -/
theorem exists_areGlued_of_partner_ne {i : Σ p, (cellManifold hL).Face p}
    (h : (cellManifold hL).partner (cellFirstSides hL hc) i ≠ i) : ∃ x y : K.Side, AreGlued P x y ∧
      (cellManifold hL).toCellGluing.faceOf x = i ∧
      (cellManifold hL).toCellGluing.faceOf y =
        (cellManifold hL).partner (cellFirstSides hL hc) i := by
  obtain ⟨y, hy⟩ := (isInterior_iff hP).1
    ((cellManifold hL).isInterior_firstSide (cellFirstSides hL hc) h)
  exact ⟨_, y, hy, (cellManifold hL).faceOf_firstSide _ i,
    congrArg (cellManifold hL).toCellGluing.faceOf (hy.glueSide_eq hP).symm⟩

/-- The triangle to the left of a side. -/
theorem verts_faceTriangle_faceOf (x : K.Side) :
    (faceTriangle hL ((cellManifold hL).toCellGluing.faceOf x)).verts = sideTriangle P x :=
  verts_triangle_face hP x

/-- The two faces in an inner triangle. -/
theorem faceTriangle_partner (i : Σ p, (cellManifold hL).Face p) :
    faceTriangle hL ((cellManifold hL).partner (cellFirstSides hL hc) i) = faceTriangle hL i := by
  by_cases h : (cellManifold hL).partner (cellFirstSides hL hc) i = i
  · rw [h]
  · obtain ⟨x, y, hxy, hx, hy⟩ := exists_areGlued_of_partner_ne hL hc h
    refine OrdTriangle.verts_injective ?_
    rw [← hy, verts_faceTriangle_faceOf, hxy.sideTriangle_eq, ← verts_faceTriangle_faceOf hL, hx]

/-- The first side of a face. -/
private theorem exists_firstSide (i : Σ p, (cellManifold hL).Face p) : ∃ x : K.Side,
    (cellManifold hL).toCellGluing.faceOf x = i ∧ sideVertices P x 1 = c (faceTriangle hL i) ∧
      (cellManifold hL).partner (cellFirstSides hL hc) i =
        (cellManifold hL).toCellGluing.faceOf (glueSide P x) :=
  ⟨(cellManifold hL).firstSide (cellFirstSides hL hc) i, (cellManifold hL).faceOf_firstSide _ i,
    toFun_cornerBase (P := P) hc i.1 i.2, rfl⟩

/-- A triangle has at most two faces. -/
theorem eq_or_eq_partner {i j : Σ p, (cellManifold hL).Face p}
    (h : faceTriangle hL i = faceTriangle hL j) :
    j = i ∨ j = (cellManifold hL).partner (cellFirstSides hL hc) i := by
  obtain ⟨x, rfl, hx, hp⟩ := exists_firstSide hL hc i
  obtain ⟨z, rfl, hz, -⟩ := exists_firstSide hL hc j
  have h2 : ∀ x : K.Side, {sideVertices P x 2, sideVertices P x 3} =
      (sideTriangle P x).erase (sideVertices P x 1) := fun x =>
    (Finset.erase_insert (by simp [(injective_sideVertices hP x).eq_iff])).symm
  have h1 : sideVertices P x 1 = sideVertices P z 1 := hx.trans ((congrArg c h).trans hz.symm)
  rw [hp]
  refine (side_eq_or_eq hP h1 ?_).imp (congrArg _) fun ⟨y, hy, h'⟩ => ?_
  · rw [h2, h2, ← verts_faceTriangle_faceOf hL, ← verts_faceTriangle_faceOf hL, h1, h]
  · rw [h', hy.glueSide_eq hP]
    exact (cellManifold hL).faceOf_step y

/-- The two tetrahedra at an inner triangle read it in opposite directions. -/
theorem isSplit_partner {i : Σ p, (cellManifold hL).Face p}
    (h : (cellManifold hL).partner (cellFirstSides hL hc) i ≠ i) :
    IsSplit P ((cellManifold hL).partner (cellFirstSides hL hc) i).1
      ((cellManifold hL).partner (cellFirstSides hL hc) i).2 ↔ ¬ IsSplit P i.1 i.2 := by
  have ht := faceTriangle_partner hL hc i
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_areGlued_of_partner_ne hL hc h
  rw [← hy, ← hx] at ht ⊢
  exact isSplit_iff_not_isSplit hP ht (hxy.ne hP)

/-- Of the two sides of an inner triangle the one that reads it as `(z, x, y)`. -/
def splitSides : (cellManifold hL).SideChoice (cellFirstSides hL hc) :=
  ⟨{i | (cellManifold hL).partner (cellFirstSides hL hc) i ≠ i ∧ IsSplit P i.1 i.2},
    fun _ hi => hi.1, fun i hi => by
      have h := isSplit_partner hL hc hi
      have hi' : (cellManifold hL).partner (cellFirstSides hL hc)
          ((cellManifold hL).partner (cellFirstSides hL hc) i) ≠
            (cellManifold hL).partner (cellFirstSides hL hc) i := fun h' =>
        hi (((cellManifold hL).involutive_partner _).injective h')
      change _ ∧ _ ↔ ¬ (_ ∧ _)
      tauto⟩

/-- **The triangles of the complex** are the chosen sides of the inner triangles and the free
faces. -/
theorem bijective_sumElim_faceTriangle
    (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, t.verts ⊆ σ.verts) :
    Function.Bijective (Sum.elim (fun i : (splitSides hL hc).chosen => faceTriangle hL i.1)
      fun f : (cellManifold hL).BoundaryFace => faceTriangle hL f.1) := by
  have hfree : ∀ f : (cellManifold hL).BoundaryFace,
      (cellManifold hL).partner (cellFirstSides hL hc) f.1 = f.1 := fun f =>
    ((cellManifold hL).partner_eq_self_iff _ f.1).2 f.2
  have hne : ∀ (i : (splitSides hL hc).chosen) (f : (cellManifold hL).BoundaryFace),
      faceTriangle hL f.1 ≠ faceTriangle hL i.1 := fun i f h =>
    (splitSides hL hc).partner_ne i.1 i.2 <| by
      obtain h | h := eq_or_eq_partner hL hc h
      exacts [h ▸ hfree f, (h.trans (hfree f)) ▸ hfree f]
  constructor
  · rintro (⟨i, hi, hs⟩ | f) (⟨j, hj, hs'⟩ | g) h
    · obtain rfl | rfl := eq_or_eq_partner hL hc h
      exacts [rfl, absurd hs ((isSplit_partner hL hc hi).1 hs')]
    · exact absurd h.symm (hne _ g)
    · exact absurd h (hne _ f)
    · obtain h | h := eq_or_eq_partner hL hc h
      exacts [congrArg _ (Subtype.ext h.symm), congrArg _ (Subtype.ext (h.trans (hfree f)).symm)]
  · intro t
    obtain ⟨σ, hσ⟩ := hK t
    obtain ⟨i, rfl⟩ := σ.exists_triangle_eq hσ
    by_cases h : (cellManifold hL).partner (cellFirstSides hL hc) ⟨σ, i⟩ = ⟨σ, i⟩
    · exact ⟨.inr ⟨_, ((cellManifold hL).partner_eq_self_iff _ _).1 h⟩, rfl⟩
    by_cases hs : IsSplit P σ i
    · exact ⟨.inl ⟨_, h, hs⟩, rfl⟩
    · exact ⟨.inl ⟨_, not_imp_comm.1 ((splitSides hL hc).mem_iff _ h).2 fun h' => hs h'.2⟩,
        faceTriangle_partner hL hc _⟩

end PreAbstractSimplicialComplex
