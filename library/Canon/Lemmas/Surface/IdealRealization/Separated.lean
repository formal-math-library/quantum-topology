/-
A space glued from finitely many ideal triangles is a Hausdorff space, and it has no boundary
only if no side is left unglued.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Glued spaces of ideal triangles: separation, and sides on the boundary

Two facts about the glued space `Surface.IdealRealization side` of a labelling
`side : F → Fin 3 → E` in which no label is carried by three sides, for which the labels that
are not used play no role.

## Main results

* `Surface.IdealRealization.t2Space`: the space glued from finitely many ideal triangles is a
  Hausdorff space.  Unlike `Surface.IdealTriangulation.t2Space` this does not ask that every
  label be the label of a side.
* `Surface.IdealRealization.not_isBoundarySide_of_boundary_eq_empty`: if the glued space has no
  boundary, every side is glued to another side.
-/

open scoped Manifold ContDiff

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- **The glued space of finitely many ideal triangles is Hausdorff.**  Here no label is carried
by three sides, and a label need not be carried by any side: the labels that are not used are
discarded, and the space is then triangulated by its own triangles. -/
theorem t2Space [Finite F] (hs : SideLeTwo side) : T2Space (IdealRealization side) := by
  -- the labelling with the unused labels discarded
  let side' : F → Fin 3 → {e : E // ∃ f k, side f k = e} := fun f k => ⟨side f k, f, k, rfl⟩
  have hs' : SideLeTwo side' := fun p q r hpq hqr =>
    hs p q r (congrArg Subtype.val hpq) (congrArg Subtype.val hqr)
  have hsurj : ∀ e : {e : E // ∃ f k, side f k = e}, ∃ f k, side' f k = e := by
    rintro ⟨e, f, k, rfl⟩
    exact ⟨f, k, rfl⟩
  have : T2Space (IdealRealization side') := (IdealTriangulation.ofSide side' hsurj hs').t2Space
  -- the two glued spaces have the same points
  have hglue : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → SideGlued side' p q := by
    rintro p q ⟨k, l, hne, hkl, h⟩
    exact ⟨k, l, hne, Subtype.ext hkl, h⟩
  have hglue' : ∀ p q : (_ : F) × idealTriangle, SideGlued side' p q → SideGlued side p q := by
    rintro p q ⟨k, l, hne, hkl, h⟩
    exact ⟨k, l, hne, congrArg Subtype.val hkl, h⟩
  let g : IdealRealization side → IdealRealization side' :=
    lift (fun f x => mk side' f x) fun p q hpq => Quot.sound (hglue p q hpq)
  have hg : Continuous g := continuous_lift _ fun f => continuous_mk side' f
  refine T2Space.of_injective_continuous (f := g) (fun z z' hzz' => ?_) hg
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨f', x', rfl⟩ := exists_rep z'
  have h1 : mk side' f x = mk side' f' x' := hzz'
  rcases (mk_eq_mk_iff hs').1 h1 with ⟨rfl, rfl⟩ | h2
  · rfl
  · exact Quot.sound (hglue' _ _ h2)

/-- **Without boundary, every side is glued.**  If the glued space of a labelling in which no
label is carried by three sides has no boundary, then no side is a boundary side: the midpoint
of a side that is glued to no other side would be a boundary point. -/
theorem not_isBoundarySide_of_boundary_eq_empty [Fact (SideLeTwo side)]
    (h : (𝓡∂ 2).boundary (IdealRealization side) = ∅) (f : F) (k : Fin 3) :
    ¬ IsBoundarySide side f k := by
  intro hb
  have hx : sideAt k (1 / 2) ∈ idealTriangle := sideAt_mem k (by norm_num) (by norm_num)
  have h1 : mk side f ⟨_, hx⟩ ∈ (𝓡∂ 2).boundary (IdealRealization side) :=
    (mk_mem_boundary_iff f _).2 ⟨k, sideAt_add_two k _, hb⟩
  rw [h] at h1
  exact h1

end IdealRealization

end Surface
