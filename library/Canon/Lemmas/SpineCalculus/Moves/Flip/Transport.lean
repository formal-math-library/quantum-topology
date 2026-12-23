/-
Flips along carrying homeomorphisms.
-/
import Canon.Lemmas.SpineCalculus.Moves.CarryingSides
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped

/-!
# Flips along carrying homeomorphisms

A homeomorphism that carries one linked triangulation to another carries a patch of a bistellar
flip to a patch, the vertices keeping their names, and then carries the flipped triangulation to
the flipped one: kept tetrahedra go as before, new ones to the new one of the same name.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Carrying.mapPatch`: the carried patch.
* `SpineCalculus.LinkedTriangulation.Carrying.newTetEquiv`: the tetrahedra after the two flips.

## Main results

* `SpineCalculus.LinkedTriangulation.Carrying.apply_flipMap`: the flipped maps are carried.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.Carrying

variable {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M} {X Y : LinkedTriangulation M}
  {P : Finset (Fin 5)}

/-- The place of a name when the vertices are renamed. -/
theorem place_mul_inv (p v : Fin 5) (π σ : Perm (Fin 4)) :
    place p (π * σ⁻¹) v = σ (place p π v) :=
  rfl

/-- The patch onto which a carrying homeomorphism carries a patch, with the same names. -/
@[reducible]
def mapPatch (C : Carrying f X Y) (S : Patch X.tri P) : Patch Y.tri P where
  tet p := C.tet (S.tet p)
  tet_injective := C.tet.injective.comp S.tet_injective
  order p := S.order p * (C.vertex (S.tet p))⁻¹
  glue p q h := by
    obtain ⟨h1, h2⟩ := S.glue p q h
    rw [place_mul_inv, place_mul_inv, C.neighbourSide_eq, C.gluingPerm_eq, h1, h2]
    exact ⟨rfl, by simp only [corr, mul_inv_rev, inv_inv, mul_assoc]⟩

/-- A tetrahedron outside the patch goes outside the carried patch. -/
theorem tet_notMem_range (C : Carrying f X Y) (S : Patch X.tri P) (t : X.tri.Tet) :
    t ∉ Set.range S.tet ↔ C.tet t ∉ Set.range (C.mapPatch S).tet := by
  simp only [Set.mem_range, EmbeddingLike.apply_eq_iff_eq]

/-- The tetrahedra after the flip of a patch and after that of the carried patch. -/
def newTetEquiv (C : Carrying f X Y) (S : Patch X.tri P) : S.NewTet ≃ (C.mapPatch S).NewTet :=
  Equiv.sumCongr (C.tet.subtypeEquiv (C.tet_notMem_range S)) (Equiv.refl _)

/-- The renaming of the vertices of a tetrahedron after the flip. -/
def newVertex (C : Carrying f X Y) (S : Patch X.tri P) : S.NewTet → Perm (Fin 4)
  | .inl t => C.vertex t.1
  | .inr _ => 1

/-- The maps after the flip are carried. -/
theorem apply_flipMap (C : Carrying f X Y) (S : Patch X.tri P) (ord : ↥Pᶜ → Perm (Fin 4))
    (hP : P.Nonempty) (t : S.NewTet) (x : stdSimplex ℝ (Fin 4)) :
    f (S.flipMap ord X.quasiRegular.1 hP t x) =
      (C.mapPatch S).flipMap ord Y.quasiRegular.1 hP (C.newTetEquiv S t)
        (renamePoint (C.newVertex S t) x) := by
  rcases t with t | q
  · exact C.map_eq t.1 x
  · exact C.map_eq _ _

end SpineCalculus.LinkedTriangulation.Carrying

end
