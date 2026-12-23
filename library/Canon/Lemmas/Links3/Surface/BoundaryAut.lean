import Canon.Published3.Surface.BoundaryAut
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Automorphisms that fix the boundary word

An automorphism of the free group on the standard generators of a surface with one boundary circle
is given by the images of the generators and by their images under the inverse. It fixes the
boundary word if the product of the commutators of the images is this word.
-/

open commutatorElement

namespace Published3

variable {g : ℕ}

/-- The boundary word is the product of the commutators of the standard generators. -/
theorem mk_surfaceWord (g : ℕ) :
    FreeGroup.mk (FlatConnection.surfaceWord g) =
      (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod := by
  have h (l : List (Fin g)) : FreeGroup.mk (l.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]) =
      (l.map fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, ih, List.map_cons, List.prod_cons]
      rfl
  rw [FlatConnection.surfaceWord, h, List.ofFn_eq_map]

namespace BoundaryAut

/-- The value of a homomorphism at the boundary word. -/
theorem map_surfaceWord {G : Type*} [Group G] (φ : FreeGroup (Fin g × Fin 2) →* G) :
    φ (FreeGroup.mk (FlatConnection.surfaceWord g)) =
      (List.ofFn fun i : Fin g =>
        ⁅φ (FreeGroup.of (i, 0)), φ (FreeGroup.of (i, 1))⁆).prod := by
  rw [mk_surfaceWord, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_commutatorElement]

/-- An automorphism that fixes the boundary word, given by the images `f x` of the generators and by
their images `f' x` under the inverse. -/
def ofImages (f f' : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2))
    (h : ∀ x, FreeGroup.lift f' (f x) = FreeGroup.of x)
    (h' : ∀ x, FreeGroup.lift f (f' x) = FreeGroup.of x)
    (hw : (List.ofFn fun i : Fin g => ⁅f (i, 0), f (i, 1)⁆).prod =
      (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, 1)⁆).prod) :
    BoundaryAut g :=
  ⟨(FreeGroup.lift f).toMulEquiv (FreeGroup.lift f')
    (FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, h, MonoidHom.id_apply])
    (FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, h', MonoidHom.id_apply]), by
    refine MulAction.mem_stabilizer_iff.2 ((map_surfaceWord (FreeGroup.lift f)).trans ?_)
    simp only [FreeGroup.lift_apply_of]
    rw [hw, mk_surfaceWord]⟩

/-- The values of `ofImages` on the generators. -/
@[simp]
theorem ofImages_of (f f' : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)) (h h' hw)
    (x : Fin g × Fin 2) : (ofImages f f' h h' hw).1 (FreeGroup.of x) = f x :=
  FreeGroup.lift_apply_of

end BoundaryAut

end Published3
