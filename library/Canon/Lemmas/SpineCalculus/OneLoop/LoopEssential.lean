/-
Translations of essential loops at shapes of positive imaginary part.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.EdgeChains
import Canon.Lemmas.SpineCalculus.OneLoop.Translation

/-!
# Translations of loops that do not bound

In the lifts of the developed vertices the side vectors of the truncation triangles are complex
multiples of `1 - z`, `z`, `-1` at each vertex and are opposite on the two sides of a face.  So
at shapes of positive imaginary part a loop that does not bound on its cusp translates.

## Main results

* `SpineCalculus.OneLoop.VertexLift.translation_ne_zero_of_im_pos`.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.VertexLift

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (V : VertexLift T)

/-- The factor of the side vectors of the truncation triangle at a vertex. -/
def sideFactor (z : T.Tet → ℂ) (t : T.Tet) (a : Fin 4) : ℂ :=
  -V.pairProd t 0 / ((1 - z t) * ∏ b ∈ Finset.univ.erase a, brk (V.vec t a) (V.vec t b))

/-- The side vector in the truncation triangle at `a` opposite to the corner on `{a, b}`, read
from the shapes. -/
def shapeSide (z : T.Tet → ℂ) (t : T.Tet) (a b : Fin 4) : ℂ :=
  if a = b then 0 else
    V.sideFactor z t a * sideVector (z t) (TetEdge.join a b).parameterIndex

/-- The factor does not vanish. -/
theorem sideFactor_ne_zero {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 1) (t : T.Tet) (a : Fin 4) :
    V.sideFactor z t a ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (V.pairProd_ne_zero t 0)) (mul_ne_zero (sub_ne_zero.2 (hz t).symm)
    (Finset.prod_ne_zero_iff.2 fun _ hb => V.brk_ne_zero t a _ (Finset.ne_of_mem_erase hb).symm))

/-- **The side vectors of the lifts are those of the shapes.** -/
theorem shapeSide_eq {z : T.Tet → ℂ} (hV : V.HasShape z) (hz : ∀ t, z t ≠ 1) (t : T.Tet)
    (π : Perm (Fin 4)) :
    V.shapeSide z t (π 0) (π 1) =
      ((Perm.sign π : ℤ) : ℂ) * sideVec (V.vec t (π 0)) (V.vec t (π 3)) (V.vec t (π 2)) := by
  have hj : (TetEdge.join (π 0) (π 1)).parameterIndex = (leadingEdge π).parameterIndex := by
    conv_lhs => rw [← typePartner_leadingEdge π, parameterIndex_join_typePartner]
  have hs : ∏ b ∈ Finset.univ.erase (π 0), brk (V.vec t (π 0)) (V.vec t b) =
      brk (V.vec t (π 0)) (V.vec t (π 1)) * brk (V.vec t (π 0)) (V.vec t (π 2)) *
        brk (V.vec t (π 0)) (V.vec t (π 3)) := by
    have e : (Finset.univ.erase (π 0)) = ({1, 2, 3} : Finset (Fin 4)).map π.toEmbedding := by
      rw [show ({1, 2, 3} : Finset (Fin 4)) = Finset.univ.erase 0 by decide, Finset.map_erase,
        Finset.map_univ_equiv]
      rfl
    rw [e, Finset.prod_map]
    simp [mul_assoc]
  have h (i j : Fin 4) (hij : i ≠ j) := V.brk_ne_zero t (π i) (π j) (π.injective.ne hij)
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have hp := V.brk_mul_brk t π
  rw [shapeSide, if_neg (π.injective.ne (by decide : (0 : Fin 4) ≠ 1)), hj, sideFactor, hs]
  have hside := hV t (leadingEdge π).parameterIndex
  have h1 : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (hz t).symm
  have hsq : (((Perm.sign π : ℤ) : ℂ)) * (((Perm.sign π : ℤ) : ℂ)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [sideVec, brk_swap (V.vec t (π 3)) (V.vec t (π 2))]
  field_simp
  grind

/-- **A loop that does not bound translates** at shapes of positive imaginary part. -/
theorem translation_ne_zero_of_im_pos (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (hV : V.HasShape z) (hz : ∀ t, 0 < (z t).im) (L : T.CuspLoop) (hL : loopClass L ≠ 0) :
    V.translation L ≠ 0 := by
  have hz1 : ∀ t, z t ≠ 1 := fun t h => by simpa [h] using hz t
  have hℓ : ∀ t a j, V.shapeSide z t a (typePartner j a) =
      V.sideFactor z t a * sideVector (z t) j := fun t a j => by
    rw [shapeSide, if_neg (ne_typePartner j a), parameterIndex_join_typePartner]
  have hglue : ∀ f a, a ≠ (T.side (f, false)).2 →
      V.shapeSide z (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -V.shapeSide z (T.side (f, false)).1 a (T.side (f, false)).2 := by
    intro f a ha
    have key : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4), π 0 = a ∧ π 1 = b := by decide +kernel
    obtain ⟨π, rfl, hπ⟩ := key a _ ha
    have e₂ := π.injective.ne (by decide : (2 : Fin 4) ≠ 1)
    have e₃ := π.injective.ne (by decide : (3 : Fin 4) ≠ 1)
    rw [hπ] at e₂ e₃
    have hinv := V.sideVec_neighbour (t := (T.side (f, false)).1) ha e₃ e₂
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hinv
    rw [← T.perm_apex, ← hπ]
    change V.shapeSide z _ ((T.perm f * π) 0) ((T.perm f * π) 1) = _
    rw [V.shapeSide_eq hV hz1, V.shapeSide_eq hV hz1, map_mul, hT.1.2 f]
    simp only [Perm.mul_apply, hinv]
    simp
  have key := SpineCalculus.OneLoop.translation_ne_zero hT hz (V.sideFactor_ne_zero hz1)
    (fun t a => if_pos rfl) hℓ hglue L hL
  convert key using 1
  refine sum_congr rfl fun i _ => ?_
  rw [V.shapeSide_eq hV hz1, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_mul]

end SpineCalculus.OneLoop.VertexLift

end
