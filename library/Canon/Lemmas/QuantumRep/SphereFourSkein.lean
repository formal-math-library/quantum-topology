/-
The skein-theoretic description of the matrices of the four-punctured sphere at the colour 1.
-/
import Canon.QuantumRep.SphereFour
import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Count
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# The pairings of four points as Temperley–Lieb diagrams

The two pairings `u`, `v` of four points without crossings are the two Temperley–Lieb diagrams
with no bottom point and four top points.  In this basis the matrices `cupCap A i` are the
composition with the generators of the Temperley–Lieb algebra on four strands, and the matrix
`gram A` is the bracket form: the value of the closed diagram obtained by gluing two pairings.
-/

namespace QuantumRep

namespace SphereFour

open TemperleyLiebB

variable {K : Type*} [Field K]

/-- The pairing function of the diagram `u` (for `j = 0`), which joins the first two and the last
two of the four points, and of the diagram `v` (for `j = 1`), which joins the two outer and the
two inner points. -/
def pairingPartner (j : Fin 2) : Fin 0 ⊕ Fin 4 → Fin 0 ⊕ Fin 4 :=
  Sum.elim Fin.elim0 fun a => Sum.inr ((if j = 0 then ![1, 0, 3, 2] else ![3, 2, 1, 0]) a)

/-- The pairings `u` and `v` as Temperley–Lieb diagrams with four top points. -/
def pairing (j : Fin 2) : Diagram 0 4 :=
  ⟨pairingPartner j, by fin_cases j <;> decide⟩

/-- The two pairings `u` and `v` are different diagrams. -/
theorem pairing_injective : Function.Injective pairing := by
  decide

/-- The pairings `u` and `v` are all the Temperley–Lieb diagrams with four top points, each once. -/
theorem pairing_bijective : Function.Bijective pairing := by
  refine (Fintype.bijective_iff_injective_and_card pairing).mpr ⟨pairing_injective, ?_⟩
  rw [card_diagram, if_pos (by decide), Fintype.card_fin]
  exact catalan_two.symm

/-- The pairings `u`, `v` are all the diagrams with four top points. -/
noncomputable def pairingEquiv : Fin 2 ≃ Diagram 0 4 :=
  Equiv.ofBijective pairing pairing_bijective

/-- The span of the pairings `u`, `v` as the space of combinations of Temperley–Lieb diagrams
with four top points. -/
noncomputable def toSkein : (Fin 2 → K) ≃ₗ[K] (Diagram 0 4 →₀ K) :=
  (Finsupp.linearEquivFunOnFinite K K (Fin 2)).symm.trans (Finsupp.domLCongr pairingEquiv)

/-- The map `toSkein` sends a pair of coefficients `x` to the combination `x 0 • u + x 1 • v` of the
two pairings. -/
theorem toSkein_apply (x : Fin 2 → K) :
    toSkein x = Finsupp.single (pairing 0) (x 0) + Finsupp.single (pairing 1) (x 1) := by
  have hx : (Finsupp.linearEquivFunOnFinite K K (Fin 2)).symm x =
      Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) := by
    ext i
    fin_cases i <;> simp [Finsupp.linearEquivFunOnFinite]
  rw [toSkein, LinearEquiv.trans_apply, hx, map_add]
  simp [Finsupp.domLCongr_apply, pairingEquiv]

/-- Stacking the generator `e_{i+1}` on a pairing: the result is `u` for the outer generators
and `v` for the middle one, with one closed curve when the generator caps an arc of the
pairing. -/
theorem comp_cupCap_pairing (i : Fin 3) (j : Fin 2) :
    (pairing j).comp (Diagram.cupCap (i : ℕ) (Nat.add_lt_add_right i.isLt 1)) =
        pairing (if i = 1 then 1 else 0) ∧
      (pairing j).loops (Diagram.cupCap (i : ℕ) (Nat.add_lt_add_right i.isLt 1)) =
        if (if i = 1 then 1 else 0) = j then 1 else 0 := by
  revert i j
  decide

/-- Gluing two pairings along the sphere gives the empty diagram and two closed curves when the
pairings are equal, one when they differ. -/
theorem comp_flip_pairing (j j' : Fin 2) :
    (pairing j).comp (pairing j').flip = Diagram.id 0 ∧
      (pairing j).loops (pairing j').flip = if j = j' then 2 else 1 := by
  revert j j'
  decide

/-- Composition with the generator `e_{i+1}` of the Temperley–Lieb algebra on four strands is
given in the basis `u`, `v` by the matrix `cupCap A i`. -/
theorem compose_toSkein_cupCap (A : K) (i : Fin 3) (x : Fin 2 → K) :
    compose (peripheralValue A 0) (toSkein x)
        (Finsupp.single (Diagram.cupCap (i : ℕ) (Nat.add_lt_add_right i.isLt 1)) 1) =
      toSkein ((cupCap A i).mulVec x) := by
  rw [toSkein_apply, toSkein_apply, map_add, LinearMap.add_apply, compose_single_single,
    compose_single_single, (comp_cupCap_pairing i 0).1, (comp_cupCap_pairing i 0).2,
    (comp_cupCap_pairing i 1).1, (comp_cupCap_pairing i 1).2]
  fin_cases i <;>
    simp [cupCap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← Finsupp.single_add, mul_comm]

/-- The bracket form: gluing two combinations of pairings along the sphere and giving each closed
curve its value is the pairing with the matrix `gram A`. -/
theorem compose_toSkein_flipLin (A : K) (x y : Fin 2 → K) :
    compose (peripheralValue A 0) (toSkein y) (flipLin (toSkein x)) (Diagram.id 0) =
      y ⬝ᵥ (gram A).mulVec x := by
  rw [toSkein_apply, toSkein_apply, map_add, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, flipLin_single, flipLin_single, compose_single_single,
    compose_single_single, compose_single_single, compose_single_single,
    (comp_flip_pairing 0 0).1, (comp_flip_pairing 0 0).2, (comp_flip_pairing 0 1).1,
    (comp_flip_pairing 0 1).2, (comp_flip_pairing 1 0).1, (comp_flip_pairing 1 0).2,
    (comp_flip_pairing 1 1).1, (comp_flip_pairing 1 1).2]
  simp [gram, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

end SphereFour

end QuantumRep
