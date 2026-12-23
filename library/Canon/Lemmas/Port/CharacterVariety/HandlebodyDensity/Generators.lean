import Canon.Lemmas.Port.CharacterVariety.HandlebodyDensity.Twist
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard

/-!
# Standard generators from the doubled disc with holes

With `V i = x 0 * ⋯ * x (i - 1)`, the pairs `(V i * s i * (V i)⁻¹, V i * x i * (V i)⁻¹)` are
standard generators: the product of their commutators is the product of the loops of the lower
sheet times the inverse of that of the upper sheet, so the relation of the doubled disc becomes
the standard relator of the closed surface.
-/

namespace Port.CharacterVariety.HandlebodyDensity

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- The values of the standard generators at a tuple. -/
def Tuple.standard (g : ℕ) (P : Tuple G) : Fin g × Fin 2 → G := fun ib =>
  prefixProd P.x ib.1 * (if ib.2 = 0 then P.s ib.1 else P.x ib.1) * (prefixProd P.x ib.1)⁻¹

/-- The standard relator at the standard generators compares the two sheets. -/
lemma Tuple.lift_standard_orientableWord (g : ℕ) (P : Tuple G) :
    FreeGroup.lift (P.standard g) (SurfaceWord.orientableWord g) =
      prefixProd P.y g * (prefixProd P.x g)⁻¹ := by
  rw [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of]
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp only [Tuple.standard, Fin.val_castSucc] at ih ⊢
    rw [ih]
    simp only [List.prod_cons, List.prod_nil, mul_one, Fin.val_last, prefixProd_succ, Tuple.y,
      if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide), commutatorElement_def]
    group

end Port.CharacterVariety.HandlebodyDensity
