import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.StableMappingClass.Torelli.TwistTables
import Canon.Published3.Surface.LickorishTwists

/-!
# The tabled twists in genus two

The proofs about the Torelli group use tables of words for the twists of a surface of genus two with
one boundary circle. After the generators are renamed, the twists in the two handles are Lickorish's
twists. The twist through both handles is about another curve than Lickorish's: it is the twist
about the image of his curve `c_0` under the twists about `b_0` and `b_1`.

## Main results

* `Published3.Links.TwistTables.congr_twistFirstB`, `congr_twistSecondB`: the twists in the handles.
* `Published3.Links.TwistTables.congr_twistBetween`: the twist through both handles.
-/

open StableMappingClass.WordTable
open FreeGroup (of)

namespace Published3.Links.TwistTables

open SymplecticAction

/-- The automorphism of a pair of tables on the generators, after these are renamed. -/
theorem congr_aut_of {k : ℕ} (P : TablePair k) (y : Fin k ⊕ Fin k) :
    MulAut.congr (relabel k) P.aut (of (BoundaryAut.letter y)) =
      relabel k (eval (gen k) (P.images.getD (index k y) [])) :=
  (congrArg (fun w => relabel k (P.aut w)) ((relabel k).symm_apply_apply (of y))).trans
    (congrArg (relabel k) FreeGroup.lift_apply_of)

/-- Two automorphisms with the same values on the generators are equal. -/
theorem mulAut_ext {k : ℕ} {φ ψ : MulAut (FreeGroup (Fin k × Fin 2))}
    (h : ∀ y, φ (of (BoundaryAut.letter y)) = ψ (of (BoundaryAut.letter y))) : φ = ψ := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  obtain ⟨y, rfl⟩ := (letterEquiv k).surjective x
  exact h y

/-- **The twist in the first handle**, about `b_0`. -/
theorem congr_twistFirstB :
    MulAut.congr (relabel 2) twistFirstB.aut = (BoundaryAut.twistB (g := 2) 0).1 := by
  refine mulAut_ext fun y => (congr_aut_of _ y).trans ?_
  rcases y with i | i <;> fin_cases i <;>
    simp [BoundaryAut.twistB, twistFirstB, index, eval, letter, gen, BoundaryAut.letter]

/-- **The twist in the second handle**, about `b_1`. -/
theorem congr_twistSecondB :
    MulAut.congr (relabel 2) twistSecondB.aut = (BoundaryAut.twistB (g := 2) 1).1 := by
  refine mulAut_ext fun y => (congr_aut_of _ y).trans ?_
  rcases y with i | i <;> fin_cases i <;>
    simp [BoundaryAut.twistB, twistSecondB, index, eval, letter, gen, BoundaryAut.letter]

/-- **The twist through both handles** is the twist about the image of `c_0` under the twists about
`b_0` and `b_1`. -/
theorem congr_twistBetween :
    MulAut.congr (relabel 2) twistBetween.aut =
      (BoundaryAut.twistB (g := 2) 0 * BoundaryAut.twistB 1 * BoundaryAut.twistC 0 *
        (BoundaryAut.twistB 0 * BoundaryAut.twistB 1)⁻¹ : BoundaryAut 2).1 := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv, eq_mul_inv_iff_mul_eq]
  have h := congr_aut_of twistBetween
  generalize MulAut.congr (relabel 2) twistBetween.aut = φ at h ⊢
  have a₀ : φ (of (0, 0)) = _ := h (.inl 0)
  have a₁ : φ (of (1, 0)) = _ := h (.inl 1)
  have b₀ : φ (of (0, 1)) = _ := h (.inr 0)
  have b₁ : φ (of (1, 1)) = _ := h (.inr 1)
  refine mulAut_ext fun y => ?_
  rcases y with i | i <;> fin_cases i <;>
    simp [BoundaryAut.twistB, BoundaryAut.twistC, BoundaryAut.chainImage, BoundaryAut.chainLoop,
      BoundaryAut.letter, a₀, a₁, b₀, b₁, twistBetween, index, eval, letter, gen, mul_assoc]

end Published3.Links.TwistTables
