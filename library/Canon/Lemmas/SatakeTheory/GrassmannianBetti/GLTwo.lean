import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.Parts

/-!
# The Betti numbers of the first level of the affine Grassmannian of `GL₂`

In the standard lattices the part of level one of the affine Grassmannian of `GL₂` has the nine
translations `t^(a, b)` with `a` and `b` at most one in absolute value. It consists of two points,
two projective lines and a quadric cone, so its Betti numbers are five, three and one, in degrees
zero, two and four.

## Main results

* `SatakeTheory.isBounded_glTwo_loopPoint_iff`: the translations of a level.
* `SatakeTheory.finrank_glTwo_level_one`: the Betti numbers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfPoint WithConv LanglandsStatement
open scoped TensorProduct
open HopfAlgebra.GLTwoBorelTorus

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable (k : Type) [Field k] [IsAlgClosed k]

/-- On the standard lattices `t^l` has level `N` exactly when the values of `l` are at most `N` in
absolute value. -/
theorem isBounded_glTwo_loopPoint_iff (N : ℕ) {l : ℤ × ℤ →+ ℤ} :
    (GLTwoSchubert.standard k).IsBounded N ((glTwo k).loopPoint l) ↔ ∀ i, |l (e i)| ≤ (N : ℤ) := by
  refine ⟨fun h i => ?_, LanglandsSatake.isBounded_glTwo_loopPoint k N⟩
  have key : ∀ m : ℤ × ℤ →+ ℤ, m (e i) < -N →
      (((glTwo k).loopPoint m).val.ofConv (1 ⊗ₜ GLTwo.x i i)).coeff (m (e i)) ≠ 0 := fun m _ => by
    rw [GLTwoSchubert.loopPoint_matrix, if_pos rfl, HahnSeries.coeff_single_same]
    exact one_ne_zero
  refine abs_le.2 ⟨not_lt.1 fun hl => key l hl (h 0 i i _ hl).1, not_lt.1 fun hl => ?_⟩
  have hl' : (-l) (e i) < -N := by simpa using hl
  refine key (-l) hl' ?_
  rw [← LanglandsSatake.glTwo_loopPoint_neg, LanglandsSatake.point_inv_apply]
  exact (h 0 i i _ hl').2

variable [CharZero k]

/-- The dimension of the Iwahori orbit of a translation for `GL₂`. -/
theorem iwahoriDim_glTwo (l : ℤ × ℤ →+ ℤ) :
    iwahoriDim (glTwo k) l =
      if l (e 0) < l (e 1) then l (e 1) - l (e 0) - 1 else l (e 0) - l (e 1) := by
  have h : l (1, -1) = l (e 0) - l (e 1) := by
    rw [← map_sub]; simp [e]
  rw [iwahoriDim, positiveRoots_eq, finsum_mem_singleton, h]
  split_ifs <;> omega

/-- The values of a homomorphism on the standard basis. -/
def evalPair : (ℤ × ℤ →+ ℤ) ≃ ℤ × ℤ where
  toFun l := (l (e 0), l (e 1))
  invFun p := AddMonoidHom.coprod ((AddMonoidHom.mulRight p.1)) ((AddMonoidHom.mulRight p.2))
  left_inv l := AddMonoidHom.ext fun ⟨x, y⟩ => by
    have : ((x, y) : ℤ × ℤ) = x • e 0 + y • e 1 := by simp [e]
    rw [this, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    simp [e]
  right_inv p := by simp [e]

/-- **The part of level one for `GL₂` has the Betti numbers five, three and one.** -/
theorem finrank_glTwo_level_one (a : ℕ) :
    Module.finrank k (Paired.closedCohomology ((GLTwoSchubert.standard k).latticeAmbient 1 k)
        (isClosed_grassmannianPart (GLTwoSchubert.standard k) 1) a) =
      if a = 0 then 5 else if a = 2 then 3 else if a = 4 then 1 else 0 := by
  have := LanglandsSatake.connectedSpace_glTwo k
  rw [(finrank_closedCohomology_grassmannianPart (LanglandsSatake.isReductive_glTwo k) (glTwo k)
    (GLTwoSchubert.standard k) 1 a).2]
  have h : {l : ℤ × ℤ →+ ℤ | (GLTwoSchubert.standard k).IsBounded 1 ((glTwo k).loopPoint l) ∧
      (a : ℤ) = 2 * iwahoriDim (glTwo k) l} =
      evalPair.symm '' ((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter fun p : ℤ × ℤ =>
        (a : ℤ) = 2 * if p.1 < p.2 then p.2 - p.1 - 1 else p.1 - p.2 : Finset (ℤ × ℤ)) := by
    rw [Equiv.image_symm_eq_preimage]
    ext l
    simp [isBounded_glTwo_loopPoint_iff, iwahoriDim_glTwo, evalPair, abs_le, Fin.forall_fin_two]
  rw [h, Set.ncard_image_of_injective _ evalPair.symm.injective, Set.ncard_coe_finset]
  split_ifs with h₀ h₂ h₄
  · subst h₀; decide
  · subst h₂; decide
  · subst h₄; decide
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp => ?_)
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    split_ifs <;> omega

end SatakeTheory

end
