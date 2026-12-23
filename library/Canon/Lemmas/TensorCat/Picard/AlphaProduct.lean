/-
The alpha-inductions of products of module categories.
-/
import Canon.Lemmas.TensorCat.Picard.AlphaEquivalence

/-!
# Products of module categories whose alpha-inductions are equivalences

Over a non-degenerate braided fusion category the module categories whose two alpha-inductions
are equivalences are closed under the relative product: `α₋` is full on the product and
faithful, the product being nonzero, so it is an equivalence and with it `α₊`.

* `TensorCat.SemisimpleModuleCat.exists_not_isZero_of_faithful`: a module category with faithful
  `α₋` is not zero.
* `TensorCat.SemisimpleModuleCat.isEquivalence_alpha_product`: closure under products.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

universe w

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier] {M N P : SemisimpleModuleCat k C}

variable (M) in
/-- A module category on which alpha-induction is faithful is not zero. -/
theorem exists_not_isZero_of_faithful [M.alphaMinus.Faithful] :
    ∃ m : M.carrier, ¬ IsZero m := by
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  by_contra! h0
  exact Simple.not_isZero (𝟙_ C.carrier) ((IsZero.iff_id_eq_zero _).2
    (M.alphaMinus.map_injective (ModuleEnd.hom_ext fun m => (h0 _).eq_of_src _ _)))

variable [IsAlgClosed k] [CharZero k]

/-- **Module categories whose alpha-inductions are equivalences are closed under products.** -/
theorem isEquivalence_alpha_product (hC : HasTrivialMugerCenter C.carrier) (c : Product M N P)
    [M.alphaMinus.IsEquivalence] [N.alphaMinus.IsEquivalence] :
    P.alphaPlus.IsEquivalence ∧ P.alphaMinus.IsEquivalence := by
  obtain ⟨m, hm⟩ := exists_not_isZero_of_faithful M
  obtain ⟨n, hn⟩ := exists_not_isZero_of_faithful N
  have := full_alphaMinus_product c
  have := faithful_alphaMinus (M := P) (not_isZero_obj_obj c hm hn)
  have hminus := isEquivalence_alphaMinus_of_full (M := P)
  exact ⟨isEquivalence_alphaPlus P hC, hminus⟩

end SemisimpleModuleCat

end TensorCat

end
