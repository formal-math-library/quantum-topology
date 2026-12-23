import Canon.Lemmas.TensorCat.LineatorExt
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Bimodule categories form a strict 2-category

* `PrTensor.BimodCatB.strict_bicategory`: composition of bimodule functors is strictly associative
  and unital.
-/

open CategoryTheory MonoidalCategory Bicategory

universe u

namespace PrTensor.BimodCatB

variable {k : Type u} [Field k] {C D : TensCat k} {M N : BimodCatB C D}

/-- The components of an identification of two bimodule functors. -/
theorem eqToHom_val_app {F G : M ⟶ N} (h : F = G) (m : M.carrier) :
    (eqToHom h).1.app m =
      eqToHom (congrArg (fun H : M ⟶ N => H.toBimoduleFunctor.toFunctor.obj m) h) := by
  subst h
  rfl

/-- **Bimodule categories form a strict 2-category** (`PrTensor.BimodCatB.bicategory`): the unitors
and the associators are identities. -/
theorem strict_bicategory : @Bicategory.Strict (BimodCatB C D) BimodCatB.bicategory := by
  have key {M N : BimodCatB C D} {F G : M ⟶ N} (h : F.toBimoduleFunctor = G.toBimoduleFunctor) :
      F = G := by
    obtain ⟨F, _⟩ := F
    obtain ⟨G, _⟩ := G
    obtain rfl : F = G := h
    rfl
  have key' {M N : BimodCatB C D} {F G : M ⟶ N} (h : F = G) {α : F ≅ G}
      (hα : ∀ m : M.carrier, α.hom.1.app m = (eqToHom h).1.app m) : α = eqToIso h :=
    Iso.ext (TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext hα)))
  refine ⟨fun F => key (TensorCat.BimoduleFunctor.ext_of_δ _ _ rfl ?_ ?_),
    fun F => key (TensorCat.BimoduleFunctor.ext_of_δ _ _ rfl ?_ ?_),
    fun F G H => key (TensorCat.BimoduleFunctor.ext_of_δ _ _ rfl ?_ ?_),
    fun F => key' _ fun m => by rw [eqToHom_val_app]; rfl,
    fun F => key' _ fun m => by rw [eqToHom_val_app]; rfl,
    fun F G H => key' _ fun m => by rw [eqToHom_val_app]; rfl⟩
  all_goals intro x y; refine heq_of_eq ?_; simp

end PrTensor.BimodCatB
