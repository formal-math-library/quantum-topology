/-
The completion of the input category is not the category of bulk excitations.
-/
import Canon.Lemmas.StringNet.TubeNotKaroubi
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The completion of `Vec_{ℤ/2}` is not its centre

* `StringNet.not_nonempty_equivalence_karoubi_mat_toric`: completing the category of colours
  itself under sums and idempotents does not give the Drinfeld centre, which has four simple
  objects in place of two: the nets that wind around the circle are needed.
-/

noncomputable section

namespace StringNet

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- The colours of the toric code, completed, are not its bulk excitations. -/
theorem not_nonempty_equivalence_karoubi_mat_toric :
    ¬ Nonempty (Idempotents.Karoubi (Mat_ ToricVec) ≌ DrinfeldCenter ToricVec) := by
  rintro ⟨e⟩
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian ℂ (C := ToricVec)
  have : HasFiniteBiproducts ToricVec := HasFiniteBiproducts.of_hasFiniteProducts
  have : IsIdempotentComplete (Mat_ ToricVec) :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence
      (Mat_.equivalenceSelfOfHasFiniteBiproducts ToricVec)).2 inferInstance
  let E : ToricVec ≌ DrinfeldCenter ToricVec :=
    (Mat_.equivalenceSelfOfHasFiniteBiproducts ToricVec).symm.trans
      ((Idempotents.toKaroubiEquivalence (Mat_ ToricVec)).trans e)
  obtain ⟨X, hs, hu, -⟩ := VecG.exists_toric_modular_data ℂ (by norm_num)
  have hS : ∀ t, Simple (E.inverse.obj (X t)) := fun t => by
    have := hs t
    exact simple_obj E.inverse (X t)
  let f : ZMod 2 × ZMod 2 → SimpleClass ToricVec := fun t =>
    haveI := hS t
    SimpleClass.mk (E.inverse.obj (X t))
  have hf : Function.Injective f := fun s t hst => by
    have := hS s
    have := hS t
    obtain ⟨i⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hst
    exact (hu (X s) (hs s)).unique ⟨Iso.refl _⟩ ⟨E.inverse.preimageIso i⟩
  have h4 := Nat.card_le_card_of_injective f hf
  rw [← Nat.card_congr (VecG.simpleClassEquiv ℂ toricCocycle)] at h4
  simp [Nat.card_eq_fintype_card] at h4

end StringNet
