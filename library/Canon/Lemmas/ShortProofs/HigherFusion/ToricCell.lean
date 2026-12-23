/-
A non-trivial cell from the identity to itself over super vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# A cell over the toric code

On the product of super vector spaces and the toric code, identified with its Müger centre by the
first factor, the character of the second factor is a monoidal automorphism of the identity that
is trivial on super vector spaces and is not the identity.  It is a non-trivial cell from the
identity equivalence to itself, so the space of such categories is no set of components of a
groupoid: it has second homotopy at this object.

## Main results

* `ShortProofs.HigherFusion.exists_cell_toric`: the cell.
-/

namespace ShortProofs.HigherFusion

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

variable (k : Type*) [Field k]

/-- **A non-trivial cell.** A monoidal automorphism of the identity of super vector spaces times
the toric code that is the identity on super vector spaces and not everywhere. -/
theorem exists_cell_toric (h2 : (2 : k) ≠ 0) :
    ∃ θ : 𝟭 (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) ≅
        𝟭 (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))),
      NatTrans.IsMonoidal θ.hom ∧
      (∀ e, θ.hom.app ((pushforward (sVecToSVecToric k).toCocycleHom).obj e) = 𝟙 _) ∧
      θ.hom ≠ 𝟙 _ := by
  let χ : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) →* kˣ :=
    { toFun := fun p => zsign k p.toAdd.2.1
      map_one' := zsign_zero k
      map_mul' := fun p q => zsign_add k p.toAdd.2.1 q.toAdd.2.1 }
  refine ⟨characterIso _ χ, ⟨?_, fun X Y => ?_⟩, fun e => ?_, fun h => h2 ?_⟩
  · simp [characterIso_hom_app_unit]
  · simp [characterIso_hom_app_tensor]
  · rw [characterIso_hom_app, id_eq_mono]
    refine mono_congr (fun _ => rfl) fun i => ?_
    change (zsign k (0 : ZMod 2) : k) = 1
    rw [zsign_zero, Units.val_one]
  · let X : VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (sVecToricCocycle k)) :=
      Obj.of k _ PUnit fun _ => Multiplicative.ofAdd (0, (1, 0))
    have h' : (characterIso _ χ).hom.app X = 𝟙 X := NatTrans.congr_app h X
    have h'' := congrArg (fun f => mat f PUnit.unit PUnit.unit) h'
    simp only [characterIso_hom_app, mat_mono_apply] at h''
    change ((zsign k (1 : ZMod 2) : kˣ) : k) = 1 at h''
    simp [zsign_one] at h''
    linear_combination -h''

end ShortProofs.HigherFusion
