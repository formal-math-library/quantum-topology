/-
The identity functor of graded vector spaces twisted by a character of the group.
-/
import Canon.Lemmas.TensorCat.TwistedIdentity
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.TensorCat.TC.Bicategory

/-!
# The identity 2-morphism of `Vec_G` twisted by a character

A character `χ` of a group `G` acts on every `G`-graded vector space, by the scalar `χ g` in
degree `g`. This is a monoidal natural automorphism of the identity functor of `Vec_G^ω`, and
twisting the left lineator of the identity functor by it gives a bimodule functor of `Vec_G^ω`
regarded as a bimodule category over itself.

* `TensorCat.VecG.characterIso ω χ`: the natural automorphism.
* `TensorCat.VecG.twistedId ω χ`: the twisted identity, as a 2-morphism of the identity
  bimodule category of the finite tensor category `Vec_G^ω`.
* `TensorCat.VecG.not_nonempty_iso_twistedId`: for a non-trivial character it is not
  isomorphic to the identity 2-morphism.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The action of a character `χ` of `G` on graded vector spaces: the scalar `χ g` on the
basis vectors of degree `g`, a natural automorphism of the identity functor. -/
def characterIso (χ : G →* kˣ) : 𝟭 (VecG k ω) ≅ 𝟭 (VecG k ω) :=
  NatIso.ofComponents
    (fun X => monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => χ (X.deg i)))
    (fun {X Y} f => by
      apply hom_ext
      intro i j
      change mat (f ≫ mono (Equiv.refl Y.ι) (Obj.DegPreserving.refl Y)
          (fun i => (χ (Y.deg i) : k))) i j =
        mat (mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X)
          (fun i => (χ (X.deg i) : k)) ≫ f) i j
      rw [mat_comp_mono, mat_mono_comp]
      by_cases h : X.deg i = Y.deg j
      · simp [h, mul_comm]
      · simp [mat_eq_zero f h])

theorem characterIso_hom_app (χ : G →* kˣ) (X : VecG k ω) :
    (characterIso ω χ).hom.app X =
      mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => (χ (X.deg i) : k)) :=
  rfl

/-- The action of a character is monoidal. -/
theorem characterIso_hom_app_tensor (χ : G →* kˣ) (X Y : VecG k ω) :
    (characterIso ω χ).hom.app (X ⊗ Y) =
      (characterIso ω χ).hom.app X ⊗ₘ (characterIso ω χ).hom.app Y := by
  rw [characterIso_hom_app, characterIso_hom_app, characterIso_hom_app, tensorHom_mono]
  exact mono_congr (fun _ => rfl) (fun p => by simp [tensor_deg])

/-- A character acts trivially on the unit object. -/
theorem characterIso_hom_app_unit (χ : G →* kˣ) :
    (characterIso ω χ).hom.app (𝟙_ (VecG k ω)) = 𝟙 (𝟙_ (VecG k ω)) := by
  rw [characterIso_hom_app, id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun p => by simp [unit_deg])

/-- The endomorphisms of the unit object of `Vec_G^ω` are scalars. -/
theorem exists_eq_smul_id_unit (f : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (VecG k ω)) := by
  refine ⟨mat f PUnit.unit PUnit.unit, hom_ext fun (i : PUnit) (j : PUnit) => ?_⟩
  rw [mat_smul, mat_id]
  cases i
  cases j
  exact (mul_one _).symm

section Finite

variable [Finite G]

/-- The identity functor of `Vec_G^ω` with left lineator twisted by a character `χ` of `G`,
as a 2-morphism of the identity bimodule category of the finite tensor category `Vec_G^ω`:
the left lineator at `a` and `m` is the action of `χ` on `a`, tensored with `m`, and the
right lineator is the identity. -/
noncomputable def twistedId (χ : G →* kˣ) :
    FinBimodCat.regular (FinTensorCat.vecG k ω) ⟶ FinBimodCat.regular (FinTensorCat.vecG k ω) :=
  show BimoduleFunctor k (VecG k ω) (VecG k ω) (VecG k ω) (VecG k ω) from
    BimoduleFunctor.twistedId k (characterIso ω χ) (characterIso_hom_app_tensor ω χ)
      (characterIso_hom_app_unit ω χ)

/-- For a non-trivial character the twisted identity is not isomorphic to the identity
2-morphism. -/
theorem not_nonempty_iso_twistedId (χ : G →* kˣ) (hχ : χ ≠ 1) :
    ¬ Nonempty (𝟙 (FinBimodCat.regular (FinTensorCat.vecG k ω)) ≅ twistedId ω χ) := by
  rintro ⟨η⟩
  apply hχ
  ext g
  have η' : BimoduleFunctor.id k (VecG k ω) (VecG k ω) (VecG k ω) ≅
      BimoduleFunctor.twistedId k (characterIso ω χ) (characterIso_hom_app_tensor ω χ)
        (characterIso_hom_app_unit ω χ) := η
  have h := BimoduleFunctor.app_eq_id_of_iso_twistedId k (exists_eq_smul_id_unit ω)
    (characterIso ω χ) (characterIso_hom_app_tensor ω χ) (characterIso_hom_app_unit ω χ) η'
    (single k ω g)
  have h2 := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
  simpa [characterIso_hom_app, mat_mono_apply, mat_id] using h2

end Finite

end VecG

end TensorCat
