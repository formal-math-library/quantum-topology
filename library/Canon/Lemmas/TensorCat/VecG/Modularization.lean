import Canon.Lemmas.TensorCat.Modularization
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Graded vector spaces and dominant ribbon functors

Facts about `Vec_G^(ω,c)` that the tests of modularizable categories use.

* `TensorCat.VecG.bijective_algebraMap_end_of_simple`: simple objects are split.
* `TensorCat.VecG.preservesTwist_pushforward`: a change of group functor of a homomorphism
  compatible with abelian 3-cocycles carries the twist `c g g` to the twist `c g g`.
* `TensorCat.VecG.exists_retract_pushforward`: it is dominant when the homomorphism is
  surjective.
* `TensorCat.VecG.AbelianCocycleHom.one`: every homomorphism is compatible with the trivial
  abelian 3-cocycles.
* `TensorCat.VecG.isModular_twist_of_subsingleton`, `TensorCat.VecG.isModular_twist_toric`:
  the categories of a trivial group and of the toric code are modular.
* `TensorCat.VecG.twist_trans_charAut_hom_app_single`: the twist multiplied by a character on
  a one-dimensional object.
* `TensorCat.VecG.signChar k`: the character of the group with two elements with the value
  `-1` at the generator.
-/

universe u v

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section Split

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The endomorphisms of a simple object of `Vec_G^ω` are the scalars. -/
theorem bijective_algebraMap_end_of_simple (X : VecG k ω) [Simple X] :
    Function.Bijective (algebraMap k (End X)) := by
  classical
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  have h1 : Function.Bijective (algebraMap k (End (single k ω (X.deg i)))) := by
    rw [bijective_algebraMap_end_iff_finrank, finrank_single_hom_single, if_pos rfl]
  exact bijective_algebraMap_end_of_iso h1 (asIso (incl X i))

/-- The unit object is a retract of `δ_g ⊗ δ_h` when `g * h = 1`. -/
theorem nonempty_retract_unit_single_tensor_single {g h : G} (hgh : g * h = 1) :
    Nonempty (Retract (𝟙_ (VecG k ω)) (single k ω g ⊗ single k ω h)) := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
  rw [hgh] at e
  exact ⟨⟨e.inv, e.hom, e.inv_hom_id⟩⟩

end Split

section Pushforward

variable {k : Type u} [Field k] {H : Type v} [CommGroup H] {G : Type v} [CommGroup G]
  {ζH : mulAbelianCocycles₃ H kˣ} {ζG : mulAbelianCocycles₃ G kˣ}
  (φ : AbelianCocycleHom ζH ζG)

/-- The change of group functor of a homomorphism compatible with abelian 3-cocycles carries
the twist `c g g` of the source to that of the target. -/
theorem preservesTwist_pushforward :
    PreservesTwist (pushforward φ.toCocycleHom) (twist ζH) (twist ζG) := by
  intro X
  apply hom_ext
  intro i j
  change (if i = j then ((ζH.1.2 (X.deg i) (X.deg i) : kˣ) : k) else 0) =
    if i = j then ((ζG.1.2 (φ.toMonoidHom (X.deg i)) (φ.toMonoidHom (X.deg i)) : kˣ) : k)
      else 0
  rw [φ.map_braid]

/-- The change of group functor of a surjective homomorphism is dominant: every object of
the target is isomorphic to a value, and so a retract of it. -/
theorem exists_retract_pushforward (hφ : Function.Surjective φ.toMonoidHom)
    (Y : VecG k (toCocycle ζG)) :
    ∃ X : VecG k (toCocycle ζH),
      Nonempty (Retract Y ((pushforward φ.toCocycleHom).obj X)) := by
  obtain ⟨X, ⟨e⟩⟩ := (essImage_pushforward_iff φ.toCocycleHom Y).2 fun i => hφ (Y.deg i)
  exact ⟨X, ⟨⟨e.inv, e.hom, e.inv_hom_id⟩⟩⟩

end Pushforward

section Trivial

variable (k : Type u) [Field k] {H : Type v} [CommGroup H] {G : Type v} [CommGroup G]

/-- Every homomorphism of abelian groups is compatible with the trivial abelian 3-cocycles. -/
def AbelianCocycleHom.one (f : H →* G) :
    AbelianCocycleHom (1 : mulAbelianCocycles₃ H kˣ) (1 : mulAbelianCocycles₃ G kˣ) where
  toMonoidHom := f
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

variable {k}

/-- Graded vector spaces of a trivial group form a modular category. -/
theorem isModular_twist_of_subsingleton [Subsingleton G] (ζ : mulAbelianCocycles₃ G kˣ) :
    IsModular k (twist ζ) :=
  (isModular_twist_iff ζ).2 fun g _ => Subsingleton.elim g 1

/-- The toric code is a modular category when `2 ≠ 0`. -/
theorem isModular_twist_toric (h2 : (2 : k) ≠ 0) : IsModular k (twist (toricCocycle k)) :=
  (isModular_twist_iff _).2 fun g hg => toricCocycle_nondegenerate h2 g hg

end Trivial

section Character

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (χ : G →* kˣ)

/-- The twist multiplied by a character `χ` is the scalar `c g g * χ g` on the one-dimensional
object `δ_g`. -/
theorem twist_trans_charAut_hom_app_single (g : G) :
    (twist ζ ≪≫ charAut (toCocycle ζ) χ).hom.app (single k (toCocycle ζ) g) =
      ((ζ.1.2 g g : k) * (χ g : k)) • 𝟙 (single k (toCocycle ζ) g) := by
  rw [Iso.trans_hom, NatTrans.comp_app, twist_hom_app, charAut_hom_app, mono_comp_mono]
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_smul_id_single]
  rfl

end Character

section SignCharacter

variable (k : Type u) [CommRing k]

/-- The character of the group with two elements whose value at the generator is `-1`. -/
def signChar : Multiplicative (ZMod 2) →* kˣ where
  toFun a := zsign k a.toAdd
  map_one' := zsign_zero k
  map_mul' a b := zsign_add k a.toAdd b.toAdd

/-- The sign character takes the value `-1` at the generator of the group with two elements. -/
theorem signChar_ofAdd_one : signChar k (Multiplicative.ofAdd 1) = -1 :=
  zsign_one k

/-- The values of the sign character have square `1`. -/
theorem signChar_sq (a : Multiplicative (ZMod 2)) : signChar k a ^ 2 = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  change zsign k a.toAdd ^ 2 = 1
  rcases h a.toAdd with h0 | h1
  · rw [h0, zsign_zero, one_pow]
  · rw [h1, zsign_one, neg_one_sq]

end SignCharacter

end VecG

end TensorCat
