/-
The central charge of a minimal extension of super vector spaces: it is a sixteenth root of
unity, and when it is `1` the extension has a boson that braids with the fermion by `-1`.
-/
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.Classification

/-!
# The central charge of a minimal extension of super vector spaces

Let `ι : sVec ⥤ M` be a minimal extension of the category of super vector spaces, with a ribbon
structure `θ` of `M` that gives every simple object a positive dimension.

* `TensorCat.IsMinimalExtension.centralCharge_pow_sixteen`: the multiplicative central charge
  of `M` is a sixteenth root of unity.
* `TensorCat.IsMinimalExtension.exists_boson_of_isInvariant_one`: an extension with braiding
  invariant `1` has an odd boson.
* `TensorCat.IsMinimalExtension.exists_boson_of_centralCharge_eq_one`: if the central charge is
  `1`, then `M` has a simple object `e` with `e ⊗ e ≅ 𝟙`, whose braiding with itself is the
  identity and whose double braiding with the image of the fermion is `-1`: the extension is
  of the type of the toric code, and `e` is its electric line.

The central charge is the braiding invariant of the extension
(`TensorCat.IsMinimalExtension.centralCharge_eq_of_isPositiveTwist`), and an extension with
invariant `ξ` has the standard type of `ξ` (`TensorCat.IsMinimalExtension.hasType`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Sixteen

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : SVec.1 ⥤ M} [ι.Braided]

/-- The multiplicative central charge of a minimal extension of the category of super vector
spaces, for a ribbon structure that gives every simple object a positive dimension, is a
sixteenth root of unity. -/
theorem IsMinimalExtension.centralCharge_pow_sixteen [RightRigidCategory M]
    (hι : IsMinimalExtension ι) {θ : 𝟭 M ≅ 𝟭 M} (hpos : IsPositiveTwist (RingHom.id ℂ) θ) :
    centralCharge (RingHom.id ℂ) θ ^ 16 = 1 := by
  obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
  rw [hι.centralCharge_eq_of_isPositiveTwist hpos hξ]
  exact hι.pow_sixteen_of_isInvariant hξ

omit [ι.Braided] in
/-- A functor from super vector spaces of Klein type with parameter `1` has a boson that is odd:
the object `e` of the label `(1, 0)` is simple, `e ⊗ e ≅ 𝟙`, its braiding with itself is the
identity and its double braiding with the image of the fermion is `-1`. -/
theorem Sixteen.IsKleinType.exists_boson (h : IsKleinType 1 ι) :
    ∃ e : M, Simple e ∧ IsOdd ι e ∧ (β_ e e).hom = 𝟙 (e ⊗ e) ∧ Nonempty (e ⊗ e ≅ 𝟙_ M) := by
  obtain ⟨Q, ε, -, hg, -, hR, ⟨φ⟩⟩ := h
  let a : ZMod 2 × ZMod 2 := (1, 0)
  have haa : a + a = 0 := by decide
  refine ⟨Q.X a, Q.simple hg a, isOdd_of_iso φ ?_, ?_, ?_⟩
  · refine Q.braiding_comp_braiding_eq_smul fun u hu => ?_
    have hu₁ : (0, 1) + a = u := hu
    have hu₂ : a + (0, 1) = u := by rw [add_comm]; exact hu
    rw [hR, kleinR, groupR, groupR, if_pos hu₁, if_pos hu₂]
    simp [kleinBraid, a]
  · have key : (β_ (Q.X a) (Q.X a)).hom = (1 : ℂ) • 𝟙 (Q.X a ⊗ Q.X a) := by
      refine Q.braiding_self_eq_smul fun u hu => ?_
      have hu₁ : a + a = u := hu
      rw [hR, kleinR, groupR, if_pos hu₁]
      simp [kleinBraid, a]
    rw [key, one_smul]
  · have hN : groupFusion (ZMod 2 × ZMod 2) a a 0 := haa
    have hsum : Q.w a a 0 ≫ Q.v a a 0 = 𝟙 (Q.X a ⊗ Q.X a) := by
      rw [← Q.sum_w_v a a]
      refine (Finset.sum_eq_single (s := Finset.univ) (f := fun u => Q.w a a u ≫ Q.v a a u)
        (0 : ZMod 2 × ZMod 2) (fun u _ hu => ?_) ?_).symm
      · have hnot : ¬ groupFusion (ZMod 2 × ZMod 2) a a u := fun h' => hu (haa.symm.trans h').symm
        rw [Q.v_eq_zero a a u hnot, Limits.comp_zero]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    exact ⟨⟨Q.w a a 0, Q.v a a 0, hsum, Q.v_w a a 0 hN⟩ ≪≫ ε.symm⟩

/-- A minimal extension of super vector spaces with braiding invariant `1` has an odd simple
object `e` with `e ⊗ e ≅ 𝟙` whose braiding with itself is the identity. -/
theorem IsMinimalExtension.exists_boson_of_isInvariant_one (hι : IsMinimalExtension ι)
    (h : IsInvariant ι 1) :
    ∃ e : M, Simple e ∧ IsOdd ι e ∧ (β_ e e).hom = 𝟙 (e ⊗ e) ∧ Nonempty (e ⊗ e ≅ 𝟙_ M) := by
  rcases hι.hasType h with ⟨h8, -⟩ | ⟨h4, -⟩ | ⟨-, hK⟩
  · norm_num at h8
  · norm_num at h4
  · exact hK.exists_boson

/-- **A minimal extension of super vector spaces with central charge `1` has an odd boson.**
If the multiplicative central charge of a minimal extension of the category of super vector
spaces, for a ribbon structure that gives every simple object a positive dimension, is `1`,
then the extension has a simple object `e` with `e ⊗ e ≅ 𝟙`, whose braiding with itself is the
identity and whose double braiding with the image of the fermion is `-1`. -/
theorem IsMinimalExtension.exists_boson_of_centralCharge_eq_one [RightRigidCategory M]
    (hι : IsMinimalExtension ι) {θ : 𝟭 M ≅ 𝟭 M} (hpos : IsPositiveTwist (RingHom.id ℂ) θ)
    (h1 : centralCharge (RingHom.id ℂ) θ = 1) :
    ∃ e : M, Simple e ∧ IsOdd ι e ∧ (β_ e e).hom = 𝟙 (e ⊗ e) ∧ Nonempty (e ⊗ e ≅ 𝟙_ M) := by
  obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
  obtain rfl : ξ = 1 := (hι.centralCharge_eq_of_isPositiveTwist hpos hξ).symm.trans h1
  exact hι.exists_boson_of_isInvariant_one hξ

end TensorCat
