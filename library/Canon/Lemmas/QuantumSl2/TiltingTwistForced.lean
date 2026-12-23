/-
The twist of the fundamental object of the quotient of the tilting modules of quantum `sl₂` is
determined up to sign by the braiding.
-/
import Canon.Lemmas.QuantumSl2.TiltingEnd
import Canon.Lemmas.Pivotal.Ribbon

/-!
# The braiding forces the twist of the fundamental object

For `s ^ 4 ≠ -1`, in the quotient `QuantumSl2.VerlindeCat s` of the tilting
modules of quantum `sl₂` by the negligible morphisms, with fundamental object `V`:

* the braiding of `V` with itself followed by the cap is `-s⁻³` times the cap
  (`QuantumSl2.VerlindeCat.braiding_fundamental_comp_cap`), and the cap is not zero
  (`QuantumSl2.VerlindeCat.cap_ne_zero`);
* hence a balancing `θ` of the braiding that is the scalar `c` on `V` has `c ^ 2 = s ^ 6`
  (`QuantumSl2.VerlindeCat.sq_eq_of_isTwist`): the balancing axiom on `V ⊗ V` against the cap.

For every `s`, every balancing `θ` of the braiding has `θ_V ∘ θ_V = s ^ 6`
(`QuantumSl2.VerlindeCat.app_fundamental_comp_self_of_isTwist`), so that it is neither `s⁻³`
nor `-s⁻³` on `V` when `s ^ 12 ≠ 1` and `V` is not zero
(`QuantumSl2.VerlindeCat.app_fundamental_ne_of_sq_eq_inv`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

universe u

variable {k : Type u} [Field k] (s : kˣ)

namespace VerlindeCat

/-- The curl of the fundamental object: the braiding followed by the cap is `-s⁻³` times the
cap. -/
theorem braiding_fundamental_comp_cap :
    (β_ (fundamental s) (fundamental s)).hom ≫ cap s = (-((s : k)⁻¹ ^ 3)) • cap s := by
  rw [braiding_fundamental, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
    Category.id_comp, Category.assoc, cup_comp_cap, Linear.comp_smul, Category.comp_id,
    smul_smul, ← add_smul]
  congr 1
  have h0 : (s : k) ≠ 0 := s.ne_zero
  field_simp
  ring

/-- The cap of the fundamental object is not zero when `s ^ 4 ≠ -1`. -/
theorem cap_ne_zero (hs : (s : k) ^ 4 ≠ -1) : cap s ≠ 0 := by
  intro h
  have h1 := cup_comp_cap s
  rw [h, Limits.comp_zero] at h1
  have h0 : (s : k) ≠ 0 := s.ne_zero
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · apply hs
    field_simp at h2
    linear_combination -h2
  · exact id_tensorUnit_ne_zero s h2

/-- The twist of the fundamental object is forced up to sign by the braiding: a balancing `θ`
of the braiding that is the scalar `c` on the fundamental object has `c ^ 2 = s ^ 6`. -/
theorem sq_eq_of_isTwist (hs : (s : k) ^ 4 ≠ -1) (θ : 𝟭 (VerlindeCat s) ≅ 𝟭 (VerlindeCat s))
    (hθ : TensorCat.IsTwist θ) (c : k)
    (hc : θ.hom.app (fundamental s) = c • 𝟙 (fundamental s)) : c ^ 2 = (s : k) ^ 6 := by
  have h1 : cap s ≫ θ.hom.app (𝟙_ (VerlindeCat s)) =
      θ.hom.app (fundamental s ⊗ fundamental s) ≫ cap s := θ.hom.naturality (cap s)
  have h2 : cap s ≫ θ.hom.app (𝟙_ (VerlindeCat s)) = cap s := by
    rw [hθ.app_unit]
    exact Category.comp_id _
  have h3 : θ.hom.app (fundamental s ⊗ fundamental s) ≫ cap s =
      (c ^ 2 * ((s : k)⁻¹ ^ 3) ^ 2) • cap s := by
    rw [hθ (fundamental s) (fundamental s), hc]
    have h5 : (c • 𝟙 (fundamental s)) ⊗ₘ (c • 𝟙 (fundamental s)) =
        (c ^ 2) • 𝟙 (fundamental s ⊗ fundamental s) := by
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
        Category.comp_id, smul_smul, ← sq]
    rw [h5, Category.assoc, Category.assoc, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Linear.comp_smul, braiding_fundamental_comp_cap, Linear.comp_smul,
      braiding_fundamental_comp_cap, smul_smul, smul_smul]
    congr 1
    ring
  have h4 : (1 - c ^ 2 * ((s : k)⁻¹ ^ 3) ^ 2) • cap s = 0 := by
    rw [sub_smul, one_smul, ← h3, ← h1, h2, sub_self]
  have h5 : 1 - c ^ 2 * ((s : k)⁻¹ ^ 3) ^ 2 = 0 := by
    by_contra hne
    exact cap_ne_zero s hs ((smul_eq_zero.mp h4).resolve_left hne)
  have h0 : (s : k) ≠ 0 := s.ne_zero
  field_simp at h5
  linear_combination -h5

/-- Every balancing `θ` of the braiding squares to `s ^ 6` on the fundamental object, for every
`s`. -/
theorem app_fundamental_comp_self_of_isTwist (θ : 𝟭 (VerlindeCat s) ≅ 𝟭 (VerlindeCat s))
    (hθ : TensorCat.IsTwist θ) :
    θ.hom.app (fundamental s) ≫ θ.hom.app (fundamental s) =
      (s : k) ^ 6 • 𝟙 (fundamental s) := by
  by_cases hs : (s : k) ^ 4 = -1
  · exact (isZero_fundamental s hs).eq_of_src _ _
  · obtain ⟨c, hc⟩ := end_fundamental s (θ.hom.app (fundamental s))
    have h1 : (c • 𝟙 (fundamental s)) ≫ (c • 𝟙 (fundamental s)) =
        (c ^ 2) • 𝟙 (fundamental s) := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← sq]
      congr 1
      exact Category.id_comp _
    rw [hc, h1, sq_eq_of_isTwist s hs θ hθ c hc]

/-- No balancing of the braiding is on the fundamental object a scalar `c` with
`c ^ 2 = s⁻⁶`, that is `c = s⁻³` or `c = -s⁻³`, when `s ^ 12 ≠ 1` and the fundamental object is
not zero. -/
theorem app_fundamental_ne_of_sq_eq_inv (h12 : (s : k) ^ 12 ≠ 1) (hs : (s : k) ^ 4 ≠ -1)
    (θ : 𝟭 (VerlindeCat s) ≅ 𝟭 (VerlindeCat s)) (hθ : TensorCat.IsTwist θ) (c : k)
    (hc : c ^ 2 = ((s : k) ^ 6)⁻¹) :
    θ.hom.app (fundamental s) ≠ c • 𝟙 (fundamental s) := by
  intro h
  have h1 := sq_eq_of_isTwist s hs θ hθ c h
  rw [hc] at h1
  apply h12
  have h0 : (s : k) ≠ 0 := s.ne_zero
  field_simp at h1
  linear_combination -h1

end VerlindeCat

end QuantumSl2
