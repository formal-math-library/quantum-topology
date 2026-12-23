/-
The objects `V_n` of the Verlinde category of quantum `sl₂` at a root of unity.
-/
import Canon.QuantumSl2.WeylObject
import Canon.Lemmas.QuantumSl2.TiltingEnd
import Canon.Lemmas.QuantumSl2.TiltingRibbon
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.QuantumSl2.TiltingTwistWeyl
import Canon.Lemmas.QuantumSl2.TiltingWeylRange
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq

/-!
# The objects `V_n` at a root of unity

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`. The objects
`V_n = QuantumSl2.VerlindeCat.weyl s n h` of the Verlinde category at `q = s ^ 2`, defined for
`n < ℓ`, where `h` says that `[1], …, [n]` do not vanish, are for `n ≤ ℓ - 2` simple and pairwise non-isomorphic, every simple object is isomorphic to one of
them, and `V_{ℓ-1}` is a zero object. On `V_n`, `n < ℓ`, the twist is the scalar
`s ^ (n (n + 2))` and the dimension taken with the twist is the quantum integer `[n + 1]`. The
tensor product of `V_1` with `V_{n+1}` is `V_{n+2} ⊕ V_n` for `n + 2 < ℓ`. For every `s` the
object `V_1` is the fundamental object, and its braiding with itself satisfies the skein relation
`s c - s⁻¹ c⁻¹ = (q - q⁻¹) id`.
-/

namespace QuantumSl2.VerlindeCat

open CategoryTheory MonoidalCategory Limits

universe u

variable {k : Type u} [Field k] {s : kˣ}

/-- The object `V_n` is the image of the Weyl module of highest weight `n` with its divided
powers, whatever proof is given that this module is a tilting module. -/
theorem weyl_eq_functor_obj {n : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h' : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    weyl s n h = (functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h'⟩ :=
  rfl

variable (s) in
/-- For every `s` the object `V_0` is the unit object. -/
theorem nonempty_weyl_zero_iso_unit
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 0 h ≅ 𝟙_ (VerlindeCat s)) :=
  nonempty_functor_obj_weyl_zero_iso_unit s _

variable (s) in
/-- For every `s` the object `V_1` is the fundamental object, the image of the two-dimensional
module. -/
theorem nonempty_fundamental_iso_weyl_one
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (fundamental s ≅ weyl s 1 h) :=
  nonempty_fundamental_iso_functor_obj_weyl_one s _

variable (s) in
/-- The skein relation on `V_1`, for every `s`: the braiding `c` of `V_1` with itself satisfies
`s c - s⁻¹ c⁻¹ = (q - q⁻¹) id` with `q = s ^ 2`. -/
theorem braiding_weyl_one_skein
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (s : k) • (β_ (weyl s 1 h) (weyl s 1 h)).hom -
        (s : k)⁻¹ • (β_ (weyl s 1 h) (weyl s 1 h)).inv =
      ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • 𝟙 (weyl s 1 h ⊗ weyl s 1 h) := by
  obtain ⟨e⟩ := nonempty_fundamental_iso_weyl_one s h
  have hb := braiding_fundamental_skein s
  have hAB : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (weyl s 1 h ⊗ weyl s 1 h) := by
    rw [tensorHom_comp_tensorHom, e.inv_hom_id, tensorHom_id, id_whiskerRight]
  have h1 : (β_ (weyl s 1 h) (weyl s 1 h)).hom =
      (e.inv ⊗ₘ e.inv) ≫ (β_ (fundamental s) (fundamental s)).hom ≫ (e.hom ⊗ₘ e.hom) := by
    rw [← BraidedCategory.braiding_naturality, ← Category.assoc, hAB, Category.id_comp]
  have h2 : (β_ (weyl s 1 h) (weyl s 1 h)).inv =
      (e.inv ⊗ₘ e.inv) ≫ (β_ (fundamental s) (fundamental s)).inv ≫ (e.hom ⊗ₘ e.hom) := by
    rw [← BraidedCategory.braiding_inv_naturality, ← Category.assoc, hAB, Category.id_comp]
  calc (s : k) • (β_ (weyl s 1 h) (weyl s 1 h)).hom - (s : k)⁻¹ • (β_ (weyl s 1 h) (weyl s 1 h)).inv
      = (e.inv ⊗ₘ e.inv) ≫ ((s : k) • (β_ (fundamental s) (fundamental s)).hom -
          (s : k)⁻¹ • (β_ (fundamental s) (fundamental s)).inv) ≫ (e.hom ⊗ₘ e.hom) := by
        rw [h1, h2, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
    _ = ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • 𝟙 (weyl s 1 h ⊗ weyl s 1 h) := by
        rw [hb, Linear.smul_comp, Linear.comp_smul, Category.id_comp, hAB]

variable (s) in
/-- For every `s` the twist is on `V_1` the scalar `s ^ 3`. -/
theorem twist_hom_app_weyl_one
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (twist s).hom.app (weyl s 1 h) = (s : k) ^ 3 • 𝟙 (weyl s 1 h) :=
  twist_hom_app_functor_obj_weyl s _

variable (s) in
/-- When `s ^ 4 ≠ -1`, that is, when `q + q⁻¹ ≠ 0`, the object `V_1` is not zero. -/
theorem id_weyl_one_ne_zero (hs : (s : k) ^ 4 ≠ -1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) : 𝟙 (weyl s 1 h) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_fundamental_iso_weyl_one s h
  intro h0
  apply id_fundamental_ne_zero s hs
  rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]

variable (s) in
/-- When `s ^ 4 ≠ -1`, the tensor square of `V_1` is not zero: the cup followed by the cap of the
fundamental object, which is the scalar `-(q + q⁻¹)`, factors through it. -/
theorem id_weyl_one_tensor_weyl_one_ne_zero (hs : (s : k) ^ 4 ≠ -1)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    𝟙 (weyl s 1 h ⊗ weyl s 1 h) ≠ 0 := by
  obtain ⟨e⟩ := nonempty_fundamental_iso_weyl_one s h
  intro h0
  have h1 : cup s ≫ cap s =
      cup s ≫ (e.hom ⊗ₘ e.hom) ≫ 𝟙 (weyl s 1 h ⊗ weyl s 1 h) ≫ (e.inv ⊗ₘ e.inv) ≫ cap s := by
    rw [Category.id_comp, ← Category.assoc (e.hom ⊗ₘ e.hom), tensorHom_comp_tensorHom,
      e.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp]
  rw [h0, zero_comp, comp_zero, comp_zero, cup_comp_cap] at h1
  have h2 : -((s : k) ^ 2) - (s : k)⁻¹ ^ 2 = 0 := by
    by_contra hne
    exact id_tensorUnit_ne_zero s ((smul_eq_zero.mp h1).resolve_left hne)
  apply hs
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  field_simp at h2
  linear_combination -h2

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the object `V_n` of the
Verlinde category with `n < ℓ` is the member `W_n` of the sequence of the images of the Weyl
modules. -/
theorem weyl_eq_weylSeq {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    weyl s n h = weylSeq hℓ hs n :=
  (weylSeq_eq hℓ hs hn _).symm

include hℓ hs in
/-- The objects `V_0, …, V_{ℓ-2}` are simple. -/
theorem simple_weyl {n : ℕ} (hn : n + 1 < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Simple (weyl s n h) := by
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact simple_weylSeq hℓ hs n hn

include hℓ hs in
/-- The object `V_{ℓ-1}`, the image of the Steinberg module, is a zero object. -/
theorem isZero_weyl_pred
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ ℓ - 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    IsZero (weyl s (ℓ - 1) h) := by
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact isZero_weylSeq hℓ hs

include hℓ hs in
/-- The objects `V_0, …, V_{ℓ-2}` are pairwise non-isomorphic. -/
theorem eq_of_nonempty_weyl_iso {m n : ℕ} (hm : m + 1 < ℓ) (hn : n + 1 < ℓ)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h : Nonempty (weyl s m h₁ ≅ weyl s n h₂)) : m = n := by
  rw [weyl_eq_weylSeq hℓ hs (by omega), weyl_eq_weylSeq hℓ hs (by omega)] at h
  exact eq_of_nonempty_weylSeq_iso hℓ hs m n hm hn h

include hℓ hs in
/-- Every simple object is isomorphic to one of `V_0, …, V_{ℓ-2}`. -/
theorem exists_weyl_iso_of_simple (X : VerlindeCat s) (hX : Simple X) :
    ∃ (n : ℕ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0),
      n + 1 < ℓ ∧ Nonempty (X ≅ weyl s n h) := by
  obtain ⟨n, hn, e⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
  refine ⟨n, qInt_sq_ne_zero_of_lt hℓ hs (by omega), hn, ?_⟩
  rw [weyl_eq_weylSeq hℓ hs (by omega)]
  exact e

include hℓ hs in
/-- The twist is on `V_n`, `n < ℓ`, the scalar `s ^ (n (n + 2))`. -/
theorem twist_hom_app_weyl {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    (twist s).hom.app (weyl s n h) = (s : k) ^ (n * (n + 2)) • 𝟙 (weyl s n h) :=
  twist_hom_app_functor_obj_weyl s (isTilting_weyl hℓ hs hn)

include hℓ hs in
/-- The dimension of `V_n`, `n < ℓ`, taken with the twist and any choice of duals, is the
quantum integer `[n + 1]` at `q = s ^ 2`. -/
theorem ribbonDim_twist_weyl [RightRigidCategory (VerlindeCat s)] {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    TensorCat.ribbonDim (twist s) (weyl s n h) =
      QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  ribbonDim_twist_functor_obj_weyl hℓ hs (isTilting_weyl hℓ hs hn)

include hℓ hs in
/-- The fusion rule: for `n + 2 < ℓ` the tensor product of `V_1` with `V_{n+1}` is the direct sum
of `V_{n+2}` and `V_n`. -/
theorem nonempty_weyl_one_tensor_weyl_iso {n : ℕ} (hn : n + 2 < ℓ)
    (h₁ : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₂ : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₃ : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0)
    (h₀ : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    Nonempty (weyl s 1 h₁ ⊗ weyl s (n + 1) h₂ ≅ weyl s (n + 2) h₃ ⊞ weyl s n h₀) := by
  obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
  obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs hn
  rw [weyl_eq_weylSeq hℓ hs (by omega : 1 < ℓ), weyl_eq_weylSeq hℓ hs (by omega : n + 1 < ℓ),
    weyl_eq_weylSeq hℓ hs hn, weyl_eq_weylSeq hℓ hs (by omega : n < ℓ)]
  exact ⟨whiskerRightIso e1.symm _ ≪≫ e⟩

end QuantumSl2.VerlindeCat
