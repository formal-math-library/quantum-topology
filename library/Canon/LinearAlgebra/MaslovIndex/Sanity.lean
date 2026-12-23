/-
Tests for the Maslov index of three subspaces.
-/
import Canon.LinearAlgebra.MaslovIndex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LinearMap.BilinForm

open QuadraticMap Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

section Signature

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The signature does not change when a quadratic form is pulled back along a surjective linear
map: the number of positive squares. -/
theorem sigPos_comp_of_surjective [FiniteDimensional ℝ M] [FiniteDimensional ℝ N]
    (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) (hf : Function.Surjective f) :
    sigPos (Q.comp f) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
    have hinj : Function.Injective (f.domRestrict U) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      by_contra hne
      have h1 := hpos u hne
      have h2 : f (u : M) = 0 := hu
      simp [h2] at h1
    have hdim : finrank ℝ (U.map f) = finrank ℝ U := by
      have := LinearMap.finrank_range_of_inj hinj
      rw [LinearMap.range_domRestrict] at this
      exact this
    rw [← hU, ← hdim]
    apply le_sigPos_of_posDef
    rintro ⟨y, hy⟩ hne
    obtain ⟨u, hu, rfl⟩ := hy
    have hu0 : (⟨u, hu⟩ : U) ≠ 0 := by
      rintro h
      apply hne
      have : u = 0 := congrArg Subtype.val h
      subst this
      simp
    simpa using hpos ⟨u, hu⟩ hu0
  · obtain ⟨W, hW, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
    have hs' : ∀ y, f (s y) = y := fun y => by
      have := congrArg (fun g : N →ₗ[ℝ] N => g y) hs
      simpa using this
    have hinj : Function.Injective (s.domRestrict W) := by
      intro a b hab
      have h1 : s (a : N) = s (b : N) := hab
      have h2 := congrArg f h1
      rw [hs', hs'] at h2
      exact Subtype.ext h2
    have hdim : finrank ℝ (W.map s) = finrank ℝ W := by
      have := LinearMap.finrank_range_of_inj hinj
      rw [LinearMap.range_domRestrict] at this
      exact this
    rw [← hW, ← hdim]
    apply le_sigPos_of_posDef
    rintro ⟨x, hx⟩ hne
    obtain ⟨w, hw, rfl⟩ := hx
    have hw0 : (⟨w, hw⟩ : W) ≠ 0 := by
      rintro h
      apply hne
      have : w = 0 := congrArg Subtype.val h
      subst this
      simp
    have := hpos ⟨w, hw⟩ hw0
    simpa [hs'] using this

/-- The signature does not change when a quadratic form is pulled back along a surjective linear
map: the number of negative squares. -/
theorem sigNeg_comp_of_surjective [FiniteDimensional ℝ M] [FiniteDimensional ℝ N]
    (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) (hf : Function.Surjective f) :
    sigNeg (Q.comp f) = sigNeg Q := by
  rw [← sigPos_neg, ← sigPos_neg, ← sigPos_comp_of_surjective (-Q) f hf]
  rfl

/-- A quadratic form without positive values has no positive squares. -/
theorem sigPos_eq_zero_of_nonpos [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M)
    (h : ∀ x, Q x ≤ 0) : sigPos Q = 0 := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ⊤) fun x _ => h x
  rw [finrank_top] at this
  omega

/-- A positive definite quadratic form has as many positive squares as the dimension. -/
theorem sigPos_eq_finrank_of_posDef [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M)
    (h : Q.PosDef) : sigPos Q = finrank ℝ M := by
  apply le_antisymm (sigPos_le_finrank Q)
  have h' : (Q.restrict ⊤).PosDef := fun x hx => h x fun h0 => hx (Subtype.ext h0)
  simpa using le_sigPos_of_posDef Q h'

end Signature


/-- Membership in the space of pairs. -/
theorem mem_maslovDomain {L₁ L₂ L₃ : Submodule ℝ V} {x : V × V} :
    x ∈ maslovDomain L₁ L₂ L₃ ↔ x.1 ∈ L₁ ∧ x.2 ∈ L₂ ∧ x.1 + x.2 ∈ L₃ := by
  simp [maslovDomain, Submodule.mem_prod, and_assoc]

/-- The value of the quadratic form at a pair. -/
theorem maslovForm_apply (B : LinearMap.BilinForm ℝ V) (L₁ L₂ L₃ : Submodule ℝ V)
    (x : maslovDomain L₁ L₂ L₃) :
    maslovForm B L₁ L₂ L₃ x = B (x : V × V).2 ((x : V × V).1 + (x : V × V).2) := by
  simp [maslovForm]


section Antisymmetry

/-- Exchanging the two vectors of a pair identifies the pairs for `(L₁, L₂, L₃)` with the pairs
for `(L₂, L₁, L₃)`. -/
def maslovSwapLeft (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovDomain L₁ L₂ L₃ ≃ₗ[ℝ] maslovDomain L₂ L₁ L₃ :=
  LinearEquiv.ofSubmodules (LinearEquiv.prodComm ℝ V V) _ _ (by
    ext ⟨a, b⟩
    simp only [Submodule.mem_map_equiv, mem_maslovDomain]
    simp [and_left_comm, add_comm])

/-- The exchange of the two vectors, in coordinates. -/
theorem maslovSwapLeft_apply (L₁ L₂ L₃ : Submodule ℝ V) (x : maslovDomain L₁ L₂ L₃) :
    ((maslovSwapLeft L₁ L₂ L₃ x : V × V)) = ((x : V × V).2, (x : V × V).1) := rfl

/-- The involution `(x₁, x₂) ↦ (-x₁, x₁ + x₂)` of `V × V`. -/
def shear : (V × V) ≃ₗ[ℝ] (V × V) :=
  LinearEquiv.ofInvolutive
    ((-LinearMap.fst ℝ V V).prod (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V))
    (fun x => by ext <;> simp)

/-- The involution `(x₁, x₂) ↦ (-x₁, x₁ + x₂)`, in coordinates. -/
theorem shear_apply (x : V × V) : shear x = (-x.1, x.1 + x.2) := rfl

/-- The involution `(x₁, x₂) ↦ (-x₁, x₁ + x₂)` is its own inverse. -/
theorem shear_symm_apply (x : V × V) : (shear (V := V)).symm x = (-x.1, x.1 + x.2) := rfl

/-- The map `(x₁, x₂) ↦ (-x₁, x₁ + x₂)` identifies the pairs for `(L₁, L₂, L₃)` with the pairs for
`(L₁, L₃, L₂)`. -/
def maslovSwapRight (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovDomain L₁ L₂ L₃ ≃ₗ[ℝ] maslovDomain L₁ L₃ L₂ :=
  LinearEquiv.ofSubmodules shear _ _ (by
    ext ⟨a, b⟩
    simp only [Submodule.mem_map_equiv, mem_maslovDomain, shear_symm_apply]
    simp only [neg_add_cancel_left, neg_mem_iff]
    tauto)

/-- The identification of the pairs for `(L₁, L₂, L₃)` and for `(L₁, L₃, L₂)`, in coordinates. -/
theorem maslovSwapRight_apply (L₁ L₂ L₃ : Submodule ℝ V) (x : maslovDomain L₁ L₂ L₃) :
    ((maslovSwapRight L₁ L₂ L₃ x : V × V)) = (-(x : V × V).1, (x : V × V).1 + (x : V × V).2) :=
  rfl

/-- For an alternating form the Maslov index changes sign when the first two subspaces are
exchanged. -/
theorem maslovIndex_swap_left (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovIndexB B L₂ L₁ L₃ = -maslovIndexB B L₁ L₂ L₃ := by
  have e : Equivalent (-(maslovForm B L₁ L₂ L₃)) (maslovForm B L₂ L₁ L₃) :=
    ⟨{ maslovSwapLeft L₁ L₂ L₃ with
        map_app' := fun x => by
          have h := hB ((x : V × V).1 + (x : V × V).2)
          simp only [LinearMap.map_add, LinearMap.add_apply] at h
          simp only [LinearEquiv.toFun_eq_coe, maslovForm_apply, maslovSwapLeft_apply,
            _root_.neg_apply, LinearMap.map_add]
          linarith }⟩
  unfold maslovIndexB
  rw [← e.sigPos_eq, ← e.sigNeg_eq, sigPos_neg, sigNeg_neg]
  ring

/-- For an alternating form the Maslov index changes sign when the last two subspaces are
exchanged. -/
theorem maslovIndex_swap_right (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovIndexB B L₁ L₃ L₂ = -maslovIndexB B L₁ L₂ L₃ := by
  have e : Equivalent (-(maslovForm B L₁ L₂ L₃)) (maslovForm B L₁ L₃ L₂) :=
    ⟨{ maslovSwapRight L₁ L₂ L₃ with
        map_app' := fun x => by
          have h := LinearMap.IsAlt.neg (B := B) hB ((x : V × V).1 + (x : V × V).2) ((x : V × V).2)
          simp only [LinearEquiv.toFun_eq_coe, maslovForm_apply, maslovSwapRight_apply,
            _root_.neg_apply, neg_add_cancel_left]
          linarith }⟩
  unfold maslovIndexB
  rw [← e.sigPos_eq, ← e.sigNeg_eq, sigPos_neg, sigNeg_neg]
  ring


/-- For an alternating form the Maslov index changes sign when the first and the last subspace are
exchanged; so it is totally antisymmetric. -/
theorem maslovIndex_swap_outer (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovIndexB B L₃ L₂ L₁ = -maslovIndexB B L₁ L₂ L₃ := by
  rw [maslovIndex_swap_left B hB L₂ L₃ L₁, maslovIndex_swap_right B hB L₂ L₁ L₃,
    maslovIndex_swap_left B hB L₁ L₂ L₃]
  ring

/-- For an alternating form the Maslov index is invariant under cyclic permutations. -/
theorem maslovIndex_cyclic (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovIndexB B L₂ L₃ L₁ = maslovIndexB B L₁ L₂ L₃ := by
  rw [maslovIndex_swap_right B hB L₂ L₁ L₃, maslovIndex_swap_left B hB L₁ L₂ L₃]
  ring

/-- For an alternating form the Maslov index vanishes when the first two subspaces coincide. -/
theorem maslovIndex_self_left (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L L₃ : Submodule ℝ V) : maslovIndexB B L L L₃ = 0 := by
  have := maslovIndex_swap_left B hB L L L₃
  omega

/-- For an alternating form the Maslov index vanishes when the last two subspaces coincide. -/
theorem maslovIndex_self_right (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L₁ L : Submodule ℝ V) : maslovIndexB B L₁ L L = 0 := by
  have := maslovIndex_swap_right B hB L₁ L L
  omega

/-- For an alternating form the Maslov index vanishes when the first and the last subspace
coincide. -/
theorem maslovIndex_self_outer (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0)
    (L L₂ : Submodule ℝ V) : maslovIndexB B L L₂ L = 0 := by
  have := maslovIndex_swap_outer B hB L L₂ L
  omega

end Antisymmetry

section Source

/-- The sum map `(x₁, x₂) ↦ x₁ + x₂` from the pairs with `x₁ ∈ L₁`, `x₂ ∈ L₂`, `x₁ + x₂ ∈ L₃` to
`L₃ ∩ (L₁ + L₂)`. -/
def maslovSum (L₁ L₂ L₃ : Submodule ℝ V) :
    maslovDomain L₁ L₂ L₃ →ₗ[ℝ] ↥(L₃ ⊓ (L₁ ⊔ L₂)) :=
  LinearMap.codRestrict _
    ((LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp (maslovDomain L₁ L₂ L₃).subtype)
    fun x => by
      obtain ⟨h₁, h₂, h₃⟩ := mem_maslovDomain.1 x.2
      exact ⟨h₃, Submodule.add_mem_sup h₁ h₂⟩

/-- The sum map, in coordinates. -/
theorem maslovSum_apply (L₁ L₂ L₃ : Submodule ℝ V) (x : maslovDomain L₁ L₂ L₃) :
    (maslovSum L₁ L₂ L₃ x : V) = (x : V × V).1 + (x : V × V).2 := rfl

/-- Every vector of `L₃ ∩ (L₁ + L₂)` is the sum of a pair. -/
theorem maslovSum_surjective (L₁ L₂ L₃ : Submodule ℝ V) :
    Function.Surjective (maslovSum L₁ L₂ L₃) := by
  rintro ⟨v, hv₃, hv⟩
  obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := Submodule.mem_sup.1 hv
  exact ⟨⟨(x₁, x₂), mem_maslovDomain.2 ⟨h₁, h₂, hv₃⟩⟩, rfl⟩

/-- For subspaces `L₁` and `L₂` on which the form `B` vanishes, the value `B x₂ (x₁ + x₂)`
depends only on the sum `x₁ + x₂`. -/
theorem maslovForm_eq_of_sum_eq (B : LinearMap.BilinForm ℝ V) {L₁ L₂ : Submodule ℝ V}
    (L₃ : Submodule ℝ V) (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, B x y = 0) (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, B x y = 0)
    (x y : maslovDomain L₁ L₂ L₃)
    (h : (x : V × V).1 + (x : V × V).2 = (y : V × V).1 + (y : V × V).2) :
    maslovForm B L₁ L₂ L₃ x = maslovForm B L₁ L₂ L₃ y := by
  obtain ⟨hx₁, hx₂, -⟩ := mem_maslovDomain.1 x.2
  obtain ⟨hy₁, hy₂, -⟩ := mem_maslovDomain.1 y.2
  rw [maslovForm_apply, maslovForm_apply, ← h]
  have hd : (x : V × V).2 - (y : V × V).2 = (y : V × V).1 - (x : V × V).1 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  have e₁ : B ((x : V × V).2 - (y : V × V).2) (x : V × V).1 = 0 := by
    rw [hd]
    exact h₁ _ (L₁.sub_mem hy₁ hx₁) _ hx₁
  have e₂ : B ((x : V × V).2 - (y : V × V).2) (x : V × V).2 = 0 :=
    h₂ _ (L₂.sub_mem hx₂ hy₂) _ hx₂
  have : B ((x : V × V).2 - (y : V × V).2) ((x : V × V).1 + (x : V × V).2) = 0 := by
    rw [map_add, e₁, e₂, add_zero]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

/-- If a quadratic form `β` on `L₃ ∩ (L₁ + L₂)` takes the value `B x₂ (x₁ + x₂)` at the vector
`x₁ + x₂`, for all `x₁ ∈ L₁` and `x₂ ∈ L₂` with sum in `L₃`, then the Maslov index is the
signature of `β`.  This is the description of the Maslov index in the source. -/
theorem maslovIndex_eq_signature [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (L₁ L₂ L₃ : Submodule ℝ V) (β : QuadraticForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)))
    (hβ : ∀ (x₁ x₂ : V) (h₁ : x₁ ∈ L₁) (h₂ : x₂ ∈ L₂) (h₃ : x₁ + x₂ ∈ L₃),
      β ⟨x₁ + x₂, h₃, Submodule.add_mem_sup h₁ h₂⟩ = B x₂ (x₁ + x₂)) :
    maslovIndexB B L₁ L₂ L₃ = (sigPos β : ℤ) - (sigNeg β : ℤ) := by
  have h : maslovForm B L₁ L₂ L₃ = β.comp (maslovSum L₁ L₂ L₃) := by
    ext x
    obtain ⟨h₁, h₂, h₃⟩ := mem_maslovDomain.1 x.2
    rw [maslovForm_apply, QuadraticMap.comp_apply, ← hβ _ _ h₁ h₂ h₃]
    rfl
  unfold maslovIndexB
  rw [h, sigPos_comp_of_surjective _ _ (maslovSum_surjective L₁ L₂ L₃),
    sigNeg_comp_of_surjective _ _ (maslovSum_surjective L₁ L₂ L₃)]

/-- For subspaces `L₁` and `L₂` on which `B` vanishes, the form of the source exists: there is a
quadratic form on `L₃ ∩ (L₁ + L₂)` whose value at `x₁ + x₂` is `B x₂ (x₁ + x₂)`. -/
theorem exists_quadraticForm_of_isotropic (B : LinearMap.BilinForm ℝ V) {L₁ L₂ : Submodule ℝ V}
    (L₃ : Submodule ℝ V) (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, B x y = 0) (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, B x y = 0) :
    ∃ β : QuadraticForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)),
      ∀ (x₁ x₂ : V) (h₁ : x₁ ∈ L₁) (h₂ : x₂ ∈ L₂) (h₃ : x₁ + x₂ ∈ L₃),
        β ⟨x₁ + x₂, h₃, Submodule.add_mem_sup h₁ h₂⟩ = B x₂ (x₁ + x₂) := by
  obtain ⟨s, hs⟩ := (maslovSum L₁ L₂ L₃).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (maslovSum_surjective L₁ L₂ L₃))
  refine ⟨(maslovForm B L₁ L₂ L₃).comp s, fun x₁ x₂ hx₁ hx₂ hx₃ => ?_⟩
  have hs' : maslovSum L₁ L₂ L₃ (s ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩) =
      ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩ := by
    have := congrArg (fun g : _ →ₗ[ℝ] _ => g ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩) hs
    simpa using this
  have key := maslovForm_eq_of_sum_eq B L₃ h₁ h₂
    (s ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩)
    ⟨(x₁, x₂), mem_maslovDomain.2 ⟨hx₁, hx₂, hx₃⟩⟩ (congrArg Subtype.val hs')
  rw [QuadraticMap.comp_apply, key, maslovForm_apply]

/-- The description of the source: for an alternating form `B` and subspaces `L₁`, `L₂`, `L₃` on
which `B` vanishes, there is a symmetric bilinear form on `L₃ ∩ (L₁ + L₂)` with
`⟨x₁ + x₂, w⟩ = B x₂ w` for `x₁ ∈ L₁` and `x₂ ∈ L₂` with sum in `L₃`, and the Maslov index is the
signature of its quadratic form. -/
theorem exists_isSymm_maslovIndex_eq_signature [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ x, B x x = 0) {L₁ L₂ L₃ : Submodule ℝ V}
    (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, B x y = 0) (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, B x y = 0)
    (h₃ : ∀ x ∈ L₃, ∀ y ∈ L₃, B x y = 0) :
    ∃ β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)),
      β.IsSymm ∧
      (∀ (x₁ x₂ : V) (hx₁ : x₁ ∈ L₁) (hx₂ : x₂ ∈ L₂) (hx₃ : x₁ + x₂ ∈ L₃)
        (w : ↥(L₃ ⊓ (L₁ ⊔ L₂))),
        β ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩ w = B x₂ w) ∧
      maslovIndexB B L₁ L₂ L₃ =
        (sigPos β.toQuadraticMap : ℤ) - (sigNeg β.toQuadraticMap : ℤ) := by
  obtain ⟨s, hs⟩ := (maslovSum L₁ L₂ L₃).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (maslovSum_surjective L₁ L₂ L₃))
  have hs' : ∀ v, maslovSum L₁ L₂ L₃ (s v) = v := fun v =>
    congrArg (fun g : _ →ₗ[ℝ] _ => g v) hs
  have hsum : ∀ v : ↥(L₃ ⊓ (L₁ ⊔ L₂)), ((s v : V × V)).1 + ((s v : V × V)).2 = (v : V) :=
    fun v => congrArg Subtype.val (hs' v)
  -- the value `B p.2 w` depends only on the sum of the pair `p`
  have key : ∀ (p q : maslovDomain L₁ L₂ L₃) (w : V), w ∈ L₁ ⊔ L₂ →
      (p : V × V).1 + (p : V × V).2 = (q : V × V).1 + (q : V × V).2 →
      B (p : V × V).2 w = B (q : V × V).2 w := by
    intro p q w hw hpq
    obtain ⟨hp₁, hp₂, -⟩ := mem_maslovDomain.1 p.2
    obtain ⟨hq₁, hq₂, -⟩ := mem_maslovDomain.1 q.2
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
    have hd : (p : V × V).2 - (q : V × V).2 = (q : V × V).1 - (p : V × V).1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, hpq, add_comm]
    have e₁ : B ((p : V × V).2 - (q : V × V).2) w₁ = 0 := by
      rw [hd]
      exact h₁ _ (L₁.sub_mem hq₁ hp₁) _ hw₁
    have e₂ : B ((p : V × V).2 - (q : V × V).2) w₂ = 0 :=
      h₂ _ (L₂.sub_mem hp₂ hq₂) _ hw₂
    have : B ((p : V × V).2 - (q : V × V).2) (w₁ + w₂) = 0 := by
      rw [map_add, e₁, e₂, add_zero]
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  let β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)) :=
    B.compl₁₂ ((LinearMap.snd ℝ V V).comp ((maslovDomain L₁ L₂ L₃).subtype.comp s))
      (L₃ ⊓ (L₁ ⊔ L₂)).subtype
  have hβ : ∀ v w : ↥(L₃ ⊓ (L₁ ⊔ L₂)), β v w = B (s v : V × V).2 (w : V) := fun v w => rfl
  have hval : ∀ (x₁ x₂ : V) (hx₁ : x₁ ∈ L₁) (hx₂ : x₂ ∈ L₂) (hx₃ : x₁ + x₂ ∈ L₃)
      (w : ↥(L₃ ⊓ (L₁ ⊔ L₂))),
      β ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩ w = B x₂ w := by
    intro x₁ x₂ hx₁ hx₂ hx₃ w
    rw [hβ]
    exact key (s ⟨x₁ + x₂, hx₃, Submodule.add_mem_sup hx₁ hx₂⟩)
      ⟨(x₁, x₂), mem_maslovDomain.2 ⟨hx₁, hx₂, hx₃⟩⟩ w w.2.2 (hsum _)
  refine ⟨β, ⟨fun v w => ?_⟩, hval, ?_⟩
  · -- symmetry: `B` vanishes on `L₃`, and on `L₁` and `L₂`
    obtain ⟨ha₁, ha₂, -⟩ := mem_maslovDomain.1 (s v).2
    obtain ⟨hb₁, hb₂, -⟩ := mem_maslovDomain.1 (s w).2
    have hvw : B (v : V) (w : V) = 0 := h₃ _ v.2.1 _ w.2.1
    rw [← hsum v, ← hsum w] at hvw
    simp only [map_add, LinearMap.add_apply] at hvw
    rw [h₁ _ ha₁ _ hb₁, h₂ _ ha₂ _ hb₂, zero_add, add_zero] at hvw
    have halt := LinearMap.IsAlt.neg (B := B) hB (s v : V × V).1 (s w : V × V).2
    rw [RingHom.id_apply, hβ, hβ, ← hsum w, ← hsum v, map_add, map_add, h₂ _ ha₂ _ hb₂,
      h₂ _ hb₂ _ ha₂, add_zero, add_zero]
    linarith
  · refine maslovIndex_eq_signature B L₁ L₂ L₃ β.toQuadraticMap fun x₁ x₂ hx₁ hx₂ hx₃ => ?_
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hval x₁ x₂ hx₁ hx₂ hx₃]

end Source

section SymplecticPair

variable (B : LinearMap.BilinForm ℝ V) {x y : V}

/-- For an alternating form `B` and vectors `x`, `y` with `B x y = 1`, the pairs for the lines of
`x`, of `y` and of `x + y` are the pairs `(a x, a y)`. -/
theorem mem_maslovDomain_span_singleton (hB : ∀ v, B v v = 0) (hxy : B x y = 1) {p : V × V} :
    p ∈ maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) ↔ ∃ a : ℝ, p = (a • x, a • y) := by
  rw [mem_maslovDomain]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    rw [← ha, ← hb] at hc
    have h1 := congrArg (fun v => B v y) hc
    have h2 := congrArg (fun v => B x v) hc
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxy,
      hB, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    refine ⟨a, Prod.ext ha.symm ?_⟩
    rw [← hb, ← h1, h2]
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩, ⟨a, by simp⟩⟩

/-- For an alternating form `B` and vectors `x`, `y` with `B x y = 1`, in a space of any
dimension, the Maslov index of the lines of `x`, of `y` and of `x + y` is `-1`: on the line of
the pairs `(a x, a y)` the quadratic form is `-a²`. -/
theorem maslovIndex_span_singleton (hB : ∀ v, B v v = 0) (hxy : B x y = 1) :
    maslovIndexB B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = -1 := by
  have hyx : B y x = -1 := by
    have := LinearMap.IsAlt.neg (B := B) hB x y
    rw [hxy] at this
    exact this.symm
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hxy
  have hdom : maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = ℝ ∙ ((x, y) : V × V) := by
    ext p
    rw [mem_maslovDomain_span_singleton B hB hxy, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have : FiniteDimensional ℝ (maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) := by
    rw [hdom]
    infer_instance
  have hrank : finrank ℝ (maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 1 := by
    rw [hdom]
    exact finrank_span_singleton fun h => hx (congrArg Prod.fst h)
  have hval : ∀ p : maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)),
      ∃ a : ℝ, (p : V × V) = (a • x, a • y) ∧ maslovForm B _ _ _ p = -(a * a) := by
    intro p
    obtain ⟨a, ha⟩ := (mem_maslovDomain_span_singleton B hB hxy).1 p.2
    refine ⟨a, ha, ?_⟩
    rw [maslovForm_apply, ha]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hyx, hB]
    ring
  have hpos : sigPos (maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 0 := by
    apply sigPos_eq_zero_of_nonpos
    intro p
    obtain ⟨a, -, h⟩ := hval p
    rw [h]
    nlinarith [mul_self_nonneg a]
  have hneg : sigNeg (maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 1 := by
    rw [← sigPos_neg, sigPos_eq_finrank_of_posDef, hrank]
    intro p hp
    obtain ⟨a, ha, h⟩ := hval p
    rw [_root_.neg_apply, h, neg_neg]
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hp
      ext : 1
      rw [ha]
      simp
    exact mul_self_pos.2 ha0
  rw [maslovIndexB, hpos, hneg]
  norm_num

/-- For an alternating form `B` and vectors `x`, `y` with `B x y ≠ 0`, the pairs for the lines of
`x`, of `y` and of `x + y` are the pairs `(a x, a y)`. -/
theorem mem_maslovDomain_span_singleton_of_ne (hB : ∀ v, B v v = 0) (hxy : B x y ≠ 0)
    {p : V × V} :
    p ∈ maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) ↔ ∃ a : ℝ, p = (a • x, a • y) := by
  rw [mem_maslovDomain]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    rw [← ha, ← hb] at hc
    have h1 := congrArg (fun v => B v y) hc
    have h2 := congrArg (fun v => B x v) hc
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB, mul_zero, add_zero, zero_add] at h1 h2
    have hca : c = a := mul_right_cancel₀ hxy h1
    have hcb : c = b := mul_right_cancel₀ hxy h2
    refine ⟨a, Prod.ext ha.symm ?_⟩
    rw [← hb, ← hcb, hca]
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩, ⟨a, by simp⟩⟩

/-- For an alternating form `B` and vectors `x`, `y` with `B x y > 0`, the Maslov index of the
lines of `x`, of `y` and of `x + y` is `-1`: on the line of the pairs `(a x, a y)` the quadratic
form is `-a² B x y`. -/
theorem maslovIndex_span_singleton_of_pos (hB : ∀ v, B v v = 0) (hxy : 0 < B x y) :
    maslovIndexB B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = -1 := by
  have hyx : B y x = -B x y := LinearMap.IsAlt.neg (B := B) hB y x ▸ (neg_neg _).symm
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hxy
  have hdom : maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)) = ℝ ∙ ((x, y) : V × V) := by
    ext p
    rw [mem_maslovDomain_span_singleton_of_ne B hB hxy.ne', Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have : FiniteDimensional ℝ (maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) := by
    rw [hdom]
    infer_instance
  have hrank : finrank ℝ (maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 1 := by
    rw [hdom]
    exact finrank_span_singleton fun h => hx (congrArg Prod.fst h)
  have hval : ∀ p : maslovDomain (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y)),
      ∃ a : ℝ, (p : V × V) = (a • x, a • y) ∧ maslovForm B _ _ _ p = -(a * a * B x y) := by
    intro p
    obtain ⟨a, ha⟩ := (mem_maslovDomain_span_singleton_of_ne B hB hxy.ne').1 p.2
    refine ⟨a, ha, ?_⟩
    rw [maslovForm_apply, ha]
    simp only [map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, hyx, hB]
    ring
  have hpos : sigPos (maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 0 := by
    apply sigPos_eq_zero_of_nonpos
    intro p
    obtain ⟨a, -, h⟩ := hval p
    rw [h]
    nlinarith [mul_self_nonneg a, mul_nonneg (mul_self_nonneg a) hxy.le]
  have hneg : sigNeg (maslovForm B (ℝ ∙ x) (ℝ ∙ y) (ℝ ∙ (x + y))) = 1 := by
    rw [← sigPos_neg, sigPos_eq_finrank_of_posDef, hrank]
    intro p hp
    obtain ⟨a, ha, h⟩ := hval p
    rw [_root_.neg_apply, h, neg_neg]
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hp
      ext : 1
      rw [ha]
      simp
    exact mul_pos (mul_self_pos.2 ha0) hxy
  rw [maslovIndexB, hpos, hneg]
  norm_num

end SymplecticPair

section Plane

/-- The standard symplectic form `ω((a, b), (c, d)) = a d - b c` of the plane. -/
def planeForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The standard symplectic form of the plane, in coordinates. -/
theorem planeForm_apply (x y : ℝ × ℝ) : planeForm x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- The standard symplectic form of the plane is alternating. -/
theorem planeForm_self (x : ℝ × ℝ) : planeForm x x = 0 := by
  rw [planeForm_apply]; ring

/-- The pairs for the two axes and the diagonal of the plane are the pairs `((a, 0), (0, a))`. -/
theorem mem_maslovDomain_plane {x : (ℝ × ℝ) × (ℝ × ℝ)} :
    x ∈ maslovDomain (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) ↔
      ∃ a : ℝ, x = ((a, 0), (0, a)) := by
  rw [mem_maslovDomain]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨a, ?_⟩
    rw [← ha, ← hb] at hc
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    ext
    · simp [← ha]
    · simp [← ha]
    · simp [← hb]
    · simp [← hb, ← h2, h1]
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨a, by simp⟩, ⟨a, by simp⟩⟩

/-- The pairs for the two axes and the diagonal of the plane form a line. -/
theorem finrank_maslovDomain_plane :
    finrank ℝ (maslovDomain (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ))) = 1 := by
  have h : maslovDomain (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) =
      ℝ ∙ (((1, 0), (0, 1)) : (ℝ × ℝ) × (ℝ × ℝ)) := by
    ext x
    rw [mem_maslovDomain_plane, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by simp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, by simp⟩
  rw [h]
  exact finrank_span_singleton (by simp)

/-- In the plane with its standard symplectic form, the Maslov index of the horizontal axis, the
vertical axis and the diagonal is `-1`. -/
theorem maslovIndex_plane :
    maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) =
      -1 := by
  have hval : ∀ x : maslovDomain (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ)), ∃ a : ℝ, (x : (ℝ × ℝ) × (ℝ × ℝ)) = ((a, 0), (0, a)) ∧
        maslovForm planeForm _ _ _ x = -(a * a) := by
    intro x
    obtain ⟨a, ha⟩ := mem_maslovDomain_plane.1 x.2
    refine ⟨a, ha, ?_⟩
    rw [maslovForm_apply, ha, planeForm_apply]
    simp
  have hpos : sigPos (maslovForm planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ))) = 0 := by
    apply sigPos_eq_zero_of_nonpos
    intro x
    obtain ⟨a, -, h⟩ := hval x
    rw [h]
    nlinarith [mul_self_nonneg a]
  have hneg : sigNeg (maslovForm planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ))) = 1 := by
    rw [← sigPos_neg, sigPos_eq_finrank_of_posDef, finrank_maslovDomain_plane]
    intro x hx
    obtain ⟨a, ha, h⟩ := hval x
    rw [_root_.neg_apply, h, neg_neg]
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hx
      ext : 1
      rw [ha]
      simp
    exact mul_self_pos.2 ha0
  rw [maslovIndexB, hpos, hneg]
  norm_num


/-- With the two axes exchanged, the Maslov index of the axes and the diagonal of the plane
is `1`. -/
theorem maslovIndex_plane_swap :
    maslovIndexB planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) =
      1 := by
  rw [maslovIndex_swap_left planeForm planeForm_self, maslovIndex_plane]
  norm_num

/-- The Maslov index of the diagonal, the horizontal axis and the vertical axis of the plane, in
this cyclic order, is `-1` as well. -/
theorem maslovIndex_plane_cyclic :
    maslovIndexB planeForm (ℝ ∙ ((1, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) =
      -1 := by
  rw [← maslovIndex_cyclic planeForm planeForm_self]
  exact maslovIndex_plane

/-- The cocycle identity of the Maslov index, for four lines of the plane with its standard
symplectic form: for the horizontal axis `L₁`, the vertical axis `L₂`, the diagonal `L₃` and the
line `L₄` of `(1, 2)` the indices `μ(L₁, L₂, L₃)`, `μ(L₁, L₂, L₄)`, `μ(L₁, L₃, L₄)` and
`μ(L₂, L₃, L₄)` are `-1`, `-1`, `1` and `1`, and
`μ(L₁, L₂, L₃) - μ(L₁, L₂, L₄) + μ(L₁, L₃, L₄) - μ(L₂, L₃, L₄) = 0`. -/
theorem maslovIndex_plane_cocycle :
    maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 2) : ℝ × ℝ)) =
        -1 ∧
      maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
        (ℝ ∙ ((1, 2) : ℝ × ℝ)) = 1 ∧
      maslovIndexB planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
        (ℝ ∙ ((1, 2) : ℝ × ℝ)) = 1 ∧
      maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
          (ℝ ∙ ((1, 1) : ℝ × ℝ)) -
        maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
          (ℝ ∙ ((1, 2) : ℝ × ℝ)) +
        maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
          (ℝ ∙ ((1, 2) : ℝ × ℝ)) -
        maslovIndexB planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
          (ℝ ∙ ((1, 2) : ℝ × ℝ)) = 0 := by
  have hspan : ∀ (c : ℝ) (v : ℝ × ℝ), c ≠ 0 → (ℝ ∙ (c • v)) = ℝ ∙ v := fun c v hc =>
    Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) v
  -- `μ(L₁, L₂, L₄)`: the pair `x = (1, 0)`, `y = (0, 2)`
  have h124 : maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) = -1 := by
    have h := maslovIndex_span_singleton_of_pos planeForm (x := ((1, 0) : ℝ × ℝ))
      (y := (2 : ℝ) • ((0, 1) : ℝ × ℝ)) planeForm_self (by rw [planeForm_apply]; norm_num)
    rw [hspan 2 _ two_ne_zero] at h
    have e : ((1, 0) : ℝ × ℝ) + (2 : ℝ) • ((0, 1) : ℝ × ℝ) = (1, 2) := by
      exact Prod.ext (by norm_num) (by norm_num)
    rwa [e] at h
  -- `μ(L₃, L₁, L₄)`: the pair `x = (2, 2)`, `y = (-1, 0)`
  have h314 : maslovIndexB planeForm (ℝ ∙ ((1, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) = -1 := by
    have h := maslovIndex_span_singleton_of_pos planeForm (x := (2 : ℝ) • ((1, 1) : ℝ × ℝ))
      (y := (-1 : ℝ) • ((1, 0) : ℝ × ℝ)) planeForm_self (by rw [planeForm_apply]; norm_num)
    rw [hspan 2 _ two_ne_zero, hspan (-1) _ (by norm_num)] at h
    have e : (2 : ℝ) • ((1, 1) : ℝ × ℝ) + (-1 : ℝ) • ((1, 0) : ℝ × ℝ) = (1, 2) := by
      exact Prod.ext (by norm_num) (by norm_num)
    rwa [e] at h
  -- `μ(L₃, L₂, L₄)`: the pair `x = (1, 1)`, `y = (0, 1)`
  have h324 : maslovIndexB planeForm (ℝ ∙ ((1, 1) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) = -1 := by
    have h := maslovIndex_span_singleton_of_pos planeForm (x := ((1, 1) : ℝ × ℝ))
      (y := ((0, 1) : ℝ × ℝ)) planeForm_self (by rw [planeForm_apply]; norm_num)
    have e : ((1, 1) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) = (1, 2) := by
      exact Prod.ext (by norm_num) (by norm_num)
    rwa [e] at h
  have h134 : maslovIndexB planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) = 1 := by
    rw [maslovIndex_swap_left planeForm planeForm_self, h314]
    norm_num
  have h234 : maslovIndexB planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) = 1 := by
    rw [maslovIndex_swap_left planeForm planeForm_self, h324]
    norm_num
  refine ⟨h124, h134, h234, ?_⟩
  rw [maslovIndex_plane, h124, h134, h234]
  norm_num

end Plane

end LinearMap.BilinForm
