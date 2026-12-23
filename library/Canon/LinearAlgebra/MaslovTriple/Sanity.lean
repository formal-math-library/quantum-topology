/-
Tests for the Maslov index of three Lagrangian subspaces.
-/
import Canon.LinearAlgebra.MaslovTriple
import Canon.LinearAlgebra.Lagrangian.Sanity
import Canon.Lemmas.LinearAlgebra.MaslovCocycle

/-!
# Tests for `LinearMap.BilinForm.IsMaslovIndex`

* The link with `LinearMap.BilinForm.maslovIndexB`, the index of three subspaces by the quadratic
  form on pairs: the Maslov index of a Lagrangian triple is its value, so a Lagrangian triple of
  a symplectic space has exactly one Maslov index.
* The form of the definition: on isotropic subspaces it does not depend on the splitting, and it
  is symmetric.
* Examples in the symplectic plane: `μ = -1` for the horizontal axis, the vertical axis and the
  diagonal, `μ = 1` with the two axes exchanged, and the cocycle identity for four lines.
* Non-examples: the value `1` is not the index of the first triple; a triple with the whole
  plane or with the zero subspace has no Maslov index; nor has any triple for the zero form,
  which is degenerate.
* Properties: the index changes sign when two of the subspaces are exchanged, it is invariant
  under cyclic permutations, it vanishes when two of the subspaces coincide, and it satisfies the
  cocycle identity for four Lagrangian subspaces.
-/

namespace LinearMap.BilinForm

open QuadraticMap Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ρ : LinearMap.BilinForm ℝ V} {L₁ L₂ L₃ : Submodule ℝ V} {μ μ' : ℤ}

/-! ### The link with the index of three subspaces -/

/-- The Maslov index of a Lagrangian triple is the index `maslovIndexB` of the three subspaces,
the signature of the quadratic form `(x₁, x₂) ↦ ρ(x₂, x₁ + x₂)` on the pairs with sum in `L₃`. -/
theorem IsMaslovIndex.eq_maslovIndexB (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) :
    μ = maslovIndexB ρ L₁ L₂ L₃ := by
  obtain ⟨-, -, -, -, -, β, hβ, rfl⟩ := h
  exact (maslovIndex_eq_signature ρ L₁ L₂ L₃ β.toQuadraticMap fun x₁ x₂ h₁ h₂ h₃ =>
    hβ ⟨x₁ + x₂, h₃, Submodule.add_mem_sup h₁ h₂⟩ ⟨x₁ + x₂, h₃, Submodule.add_mem_sup h₁ h₂⟩
      x₁ x₂ h₁ h₂ rfl).symm

/-- A Lagrangian triple of a symplectic vector space has a Maslov index, the index
`maslovIndexB` of the three subspaces. -/
theorem isMaslovIndex_maslovIndexB (hρ : ρ.IsAlt)
    (hnd : ρ.Nondegenerate) (h₁ : ρ.IsLagrangianB L₁) (h₂ : ρ.IsLagrangianB L₂)
    (h₃ : ρ.IsLagrangianB L₃) : IsMaslovIndex ρ L₁ L₂ L₃ (maslovIndexB ρ L₁ L₂ L₃) := by
  obtain ⟨β, -, hβ, hμ⟩ := exists_isSymm_maslovIndex_eq_signature ρ hρ h₁.1 h₂.1 h₃.1
  refine ⟨hρ, hnd, h₁, h₂, h₃, β, fun v w v₁ v₂ hv₁ hv₂ hv => ?_, hμ⟩
  have hv₃ : v₁ + v₂ ∈ L₃ := hv ▸ v.2.1
  have e : v = ⟨v₁ + v₂, hv₃, Submodule.add_mem_sup hv₁ hv₂⟩ := Subtype.ext hv
  rw [e]
  exact hβ v₁ v₂ hv₁ hv₂ hv₃ w

/-- A triple has at most one Maslov index. -/
theorem IsMaslovIndex.unique (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) (h' : IsMaslovIndex ρ L₁ L₂ L₃ μ') :
    μ = μ' :=
  h.eq_maslovIndexB.trans h'.eq_maslovIndexB.symm

/-- For a Lagrangian triple of a symplectic vector space the relation gives the index
`maslovIndexB` back. -/
theorem isMaslovIndex_iff (hρ : ρ.IsAlt) (hnd : ρ.Nondegenerate)
    (h₁ : ρ.IsLagrangianB L₁) (h₂ : ρ.IsLagrangianB L₂) (h₃ : ρ.IsLagrangianB L₃) :
    IsMaslovIndex ρ L₁ L₂ L₃ μ ↔ μ = maslovIndexB ρ L₁ L₂ L₃ :=
  ⟨fun h => h.eq_maslovIndexB, fun h => h ▸ isMaslovIndex_maslovIndexB hρ hnd h₁ h₂ h₃⟩

/-- A Maslov index exists only for Lagrangian subspaces of a symplectic form. -/
theorem IsMaslovIndex.isLagrangian (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) :
    ρ.IsAlt ∧ ρ.Nondegenerate ∧ ρ.IsLagrangianB L₁ ∧ ρ.IsLagrangianB L₂ ∧ ρ.IsLagrangianB L₃ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-! ### The form of the definition -/

omit [FiniteDimensional ℝ V] in
/-- On subspaces on which the form `ρ` vanishes, the value `ρ(v₂, w)` does not depend on the
splitting `v = v₁ + v₂`, for `w` in `L₁ + L₂`. -/
theorem apply_eq_of_add_eq_add (h₁ : ∀ a ∈ L₁, ∀ b ∈ L₁, ρ a b = 0)
    (h₂ : ∀ a ∈ L₂, ∀ b ∈ L₂, ρ a b = 0) {v₁ v₂ u₁ u₂ w : V} (hv₁ : v₁ ∈ L₁) (hv₂ : v₂ ∈ L₂)
    (hu₁ : u₁ ∈ L₁) (hu₂ : u₂ ∈ L₂) (hw : w ∈ L₁ ⊔ L₂) (h : v₁ + v₂ = u₁ + u₂) :
    ρ v₂ w = ρ u₂ w := by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
  have hd : v₂ - u₂ = u₁ - v₁ := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  have e₁ : ρ (v₂ - u₂) w₁ = 0 := by
    rw [hd]
    exact h₁ _ (L₁.sub_mem hu₁ hv₁) _ hw₁
  have e₂ : ρ (v₂ - u₂) w₂ = 0 := h₂ _ (L₂.sub_mem hv₂ hu₂) _ hw₂
  have e : ρ (v₂ - u₂) (w₁ + w₂) = 0 := by rw [map_add, e₁, e₂, add_zero]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e
  exact e

omit [FiniteDimensional ℝ V] in
/-- The form of the definition is symmetric: if the alternating form `ρ` vanishes on `L₁`, `L₂`
and `L₃`, a bilinear form on `L₃ ∩ (L₁ + L₂)` with `⟨v, w⟩ = ρ(v₂, w)` for the splittings
`v = v₁ + v₂` is symmetric. -/
theorem isSymm_of_forall_splitting (hρ : ρ.IsAlt) (h₁ : ∀ a ∈ L₁, ∀ b ∈ L₁, ρ a b = 0)
    (h₂ : ∀ a ∈ L₂, ∀ b ∈ L₂, ρ a b = 0) (h₃ : ∀ a ∈ L₃, ∀ b ∈ L₃, ρ a b = 0)
    (β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)))
    (hβ : ∀ (v w : ↥(L₃ ⊓ (L₁ ⊔ L₂))) (v₁ v₂ : V), v₁ ∈ L₁ → v₂ ∈ L₂ → (v : V) = v₁ + v₂ →
      β v w = ρ v₂ w) : β.IsSymm := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := Submodule.mem_sup.1 v.2.2
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Submodule.mem_sup.1 w.2.2
  rw [hβ v w v₁ v₂ hv₁ hv₂ hv.symm, hβ w v w₁ w₂ hw₁ hw₂ hw.symm]
  have h := h₃ _ v.2.1 _ w.2.1
  rw [← hv, ← hw] at h ⊢
  simp only [map_add, LinearMap.add_apply] at h ⊢
  rw [h₁ _ hv₁ _ hw₁, h₂ _ hv₂ _ hw₂] at h
  rw [h₂ _ hv₂ _ hw₂, h₂ _ hw₂ _ hv₂]
  have hneg := LinearMap.IsAlt.neg hρ w₂ v₁
  linarith

/-! ### Examples and non-examples in the symplectic plane -/

/-- In the symplectic plane the Maslov index of the horizontal axis, the vertical axis and the
diagonal is `-1`: for `v = (a, a) = (a, 0) + (0, a)` the form is
`⟨v, v⟩ = ρ((0, a), (a, a)) = -a²`. -/
theorem isMaslovIndex_plane :
    IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      (-1) := by
  have h := isMaslovIndex_maslovIndexB planeForm_isAlt planeForm_nondegenerate
    isLagrangian_planeForm_horizontal isLagrangian_planeForm_vertical
    isLagrangian_planeForm_diagonal
  rwa [maslovIndex_plane] at h

/-- With the two axes exchanged the Maslov index is `1`. -/
theorem isMaslovIndex_plane_swap :
    IsMaslovIndex planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      1 := by
  have h := isMaslovIndex_maslovIndexB planeForm_isAlt planeForm_nondegenerate
    isLagrangian_planeForm_vertical isLagrangian_planeForm_horizontal
    isLagrangian_planeForm_diagonal
  rwa [maslovIndex_plane_swap] at h

/-- The value `1` is not the Maslov index of the horizontal axis, the vertical axis and the
diagonal. -/
theorem not_isMaslovIndex_plane_one :
    ¬ IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ)) 1 := by
  intro h
  have h1 := h.unique isMaslovIndex_plane
  norm_num at h1

/-- The whole plane is not Lagrangian: a triple with it has no Maslov index. -/
theorem not_isMaslovIndex_plane_top (μ : ℤ) :
    ¬ IsMaslovIndex planeForm (⊤ : Submodule ℝ (ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ)) μ :=
  fun h => not_isLagrangian_planeForm_top h.isLagrangian.2.2.1

/-- The zero subspace is not Lagrangian: a triple with it in the last place has no Maslov
index. -/
theorem not_isMaslovIndex_plane_bot (μ : ℤ) :
    ¬ IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (⊥ : Submodule ℝ (ℝ × ℝ)) μ :=
  fun h => not_isLagrangian_planeForm_bot h.isLagrangian.2.2.2.2

/-- The zero form of the plane is degenerate: no triple has a Maslov index for it, although the
whole plane is Lagrangian for it. -/
theorem not_isMaslovIndex_zero (L₁ L₂ L₃ : Submodule ℝ (ℝ × ℝ)) (μ : ℤ) :
    ¬ IsMaslovIndex (0 : LinearMap.BilinForm ℝ (ℝ × ℝ)) L₁ L₂ L₃ μ := by
  intro h
  have hnd := h.isLagrangian.2.1
  have h1 := hnd.1 ((1, 0) : ℝ × ℝ) fun y => rfl
  simp at h1

/-- The cocycle identity for four lines of the symplectic plane: for the horizontal axis `L₁`,
the vertical axis `L₂`, the diagonal `L₃` and the line `L₄` of `(1, 2)`,
`μ(L₁, L₂, L₃) - μ(L₁, L₂, L₄) + μ(L₁, L₃, L₄) - μ(L₂, L₃, L₄) = 0`. -/
theorem isMaslovIndex_plane_cocycle {a b c d : ℤ}
    (ha : IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 1) : ℝ × ℝ)) a)
    (hb : IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) b)
    (hc : IsMaslovIndex planeForm (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) c)
    (hd : IsMaslovIndex planeForm (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ))
      (ℝ ∙ ((1, 2) : ℝ × ℝ)) d) : a - b + c - d = 0 := by
  rw [ha.eq_maslovIndexB, hb.eq_maslovIndexB, hc.eq_maslovIndexB, hd.eq_maslovIndexB]
  exact maslovIndex_plane_cocycle.2.2.2

/-! ### Properties -/

/-- The Maslov index changes sign when the first two subspaces are exchanged. -/
theorem IsMaslovIndex.swap_left (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) :
    IsMaslovIndex ρ L₂ L₁ L₃ (-μ) := by
  obtain ⟨hρ, hnd, h₁, h₂, h₃⟩ := h.isLagrangian
  rw [isMaslovIndex_iff hρ hnd h₂ h₁ h₃, h.eq_maslovIndexB, maslovIndex_swap_left ρ hρ L₁ L₂ L₃]

/-- The Maslov index changes sign when the last two subspaces are exchanged. -/
theorem IsMaslovIndex.swap_right (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) :
    IsMaslovIndex ρ L₁ L₃ L₂ (-μ) := by
  obtain ⟨hρ, hnd, h₁, h₂, h₃⟩ := h.isLagrangian
  rw [isMaslovIndex_iff hρ hnd h₁ h₃ h₂, h.eq_maslovIndexB, maslovIndex_swap_right ρ hρ L₁ L₂ L₃]

/-- The Maslov index is invariant under cyclic permutations. -/
theorem IsMaslovIndex.cyclic (h : IsMaslovIndex ρ L₁ L₂ L₃ μ) :
    IsMaslovIndex ρ L₂ L₃ L₁ μ := by
  obtain ⟨hρ, hnd, h₁, h₂, h₃⟩ := h.isLagrangian
  rw [isMaslovIndex_iff hρ hnd h₂ h₃ h₁, h.eq_maslovIndexB, maslovIndex_cyclic ρ hρ L₁ L₂ L₃]

/-- The Maslov index vanishes when the first two subspaces coincide. -/
theorem IsMaslovIndex.eq_zero_of_left (h : IsMaslovIndex ρ L₁ L₁ L₃ μ) : μ = 0 := by
  rw [h.eq_maslovIndexB, maslovIndex_self_left ρ h.isLagrangian.1]

/-- The Maslov index vanishes when the last two subspaces coincide. -/
theorem IsMaslovIndex.eq_zero_of_right (h : IsMaslovIndex ρ L₁ L₃ L₃ μ) : μ = 0 := by
  rw [h.eq_maslovIndexB, maslovIndex_self_right ρ h.isLagrangian.1]

/-- The cocycle identity: for Lagrangian subspaces `L₁`, `L₂`, `L₃`, `L₄` of a symplectic vector
space, `μ(L₁, L₂, L₃) - μ(L₁, L₂, L₄) + μ(L₁, L₃, L₄) - μ(L₂, L₃, L₄) = 0`. -/
theorem IsMaslovIndex.cocycle {L₄ : Submodule ℝ V} {a b c d : ℤ}
    (ha : IsMaslovIndex ρ L₁ L₂ L₃ a) (hb : IsMaslovIndex ρ L₁ L₂ L₄ b)
    (hc : IsMaslovIndex ρ L₁ L₃ L₄ c) (hd : IsMaslovIndex ρ L₂ L₃ L₄ d) :
    a - b + c - d = 0 := by
  obtain ⟨hρ, -, h₁, h₂, h₃⟩ := ha.isLagrangian
  rw [ha.eq_maslovIndexB, hb.eq_maslovIndexB, hc.eq_maslovIndexB, hd.eq_maslovIndexB]
  exact maslovIndexB_cocycle hρ h₁ h₂ h₃ hd.isLagrangian.2.2.2.2

end LinearMap.BilinForm
