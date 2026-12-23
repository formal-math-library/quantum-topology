/-
Diffeomorphisms of a surface with ends, extended to the closed surface.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport

/-!
# Diffeomorphisms that fix the ends of a surface

A diffeomorphism of a surface with ends which fixes the ends extends by the identity to the closed
surface. It is isotopic to the identity relative to the ends if its extension is isotopic to the
identity relative to the half discs.

## Main results

* `StatementNotions.OpenModuli.IsEnds.exists_extension`.
-/

open Set Function Topology Manifold Filter StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

section Extension

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {o' : Manifold.Orientation (𝓡∂ 2) M} {j : S → M} {K : Set M}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The extension by the identity of a smooth map of an open part is smooth if the map fixes a
neighbourhood of the rest. -/
theorem contMDiff_extendMap_of_fixes (hinj : Injective j)
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hK : (range j)ᶜ ⊆ interior K) {f : S → S}
    (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfK : ∀ x ∈ K, extendMap j f x = x) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (extendMap j f) := fun x => by
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    exact ((hj.contMDiff _).comp _ ((hf _).comp _ (hj y).localInverse_contMDiffAt)
      ).congr_of_eventuallyEq (extendMap_eventuallyEq_localInverse hinj f (hj y))
  · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_interior.mem_nhds (hK hx)) fun z hz => hfK z (interior_subset hz))

/-- **Extension by the identity.** A diffeomorphism of an open part which fixes a neighbourhood of
the rest extends. -/
theorem exists_diffeomorph_extension [T2Space M] (hinj : Injective j)
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hjo : o.Preserves o' j)
    (hK : (range j)ᶜ ⊆ interior K) (γ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hγo : o.Preserves o γ)
    (hγ : ∀ y, j y ∈ K → γ y = y) :
    ∃ φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, o'.Preserves o' φ ∧ (∀ y, φ (j y) = j (γ y)) ∧
      (∀ x ∈ K, φ x = x) ∧ (φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) K →
        γ.toEquiv ∈ isotopyGroup (𝓡∂ 2) (j ⁻¹' K)) := by
  have hfix : ∀ f : S → S, (∀ y, j y ∈ K → f y = y) → ∀ x ∈ K, extendMap j f x = x := by
    intro f hf x hx
    by_cases hxj : x ∈ range j
    · obtain ⟨y, rfl⟩ := hxj
      rw [extendMap_apply hinj, hf y hx]
    · exact extendMap_of_notMem j f hxj
  have hγ' : ∀ y, j y ∈ K → γ.symm y = y := fun y hy => by
    conv_lhs => rw [← hγ y hy]
    exact γ.symm_apply_apply y
  let φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M :=
    { toFun := extendMap j γ
      invFun := extendMap j γ.symm
      left_inv := fun y => by
        rw [extendMap_extendMap hinj]
        exact extendMap_of_forall_eq hinj γ.symm_apply_apply y
      right_inv := fun y => by
        rw [extendMap_extendMap hinj]
        exact extendMap_of_forall_eq hinj γ.apply_symm_apply y
      contMDiff_toFun := contMDiff_extendMap_of_fixes hinj hj hK γ.contMDiff (hfix γ hγ)
      contMDiff_invFun := contMDiff_extendMap_of_fixes hinj hj hK γ.symm.contMDiff (hfix _ hγ') }
  have hφj : ∀ y, φ (j y) = j (γ y) := extendMap_apply hinj γ
  refine ⟨φ, fun x => ?_, hφj, hfix γ hγ, fun hφ => ?_⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      refine .of_comp_right (hjo y) ?_ (φ.contMDiff.mdifferentiable (by simp) _)
        ((hj y).mdifferentiableAt (by simp))
      refine ((hjo (γ y)).comp (hγo y) ((hj _).mdifferentiableAt (by simp))
        (γ.contMDiff.mdifferentiable (by simp) _)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (hφj y).symm)
    · exact (o'.preservesAt_id x).congr_of_eventuallyEq (eventually_of_mem
        (isOpen_interior.mem_nhds (hK hx)) fun z hz => (hfix γ hγ z (interior_subset hz)).symm)
  · obtain ⟨e, he, -⟩ := exists_equiv_isotopyGroup hinj hj hK
    have h1 : (e.symm ⟨_, hφ⟩ : Equiv.Perm S) = γ.toEquiv := Equiv.ext fun y => hinj (by
      rw [← he, e.apply_symm_apply]
      exact hφj y)
    exact h1 ▸ (e.symm ⟨_, hφ⟩).2

end Extension

variable [T2Space S] {ι : Type} [Finite ι] {e : ι → EuclideanHalfSpace 2 → S}

/-- **The diffeomorphisms that fix the ends** extend to the closed surface. -/
theorem IsEnds.exists_extension {r R : ℝ} (h : IsEnds R o e) (hr : 1 < r) (hr' : r < R) :
    ∃ (M : CappedSurface ι) (j : S → M.carrier), IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧
      Injective j ∧ o.Preserves M.orientation j ∧ range j = M.opened ∧
      (∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ r → j (e i z) = M.cap i z) ∧
      ∀ γ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, o.Preserves o γ →
        (∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < r → γ (e i z) = e i z) →
        ∃ φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M.carrier, M.orientation.Preserves M.orientation φ ∧
          (∀ x, φ (j x) = j (γ x)) ∧ (∀ i y, ‖y.1‖ ≤ r → φ (M.cap i y) = M.cap i y) ∧
          (φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) (⋃ i, M.cap i '' {y | ‖y.1‖ < r}) →
            γ.toEquiv ∈ isotopyGroup (𝓡∂ 2) (⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r})) := by
  obtain ⟨M, j, hj, hinj, hjo, hrange, hcap⟩ := h.exists_cappedSurface hr hr'
  refine ⟨M, j, hj, hinj, hjo, hrange, hcap, fun γ hγo hγ => ?_⟩
  set K : Set M.carrier := ⋃ i, M.cap i '' {y | ‖y.1‖ < r} with hK
  have hKo : IsOpen K := isOpen_iUnion fun i =>
    (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_subtype_val.norm continuous_const)
  have hKj : (range j)ᶜ ⊆ interior K := by
    rw [hKo.interior_eq, hrange, CappedSurface.opened, compl_compl]
    exact iUnion_mono fun i => image_mono fun y hy => lt_of_le_of_lt hy hr
  have hpre : j ⁻¹' K = ⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
      have hy1 : 1 < ‖y.1‖ := by
        by_contra hy1
        exact (hrange ▸ mem_range_self x : j x ∈ M.opened)
          (mem_iUnion.2 ⟨i, y, not_lt.1 hy1, hyx⟩)
      rw [← hcap i y hy1 (le_of_lt hy)] at hyx
      exact mem_iUnion.2 ⟨i, y, ⟨hy1, hy⟩, hinj hyx⟩
    · intro hx
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, z, hz.2, (hcap i z hz.1 hz.2.le).symm⟩
  obtain ⟨φ, hφo, hφj, hφK, hφ⟩ := exists_diffeomorph_extension hinj hj hjo hKj γ hγo fun y hy => by
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 (hpre.subset hy)
    exact hγ i z hz.1 hz.2
  refine ⟨φ, hφo, hφj, fun i y hy => ?_, hpre ▸ hφ⟩
  -- the points of radius `r` are limits of points of smaller radius
  have hc := (M.isLocalDiffeomorph_cap i).contMDiff.continuous
  have hφc := φ.continuous
  have hs : Continuous fun t : ℝ => (𝓡∂ 2).symm (t • y.1) :=
    (𝓡∂ 2).continuous_symm.comp (continuous_id.smul continuous_const)
  have hcl : IsClosed {t : ℝ | φ (M.cap i ((𝓡∂ 2).symm (t • y.1))) =
      M.cap i ((𝓡∂ 2).symm (t • y.1))} := isClosed_eq (by fun_prop) (by fun_prop)
  have h1 : (1 : ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have h2 := hcl.closure_subset_iff.2 (fun t (ht : t ∈ Ico (0 : ℝ) 1) =>
    hφK _ (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)) h1
  · rw [mem_ofPred_eq, one_smul] at h2
    exact (𝓡∂ 2).left_inv y ▸ h2
  · show ‖((𝓡∂ 2).symm (t • y.1)).1‖ < r
    rw [HalfSpace.val_symm (mul_nonneg ht.1 y.2), norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg y.1]

end StatementNotions.OpenModuli
