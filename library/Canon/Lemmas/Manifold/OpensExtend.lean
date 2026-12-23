/-
A diffeomorphism with compact support of an open submanifold extends by the identity.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Extension of a compactly supported diffeomorphism from an open submanifold

Let `U` be an open subset of a Hausdorff manifold, possibly with boundary.  A diffeomorphism of
`U` which is the identity outside a compact subset of `U` extends by the identity to a
diffeomorphism of the manifold, which preserves an orientation when the first one does.

## Main results

* `Manifold.exists_diffeomorph_extend_opens`: the extension.
* `Manifold.exists_diffeomorph_extend_opens_preserves`: the extension preserves orientation.
-/

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {U : Opens M}

/-- The map which is `φ` on `U` and the identity elsewhere is smooth, if `φ` is smooth and is the
identity outside a compact subset of `U`. -/
theorem contMDiff_extend_opens {φ : U → U} (hφ : ContMDiff I I ∞ φ) {C : Set U}
    (hC : IsCompact C) (h : ∀ p, p ∉ C → φ p = p) :
    ContMDiff I I ∞ (extend Subtype.val (fun p => (φ p : M)) id) := by
  intro y
  by_cases hy : y ∈ U
  · have e : (extend Subtype.val (fun p => (φ p : M)) id) ∘ (Subtype.val : U → M) =
        fun p => (φ p : M) := funext fun p => Subtype.val_injective.extend_apply _ _ p
    refine (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1 ?_
    change ContMDiffAt I I ∞ (extend Subtype.val (fun p => (φ p : M)) id ∘ Subtype.val) _
    rw [e]
    exact (contMDiff_subtype_val.comp hφ) _
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have hcl : IsClosed ((Subtype.val : U → M) '' C) := (hC.image continuous_subtype_val).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hy (e ▸ p.2)] with z hz
    by_cases hzU : z ∈ U
    · show extend Subtype.val _ id ((⟨z, hzU⟩ : U) : M) = z
      rw [Subtype.val_injective.extend_apply, h _ fun hm => hz ⟨_, hm, rfl⟩]
    · exact extend_apply' _ _ _ fun ⟨p, e⟩ => hzU (e ▸ p.2)

/-- **A diffeomorphism with compact support of an open submanifold extends by the identity.** -/
theorem exists_diffeomorph_extend_opens (Φ : U ≃ₘ⟮I, I⟯ U) {C : Set U} (hC : IsCompact C)
    (h : ∀ p, p ∉ C → Φ p = p) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, (∀ p : U, Ψ p = Φ p) ∧
      ∀ y, y ∉ (Subtype.val : U → M) '' C → Ψ y = y := by
  have h' : ∀ p, p ∉ C → Φ.symm p = p := fun p hp => by
    conv_lhs => rw [← h p hp]
    exact Φ.symm_apply_apply p
  have hinv : ∀ (a b : U → U), (∀ p, a (b p) = p) → ∀ y : M,
      extend Subtype.val (fun p => (a p : M)) id (extend Subtype.val (fun p => (b p : M)) id y) =
        y := fun a b hab y => by
    by_cases hy : y ∈ U
    · show extend Subtype.val _ id (extend Subtype.val _ id ((⟨y, hy⟩ : U) : M)) = y
      rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply, hab]
    · have e : ∀ g : U → M, extend Subtype.val g id y = y := fun g =>
        extend_apply' _ _ _ fun ⟨p, e⟩ => hy (e ▸ p.2)
      rw [e, e]
  refine ⟨{ toFun := extend Subtype.val (fun p => (Φ p : M)) id
            invFun := extend Subtype.val (fun p => (Φ.symm p : M)) id
            left_inv := hinv _ _ Φ.symm_apply_apply
            right_inv := hinv _ _ Φ.apply_symm_apply
            contMDiff_toFun := contMDiff_extend_opens Φ.contMDiff hC h
            contMDiff_invFun := contMDiff_extend_opens Φ.symm.contMDiff hC h' },
    fun p => ?_, fun y hy => ?_⟩
  · show extend Subtype.val (fun p => (Φ p : M)) id p = Φ p
    rw [Subtype.val_injective.extend_apply]
  show extend Subtype.val (fun p => (Φ p : M)) id y = y
  by_cases hyU : y ∈ U
  · show extend Subtype.val _ id ((⟨y, hyU⟩ : U) : M) = y
    rw [Subtype.val_injective.extend_apply, h _ fun hm => hy ⟨_, hm, rfl⟩]
  · exact extend_apply' _ _ _ fun ⟨p, e⟩ => hyU (e ▸ p.2)

/-- The extension by the identity preserves an orientation which the diffeomorphism preserves. -/
theorem exists_diffeomorph_extend_opens_preserves [IsManifold I 1 M] {o : Orientation I M}
    (Φ : U ≃ₘ⟮I, I⟯ U) (hor : (o.restrictOpens U).Preserves (o.restrictOpens U) Φ) {C : Set U}
    (hC : IsCompact C) (h : ∀ p, p ∉ C → Φ p = p) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, o.Preserves o Ψ ∧ (∀ p : U, Ψ p = Φ p) ∧
      ∀ y, y ∉ (Subtype.val : U → M) '' C → Ψ y = y := by
  obtain ⟨Ψ, h1, h2⟩ := exists_diffeomorph_extend_opens Φ hC h
  refine ⟨Ψ, fun y => ?_, h1, h2⟩
  by_cases hy : y ∈ U
  · have hv : MDifferentiable I I (Subtype.val : U → M) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
    have e : o.restrictOpens U |>.PreservesAt o (Ψ ∘ Subtype.val) ⟨y, hy⟩ :=
      (Orientation.PreservesAt.comp (o.restrictOpens_preserves U (Φ ⟨y, hy⟩)) (hor ⟨y, hy⟩)
        (hv _) (Φ.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun p => (h1 p).symm)
    exact Orientation.PreservesAt.of_comp_right (o.restrictOpens_preserves U ⟨y, hy⟩) e
      (Ψ.contMDiff.mdifferentiableAt (by simp)) (hv _)
  · refine (o.preservesAt_id y).congr_of_eventuallyEq ?_
    have hcl : IsClosed ((Subtype.val : U → M) '' C) := (hC.image continuous_subtype_val).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, _, e⟩ => hy (e ▸ p.2)] with z hz
    exact (h2 z hz).symm

end Manifold
