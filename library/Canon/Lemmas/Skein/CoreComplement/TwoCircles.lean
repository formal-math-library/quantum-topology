/-
The skein module of a three-manifold presented off two disjoint circles.
-/
import Canon.Lemmas.Skein.CoreComplement.Pushout
import Canon.Lemmas.Skein.CoreComplement.Relations
import Canon.Lemmas.Skein.TwoCores.PushOff

/-!
# The skein module presented off two circles: the relations

Let `c₁`, `c₂` be disjoint tubed circles (`Skein.IsTubedCircle`) of an oriented Hausdorff
sigma-compact three-manifold `M`, `W` the complement of `c₁ ∪ c₂`, and `U₁`, `U₂` the
complements of `c₂` and of `c₁`.  The union `c₁ ∪ c₂` is closed, has no interior points, and
finitely many smooth curves are pushed off it by a diffeotopy supported in any given
neighbourhood: push them off `c₁` inside the complement of `c₂`, then off `c₂` inside the
complement of `c₁`.  So the pictures of the skein relations of `M` are pictures of `W`, up to
isotopy of their links (`Canon.Lemmas.Skein.CoreComplement.Relations`), and the presentation of
`Skein.SkeinModule.surjective_and_ker_map_val_of_isTubedCircle` holds without further
hypotheses.

## Main results

* `Skein.IsTubedCircle.interior_eq_empty`: a tubed circle has no interior points.
* `Skein.IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem_union`: curves are pushed off
  two disjoint tubed circles.
* `Skein.SkeinModule.surjective_and_ker_map_val_compl_circles`: the skein module of `W` maps
  onto the skein module of `M`, with kernel the sum of the kernels of the maps to the skein
  modules of `U₁` and `U₂`.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {c₁ c₂ : Set M}

omit [T2Space M] [IsManifold I ∞ M] in
/-- A tubed circle has no interior points: a tube is continuous, and near a point of the axis
there are points off the axis, which the tube does not map into the circle. -/
theorem IsTubedCircle.interior_eq_empty {c : Set M} (hc : IsTubedCircle I c) :
    interior c = ∅ := by
  obtain ⟨π, hπ, hπc, -⟩ := hc univ isOpen_univ (subset_univ _)
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxc : x ∈ c := interior_subset hx
  rw [← hπc] at hxc
  obtain ⟨p, hp, rfl⟩ := hxc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hπ.1.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hx))
  have hq : p + (ε / 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε), norm_one, mul_one]
    exact half_lt_self hε
  have hqc := interior_subset (hball hq)
  rw [← hπc] at hqc
  obtain ⟨a, ha, hqa⟩ := hqc
  have h1 := apply_add_of_mem_zmultiples_single ((hπ.2.2.2 a _).1 hqa)
    (p + (ε / 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (j := 1) (by decide)
  rw [add_sub_cancel, ha.1] at h1
  simp [hp.1] at h1
  linarith

/-- **Pushing curves off two circles.**  Let `c₁`, `c₂` be disjoint tubed circles of a Hausdorff
three-manifold `M` and `V` an open set which contains them.  For countably many smooth curves of
`M` there is a diffeotopy of `M`, the identity outside `V`, whose end carries every point of the
curves off `c₁ ∪ c₂`: the curves are pushed off `c₁` inside the complement of `c₂`, and their
images are pushed off `c₂` inside the complement of `c₁`. -/
theorem IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem_union
    (hE : Module.finrank ℝ E = 3) (h₁ : IsTubedCircle I c₁) (h₂ : IsTubedCircle I c₂)
    (hd : Disjoint c₁ c₂) {V : Set M} (hV : IsOpen V) (hcV : c₁ ∪ c₂ ⊆ V) {ι : Type*}
    [Countable ι] {γ : ι → ℝ → M} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧ (∀ u, ∀ x ∉ V, Φ u x = x) ∧
      ∀ i t, Φ 1 (γ i t) ∉ c₁ ∪ c₂ := by
  obtain ⟨Φ₁, hΦ₁, hid₁, hoff₁⟩ := h₁.exists_isInteriorDiffeotopy_forall_notMem hE
    (hV.inter h₂.isCompact.isClosed.isOpen_compl)
    (fun x hx => ⟨hcV (Or.inl hx), fun hx₂ => Set.disjoint_left.1 hd hx hx₂⟩) hγ
  obtain ⟨Φ₂, hΦ₂, hid₂, hoff₂⟩ := h₂.exists_isInteriorDiffeotopy_forall_notMem hE
    (hV.inter h₁.isCompact.isClosed.isOpen_compl)
    (fun x hx => ⟨hcV (Or.inr hx), fun hx₁ => Set.disjoint_left.1 hd hx₁ hx⟩)
    (γ := fun i t => Φ₁ 1 (γ i t)) fun i => (hΦ₁.contMDiff_apply 1).comp (hγ i)
  refine ⟨fun u => Φ₂ u ∘ Φ₁ u, hΦ₂.comp hΦ₁, fun u x hx => ?_, fun i t => ?_⟩
  · show Φ₂ u (Φ₁ u x) = x
    rw [hid₁ u x fun h => hx h.1, hid₂ u x fun h => hx h.1]
  · rintro (h | h)
    · have hfix : Φ₂ 1 (Φ₂ 1 (Φ₁ 1 (γ i t))) = Φ₂ 1 (Φ₁ 1 (γ i t)) :=
        hid₂ 1 _ fun hm => hm.2 h
      have heq := hΦ₂.injective 1 (right_mem_Icc.2 zero_le_one) hfix
      exact hoff₁ i t (heq ▸ h)
    · exact hoff₂ i t h

namespace SkeinModule

variable {W U₁ U₂ : Opens M} {R : Type*} [CommRing R] {A : Rˣ}

/-- **The skein module presented off two circles.**  Let `c₁`, `c₂` be disjoint tubed circles of
an oriented Hausdorff sigma-compact three-manifold `M`, `W` the complement of `c₁ ∪ c₂`, and
`U₁`, `U₂` the complements of `c₂` and of `c₁`.  The skein module of `W` maps onto the skein
module of `M`, and the kernel is the sum of the kernels of the maps to the skein modules of `U₁`
and `U₂`. -/
theorem surjective_and_ker_map_val_compl_circles [SigmaCompactSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (h₁ : IsTubedCircle I c₁)
    (h₂ : IsTubedCircle I c₂) (hd : Disjoint c₁ c₂) (hW : (W : Set M) = (c₁ ∪ c₂)ᶜ)
    (hU₁ : (U₁ : Set M) = c₂ᶜ) (hU₂ : (U₂ : Set M) = c₁ᶜ) (hWU₁ : W ≤ U₁) (hWU₂ : W ≤ U₂) :
    Surjective (map (o.restrictOpens W) o R A (Subtype.val : W → M)) ∧
      LinearMap.ker (map (o.restrictOpens W) o R A (Subtype.val : W → M)) =
        LinearMap.ker (map (o.restrictOpens W) (o.restrictOpens U₁) R A (Opens.inclusion hWU₁)) ⊔
          LinearMap.ker
            (map (o.restrictOpens W) (o.restrictOpens U₂) R A (Opens.inclusion hWU₂)) := by
  have hC : IsClosed (c₁ ∪ c₂) := h₁.isCompact.isClosed.union h₂.isCompact.isClosed
  have hCi : interior (c₁ ∪ c₂) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty h₁.isCompact.isClosed h₂.interior_eq_empty,
      h₁.interior_eq_empty]
  have hpush : ∀ V : Set M, IsOpen V → c₁ ∪ c₂ ⊆ V → ∀ (m : ℕ) (γ : Fin m → ℝ → M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) → ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
        (∀ u, ∀ x ∉ V, Φ u x = x) ∧ ∀ i t, Φ 1 (γ i t) ∉ c₁ ∪ c₂ :=
    fun V hV hcV m γ hγ =>
      IsTubedCircle.exists_isInteriorDiffeotopy_forall_notMem_union hE h₁ h₂ hd hV hcV hγ
  exact surjective_and_ker_map_val_of_isTubedCircle o hE h₁ h₂ hd hW hU₁ hU₂ hWU₁ hWU₂
    (fun Lp L0 Li h => CoreComplement.exists_isSkeinTriple_opens_of_push hC hCi hpush hW h)
    (fun L L' h => CoreComplement.exists_isTrivialUnion_opens_of_push hC hCi hpush hW h)

end SkeinModule

end Skein
