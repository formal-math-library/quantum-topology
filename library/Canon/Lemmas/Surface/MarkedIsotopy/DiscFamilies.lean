/-
Isotopies in finitely many disjoint discs.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Surface.EndIsotopy
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Isotopies in finitely many discs

Isotopies with bounded support of a vector space, one for each of finitely many disjoint parts of a
manifold parametrised by it, form one isotopy of the manifold.

## Main results

* `Surface.exists_isotopy_of_discs`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {ι : Type*} [Finite ι]

/-- **Isotopies in finitely many discs.** -/
theorem exists_isotopy_of_discs {e : ι → V → M} (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) J ∞ (e i))
    (hei : ∀ i, Injective (e i)) (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {g : ι → I → V ≃ₜ V} (hg : ∀ i, Continuous fun w : I × V => g i w.1 w.2) {R : ℝ}
    (hR : ∀ i t z, R ≤ ‖z‖ → g i t z = z) (hs : ∀ i, ContDiff ℝ ∞ (g i 1))
    (hs' : ∀ i, ContDiff ℝ ∞ (g i 1).symm) :
    ∃ G : I → M ≃ₜ M, (Continuous fun w : I × M => G w.1 w.2) ∧
      (∀ t i z, G t (e i z) = e i (g i t z)) ∧ (∀ t x, (∀ i, x ∉ range (e i)) → G t x = x) ∧
      ContMDiff J J ∞ (G 1) ∧ ContMDiff J J ∞ (G 1).symm := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let j (w : ι × V) : M := e w.1 w.2
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (he i).contMDiff.continuous)
    (fun ⟨i, z⟩ ⟨i', z'⟩ h => by
      obtain rfl : i = i' := by
        by_contra hii
        exact disjoint_left.1 (hd hii) ⟨z, rfl⟩ ⟨z', h.symm⟩
      exact Prod.ext rfl (hei i h))
    (isOpenMap_prod_of_discrete_left.2 fun i => (he i).isOpenMap)
  let K : Set (ι × V) := univ ×ˢ closedBall 0 R
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 R)
  have hKR : ∀ w ∉ K, R ≤ ‖w.2‖ := fun w hw => (not_le.1 fun h => hw
    ⟨trivial, mem_closedBall_zero_iff.2 h⟩).le
  have hR' : ∀ i t z, R ≤ ‖z‖ → (g i t).symm z = z := fun i t z hz => by
    rw [Homeomorph.symm_apply_eq, hR i t z hz]
  let A (k : ι → V → V) : M → M := extendThrough j fun w => (w.1, k w.1 w.2)
  have hA : ∀ k i z, A k (e i z) = e i (k i z) := fun k i z =>
    extendThrough_apply hj.injective _ (i, z)
  have hAoff : ∀ k x, (∀ i, x ∉ range (e i)) → A k x = x := fun k x hx =>
    extendThrough_of_notMem _ fun ⟨w, hw⟩ => hx w.1 ⟨w.2, hw⟩
  have hinv : ∀ k k', (∀ i z, k i (k' i z) = z) → ∀ x, A k (A k' x) = x := fun k k' h x => by
    by_cases hx : ∀ i, x ∉ range (e i)
    · rw [hAoff k' x hx, hAoff k x hx]
    · push Not at hx
      obtain ⟨i, z, rfl⟩ := hx
      rw [hA, hA, h]
  have hAs : ∀ k, (∀ i, ContDiff ℝ ∞ (k i)) → (∀ i z, R ≤ ‖z‖ → k i z = z) →
      ContMDiff J J ∞ (A k) := fun k hk hkR x => by
    by_cases hx : ∀ i, x ∉ range (e i)
    · have hx' : x ∉ j '' K := fun ⟨w, _, hw⟩ => hx w.1 ⟨w.2, hw⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact extendThrough_of_notMem_image hj.injective (S := K) (g := fun w => (w.1, k w.1 w.2))
        (fun w hw => Prod.ext rfl (hkR w.1 w.2 (hKR w hw))) hy
    · push Not at hx
      obtain ⟨i, z, rfl⟩ := hx
      refine (he i z).contMDiffAt_comp_iff.1 ?_
      rw [show A k ∘ e i = e i ∘ k i from funext (hA k i)]
      exact ((he i).contMDiff _).comp z (hk i).contMDiff.contMDiffAt
  have hAc : ∀ k : I → ι → V → V, (∀ i, Continuous fun w : I × V => k w.1 i w.2) →
      (∀ t i z, R ≤ ‖z‖ → k t i z = z) → Continuous fun w : I × M => A (k w.1) w.2 :=
    fun k hk hkR => by
    have h1 : Continuous fun w : ι × I × V => (w.1, k w.2.1 w.1 w.2.2) :=
      continuous_prod_of_discrete_left.2 fun i => continuous_const.prodMk (hk i)
    exact continuous_extendThrough (g := fun t w => (w.1, k t w.1 w.2)) hj
      (h1.comp (f := fun w : I × ι × V => (w.2.1, w.1, w.2.2)) (by fun_prop)) hK fun t w hw =>
      Prod.ext rfl (hkR t w.1 w.2 (hKR w hw))
  have hAc' : ∀ k : ι → V → V, (∀ i, Continuous (k i)) → (∀ i z, R ≤ ‖z‖ → k i z = z) →
      Continuous (A k) := fun k hk hkR =>
    (hAc (fun _ => k) (fun i => (hk i).comp continuous_snd) fun _ => hkR).comp
      (f := fun x => (0, x)) (by fun_prop)
  exact ⟨fun t =>
    { toFun := A fun i => g i t
      invFun := A fun i => (g i t).symm
      left_inv := hinv _ _ fun i => (g i t).symm_apply_apply
      right_inv := hinv _ _ fun i => (g i t).apply_symm_apply
      continuous_toFun := hAc' _ (fun i => (g i t).continuous) fun i => hR i t
      continuous_invFun := hAc' _ (fun i => (g i t).symm.continuous) fun i => hR' i t },
    hAc (fun t i => g i t) hg fun t i => hR i t, fun t => hA fun i => g i t,
    fun t => hAoff fun i => g i t,
    hAs _ hs fun i => hR i 1, hAs _ hs' fun i => hR' i 1⟩

end Surface
