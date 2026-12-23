/-
Lemmas only: chain homotopies of small deformations of singular chains.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothingOperator

/-!
# Deformations of singular chains

Let a manifold be a smooth retract of an open set of a normed space.  Its singular chains are made
smooth by a chain homotopy which keeps smooth chains and moves no point far.  A homotopy of the
identity moves the chains by prisms over their simplices.

## Main results

* `Manifold.exists_smoothing_operator_near`: the smoothing operator.
* `SingularSubdivision.homotopyPrism`: the prism operator.
-/

open Finsupp Set
open scoped ContDiff Manifold

universe u

noncomputable section

namespace SingularSubdivision

open Manifold

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The **prisms** over the simplices of a chain along a homotopy `G` of the identity. -/
def homotopyPrism (G : C(ℝ × X, X)) (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  prismChain (fun n σ => ⟨fun x => G (secondWeight n x, σ (collapse n x)), G.continuous.comp
    ((continuous_finsetSum _ fun l _ => ((continuous_apply l).comp continuous_subtype_val).mul
      continuous_const).prodMk (σ.continuous.comp (collapse n).continuous))⟩) n

/-- The prisms are a chain homotopy from the identity to the end of the homotopy. -/
theorem sbdry_homotopyPrism {G : C(ℝ × X, X)} (hG : ∀ x, G (0, x) = x) (c : SChain X (n + 1)) :
    c + sbdry X (n + 1) (homotopyPrism G (n + 1) c) + homotopyPrism G n (sbdry X n c) =
      push (G.comp (.prodMk (.const X 1) (.id X))) (n + 1) c := by
  rw [add_assoc, homotopyPrism, homotopyPrism, sbdry_prismChain n fun σ _ =>
    ⟨ContinuousMap.ext fun t => ?_, fun i => ContinuousMap.ext fun x => ?_⟩, add_sub_cancel]
  · suffices h : moveChain _ (n + 1) = push (G.comp (.prodMk (.const X 1) (.id X))) (n + 1) from
      LinearMap.congr_fun h c
    refine schain_hom_ext fun σ => ?_
    simp only [moveChain, linearCombination_single, one_smul, push_single]
    refine congrArg (single · 1) (ContinuousMap.ext fun t => congrArg G (Prod.ext ?_ ?_))
    · simp [secondWeight_affine, secondWeight_doubledVertex]
    · exact congrArg σ ((collapse_affine _ t).trans (affine_vertices t))
  · have h1 : secondWeight (n + 1)
        (SingularSubdivision.affine (doubledVertex (n + 1) ∘ Sum.inl) t) = 0 := by
      simp [secondWeight_affine, secondWeight_doubledVertex]
    have h2 : collapse (n + 1) (SingularSubdivision.affine (doubledVertex (n + 1) ∘ Sum.inl) t) =
        t := (collapse_affine _ t).trans (affine_vertices t)
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, h1, h2, hG]
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, secondWeight_doubledFace,
      collapse_doubledFace]

/-- The simplices of a prism: each vertex lies at the beginning or at the end of the homotopy. -/
theorem exists_eq_of_mem_support_homotopyPrism {G : C(ℝ × X, X)} {σ : C(Splx n, X)}
    {τ : C(Splx (n + 1), X)} (hτ : τ ∈ (homotopyPrism G n (single σ 1)).support) :
    ∃ w : Fin (n + 2) → Fin (n + 1) ⊕ Fin (n + 1), ∀ t, τ t =
      G (∑ j, t j * Sum.elim (fun _ => 0) (fun _ => 1) (w j),
        σ (stdSimplex.map (Sum.elim id id ∘ w) t)) := by
  classical
  simp only [homotopyPrism, prismChain, linearCombination_single, one_smul] at hτ
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hv)
  refine ⟨w, fun t => congrArg G (Prod.ext ?_
    (congrArg σ ((collapse_affine w t).trans (map_eq_affine _ t).symm)))⟩
  simp [secondWeight_affine, secondWeight_doubledVertex]

end SingularSubdivision

namespace Manifold

open SingularSubdivision

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V} {U : Set V}
  {r : V → M}

/-- **Smoothing without moving far.** The singular chains are made smooth by a chain homotopy that
keeps smooth chains and moves points as little as one likes: the pairs of points that matter lie in
a given neighbourhood `R` of the diagonal. -/
theorem exists_smoothing_operator_near (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {R : Set (M × M)} (hR : IsOpen R) (hdiag : ∀ x, (x, x) ∈ R) :
    ∃ D : ∀ n, SChain M n →ₗ[ℤ] SChain M (n + 1),
      (∀ n c, c + sbdry M (n + 1) (D (n + 1) c) + D n (sbdry M n c) ∈
        supported ℤ ℤ (smoothMaps I M (n + 1))) ∧
      (∀ n, ∀ c ∈ supported ℤ ℤ (smoothMaps I M n),
        D n c ∈ supported ℤ ℤ (smoothMaps I M (n + 1))) ∧
      ∀ n σ, ∀ τ ∈ (D n (single σ 1)).support, ∀ t, ∃ s, (σ s, τ t) ∈ R := by
  classical
  set 𝒰 : Set (Set M) := {S | convexHull ℝ (ι '' S) ⊆ U ∧
    ∀ x ∈ S, ∀ v ∈ convexHull ℝ (ι '' S), (x, r v) ∈ R}
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1 hR x x (hdiag x)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hr.continuousOn.isOpen_inter_preimage hU hB) (ι x)
      ⟨hmem x, by rwa [mem_preimage, hrι]⟩
    have hsub : convexHull ℝ (ι '' (A ∩ ι ⁻¹' Metric.ball (ι x) ε)) ⊆ U ∩ r ⁻¹' B :=
      (convexHull_min (image_subset_iff.2 inter_subset_right) (convex_ball _ _)).trans hball
    refine mem_biUnion (x := A ∩ ι ⁻¹' Metric.ball (ι x) ε)
      ⟨fun v hv => (hsub hv).1, fun y hy v hv => hAB ⟨hy.1, (hsub hv).2⟩⟩ ?_
    rw [(hA.inter (Metric.isOpen_ball.preimage hι.continuous)).interior_eq]
    exact ⟨hxA, Metric.mem_ball_self hε⟩
  have hhull {k : ℕ} {c : SChain M k} (hc : SmallSupp 𝒰 c) :
      SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} c := fun σ hσ => by
    obtain ⟨S, hS, hσS⟩ := hc σ hσ
    exact ⟨S, hS.1, hσS⟩
  let K := straight hι.continuous r hr.continuousOn
  refine ⟨fun n => prismChain K n ∘ₗ toSmall 𝒰 n - hop 𝒰 n, fun n c => ?_, fun n c hc => ?_,
    fun n σ τ hτ t => ?_⟩
  · have he := sbdry_prismChain_straight (hι := hι.continuous) (hr := hr.continuousOn) hrι
      (hhull (smallSupp_toSmall h𝒰 c))
    rw [sbdry_toSmall] at he
    have hT : toSmall 𝒰 (n + 1) c =
        c - sbdry M (n + 1) (hop 𝒰 (n + 1) c) - hop 𝒰 n (sbdry M n c) := rfl
    have key : c + sbdry M (n + 1) ((prismChain K (n + 1) ∘ₗ toSmall 𝒰 (n + 1) -
        hop 𝒰 (n + 1)) c) + (prismChain K n ∘ₗ toSmall 𝒰 n - hop 𝒰 n) (sbdry M n c) =
          moveChain K (n + 1) (toSmall 𝒰 (n + 1) c) := by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      linear_combination (norm := abel) he - hT
    rw [key]
    exact moveChain_straight_mem hU hr _
  · have hT : toSmall 𝒰 n c ∈ supported ℤ ℤ (smoothMaps I M n) := by
      cases n with
      | zero => exact Submodule.sub_mem _ hc (sbdry_mem_supported (hop_mem_supported _ hc))
      | succ n =>
        exact Submodule.sub_mem _ (Submodule.sub_mem _ hc
          (sbdry_mem_supported (hop_mem_supported _ hc)))
          (hop_mem_supported _ (sbdry_mem_supported hc))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    refine Submodule.sub_mem _ (map_mem_supported _ (fun σ hσ => ?_) hT) (hop_mem_supported _ hc)
    simp only [prismChain, linearCombination_single, one_smul]
    exact real_mem_supported (straight_mem hι hU hr hσ) _
  · have hσ : SmallSupp {range σ} (single σ 1) :=
      smallSupp_single ⟨range σ, mem_singleton _, subset_rfl⟩ 1
    rcases Finset.mem_union.1 (support_sub hτ) with h | h
    · obtain ⟨ρ, hρ, h⟩ := Finset.mem_biUnion.1 (support_apply_subset (prismChain K n) _ h)
      simp only [prismChain, linearCombination_single, one_smul] at h
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
      obtain ⟨S, hS, hρS⟩ := smallSupp_toSmall h𝒰 _ ρ hρ
      obtain ⟨_, rfl, hρσ⟩ := hσ.map_toSmall ρ hρ
      obtain ⟨s, hs⟩ := hρσ ⟨vertices n 0, rfl⟩
      refine ⟨s, ?_⟩
      set x := SingularSubdivision.affine w t
      have h1 : ∀ x, straightValue ι ρ x ∈ convexHull ℝ (ι '' S) := straightValue_mem subset_rfl hρS
      have h2 : K n ρ x = r (straightValue ι ρ x) := by
        simp only [K, straight, dif_pos fun x => hS.1 (h1 x)]
        rfl
      exact (congrArg (fun y => (σ s, y) ∈ R) h2).mpr (hS.2 (σ s) (hs ▸ hρS ⟨_, rfl⟩) _ (h1 x))
    · obtain ⟨_, rfl, h⟩ := hσ.map_hop τ h
      obtain ⟨s, hs⟩ := h ⟨t, rfl⟩
      exact ⟨s, hs ▸ hdiag _⟩

end Manifold
