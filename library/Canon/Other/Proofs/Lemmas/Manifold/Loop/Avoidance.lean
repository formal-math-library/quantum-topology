import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Mathlib.Algebra.Field.Periodic

/-!
# Moving loops off curves in a three-manifold

Finitely many closed curves in a three-manifold are carried off a closed set covered by countably
many curves by an isotopy supported in any neighbourhood of the set. So the fundamental group of
the complement of such a set maps onto that of the manifold.

## Main results

* `Canon.exists_isIsotopicToIdIn_disjoint_periodic`
* `Canon.surjective_map_compl_of_subset_iUnion_range`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Finitely many closed curves are carried off a closed set covered by countably many curves by
an isotopy supported in any open set that holds the points where they meet it. -/
theorem exists_isIsotopicToIdIn_disjoint_periodic_of_inter_subset {K W : Set M} (hK : IsClosed K)
    {ι : Type*} [Countable ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKk : K ⊆ ⋃ j, range (k j)) (hW : IsOpen W) {κ : Type*} [Finite κ]
    {c : κ → ℝ → M} (hc : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c a)) (hper : ∀ a, Periodic (c a) 1)
    (hcW : ∀ a, range (c a) ∩ K ⊆ W) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ ∀ a, Disjoint (g '' range (c a)) K := by
  have hC : IsCompact (⋃ a, range (c a)) := isCompact_iUnion fun a =>
    (hper a).image_Icc one_pos 0 ▸ isCompact_Icc.image (hc a).continuous
  obtain ⟨A, B, hA, hB, hAW, hBK, hAB⟩ := hC.binary_compact_cover hW hK.isOpen_compl
    fun x hx => (em (x ∈ K)).imp (fun h => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      exact hcW a ⟨ha, h⟩) id
  obtain ⟨g, hg, hgd⟩ := exists_isIsotopicToIdIn_disjoint_of_subset_curves hk hK hKk
    (γ := c) (S := fun _ => univ) (fun _ => convex_univ) (fun a => (hc a).contMDiffOn) hA
    (by simpa only [image_univ] using (hAB.symm ▸ subset_union_left : A ⊆ ⋃ a, range (c a))) hB
    (subset_compl_iff_disjoint_right.1 hBK) hW hAW
  exact ⟨g, hg, fun a => hgd.mono_left (image_mono
    ((subset_iUnion (fun a => range (c a)) a).trans (hAB.trans (union_comm A B)).subset))⟩

/-- Finitely many closed curves are carried off a closed set covered by countably many curves by
an isotopy supported in any neighbourhood of the set. -/
theorem exists_isIsotopicToIdIn_disjoint_periodic {K W : Set M} (hK : IsClosed K) {ι : Type*}
    [Countable ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKk : K ⊆ ⋃ j, range (k j)) (hW : IsOpen W) (hKW : K ⊆ W) {κ : Type*} [Finite κ]
    {c : κ → ℝ → M} (hc : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c a)) (hper : ∀ a, Periodic (c a) 1) :
    ∃ g, IsIsotopicToIdIn (𝓡 3) W g ∧ ∀ a, Disjoint (g '' range (c a)) K :=
  exists_isIsotopicToIdIn_disjoint_periodic_of_inter_subset hK hk hKk hW hc hper
    fun _ => inter_subset_right.trans hKW

/-- The fundamental group of the complement of a closed set covered by countably many curves maps
onto that of the three-manifold. -/
theorem surjective_map_compl_of_subset_iUnion_range {K : Set M} (hK : IsClosed K) {ι : Type*}
    [Countable ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hKk : K ⊆ ⋃ j, range (k j)) {x₀ : M} (hx₀ : x₀ ∉ K) :
    Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Kᶜ, M)) ⟨x₀, hx₀⟩) := by
  intro b
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀, FundamentalGroup.fromPath (.mk γ) = b :=
    Quotient.exists_rep b
  obtain ⟨f, r, F, hf, hper, -, -, hFp, hF0, hF1, hFx⟩ :=
    Skein.exists_smooth_loop_homotopy (I := 𝓡 3) γ
  obtain ⟨g, hg, hgd⟩ := exists_isIsotopicToIdIn_disjoint_periodic hK hk hKk
    isOpen_compl_singleton (fun x hx h => hx₀ (h ▸ hx) : K ⊆ {x₀}ᶜ) (c := fun _ : Unit => f)
    (fun _ => hf) (fun _ => hper)
  have hgK : ∀ t, g (f t) ∉ K := fun t =>
    (hgd ()).notMem_of_mem_left ⟨f t, mem_range_self t, rfl⟩
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, C, -, hCW, hfix⟩ := hg
  have hΦx : ∀ s, Φ s x₀ = x₀ := fun s => hfix s x₀ fun h => hCW h rfl
  have hf0 : f 0 = x₀ := by rw [← hF1, hFx]
  have hf1 : f 1 = x₀ := by
    have := hper 0
    rw [zero_add] at this
    rw [this, hf0]
  have hg0 : g x₀ = x₀ := (congrFun hΦ1 x₀).symm.trans (hΦx 1)
  let δ : Path x₀ x₀ :=
    ⟨⟨fun t => f t, hf.continuous.comp continuous_subtype_val⟩, hf0, hf1⟩
  have hΦc : Continuous fun p : ℝ × M => Φ p.1 p.2 := hΦ.continuous
  have hgc : Continuous g := hΦ1 ▸ (Φ 1).continuous
  let η : Path (⟨x₀, hx₀⟩ : ↥Kᶜ) ⟨x₀, hx₀⟩ :=
    ⟨⟨fun t => ⟨g (f t), hgK t⟩,
      (hgc.comp (hf.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
      Subtype.ext (by simp [hf0, hg0]), Subtype.ext (by simp [hf1, hg0])⟩
  refine ⟨FundamentalGroup.fromPath (.mk η), Path.Homotopic.Quotient.eq.2 ?_⟩
  -- the loop is deformed to the smooth one, and this off the set
  have h₁ : γ.Homotopic δ := ⟨{
    toFun := fun p => F ((p.1 : ℝ), (p.2 : ℝ))
    continuous_toFun := F.continuous.comp (by fun_prop)
    map_zero_left := fun t => by
      show F (((0 : unitInterval) : ℝ), (t : ℝ)) = γ t
      rw [Icc.coe_zero, hF0]
      rcases eq_or_lt_of_le t.2.2 with h | h
      · rw [h, Int.fract_one, γ.extend_zero, show t = 1 from Subtype.ext h, γ.target]
      · rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, γ.extend_apply t.2]
    map_one_left := fun t => by
      show F (((1 : unitInterval) : ℝ), (t : ℝ)) = f t
      rw [Icc.coe_one, hF1]
    prop' := fun s t ht => by
      show F ((s : ℝ), (t : ℝ)) = γ t
      rcases ht with rfl | rfl
      · rw [Icc.coe_zero, hFx, γ.source]
      · rw [Icc.coe_one, γ.target]
        simpa [hFx] using hFp (s : ℝ) 0 }⟩
  have h₂ : δ.Homotopic (η.map continuous_subtype_val) := ⟨{
    toFun := fun p => Φ (p.1 : ℝ) (f p.2)
    continuous_toFun := hΦc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hf.continuous.comp (continuous_subtype_val.comp continuous_snd)))
    map_zero_left := fun t => by
      show Φ ((0 : unitInterval) : ℝ) (f t) = f t
      rw [Icc.coe_zero, hΦ0]
    map_one_left := fun t => by
      show Φ ((1 : unitInterval) : ℝ) (f t) = g (f t)
      rw [Icc.coe_one, hΦ1]
    prop' := fun s t ht => by
      show Φ (s : ℝ) (f t) = f t
      rcases ht with rfl | rfl
      · rw [Icc.coe_zero, hf0, hΦx]
      · rw [Icc.coe_one, hf1, hΦx] }⟩
  exact (h₁.trans h₂).symm

end Canon

end
