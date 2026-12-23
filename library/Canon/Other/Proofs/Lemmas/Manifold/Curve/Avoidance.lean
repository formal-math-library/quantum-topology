import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Moving curves off curves in a three-manifold

Finitely many arcs in a three-manifold are carried off a closed set covered by countably many
curves by an isotopy supported near them: they are cut into pieces lying in coordinate balls, and
each piece is translated there by a short vector outside a set of dimension two, so short that the
pieces already moved, and a given compact set, stay off.
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The short translations of a coordinate ball: for small `v` an isotopy supported near it moves
the ball of radius two by `v` and, for any compact set in an open set, keeps it in that set. -/
theorem exists_short_translations (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (hemb : IsOpenEmbedding e) {U : Set M} (heU : range e ⊆ U) :
    ∃ (ε : ℝ) (k : EuclideanSpace ℝ (Fin 3) → M → M), 0 < ε ∧
      (∀ v ∈ ball 0 ε, IsIsotopicToIdIn (𝓡 3) U (k v) ∧
        ∀ q ∈ closedBall 0 2, k v (e q) = e (q + v)) ∧
      ∀ C O : Set M, IsCompact C → IsOpen O → C ⊆ O → ∀ᶠ v in 𝓝 0, k v '' C ⊆ O := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨2, 3, two_pos, by norm_num⟩
  obtain ⟨C₀, hC₀⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hε : (0 : ℝ) < 1 / (2 * (C₀ + 1)) := by positivity
  set k := fun v : EuclideanSpace ℝ (Fin 3) =>
    extendById e fun q : EuclideanSpace ℝ (Fin 3) => q + χ q • v
  refine ⟨_, k, hε, fun v hv => ⟨?_, fun q hq => ?_⟩, fun C O hC hO hCO => ?_⟩
  · rw [mem_ball_zero_iff] at hv
    refine isIsotopicToIdIn_extendById_of_supported he hemb.injective heU
      (isSupportedDiffeotopic_add (χ.contDiff.smul contDiff_const) (fun q => ?_)
        χ.hasCompactSupport.smul_right)
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (χ.contDiffAt (n := ⊤)
      |>.differentiableAt (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ χ q‖ * ‖v‖ ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) :=
          mul_le_mul ((hC₀ q).trans (by linarith)) hv.le (norm_nonneg _) (by positivity)
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
  · simp only [k, extendById_apply hemb.injective, χ.one_of_mem_closedBall hq, one_smul]
  · set C' : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 3 ∩ e ⁻¹' C
    have hC' : IsCompact C' :=
      (isCompact_closedBall _ _).inter_right (hC.isClosed.preimage hemb.continuous)
    obtain ⟨δ, hδ, hδO⟩ := hC'.exists_cthickening_subset_open (hO.preimage hemb.continuous)
      fun q hq => hCO hq.2
    filter_upwards [ball_mem_nhds _ hδ] with v hvδ
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ e '' closedBall 0 3
    · obtain ⟨q, hq, rfl⟩ := h
      simp only [k, extendById_apply hemb.injective]
      refine hδO (mem_cthickening_of_dist_le _ q δ C' ⟨hq, hx⟩ ?_)
      rw [mem_ball_zero_iff] at hvδ
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg v) χ.le_one).trans hvδ.le
    · have hfix : k v x = x := extendById_of_notMem_image
        (φ := fun (_ : ℝ) q => q + χ q • v) (C := closedBall 0 3)
        (fun _ a b hab => by rw [hemb.injective hab])
        (fun _ q hq => by
          rw [mem_closedBall_zero_iff, not_le] at hq
          simp [χ.zero_of_le_dist (x := q) (by rw [dist_zero_right]; exact hq.le)]) h (0 : ℝ)
      rw [hfix]
      exact hCO hx

omit [T2Space M] in
omit [IsManifold (𝓡 3) ∞ M] in
/-- In a coordinate ball the differences of the points of curves and the points of curves form a
set of dimension at most two. -/
theorem dimH_differences_le (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hemb : IsOpenEmbedding e)
    {ι κ : Type*} [Countable ι] [Countable κ] {k : ι → ℝ → M} {m : ℕ∞ω}
    (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) m (k j)) {γ : κ → ℝ → M} {S : κ → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i))
    (hm : 1 ≤ m := by simp) :
    dimH {v | ∃ i, ∃ t ∈ S i, ∃ j u q, e q = γ i t ∧ e (q + v) = k j u} ≤ 2 := by
  let f : κ × ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a p =>
    invFun e (k a.2 p.2) - invFun e (γ a.1 p.1)
  let s : κ × ι → Set (ℝ × ℝ) := fun a =>
    {p | p.1 ∈ S a.1 ∧ γ a.1 p.1 ∈ range e ∧ k a.2 p.2 ∈ range e}
  refine (dimH_mono (t := ⋃ a, f a '' s a) ?_).trans ?_
  · rintro v ⟨i, t, ht, j, u, q, hq, hv⟩
    refine mem_iUnion.2 ⟨(i, j), (t, u), ⟨ht, ⟨q, hq⟩, ⟨_, hv⟩⟩, ?_⟩
    simp only [f, ← hq, ← hv, leftInverse_invFun hemb.injective _, add_sub_cancel_left]
  rw [dimH_iUnion]
  refine iSup_le fun a => (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans ?_
  · obtain ⟨hp₁, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hp
    have hat : ∀ {x : M} {q}, e q = x → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun e) x := fun {x q} hx =>
      hx ▸ contMDiffAt_invFun he.contMDiff hemb
        ((he q).mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
    have h₂ : ContDiffAt ℝ 1 (fun r => invFun e (k a.2 r)) p.2 :=
      contMDiffAt_iff_contDiffAt.1
        (((hat hq₂).of_le (by simp)).comp p.2 ((hk a.2 p.2).of_le hm))
    have h₁ : ContDiffWithinAt ℝ 1 (fun r => invFun e (γ a.1 r)) (S a.1) p.1 :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        (((hat hq₁).comp_contMDiffWithinAt p.1 (hγ a.1 p.1 hp₁)).of_le (by simp))
    have hf : ContDiffWithinAt ℝ 1 (f a) (S a.1 ×ˢ univ) p :=
      (((h₂.comp p contDiffAt_snd).contDiffWithinAt).sub
        (h₁.comp p contDiffWithinAt_fst fun r hr => hr.1))
    obtain ⟨C, t, ht, hlip⟩ := hf.exists_lipschitzOnWith ((hS a.1).prod convex_univ)
    exact ⟨C, t, nhdsWithin_mono p (show s a ⊆ S a.1 ×ˢ univ from fun r hr => ⟨hr.1, trivial⟩) ht,
      hlip⟩
  · refine (dimH_mono (subset_univ _)).trans ?_
    rw [Real.dimH_univ_eq_finrank]
    simp

/-- A compact set covered by countably many arcs is carried off a closed set covered by countably
many curves by an isotopy supported in any given neighbourhood of it, a compact set that is off
the closed set staying off it. -/
theorem exists_isIsotopicToIdIn_disjoint_of_subset_curves {ι κ : Type*} [Countable ι]
    [Countable κ] {k : ι → ℝ → M} {m : ℕ∞ω} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) m (k j)) {K : Set M}
    (hK : IsClosed K) (hKk : K ⊆ ⋃ j, range (k j)) {γ : κ → ℝ → M} {S : κ → Set ℝ}
    (hS : ∀ i, Convex ℝ (S i)) (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i)) {A : Set M}
    (hA : IsCompact A) (hAγ : A ⊆ ⋃ i, γ i '' S i) {B : Set M}
    (hB : IsCompact B) (hBK : Disjoint B K) {V : Set M} (hV : IsOpen V) (hAV : A ⊆ V)
    (hm : 1 ≤ m := by simp) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧ Disjoint (h '' (B ∪ A)) K := by
  classical
  choose e he hemb heV he0 using fun x : A =>
    exists_modelSpace_embedding_subset (E := EuclideanSpace ℝ (Fin 3)) hV (hAV x.2)
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover (fun x : A => e x '' ball 0 1)
    (fun x => (hemb x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self one_pos, he0 _⟩
  set P : A → Set M := fun x => A ∩ e x '' closedBall 0 1
  have hP : ∀ x, IsCompact (P x) := fun x =>
    hA.inter ((isCompact_closedBall _ _).image (hemb x).continuous)
  suffices key : ∀ G ⊆ F, ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧
      Disjoint (h '' (B ∪ ⋃ x ∈ G, P x)) K ∧ ∀ x ∈ F, h '' P x ⊆ e x '' ball 0 2 by
    obtain ⟨h, hh, hd, -⟩ := key F subset_rfl
    refine ⟨h, hh, hd.mono_left (image_mono (union_subset_union_right B fun y hy => ?_))⟩
    obtain ⟨x, hx, hy'⟩ := mem_iUnion₂.1 (hF hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy, image_mono ball_subset_closedBall hy'⟩
  intro G hG
  induction G using Finset.induction_on with
  | empty =>
    refine ⟨id, IsIsotopicToIdIn.id, by simpa using hBK, fun x _ => ?_⟩
    rw [image_id]
    exact inter_subset_right.trans (image_mono (closedBall_subset_ball one_lt_two))
  | @insert a G _ ih =>
    obtain ⟨haF, hG⟩ := Finset.insert_subset_iff.1 hG
    obtain ⟨h, hh, hd, hin⟩ := ih hG
    obtain ⟨ε, τ, hε, hτ, hτk⟩ := exists_short_translations (he a) (hemb a) (heV a)
    have hcont : Continuous h := hh.contMDiff.continuous
    have hstay : ∀ᶠ v in 𝓝 0, ∀ x ∈ F, τ v '' (h '' P x) ⊆ e x '' ball 0 2 :=
      (F.eventually_all).2 fun x hx => hτk _ _ ((hP x).image hcont)
        ((hemb x).isOpenMap _ isOpen_ball) (hin x hx)
    have hoff : ∀ᶠ v in 𝓝 0, τ v '' (h '' (B ∪ ⋃ x ∈ G, P x)) ⊆ Kᶜ :=
      hτk _ _ ((hB.union (G.finite_toSet.isCompact_biUnion fun x _ => hP x)).image hcont)
        hK.isOpen_compl (subset_compl_iff_disjoint_right.2 hd)
    obtain ⟨U, hU, hUo, h0U⟩ :=
      _root_.eventually_nhds_iff.1 ((hstay.and hoff).and (ball_mem_nhds _ hε))
    have hdim := dimH_differences_le (he a) (hemb a) hk hS (fun i =>
      (hh.contMDiff.comp_contMDiffOn (hγ i) : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (h ∘ γ i) (S i))) hm
    obtain ⟨v, hvU, hv⟩ := (dense_compl_of_dimH_lt_finrank (hdim.trans_lt (by
      rw [finrank_euclideanSpace_fin]; norm_num))).inter_open_nonempty U hUo ⟨0, h0U⟩
    obtain ⟨⟨hvstay, hvoff⟩, hvε⟩ := hU v hvU
    obtain ⟨hτv, hτeq⟩ := hτ v hvε
    refine ⟨τ v ∘ h, hτv.comp hh, ?_, fun x hx => ?_⟩
    · rw [Finset.set_biUnion_insert, ← union_assoc, union_comm B, union_assoc, image_union,
        disjoint_union_left, image_comp, image_comp]
      refine ⟨disjoint_left.2 ?_, subset_compl_iff_disjoint_right.1 hvoff⟩
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hyK
      obtain ⟨q, hq, hqy⟩ := hin a haF ⟨y, hy, rfl⟩
      rw [← hqy, hτeq q (ball_subset_closedBall hq)] at hyK
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hAγ hy.1)
      obtain ⟨j, u, hju⟩ := mem_iUnion.1 (hKk hyK)
      exact hv ⟨i, t, ht, j, u, q, hqy, hju.symm⟩
    · rw [image_comp]
      exact hvstay x hx

/-- Finitely many arcs are carried off a closed set covered by countably many curves by an
isotopy supported in any given neighbourhood of them, a compact set that is off it staying off
it. -/
theorem exists_isIsotopicToIdIn_disjoint_curves {ι κ : Type*} [Countable ι] [Finite κ]
    {k : ι → ℝ → M} {m : ℕ∞ω} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) m (k j)) {K : Set M}
    (hK : IsClosed K)
    (hKk : K ⊆ ⋃ j, range (k j)) {γ : κ → ℝ → M} {S : κ → Set ℝ} (hSc : ∀ i, IsCompact (S i))
    (hS : ∀ i, Convex ℝ (S i)) (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i)) {B : Set M}
    (hB : IsCompact B) (hBK : Disjoint B K) {V : Set M} (hV : IsOpen V)
    (hγV : ∀ i, γ i '' S i ⊆ V) (hm : 1 ≤ m := by simp) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) V h ∧ Disjoint (h '' (B ∪ ⋃ i, γ i '' S i)) K :=
  exists_isIsotopicToIdIn_disjoint_of_subset_curves hk hK hKk hS hγ
    (isCompact_iUnion fun i => (hSc i).image_of_continuousOn (hγ i).continuousOn) subset_rfl hB hBK
    hV (iUnion_subset hγV) hm

end Canon

end
