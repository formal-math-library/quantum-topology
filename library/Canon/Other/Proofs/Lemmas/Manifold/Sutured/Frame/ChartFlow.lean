import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Flows in a chart that keep the sides

A compactly supported field in the coordinates of a chart has a flow of diffeomorphisms of the
manifold; if it keeps the signs of a function in the coordinates, it keeps them in the manifold. In
a chart of the edge a convex body that meets the edge is so squeezed into any neighbourhood of a
point of it on the edge.

## Main results

* `Canon.exists_fieldFlow`
* `Canon.exists_diffeomorph_keeping_sides`, `Canon.exists_diffeomorph_keeping_sides_boxes`
* `Canon.Sutured.IsLevelChart.exists_squeeze`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A compactly supported smooth field has a flow of diffeomorphisms fixed off its support, which
follows every forward integral curve. -/
theorem exists_fieldFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) :
    ∃ g : ℝ → (E ≃ₘ[ℝ] E), ContDiff ℝ ∞ (fun p : ℝ × E => g p.1 p.2) ∧ (∀ x, g 0 x = x) ∧
      (∀ s t x, g (s + t) x = g s (g t x)) ∧
      (∀ x t, HasDerivAt (fun u => g u x) (V (g t x)) t) ∧
      (∀ t, ∀ x ∉ tsupport V, g t x = x) ∧
      ∀ (c : ℝ → E) (T : ℝ), 0 ≤ T → (∀ s ∈ Icc 0 T, HasDerivAt c (V (c s)) s) →
        g T (c 0) = c T := by
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨C, hC⟩ := hV.continuous.bounded_above_of_compact_support hc
  obtain ⟨Φ, hΦ, h0, hadd, hd⟩ :=
    exists_smoothFlow hK (fun q => (hC q).trans (Real.le_coe_toNNReal C)) hV
  have hs : ∀ t : ℝ, ContDiff ℝ ∞ (Φ t) := fun t => hΦ.comp (contDiff_const.prodMk contDiff_id)
  let g : ℝ → (E ≃ₘ[ℝ] E) := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := (hs t).contMDiff
      contMDiff_invFun := (hs (-t)).contMDiff }
  refine ⟨g, hΦ, h0, hadd, hd, fun t x hx => ?_, fun c T hT hcd => ?_⟩
  · refine congrFun (integralCurve_unique hK (hd x) (δ := fun _ => x) (fun s => ?_) (t₀ := 0)
      (by simp [h0])) t
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact hasDerivAt_const s x
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ)
      (a := 0) (b := T) (f := fun s => Φ s (c 0)) (g := c)
      (fun _ _ => hK.lipschitzOnWith)
      (fun s _ => (hd (c 0) s).continuousAt.continuousWithinAt)
      (fun s _ => (hd (c 0) s).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun s hs => (hcd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hcd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (h0 _) (right_mem_Icc.2 hT)

/-- Along a curve on which a function satisfies a linear homogeneous equation its sign is kept. -/
theorem sign_eq_of_hasDerivAt_mul {u a : ℝ → ℝ} (ha : Continuous a)
    (hu : ∀ s, HasDerivAt u (a s * u s) s) (t : ℝ) :
    (0 < u t ↔ 0 < u 0) ∧ (u t = 0 ↔ u 0 = 0) := by
  set A : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, a r
  have hA : ∀ s, HasDerivAt A (a s) s := fun s => (ha.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hq : ∀ s, HasDerivAt (fun s => u s * Real.exp (-A s)) 0 s := fun s =>
    ((hu s).mul (hA s).fun_neg.exp).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hq s).differentiableAt) (fun s => (hq s).deriv) t 0
  have hA0 : A 0 = 0 := intervalIntegral.integral_same
  rw [hA0, neg_zero, Real.exp_zero, mul_one] at h
  rw [← h]
  exact ⟨(mul_pos_iff_of_pos_right (Real.exp_pos _)).symm,
    (mul_eq_zero_iff_right (Real.exp_pos _).ne').symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace F N]

/-- A diffeomorphism of the coordinates of a chart, fixed off a compact part of it, that keeps the
signs in which a function is read there extends to one of the manifold that keeps the signs of
the function. -/
theorem exists_diffeomorph_keeping_sides {h : N → ℝ} {L : E → ℝ}
    (e : OpenPartialHomeomorph E N) (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hL : ∀ p ∈ e.source, (0 < h (e p) ↔ 0 < L p) ∧ (h (e p) = 0 ↔ L p = 0))
    (g : E ≃ₘ[ℝ] E) {C : Set E} (hC : IsCompact C) (hCe : C ⊆ e.source) (hg : ∀ p ∉ C, g p = p)
    (hgL : ∀ p ∈ e.source, (0 < L (g p) ↔ 0 < L p) ∧ (L (g p) = 0 ↔ L p = 0)) :
    ∃ G : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N,
      (∀ x, (0 < h (G x) ↔ 0 < h x) ∧ (h (G x) = 0 ↔ h x = 0)) ∧
      (∀ p ∈ e.source, G (e p) = e (g p)) ∧ ∀ y ∉ e '' C, G y = y := by
  obtain ⟨G, hGe, hGfix⟩ := Chartwise.exists_diffeomorph_supported e he he' g hC hCe hg
  refine ⟨G, fun x => ?_, hGe, hGfix⟩
  by_cases hx : x ∈ e '' C
  · obtain ⟨p, hp, rfl⟩ := hx
    have hgp : g p ∈ e.source := by
      by_cases hq : g p ∈ C
      · exact hCe hq
      · exact absurd hp ((g.injective (hg _ hq)) ▸ hq)
    rw [hGe p (hCe hp)]
    exact ⟨(hL _ hgp).1.trans ((hgL p (hCe hp)).1.trans (hL p (hCe hp)).1.symm),
      (hL _ hgp).2.trans ((hgL p (hCe hp)).2.trans (hL p (hCe hp)).2.symm)⟩
  · rw [hGfix x hx]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Diffeomorphisms of the coordinates of charts, fixed off compact parts of boxes whose images
are disjoint, that keep the signs in which a function is read there extend at once to one of the
manifold that keeps the signs of the function. -/
theorem exists_diffeomorph_keeping_sides_boxes {ι : Type*} [Fintype ι] {h : N → ℝ} {L : E → ℝ}
    (e : ι → OpenPartialHomeomorph E N)
    (he : ∀ a, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e a) (e a).source)
    (he' : ∀ a, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (e a).symm (e a).target)
    (hL : ∀ a, ∀ p ∈ (e a).source, (0 < h (e a p) ↔ 0 < L p) ∧ (h (e a p) = 0 ↔ L p = 0))
    (g : ι → (E ≃ₘ[ℝ] E)) {C B : ι → Set E} (hC : ∀ a, IsCompact (C a)) (hCB : ∀ a, C a ⊆ B a)
    (hBe : ∀ a, B a ⊆ (e a).source) (hg : ∀ a, ∀ p ∉ C a, g a p = p)
    (hgL : ∀ a, ∀ p ∈ (e a).source, (0 < L (g a p) ↔ 0 < L p) ∧ (L (g a p) = 0 ↔ L p = 0))
    (hd : Pairwise fun a b => Disjoint (e a '' B a) (e b '' B b)) :
    ∃ G : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N,
      (∀ x, (0 < h (G x) ↔ 0 < h x) ∧ (h (G x) = 0 ↔ h x = 0)) ∧
      (∀ a, ∀ p ∈ B a, g a p ∈ B a ∧ G (e a p) = e a (g a p)) ∧
      ∀ x, (∀ a, x ∉ e a '' C a) → G x = x := by
  classical
  have hin : ∀ a, ∀ p ∈ B a, g a p ∈ B a := fun a p hp => by
    by_cases hpC : g a p ∈ C a
    · exact hCB a hpC
    · exact ((g a).injective (hg a _ hpC)).symm ▸ hp
  choose Γ hΓ hΓe hΓfix using fun a => exists_diffeomorph_keeping_sides (e a) (he a) (he' a)
    (hL a) (g a) (hC a) ((hCB a).trans (hBe a)) (hg a) (hgL a)
  have hall : ∀ s : Finset ι, ∃ G : N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N,
      (∀ x, (0 < h (G x) ↔ 0 < h x) ∧ (h (G x) = 0 ↔ h x = 0)) ∧
      (∀ a ∈ s, ∀ p ∈ B a, G (e a p) = e a (g a p)) ∧
      ∀ x, (∀ a ∈ s, x ∉ e a '' C a) → G x = x := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, fun x => ⟨Iff.rfl, Iff.rfl⟩, by simp, fun x _ => rfl⟩
    | @insert b s hb ih =>
      obtain ⟨G, hG, hGe, hGfix⟩ := ih
      refine ⟨G.trans (Γ b), fun x => ?_, fun a ha p hp => ?_, fun x hx => ?_⟩
      · exact ⟨(hΓ b _).1.trans (hG x).1, (hΓ b _).2.trans (hG x).2⟩
      · show Γ b (G (e a p)) = e a (g a p)
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · rw [hGfix _ fun a' ha' hmem => disjoint_left.1 (hd (ne_of_mem_of_not_mem ha' hb))
            (image_mono (hCB a') hmem) (mem_image_of_mem _ hp), hΓe _ p (hBe _ hp)]
        · rw [hGe a ha' p hp]
          exact hΓfix b _ fun hmem => disjoint_left.1 (hd (ne_of_mem_of_not_mem ha' hb))
            (mem_image_of_mem _ (hin a p hp)) (image_mono (hCB b) hmem)
      · show Γ b (G x) = x
        rw [hGfix x fun a ha => hx a (Finset.mem_insert_of_mem ha)]
        exact hΓfix b x (hx b (Finset.mem_insert_self b s))
  obtain ⟨G, hG, hGe, hGfix⟩ := hall Finset.univ
  exact ⟨G, hG, fun a p hp => ⟨hin a p hp, hGe a (Finset.mem_univ a) p hp⟩,
    fun x hx => hGfix x fun a _ => hx a⟩

namespace Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A convex body in a chart of the edge is squeezed, within any neighbourhood of it and keeping
the sides, into any neighbourhood of a point of it on the edge. -/
theorem IsLevelChart.exists_squeeze {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : IsLevelChart h e) {C : Set (ℂ × ℝ)} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hCe : C ⊆ e.source) {q : ℂ × ℝ} (hq : q ∈ C) (hq0 : q.2 = 0) {U W : Set N} (hU : IsOpen U)
    (hCU : e '' C ⊆ U) (hW : W ∈ 𝓝 (e q)) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, (0 < h (G x) ↔ 0 < h x) ∧ (h (G x) = 0 ↔ h x = 0)) ∧
      (∀ y ∉ U, G y = y) ∧ G '' (e '' C) ⊆ W := by
  have hΩ : IsOpen (e.source ∩ e ⁻¹' U) := e.isOpen_inter_preimage hU
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ :=
    exists_contDiff_bump hC hΩ (subset_inter hCe (image_subset_iff.1 hCU))
  let V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • (q - p)
  have hV : ContDiff ℝ ∞ V := hχ.smul (contDiff_const.sub contDiff_id)
  have hVs : tsupport V ⊆ tsupport χ := tsupport_smul_subset_left χ _
  obtain ⟨g, hgs, hg0, -, hgd, hgfix, hguniq⟩ := exists_fieldFlow hV hχc.smul_right
  have hgc := hgs.continuous
  have hsrc : e.source ∈ 𝓝 q := e.open_source.mem_nhds (hCe hq)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hsrc ((e.continuousAt (hCe hq)).preimage_mem_nhds hW))
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall q
  obtain ⟨T, hT, hT0⟩ := (((Real.tendsto_exp_neg_atTop_nhds_zero.mul_const R).eventually
    (eventually_lt_nhds (by rwa [zero_mul] : 0 * R < ε))).and (eventually_ge_atTop (0 : ℝ))).exists
  have hline : ∀ p ∈ C, g T p = q + Real.exp (-T) • (p - q) := fun p hp => by
    have key := hguniq (fun s => q + Real.exp (-s) • (p - q)) T hT0 fun s hs => by
      have hmem : q + Real.exp (-s) • (p - q) ∈ C := hCv.add_smul_sub_mem hq hp
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hs.1)⟩
      refine ((((hasDerivAt_neg s).exp).smul_const (p - q)).const_add q).congr_deriv ?_
      simp only [V, hχ1.self_of_nhdsSet _ hmem, one_smul]
      module
    simpa using key
  have hkeep : ∀ p, (0 < (g T p).2 ↔ 0 < p.2) ∧ ((g T p).2 = 0 ↔ p.2 = 0) := fun p => by
    have h := sign_eq_of_hasDerivAt_mul (u := fun s => (g s p).2)
      (a := fun s => -χ (g s p))
      (hχ.continuous.comp (hgc.comp (continuous_id.prodMk continuous_const))).neg
      (fun s => ((hasFDerivAt_snd (p := g s p)).comp_hasDerivAt s (hgd p s)).congr_deriv (by
        simp [V, hq0])) T
    simpa [hg0] using h
  obtain ⟨G, hGh, hGe, hGfix⟩ := exists_diffeomorph_keeping_sides (L := Prod.snd) e he.contMDiffOn
    he.contMDiffOn_symm (fun p hp => ⟨he.pos_iff p hp, he.eq_zero_iff p hp⟩) (g T) hχc.isCompact
    (hχs.trans inter_subset_left) (fun p hp => hgfix T p fun h => hp (hVs h))
    (fun p _ => hkeep p)
  refine ⟨G, hGh, fun y hy => hGfix y ?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hy (hχs hp).2
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hGe p (hCe hp), hline p hp]
    refine (hball ?_).2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_lt hT
    simpa [dist_eq_norm] using hR hp

end Sutured

end Canon

end
