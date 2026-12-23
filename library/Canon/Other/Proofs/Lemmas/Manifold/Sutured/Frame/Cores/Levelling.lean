import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Levelling a surface along a vertical line

A compact regular level in the product of the plane and the line is crossed transversally by the
vertical line over some point of any open set of the plane. Near such a line it consists of
graphs, which an isotopy along the verticals, supported near the crossings, makes levels.

## Main results

* `Canon.exists_transversal_line`
* `Canon.exists_levelling`
-/

noncomputable section

open Set Metric Filter Function Topology MeasureTheory
open scoped ContDiff Manifold

namespace Canon

variable {f : ℂ × ℝ → ℝ}

/-- An injective endomorphism of space as an equivalence. -/
private def equivOfInjective (A : ℂ × ℝ →L[ℝ] ℂ × ℝ) (h : Injective A) :
    (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  (LinearEquiv.ofInjectiveEndo A.toLinearMap h).toContinuousLinearEquiv

/-- The inverse function theorem on an open set where the derivative is injective. -/
private theorem exists_localInverse {H : ℂ × ℝ → ℂ × ℝ} (hH : ContDiff ℝ ∞ H)
    {W : Set (ℂ × ℝ)} (hW : IsOpen W) (hinj : ∀ p ∈ W, Injective (fderiv ℝ H p)) {p₀ : ℂ × ℝ}
    (hp₀ : p₀ ∈ W) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), p₀ ∈ Φ.source ∧ Φ.source ⊆ W ∧ ⇑Φ = H ∧
      ∀ a ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm a ∧
        ∀ v, fderiv ℝ Φ.symm a (fderiv ℝ H (Φ.symm a) v) = v := by
  have hd : ∀ p, HasFDerivAt H (fderiv ℝ H p) p := fun p =>
    (hH.differentiable (by simp) p).hasFDerivAt
  let A : ∀ p ∈ W, (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) := fun p hp => equivOfInjective _ (hinj p hp)
  have hA : ∀ p (hp : p ∈ W), HasFDerivAt H (A p hp : ℂ × ℝ →L[ℝ] ℂ × ℝ) p := fun p hp =>
    (hd p).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  set Φ₀ := (hH.contDiffAt (x := p₀)).toOpenPartialHomeomorph H (hA p₀ hp₀) (by simp)
  set Φ := Φ₀.restrOpen W hW
  have hsW : Φ.source ⊆ W := fun p hp => by
    rw [Φ₀.restrOpen_source] at hp
    exact hp.2
  have hΦ : ⇑Φ = H := rfl
  refine ⟨Φ, ?_, hsW, hΦ, fun a ha => ?_⟩
  · rw [Φ₀.restrOpen_source]
    exact ⟨(hH.contDiffAt (x := p₀)).mem_toOpenPartialHomeomorph_source (hA p₀ hp₀) (by simp),
      hp₀⟩
  have hp : Φ.symm a ∈ W := hsW (Φ.map_target ha)
  refine ⟨Φ.contDiffAt_symm ha (hA _ hp) hH.contDiffAt, fun v => ?_⟩
  have h := Φ.hasFDerivAt_symm ha (hA _ hp)
  rw [h.fderiv]
  exact (A _ hp).symm_apply_apply v

/-- **A transversal line.** A compact regular level is crossed transversally by the vertical line
over some point of any nonempty open set of the plane. -/
theorem exists_transversal_line (hf : ContDiff ℝ ∞ f) {S : Set (ℂ × ℝ)} (hS : IsCompact S)
    (h0 : ∀ p ∈ S, f p = 0) (hreg : ∀ p ∈ S, fderiv ℝ f p ≠ 0) {W : Set ℂ} (hW : IsOpen W)
    (hne : W.Nonempty) :
    ∃ z ∈ W, ∀ t, (z, t) ∈ S → fderiv ℝ f (z, t) (0, 1) ≠ 0 := by
  have hfd : Continuous fun p => fderiv ℝ f p := hf.continuous_fderiv (by simp)
  set C := {p ∈ S | fderiv ℝ f p (0, 1) = 0}
  have hC : IsCompact C := hS.inter_right
    (isClosed_eq (hfd.clm_apply continuous_const) continuous_const)
  suffices h : volume (Prod.fst '' C) = 0 by
    obtain ⟨z, hzW, hz⟩ : ∃ z ∈ W, z ∉ Prod.fst '' C := by
      by_contra! hall
      exact hW.measure_pos volume hne |>.ne' (measure_mono_null hall h)
    exact ⟨z, hzW, fun t ht h' => hz ⟨(z, t), ⟨ht, h'⟩, rfl⟩⟩
  refine hC.induction_on (p := fun s => volume (Prod.fst '' s) = 0) (by simp)
    (fun s t hst ht => measure_mono_null (image_mono hst) ht)
    (fun s t hs ht => by rw [image_union]; exact measure_union_null hs ht) fun p₀ hp₀ => ?_
  obtain ⟨v, hv⟩ : ∃ v : ℂ, fderiv ℝ f p₀ (v, 0) ≠ 0 := by
    by_contra! hall
    refine hreg p₀ hp₀.1 (ContinuousLinearMap.ext fun u => ?_)
    rw [show u = (u.1, (0 : ℝ)) + u.2 • ((0 : ℂ), (1 : ℝ)) from Prod.ext (by simp) (by simp),
      map_add, map_smul, hall, hp₀.2]
    simp
  set c : ℂ →L[ℝ] ℝ := Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (starRingEnd ℂ v))
  let Λ : ℂ × ℝ → ℂ × ℝ := fun p => ((c p.1 : ℂ) + (p.2 : ℂ) * Complex.I, f p)
  have hΛ : ContDiff ℝ ∞ Λ := ((Complex.ofRealCLM.contDiff.comp (c.contDiff.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).prodMk hf
  have hΛd : ∀ p u, fderiv ℝ Λ p u = ((c u.1 : ℂ) + (u.2 : ℂ) * Complex.I, fderiv ℝ f p u) :=
    fun p u => by
      have h1 : HasFDerivAt (fun p : ℂ × ℝ => (c p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
          (Complex.ofRealCLM.comp (c.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
            ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
              (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) p :=
        (Complex.ofRealCLM.comp (c.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
            ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
              (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))).hasFDerivAt
      rw [show fderiv ℝ Λ p = _ from
        (h1.prodMk (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
      rfl
  set W₀ := {p | fderiv ℝ f p (v, 0) ≠ 0}
  have hinj : ∀ p ∈ W₀, Injective (fderiv ℝ Λ p) := fun p hp => by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [hΛd, Prod.mk_eq_zero, Complex.ext_iff] at hu
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    have hu2 : u.2 = 0 := by simpa using h2
    have hc : (u.1 * starRingEnd ℂ v).im = 0 := by
      simp [c] at h1 ⊢
      linarith
    have hv0 : v ≠ 0 := fun h => hp (by rw [h]; exact map_zero _)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, u.1 = r • v := by
      refine ⟨(u.1 * starRingEnd ℂ v).re / Complex.normSq v, ?_⟩
      have hn : (Complex.normSq v : ℂ) ≠ 0 := by simpa using hv0
      rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hn,
        ← Complex.mul_conj v, show ((u.1 * starRingEnd ℂ v).re : ℂ) = u.1 * starRingEnd ℂ v from
          Complex.ext rfl (by simp [hc])]
      ring
    have hu' : u = r • (v, (0 : ℝ)) := Prod.ext (by simp [hr]) (by simp [hu2])
    rw [hu', map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hp] at h3
    rw [hu', h3, zero_smul]
  obtain ⟨Φ, hpΦ, -, hΦ, hΦd⟩ := exists_localInverse hΛ
    (isOpen_ne_fun (hfd.clm_apply continuous_const) continuous_const) hinj (p₀ := p₀) hv
  refine ⟨C ∩ Φ.source, inter_mem_nhdsWithin C (Φ.open_source.mem_nhds hpΦ), ?_⟩
  let Γ : ℂ → ℂ := fun u => (Φ.symm (u, 0)).1
  refine measure_mono_null (t := Γ '' ((fun p => (Λ p).1) '' (C ∩ Φ.source))) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
    change (Φ.symm ((Λ p).1, 0)).1 = p.1
    rw [show ((Λ p).1, (0 : ℝ)) = Φ p by rw [hΦ]; exact Prod.ext rfl (h0 p hp.1.1).symm,
      Φ.left_inv hp.2]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun u => (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      ((fderiv ℝ Φ.symm (u, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hmem : ((Λ p).1, (0 : ℝ)) = Φ p := by rw [hΦ]; exact Prod.ext rfl (h0 p hp.1.1).symm
    have hs := (hΦd _ (hmem ▸ Φ.map_source hp.2)).1.differentiableAt (by simp)
    have hl : HasFDerivAt (fun u : ℂ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) (Λ p).1 :=
      hasFDerivAt_prodMk_left (Λ p).1 (0 : ℝ)
    exact (hasFDerivAt_fst.comp (Λ p).1
      (hs.hasFDerivAt.comp (f := fun u : ℂ => (u, (0 : ℝ))) (Λ p).1 hl)).hasFDerivWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    have hmem : ((Λ p).1, (0 : ℝ)) = Φ p := by rw [hΦ]; exact Prod.ext rfl (h0 p hp.1.1).symm
    have h := (hΦd _ (hmem ▸ Φ.map_source hp.2)).2 ((0 : ℂ), (1 : ℝ))
    rw [hΛd, hmem, Φ.left_inv hp.2, hp.1.2] at h
    by_contra hdet
    have hI := (LinearMap.equivOfDetNeZero _ hdet).injective
      (a₁ := Complex.I) (a₂ := 0) (by
        show (fderiv ℝ Φ.symm ((Λ p).1, 0) (Complex.I, 0)).1 =
          (fderiv ℝ Φ.symm ((Λ p).1, 0) ((0 : ℂ), (0 : ℝ))).1
        rw [show (Complex.I, (0 : ℝ)) = (((c 0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) by
          simp, hmem, h, show ((0 : ℂ), (0 : ℝ)) = 0 from rfl, map_zero]
        rfl)
    exact Complex.I_ne_zero hI

/-- Near a transversal crossing of a vertical line the level is a graph. -/
private theorem exists_graph (hf : ContDiff ℝ ∞ f) {z₀ : ℂ} {ℓ : ℝ} (h0 : f (z₀, ℓ) = 0)
    (hd : fderiv ℝ f (z₀, ℓ) (0, 1) ≠ 0) :
    ∃ g : ℂ → ℝ, ∃ ε > 0, g z₀ = ℓ ∧ ContDiffOn ℝ ∞ g (ball z₀ ε) ∧
      ∀ z ∈ ball z₀ ε, f (z, g z) = 0 ∧ ∀ t ∈ ball ℓ ε, f (z, t) = 0 → t = g z := by
  let H : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, f p)
  have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk hf
  have hHd : ∀ p u, fderiv ℝ H p u = (u.1, fderiv ℝ f p u) := fun p u => by
    rw [show fderiv ℝ H p = _ from
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
        (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
    rfl
  have hinj : ∀ p ∈ {p | fderiv ℝ f p (0, 1) ≠ 0}, Injective (fderiv ℝ H p) := fun p hp => by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [hHd, Prod.mk_eq_zero] at hu
    have hu' : u = u.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [hu.1]) (by simp)
    rw [hu'] at hu
    simp only [map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hp] at hu
    rw [hu', hu.2, zero_smul]
  obtain ⟨Φ, hpΦ, -, hΦ, hΦd⟩ := exists_localInverse hH
    (isOpen_ne_fun ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) continuous_const)
    hinj (p₀ := (z₀, ℓ)) hd
  have hH0 : H (z₀, ℓ) = (z₀, 0) := Prod.ext rfl h0
  have htgt : ∀ᶠ z in 𝓝 z₀, (z, (0 : ℝ)) ∈ Φ.target :=
    (Continuous.prodMk continuous_id continuous_const).tendsto z₀ |>.eventually
      (Φ.open_target.mem_nhds (hH0 ▸ hΦ ▸ Φ.map_source hpΦ))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1 (Φ.open_source.mem_nhds hpΦ)
  obtain ⟨ε₂, hε₂, hball'⟩ := Metric.mem_nhds_iff.1 htgt
  refine ⟨fun z => (Φ.symm (z, 0)).2, min ε₁ ε₂, lt_min hε₁ hε₂, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · change (Φ.symm (z₀, 0)).2 = ℓ
    rw [← hH0, ← hΦ, Φ.left_inv hpΦ]
  · exact (contDiffAt_snd.comp z ((hΦd _ (hball' (ball_subset_ball (min_le_right _ _) hz))).1.comp z
      (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt
  have hzt : (z, (0 : ℝ)) ∈ Φ.target := hball' (ball_subset_ball (min_le_right _ _) hz)
  refine ⟨?_, fun t ht ht0 => ?_⟩
  · have h := Φ.right_inv hzt
    rw [hΦ] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change (Φ.symm (z, 0)).1 = z at h1
    change f (Φ.symm (z, 0)) = 0 at h2
    rwa [show Φ.symm (z, 0) = (z, (Φ.symm (z, 0)).2) from Prod.ext h1 rfl] at h2
  · have hsrc : (z, t) ∈ Φ.source := hball (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hz (min_le_left _ _), lt_of_lt_of_le ht (min_le_left _ _)⟩)
    have h := Φ.left_inv hsrc
    rw [hΦ, show H (z, t) = (z, 0) from Prod.ext rfl ht0] at h
    exact (congrArg Prod.snd h).symm

/-- **Levelling.** Where a vertical line crosses a closed set transversally, in finitely many
points near each of which the set is the level zero, an isotopy along the verticals, supported
near these points, makes the set a union of levels over a disc about the line. -/
theorem exists_levelling (hf : ContDiff ℝ ∞ f) {S : Set (ℂ × ℝ)} (hS : IsClosed S) {z₀ : ℂ}
    {η b r : ℝ} (hbη : b ≤ η) (hr : 0 < r)
    (hloc : ∀ t ∈ Icc 0 η, (z₀, t) ∈ S → t ∈ Ioo 0 b ∧
      (∀ᶠ p in 𝓝 (z₀, t), p ∈ S ↔ f p = 0) ∧ fderiv ℝ f (z₀, t) (0, 1) ≠ 0) :
    ∃ (T : Finset ℝ) (ρ : ℝ) (C : Set (ℂ × ℝ)) (g : ℝ → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))),
      (T : Set ℝ) ⊆ Ioo 0 b ∧ 0 < ρ ∧ ρ ≤ r ∧ IsCompact C ∧ C ⊆ ball z₀ r ×ˢ Ioo 0 b ∧
      Continuous (fun q : ℝ × (ℂ × ℝ) => g q.1 q.2) ∧ (∀ p, g 0 p = p) ∧
      (∀ s, ∀ p ∉ C, g s p = p) ∧ (∀ s p, (g s p).1 = p.1) ∧
      ∀ z ∈ closedBall z₀ ρ, ∀ t ∈ Icc 0 η, g 1 (z, t) ∈ S ↔ t ∈ T := by
  classical
  set L := {t ∈ Icc 0 η | (z₀, t) ∈ S}
  have hgraph : ∀ ℓ ∈ L, ∃ gℓ : ℂ → ℝ, ∃ ε > 0, gℓ z₀ = ℓ ∧
      ContDiffOn ℝ ∞ gℓ (ball z₀ ε) ∧ ∀ z ∈ ball z₀ ε,
        ∀ t ∈ ball ℓ ε, (z, t) ∈ S ↔ t = gℓ z := fun ℓ hℓ => by
    obtain ⟨-, hev, hd⟩ := hloc ℓ hℓ.1 hℓ.2
    obtain ⟨gℓ, ε, hε, hg0, hgs, hg⟩ := exists_graph hf (hev.self_of_nhds.1 hℓ.2) hd
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨gℓ, min ε δ, lt_min hε hδ, hg0, hgs.mono (ball_subset_ball (min_le_left _ _)),
      fun z hz t ht => ?_⟩
    have hmem : ((z, t) : ℂ × ℝ) ∈ ball (z₀, ℓ) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hz.trans_le (min_le_right _ _), ht.trans_le (min_le_right _ _)⟩
    have hz' : z ∈ ball z₀ ε := ball_subset_ball (min_le_left _ _) hz
    refine (hball _ hmem).trans ⟨(hg z hz').2 t (ball_subset_ball (min_le_left _ _) ht), ?_⟩
    rintro rfl
    exact (hg z hz').1
  choose! gℓ ε hε hg0 hgs hg using hgraph
  have hL : L.Finite := by
    refine (isCompact_Icc.inter_right (hS.preimage (Continuous.prodMk_right z₀))).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun ℓ hℓ =>
        ⟨ball ℓ (ε ℓ), isOpen_ball, ext fun t => ⟨fun ht => ?_, ?_⟩⟩)
    · exact ((hg ℓ hℓ z₀ (mem_ball_self (hε ℓ hℓ)) t ht.1).1 ht.2.2).trans (hg0 ℓ hℓ)
    · rintro rfl
      exact ⟨mem_ball_self (hε t hℓ), hℓ⟩
  set T := hL.toFinset
  have hT : ∀ {ℓ}, ℓ ∈ T ↔ ℓ ∈ L := fun {ℓ} => hL.mem_toFinset
  have hTI : ∀ ℓ ∈ T, ℓ ∈ Ioo 0 b := fun ℓ hℓ => (hloc ℓ (hT.1 hℓ).1 (hT.1 hℓ).2).1
  -- the windows
  obtain ⟨w, hw, hwin⟩ : ∃ w > 0, ∀ ℓ ∈ T, w < ℓ ∧ ℓ + w < b ∧ w < ε ℓ ∧
      ∀ ℓ' ∈ T, ℓ' ≠ ℓ → 2 * w < |ℓ' - ℓ| := by
    have hev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ ℓ ∈ T, w < ℓ ∧ ℓ + w < b ∧ w < ε ℓ ∧
        ∀ ℓ' ∈ T, ℓ' ≠ ℓ → 2 * w < |ℓ' - ℓ| := by
      refine T.eventually_all.2 fun ℓ hℓ => (eventually_lt_nhds (hTI ℓ hℓ).1).and
        (((continuous_const.add continuous_id).tendsto 0 |>.eventually_lt_const
          (show ℓ + id (0 : ℝ) < b by simpa using (hTI ℓ hℓ).2)).and
        ((eventually_lt_nhds (hε ℓ (hT.1 hℓ))).and (T.eventually_all.2 fun ℓ' _ => ?_)))
      refine eventually_imp_distrib_left.2 fun hne => ?_
      exact ((continuous_const.mul continuous_id).tendsto 0).eventually_lt_const
        (show (2 : ℝ) * id (0 : ℝ) < |ℓ' - ℓ| by simpa [sub_eq_zero] using hne)
    obtain ⟨w, h, hw⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨w, hw, h⟩
  -- a disc over which the graphs stay in the windows and nothing else is met
  obtain ⟨e, he, hdisc⟩ : ∃ e > 0, ∀ z ∈ ball z₀ e, z ∈ ball z₀ r ∧
      (∀ ℓ ∈ T, z ∈ ball z₀ (ε ℓ) ∧ |gℓ ℓ z - ℓ| < w / 2) ∧
      ∀ t ∈ Icc 0 η, (z, t) ∈ S → ∃ ℓ ∈ T, |t - ℓ| < w / 2 := by
    refine Metric.eventually_nhds_iff_ball.1 ((eventually_mem_nhds_iff.2 (ball_mem_nhds z₀ hr)
      |>.mono fun z hz => mem_of_mem_nhds hz).and ((T.eventually_all.2 fun ℓ hℓ => ?_).and ?_))
    · have hℓ' := hT.1 hℓ
      refine Filter.Eventually.and (eventually_mem_set.2
        (ball_mem_nhds z₀ (hε ℓ hℓ'))) ?_
      have hc : ContinuousAt (gℓ ℓ) z₀ :=
        (hgs ℓ hℓ').continuousOn.continuousAt (ball_mem_nhds z₀ (hε ℓ hℓ'))
      exact ((continuous_abs.continuousAt.comp (hc.sub continuousAt_const)).tendsto).eventually
        (eventually_lt_nhds (show |gℓ ℓ z₀ - ℓ| < w / 2 by simpa [hg0 ℓ hℓ'] using half_pos hw))
    · refine IsCompact.eventually_forall_of_forall_eventually isCompact_Icc fun t ht => ?_
      by_cases h : (z₀, t) ∈ S
      · refine ((continuous_abs.comp (continuous_snd.sub continuous_const)).tendsto (z₀, t)
          |>.eventually_lt_const (show |t - t| < w / 2 by simpa using half_pos hw)).mono
            fun p hp _ => ⟨t, hT.2 ⟨ht, h⟩, hp⟩
      · exact Filter.Eventually.mono (eventually_mem_set.2
          (hS.isOpen_compl.mem_nhds (show (z₀, t) ∈ Sᶜ from h))) fun p hp hp' => absurd hp' hp
  obtain ⟨σ, hσ, hσ1, hσc, hσs⟩ := exists_contDiff_bump (isCompact_closedBall z₀ (e / 2))
    isOpen_ball (closedBall_subset_ball (half_lt_self he))
  choose β hβ hβ1 hβc hβs using fun ℓ : ℝ => exists_contDiff_bump (isCompact_closedBall ℓ (w / 2))
    isOpen_ball (closedBall_subset_ball (half_lt_self hw))
  let V : ℂ × ℝ → ℂ × ℝ := fun p => (0, ∑ ℓ ∈ T, σ p.1 * (gℓ ℓ p.1 - ℓ) * β ℓ p.2)
  have hcoef : ∀ ℓ ∈ T, ContDiff ℝ ∞ fun z => σ z * (gℓ ℓ z - ℓ) := fun ℓ hℓ => by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport σ
    · exact hσ.contDiffAt.mul (((hgs ℓ (hT.1 hℓ)).contDiffAt
        (isOpen_ball.mem_nhds ((hdisc z (hσs hz)).2.1 ℓ hℓ).1)).sub contDiffAt_const)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy => by simp [hy])
  have hV : ContDiff ℝ ∞ V := contDiff_const.prodMk (ContDiff.sum fun ℓ hℓ =>
    ((hcoef ℓ hℓ).comp contDiff_fst).mul ((hβ ℓ).comp contDiff_snd))
  set C := tsupport σ ×ˢ ⋃ ℓ ∈ T, tsupport (β ℓ)
  have hC : IsCompact C := hσc.isCompact.prod (T.isCompact_biUnion fun ℓ _ => (hβc ℓ).isCompact)
  have hCsub : C ⊆ ball z₀ r ×ˢ Ioo 0 b := by
    rintro p ⟨hp1, hp2⟩
    obtain ⟨ℓ, hℓ, hp⟩ := mem_iUnion₂.1 hp2
    refine ⟨(hdisc _ (hσs hp1)).1, ?_⟩
    obtain ⟨h1, h2, -⟩ := hwin ℓ hℓ
    have hd := abs_lt.1 (Real.dist_eq p.2 ℓ ▸ mem_ball.1 (hβs ℓ hp))
    exact ⟨by linarith, by linarith⟩
  have hVC : ∀ p, V p ≠ 0 → p ∈ C := fun p hp => by
    obtain ⟨ℓ, hℓ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun h => hp (Prod.ext rfl h) : ∑ ℓ ∈ T, σ p.1 * (gℓ ℓ p.1 - ℓ) * β ℓ p.2 ≠ 0)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    exact ⟨subset_tsupport _ (mem_support.2 (mul_ne_zero_iff.1 h1).1),
      mem_iUnion₂.2 ⟨ℓ, hℓ, subset_tsupport _ (mem_support.2 h2)⟩⟩
  have hts : tsupport V ⊆ C := closure_minimal hVC hC.isClosed
  obtain ⟨g, hgsm, hgzero, -, hgd, hgfix, hguniq⟩ :=
    exists_fieldFlow hV (HasCompactSupport.of_support_subset_isCompact hC hVC)
  have hfst : ∀ s p, (g s p).1 = p.1 := fun s p => by
    have hd : ∀ u, HasDerivAt (fun u => (g u p).1) 0 u := fun u =>
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := g u p)).comp_hasDerivAt u (hgd p u)).congr_deriv rfl
    simpa [hgzero] using is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) s 0
  have hfix : ∀ s, ∀ p ∉ C, g s p = p := fun s p hp => hgfix s p fun h => hp (hts h)
  refine ⟨T, min r (e / 3), C, g, fun ℓ hℓ => hTI ℓ hℓ, lt_min hr (by linarith),
    min_le_left _ _, hC, hCsub, hgsm.continuous, hgzero, hfix, hfst, fun z hz t ht => ?_⟩
  have hze : dist z z₀ ≤ e / 3 := (mem_closedBall.1 hz).trans (min_le_right _ _)
  obtain ⟨-, hwz, honly⟩ := hdisc z (mem_ball.2 (by linarith))
  have hmove : ∀ ℓ ∈ T, g 1 (z, ℓ) = (z, gℓ ℓ z) := fun ℓ hℓ => by
    have h := hguniq (fun u => (z, ℓ + u * (gℓ ℓ z - ℓ))) 1 zero_le_one fun u hu => by
      refine ((hasDerivAt_const u z).prodMk
        (((hasDerivAt_id' u).mul_const (gℓ ℓ z - ℓ)).const_add ℓ)).congr_deriv
          (Prod.ext rfl (Eq.symm ?_))
      have hin : |ℓ + u * (gℓ ℓ z - ℓ) - ℓ| ≤ w / 2 := by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (hwz ℓ hℓ).2.le
      change ∑ k ∈ T, σ z * (gℓ k z - k) * β k (ℓ + u * (gℓ ℓ z - ℓ)) = 1 * (gℓ ℓ z - ℓ)
      rw [Finset.sum_eq_single ℓ (fun k hk hkℓ => ?_) (fun h => absurd hℓ h),
        hσ1.self_of_nhdsSet z (mem_closedBall.2 (by linarith)),
        (hβ1 ℓ).self_of_nhdsSet _ (mem_closedBall.2 (by rwa [Real.dist_eq])), mul_one, one_mul]
      refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h => ?_)
      have h1 := Real.dist_eq (ℓ + u * (gℓ ℓ z - ℓ)) k ▸ mem_ball.1 (hβs k h)
      have h2 := (hwin ℓ hℓ).2.2.2 k hk hkℓ
      have h3 : |k - ℓ| ≤ |ℓ + u * (gℓ ℓ z - ℓ) - k| + |ℓ + u * (gℓ ℓ z - ℓ) - ℓ| :=
        (abs_sub_le k (ℓ + u * (gℓ ℓ z - ℓ)) ℓ).trans_eq (by rw [abs_sub_comm k])
      linarith
    simpa using h
  refine ⟨fun hmem => ?_, fun hℓ => ?_⟩
  · obtain ⟨t', ht'⟩ : ∃ t', g 1 (z, t) = (z, t') :=
      ⟨(g 1 (z, t)).2, Prod.ext (hfst 1 (z, t)) rfl⟩
    have htI : t' ∈ Icc 0 η := by
      by_cases hc : g 1 (z, t) = (z, t)
      · rwa [show t' = t from (Prod.ext_iff.1 (ht'.symm.trans hc)).2]
      · have hC' : g 1 (z, t) ∈ C := by
          by_contra h
          exact hc ((g 1).injective (hfix 1 _ h))
        rw [ht'] at hC'
        exact ⟨(hCsub hC').2.1.le, (hCsub hC').2.2.le.trans hbη⟩
    rw [ht'] at hmem
    obtain ⟨ℓ, hℓ, hd⟩ := honly t' htI hmem
    have hgt : t' = gℓ ℓ z := (hg ℓ (hT.1 hℓ) z (hwz ℓ hℓ).1 t'
      (mem_ball.2 (by rw [Real.dist_eq]; linarith [(hwin ℓ hℓ).2.2.1]))).1 hmem
    rw [hgt, ← hmove ℓ hℓ] at ht'
    have htℓ : t = ℓ := congrArg Prod.snd ((g 1).injective ht')
    rwa [htℓ]
  · rw [hmove t hℓ]
    exact (hg t (hT.1 hℓ) z (hwz t hℓ).1 _ (mem_ball.2 (by
      rw [Real.dist_eq]; linarith [(hwz t hℓ).2, (hwin t hℓ).2.2.1]))).2 rfl

end Canon
