/-
The multiplicities of a functional that vanishes on the differentials of one-forms without periods.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Axes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Primitive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Quadrants
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Region

/-!
# The multiplicities of a functional

A functional on two-forms that vanishes on the differentials of the one-forms without periods along
the curves of a Heegaard diagram has a multiplicity in every region.

* `SeibergWitten.HeegaardPlug.exists_isMultiple_nhds`: the multiplicity at a point off the curves.
* `SeibergWitten.HeegaardPlug.exists_balanced_nhds`: the corner condition.
-/

open Filter Set Topology Metric FloerAnalysis.CPT HeegaardFloer Complex Manifold3
open FurtherProofs.TautFoliation (arcIntegral)
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {L J : (S → ℝ) →ₗ[ℝ] ℝ} {c : OpenPartialHomeomorph S ℂ} {Γ : Set (Circle → S)}

/-- Off the curves and the disc the functional is locally a multiple of the integral. -/
theorem exists_isMultiple_nhds
    (hΓ : ∀ γ ∈ Γ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (hL : ∀ t lam, IsPrimitive Γ c t lam → L (curl lam) = 0)
    (hJ0 : ∀ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam → J (curl lam) = 0)
    (hJ : ∀ c, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c)
    {p : S} {U : Set S} (hU : U ∈ 𝓝 p) (hUc : Disjoint U (c.symm '' closedBall 0 2))
    (hUΓ : ∀ γ ∈ Γ, Disjoint U (range γ)) : ∃ r, ∃ N ∈ 𝓝 p, IsMultiple L J N r := by
  set e := chartAt ℂ p
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (e.open_target.mem_nhds (e.map_source hps))
      ((e.continuousAt_symm (e.map_source hps)).preimage_mem_nhds (by rwa [e.left_inv hps])))
  set x := (e p).re
  set y := (e p).im
  have hQ : Icc (x - δ / 4) (x + δ / 4) ×ℂ Icc (y - δ / 4) (y + δ / 4) ⊆ ball (e p) δ := by
    intro w hw
    rw [mem_ball_iff_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(w - e p).re| ≤ δ / 4 := by
      rw [sub_re, abs_le]
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have h2 : |(w - e p).im| ≤ δ / 4 := by
      rw [sub_im, abs_le]
      exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    linarith
  have hQc : IsCompact (Icc (x - δ / 4) (x + δ / 4) ×ℂ Icc (y - δ / 4) (y + δ / 4)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hQt := hQ.trans (hsub.trans inter_subset_left)
  have hQU : e.symm '' (Icc (x - δ / 4) (x + δ / 4) ×ℂ Icc (y - δ / 4) (y + δ / 4)) ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub (hQ hw)).2
  have hper : ∀ M : ℂ → ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ M →
      (∀ w ∉ Icc (x - δ / 4) (x + δ / 4) ×ℂ Icc (y - δ / 4) (y + δ / 4), M w = 0) → ∀ γ ∈ Γ,
        arcIntegral γ (toForm (localForm e M)) 0 (2 * π) = 0 := by
    refine fun M hM hM0 γ hγ => arcIntegral_localForm_eq_zero (P := 0) (l := 0) he (hΓ γ hγ) hQc hQt
      hM hM0 (differentiable_const (0 : ℝ)) (fun _ _ => rfl) fun q hq hqγ => ⟨rfl, fun v _ => ?_⟩
    rw [hM0 _ fun h => disjoint_left.1 (hUΓ γ hγ) (hQU ⟨_, h, e.left_inv hq⟩) hqγ]
    simp
  obtain ⟨r, hr⟩ := exists_isMultiple hJ0 hJ he (L := L) (by linarith : x - δ / 4 < x + δ / 4)
    (by linarith : y - δ / 4 < y + δ / 4) hQt fun M hM hM0 =>
      hL 0 _ (isPrimitive_localForm he hQc hQt hM hM0 (hUc.mono_left hQU) (hper M hM hM0))
  refine ⟨r, _, inter_mem (e.open_source.mem_nhds hps) ((e.continuousAt hps).preimage_mem_nhds ?_),
    hr⟩
  exact mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
    (⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ :
      e p ∈ Ioo (x - δ / 4) (x + δ / 4) ×ℂ Ioo (y - δ / 4) (y + δ / 4))) fun z hz =>
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

variable {d : ℕ} {α β : Fin d → Circle → S}

/-- At a point of the curves the four multiplicities are balanced, and if they vanish the
functional vanishes near the point. -/
theorem exists_balanced_nhds (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β)
    (hαs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ))
    (hβs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β k (Circle.exp θ))
    (hL : ∀ t lam, IsPrimitive (range α ∪ range β) c t lam → L (curl lam) = 0)
    (hJ0 : ∀ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam → J (curl lam) = 0)
    (hJ : ∀ c, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c)
    {p : S} (hp : p ∈ circleSet α ∪ circleSet β) (hpc : (c.symm '' closedBall 0 2)ᶜ ∈ 𝓝 p)
    {m : S → ℝ} (hm : ∀ q ∉ circleSet α ∪ circleSet β, ∃ N ∈ 𝓝 q, IsMultiple L J N (m q)) :
    (p ∈ circleSet α ∩ circleSet β →
      ∃ Ψ, p ∈ Ψ.source ∧ IsBalancedAt (circleSet α) (circleSet β) m Ψ) ∧
    ((∀ q ∉ circleSet α ∪ circleSet β, m q = 0) →
      ∃ k, IsSmoothDensity k ∧ (∀ q, 0 ≤ k q) ∧ 0 < k p ∧ L k = 0) := by
  obtain ⟨Ψ, hΨ, hsub, hax, hcross⟩ := exists_axes hα hβ hαβ hαs hβs hp hpc
  have hΨm : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S :=
    Ψ.mem_maximalAtlas_of_contMDiffOn hΨ.contMDiffOn hΨ.contMDiffOn_symm
  have hQc : IsCompact (Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hQt : Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8) ⊆ Ψ.target := fun w hw => by
    rw [hΨ.target_eq, mem_ball_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |w.re| ≤ 3 / 8 := abs_le.2 ⟨by linarith [hw.1.1], hw.1.2⟩
    have h2 : |w.im| ≤ 3 / 8 := abs_le.2 ⟨by linarith [hw.2.1], hw.2.2⟩
    linarith
  have hΓ : ∀ γ ∈ range α ∪ range β,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ) := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hα.contMDiff k
    · exact hβ.contMDiff k
  have hd : Disjoint (Ψ.symm '' (Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8)))
      (c.symm '' closedBall 0 2) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ h
    exact hsub (Ψ.map_target (hQt hw)) h
  have hper : ∀ (M : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ → ℝ), ContDiff ℝ ∞ M → ContDiff ℝ ∞ P →
      (∀ w ∉ Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8), M w = 0) →
      (∀ w ∉ Icc (-3 / 8 : ℝ) (3 / 8) ×ℂ Icc (-3 / 8 : ℝ) (3 / 8), P w = 0) →
      (∀ w, w.im = 0 → M w 1 = 0) → (∀ w, w.re = 0 → M w I = fderiv ℝ P w I) →
        ∀ γ ∈ range α ∪ range β, arcIntegral γ (toForm (localForm Ψ M)) 0 (2 * π) = 0 := by
    intro M P hM hP hM0 hP0 hM1 hMI γ hγ
    rcases hax γ hγ with h | h
    · refine arcIntegral_localForm_eq_zero (P := 0) (l := imCLM) hΨm (hΓ γ hγ) hQc hQt hM hM0
        (differentiable_const (0 : ℝ)) (fun _ _ => rfl) fun q hq hqγ => ⟨h q hq hqγ, fun v hv => ?_⟩
      have hv' : v.im = 0 := hv
      rw [apply_eq_re_im (M (Ψ q)) v, hM1 _ (h q hq hqγ), hv']
      simp
    · refine arcIntegral_localForm_eq_zero (P := P) (l := reCLM) hΨm (hΓ γ hγ) hQc hQt hM hM0
        (hP.differentiable (by simp)) hP0 fun q hq hqγ => ⟨h q hq hqγ, fun v hv => ?_⟩
      have hv' : v.re = 0 := hv
      rw [apply_eq_re_im (M (Ψ q)) v, apply_eq_re_im (fderiv ℝ P (Ψ q)) v, hMI _ (h q hq hqγ), hv']
      simp
  obtain ⟨r, hr, hsum, hzero⟩ := exists_quadrants hJ0 hJ hΨm (L := L) rfl hQt
    (fun x hx => (hΨ.det_mfderiv_pos hx).trans_eq (planeDet_eq_det _).symm)
    fun M P hM hP hM0 hP0 hM1 hMI => hL 0 _ (isPrimitive_localForm hΨm hQc hQt hM hM0 hd
      (hper M P hM hP hM0 hP0 hM1 hMI))
  have hoff : ∀ x ∈ Ψ.source, (Ψ x).re ≠ 0 → (Ψ x).im ≠ 0 → x ∉ circleSet α ∪ circleSet β := by
    rintro x hx hre him (h | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (hax _ (.inl ⟨k, rfl⟩)).elim (fun h => him (h x hx hk)) fun h => hre (h x hx hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (hax _ (.inr ⟨k, rfl⟩)).elim (fun h => him (h x hx hk)) fun h => hre (h x hx hk)
  have hval : ∀ (i j : Bool) (s t : ℝ), s ≠ 0 → t ≠ 0 → side i ∈ 𝓝 s → side j ∈ 𝓝 t →
      Ψ.symm ⟨s, t⟩ ∉ circleSet α ∪ circleSet β ∧ m (Ψ.symm ⟨s, t⟩) = r i j := by
    intro i j s t hs ht hi hj
    have hw : (⟨s, t⟩ : ℂ) ∈ Ψ.target :=
      hQt ⟨side_subset i (mem_of_mem_nhds hi), side_subset j (mem_of_mem_nhds hj)⟩
    have hws := Ψ.map_target hw
    have h1 : Ψ.symm ⟨s, t⟩ ∉ circleSet α ∪ circleSet β :=
      hoff _ hws (by rwa [Ψ.right_inv hw]) (by rwa [Ψ.right_inv hw])
    obtain ⟨N, hN, hmN⟩ := hm _ h1
    refine ⟨h1, hmN.eq hJ (hr i j) hN (inter_mem (Ψ.open_source.mem_nhds hws)
      ((Ψ.continuousAt hws).preimage_mem_nhds ?_))⟩
    rw [Ψ.right_inv hw]
    exact inter_mem (continuous_re.continuousAt.preimage_mem_nhds hi)
      (continuous_im.continuousAt.preimage_mem_nhds hj)
  have hp1 : side true ∈ 𝓝 (1 / 4 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hn1 : side false ∈ 𝓝 (-1 / 4 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have v1 := hval _ _ _ _ (by norm_num) (by norm_num) hp1 hp1
  have v2 := hval _ _ _ _ (by norm_num) (by norm_num) hp1 hn1
  have v3 := hval _ _ _ _ (by norm_num) (by norm_num) hn1 hp1
  have v4 := hval _ _ _ _ (by norm_num) (by norm_num) hn1 hn1
  refine ⟨fun h => ⟨Ψ, hΨ.mem_source, hΨ.target_eq, hcross h, ?_⟩, fun h => ?_⟩
  · rw [v1.2, v2.2, v3.2, v4.2, hsum]
  · obtain ⟨k, hk, hk0, hkp, hLk⟩ := hzero (by
      rintro (_ | _) (_ | _)
      · rw [← v4.2, h _ v4.1]
      · rw [← v3.2, h _ v3.1]
      · rw [← v2.2, h _ v2.1]
      · rw [← v1.2, h _ v1.1])
    rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source] at hkp
    exact ⟨k, hk, hk0, hkp, hLk⟩

end SeibergWitten.HeegaardPlug
