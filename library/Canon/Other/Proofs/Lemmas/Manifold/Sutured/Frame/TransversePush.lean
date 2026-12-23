import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse

/-!
# A small push off tangency

Where the tangencies of two regular levels lie in an open set, the flow of a field supported there
along which the second function rises at unit speed makes the levels transversal at arbitrarily
small times: near the tangencies these are the regular values of the second function on the level
of the first, elsewhere transversality persists.

## Main results

* `Canon.Sutured.exists_transverse_push`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Where the differential of one map of a smooth family is onto, so is that of its neighbours. -/
private theorem eventually_surjective_mfderiv_family {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : ℝ × N → V}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ F) {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => F (0, y)) x)) :
    ∀ᶠ p : ℝ × N in 𝓝 (0, x),
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y => F (p.1, y)) p.2) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  set H : ℝ × EuclideanSpace ℝ (Fin 3) → V := fun p => F (p.1, e.symm p.2)
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ e.target) := by
    have h : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ H (univ ×ˢ e.target) :=
      hF.comp_contMDiffOn (contMDiffOn_fst.prodMk
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).comp
          contMDiffOn_snd fun p hp => hp.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  set L := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  have hopen : IsOpen (univ ×ˢ e.target : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :=
    isOpen_univ.prod e.open_target
  have hs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun y => F (t, y) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : ∀ (t : ℝ), ∀ y ∈ e.source,
      fderiv ℝ ((fun z => F (t, z)) ∘ e.symm) (e y) = (fderiv ℝ H (t, e y)).comp L := fun t y hy =>
    (((hH.contDiffAt (hopen.mem_nhds ⟨mem_univ t, e.map_source hy⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp (e y) (hasFDerivAt_prodMk_right t (e y))).fderiv
  have h0 := (surjective_mfderiv_iff x hxe ((hs 0).mdifferentiableAt (by simp))).1 hx
  rw [hd 0 x hxe] at h0
  have hc : ContinuousAt (fun p : ℝ × N => (fderiv ℝ H (p.1, e p.2)).comp L) (0, x) := by
    refine ContinuousAt.clm_comp ?_ continuousAt_const
    exact ((hH.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
      (hopen.mem_nhds ⟨mem_univ _, e.map_source hxe⟩)).comp_of_eq
        (continuousAt_fst.prodMk ((e.continuousAt hxe).comp continuousAt_snd)) rfl
  filter_upwards [hc.eventually_mem ((isOpen_setOf_surjective
      (X := EuclideanSpace ℝ (Fin 3)) (V := V)).mem_nhds h0),
    continuousAt_snd.eventually_mem (e.open_source.mem_nhds hxe)] with p hp hpe
  refine (surjective_mfderiv_iff x hpe ((hs p.1).mdifferentiableAt (by simp))).2 ?_
  rw [hd p.1 p.2 hpe]
  exact hp

variable [T2Space N] [SigmaCompactSpace N]

/-- **A small push off tangency.** If the tangencies on a compact set of the regular levels of two
functions lie in an open set, a family of diffeomorphisms that starts at the identity and moves
only a compact part of it makes the levels transversal at arbitrarily small times. -/
theorem exists_transverse_push {f g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {K W : Set N} (hK : IsCompact K) (hW : IsOpen W)
    (hbad : ∀ x ∈ K, f x = 0 → g x = 0 →
      ¬ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) →
        x ∈ W ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ (e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (L : Set N), IsCompact L ∧ L ⊆ W ∧
      (∀ t, ∀ x ∉ L, e t x = x) ∧ (Continuous fun p : ℝ × N => e p.1 p.2) ∧ (∀ x, e 0 x = x) ∧
      ∀ ε > (0 : ℝ), ∃ t, |t| < ε ∧ ∀ x ∈ K, f x = 0 → g (e t x) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g (e t y))) x) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set S := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx =>
    eventually_surjective_mfderiv (hf.prodMk_space hg) hx
  set C := K ∩ f ⁻¹' {0} ∩ g ⁻¹' {0} ∩ Sᶜ
  have hC : IsCompact C := ((hK.inter_right (isClosed_singleton.preimage hf.continuous)).inter_right
    (isClosed_singleton.preimage hg.continuous)).inter_right hS.isClosed_compl
  have hCW : ∀ x ∈ C, x ∈ W ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 :=
    fun x hx => hbad x hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
  obtain ⟨X, -, V, -, hX, -, -, hV, hCV, hXg, -⟩ := exists_constrained_field (ι := Empty)
    (σ := fun i => i.elim) (Z := fun i => i.elim) hg (fun i => i.elim) hC (fun i => i.elim)
    fun x hx c v => by
      obtain ⟨w, hw⟩ := exists_mfderiv_single (hCW x hx).2.2 c
      exact ⟨w, hw, fun i => i.elim⟩
  -- where the first function is regular
  set R := interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0}
  have hCR : C ⊆ R := fun x hx => mem_interior_iff_mem_nhds.2 <|
    (eventually_surjective_mfderiv hf (surjective_mfderiv_of_ne_zero (hCW x hx).2.1)).mono
      fun y hy h => by
        obtain ⟨w, hw⟩ := hy (1 : ℝ)
        rw [h] at hw
        exact one_ne_zero (α := ℝ) hw.symm
  obtain ⟨L, hLc, hCL, hLW⟩ := exists_compact_between hC ((hW.inter hV).inter isOpen_interior)
    fun x hx => ⟨⟨(hCW x hx).1, hCV hx⟩, hCR hx⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    isOpen_interior.isClosed_compl hC.isClosed (disjoint_left.2 fun x hx hx' => hx (hCL hx'))
  obtain ⟨V₁, hV₁, hCV₁, hV₁χ⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  set V' := V₁ ∩ interior L
  have hV' : IsOpen V' := hV₁.inter isOpen_interior
  obtain ⟨C', hC', hCC', hC'V⟩ := exists_compact_between hC hV' fun x hx => ⟨hCV₁ hx, hCL hx⟩
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => χ y • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N) :=
    χ.contMDiff.smul_section hX
  have hY0 : ∀ y ∉ L, Y y = 0 := fun y hy => by
    simp only [Y, hχ0.self_of_nhdsSet y fun h => hy (interior_subset h)]
    exact zero_smul ℝ _
  have hYg : ∀ y ∈ V', mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y (Y y) = (1 : ℝ) := fun y hy => by
    simp only [Y, hV₁χ y hy.1, one_smul]
    exact hXg y (hLW (interior_subset hy.2)).1.2
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hLc hY0
  have hsm := contMDiff_flow_of_eq_zero hY h0 hint hLc hY0
  have hst : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) := fun t =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  let e : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hst t
      contMDiff_invFun := hst (-t) }
  have hfix : ∀ t, ∀ x ∉ L, Φ t x = x := fun t x hx => congrFun
    (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hY.of_le (by simp)) (hint x)
      (isMIntegralCurve_const (hY0 x hx)) (h0 x)) t
  refine ⟨e, L, hLc, hLW.trans fun x hx => hx.1.1, hfix, hsm.continuous, h0, fun ε hε => ?_⟩
  -- small times keep the neighbourhood of the tangencies
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ C', Φ s x ∈ V' :=
    hC'.eventually_forall_of_forall_eventually fun x hx =>
      hsm.continuous.continuousAt.eventually_mem (hV'.mem_nhds (by rw [h0]; exact hC'V hx))
  -- elsewhere the levels stay transversal
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K \ interior C', f x = 0 → g (Φ t x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g (Φ t y))) x) := by
    refine (hK.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx => ?_
    have hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × N => (f p.2, g (Φ p.1 p.2)) := (hf.comp contMDiff_snd).prodMk_space
      (hg.comp hsm)
    by_cases h : f x = 0 ∧ g x = 0
    · have hxS : x ∈ S := by
        by_contra hxS
        exact hx.2 (hCC' ⟨⟨⟨hx.1, h.1⟩, h.2⟩, hxS⟩)
      refine (eventually_surjective_mfderiv_family hF ?_).mono fun p hp _ _ => hp
      rw [show (fun y => (f y, g (Φ 0 y))) = fun y => (f y, g y) from funext fun y => by rw [h0]]
      exact hxS
    · have hne : (f x, g (Φ 0 x)) ≠ (0, 0) := fun e => h (by simpa [h0] using e)
      filter_upwards [hF.continuous.continuousAt.eventually_ne (x := ((0 : ℝ), x)) hne]
        with p hp hpf hpg
      exact absurd (by rw [hpf, hpg]) hp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨c, ⟨hc, hcr⟩, hreg⟩ := exists_small_regularValue isOpen_interior hf
    (fun x (hx : x ∈ R) _ => interior_subset (s := {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0}) hx) hg
    (lt_min hε hr)
  obtain ⟨hcε, hcr⟩ := lt_min_iff.1 hcr
  have hdist : ∀ s ∈ Icc (-c) c, dist s 0 < r := fun s hs => by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hs).trans_lt hcr
  refine ⟨-c, by rwa [abs_neg, abs_of_pos hc], fun x hx hfx hgx => ?_⟩
  change g (Φ (-c) x) = 0 at hgx
  by_cases hxC : x ∈ interior C'
  swap
  · exact (hball (hdist (-c) ⟨le_rfl, by linarith⟩)).2 x ⟨hx, hxC⟩ hfx hgx
  have hlin : ∀ y ∈ interior C', g (Φ (-c) y) = g y + -c := fun y hy => by
    have h := map_curve_eq_add_smul (v := (1 : ℝ)) (a := -c) (b := c) (t₀ := 0) (hint y)
      hg.continuous hV' (fun z hz => ⟨hg.mdifferentiableAt (by simp), hYg z hz⟩)
      ⟨by linarith, hc.le⟩ (fun s hs _ => (hball (hdist s hs)).1 y (interior_subset hy))
      (-c) ⟨le_rfl, by linarith⟩
    simpa [h0] using h
  have hgc : g x = c := by linarith [hlin x hxC]
  have hs := hreg x (hLW (interior_subset (hC'V (interior_subset hxC)).2)).2 hfx hgc
  have hev : (fun y => (f y, g (Φ (-c) y))) =ᶠ[𝓝 x]
      (fun p : ℝ × ℝ => p + (0, -c)) ∘ fun y => (f y, g y) :=
    eventually_of_mem (isOpen_interior.mem_nhds hxC) fun y hy => Prod.ext (by simp)
      (by simp [hlin y hy])
  show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g (Φ (-c) y))) x)
  have hd : HasFDerivAt (fun p : ℝ × ℝ => p + ((0 : ℝ), -c))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (f x, g x) := (hasFDerivAt_id _).add_const _
  have hcomp := hd.hasMFDerivAt.comp x
    ((hf.prodMk_space hg).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  rw [hev.mfderiv_eq, hcomp.mfderiv]
  exact hs

end Canon.Sutured

end
