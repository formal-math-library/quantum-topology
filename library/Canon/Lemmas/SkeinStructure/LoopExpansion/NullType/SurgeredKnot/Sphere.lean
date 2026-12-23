/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.IsPass
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Subdivide
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Skein.SphereProjection

/-!
# Isotopies of knots of the sphere across cores of tubes

A function of knots of the 3-sphere invariant under isotopy off the cores of open solid tori and
under turns round them takes the same value on isotopic knots off the cores.  A point of the
sphere missed by the isotopy and by the cores is sent to the pole.

## Main results

* `SkeinStructure.NullType.eq_of_isotopicB_tubes`: the invariance.
-/

open Set Metric Real Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

/-- A point of the sphere off an isotopy and off the cores is, for some chart of its complement,
the only point missed. -/
theorem exists_stereographic_chart {ι : Type*} [Finite ι]
    {ν : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν x) (univ ×ˢ ball (0 : ℂ) 1))
    {F : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hF : Knot.Link.IsSmoothFamily F) :
    ∃ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (π₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧
      (∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) ψ x)) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ π₀ {p}ᶜ ∧
      (∀ y, y ≠ p → ψ (π₀ y) = y) ∧ (∀ u t, F u 0 t ≠ p) ∧ ∀ x t, ν x (t, 0) ≠ p := by
  have : Countable ι := Finite.to_countable
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp1, -, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun (i : Option ι) (z : ℝ × ℝ) => i.elim
      ((F z.1 0 z.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
      fun x => (ν x (z.2, 0) : EuclideanSpace ℝ (Fin 4)))
    (fun i => by
      cases i with
      | none => exact (hF.contDiff_coe_sphere 0).of_le (by simp)
      | some x =>
        refine ContDiff.of_le ?_ (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
        have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => ν x (t, 0) :=
          (hν x).comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff
            fun t => ⟨trivial, mem_ball_self one_pos⟩
        exact (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp h1)).comp contDiff_snd)
    (by simp [Module.finrank_prod])
    (x := EuclideanSpace.single 3 1) (by simp) one_pos
  set p' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨p, mem_sphere_zero_iff_norm.2 hp1⟩
  obtain ⟨R, -, hR1, -⟩ := Skein.exists_rotation_path_pole p'
  set A := R 1
  have hAp : Manifold.sphereEquiv A p' = Knot.spherePole := Subtype.ext hR1
  have hne : ∀ y, y ≠ p' → Manifold.sphereEquiv A y ≠ Knot.spherePole := fun y hy h =>
    hy ((Manifold.sphereEquiv A).injective (h.trans hAp.symm))
  refine ⟨p', fun x => (Manifold.sphereEquiv A).symm (Knot.stereoInv x),
    fun y => Knot.stereoProj (Manifold.sphereEquiv A y), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((Manifold.contMDiff_sphereEquiv A.symm).of_le le_top).comp Knot.contMDiff_stereoInv
  · exact (Manifold.sphereEquiv A).symm.injective.comp Knot.stereoInv_injective
  · intro x
    rw [show (fun x => (Manifold.sphereEquiv A).symm (Knot.stereoInv x)) =
      Manifold.sphereEquiv A.symm ∘ Knot.stereoInv from rfl, mfderiv_comp x
      (((Manifold.contMDiff_sphereEquiv A.symm).of_le le_top :
        ContMDiff (𝓡 3) (𝓡 3) ∞ _).mdifferentiableAt (by simp))
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))]
    exact (Knot.Link.injective_mfderiv_sphereEquiv A.symm _).comp
      (Knot.mfderiv_stereoInv_injective x)
  · exact Knot.contMDiffOn_stereoProj_coe.comp
      ((Manifold.contMDiff_sphereEquiv A).of_le le_top).contMDiffOn fun y hy => hne y hy
  · intro y hy
    simp only [Knot.stereoInv_stereoProj_of_ne_spherePole (hne y hy), Equiv.symm_apply_apply]
  · intro u t h
    exact hp none ⟨(u, t), congrArg Subtype.val h⟩
  · intro x t h
    exact hp (some x) ⟨(0, t), congrArg Subtype.val h⟩

/-- **Isotopies across cores.** A function of knots of the 3-sphere invariant under isotopy off
the cores of open solid tori and under turns round them takes the same value on isotopic knots
off the cores. -/
theorem eq_of_isotopicB_tubes {ι α : Type*} [Finite ι]
    {ν : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hν : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (ν x) (univ ×ˢ ball (0 : ℂ) 1))
    (hbij : ∀ x, ∀ p ∈ univ ×ˢ ball (0 : ℂ) 1,
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ν x) p))
    (heq : ∀ x x', ∀ p ∈ univ ×ˢ ball (0 : ℂ) 1, ∀ p' ∈ univ ×ˢ ball (0 : ℂ) 1,
      ν x p = ν x' p' ↔ x = x' ∧ p.2 = p'.2 ∧
        Complex.exp ((p.1 : ℂ) * Complex.I) = Complex.exp ((p'.1 : ℂ) * Complex.I))
    {Φ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → α}
    (hiso : ∀ K K', IsotopicOff ν K K' → Φ K = Φ K')
    (hturn : ∀ K K', IsOffCores ν K → IsOffCores ν K' → IsTurn ν (K 0) (K' 0) → Φ K = Φ K')
    {K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₀ : IsOffCores ν K₀) (h₁ : IsOffCores ν K₁)
    (h : K₀.IsotopicB K₁) : Φ K₀ = Φ K₁ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨p, ψ, π₀, hψ, hψinj, hψd, hπ₀, hψπ, hFp, hcp⟩ := exists_stereographic_chart hν hF
  -- thinner tubes avoiding the point
  have hthin : ∀ x, ∀ᶠ v in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * π), ν x (s, v) ≠ p := by
    intro x
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : ContinuousAt (fun z : ℂ × ℝ => ν x (z.2, z.1)) (0, s) :=
      ContinuousAt.comp (g := ν x) (f := fun z : ℂ × ℝ => (z.2, z.1))
        ((hν x).continuousOn.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          (⟨trivial, mem_ball_self one_pos⟩ : (s, (0 : ℂ)) ∈ univ ×ˢ ball (0 : ℂ) 1)))
        (continuous_snd.prodMk continuous_fst).continuousAt
    exact hc.eventually_ne (hcp x s)
  obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hthin)
  set ρ := min ρ' 1
  have hρ : 0 < ρ := lt_min hρ' one_pos
  have hscale : ∀ z ∈ univ ×ˢ ball (0 : ℂ) 1,
      ((z : ℝ × ℂ).1, ρ • z.2) ∈ univ ×ˢ ball (0 : ℂ) 1 := by
    rintro ⟨s, v⟩ ⟨-, hv⟩
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg v, min_le_right ρ' 1]
  have hnep : ∀ x, ∀ z ∈ univ ×ˢ ball (0 : ℂ) 1, ν x ((z : ℝ × ℂ).1, ρ • z.2) ≠ p := by
    rintro x ⟨s, v⟩ hz
    have hs := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    have h1 : ν x (toIcoMod Real.two_pi_pos 0 s, ρ • v) = ν x (s, ρ • v) := by
      refine (heq x x (toIcoMod Real.two_pi_pos 0 s, ρ • v)
        (hscale (toIcoMod Real.two_pi_pos 0 s, v) ⟨trivial, hz.2⟩) (s, ρ • v) (hscale _ hz)).2
          ⟨rfl, rfl, ?_⟩
      rw [Complex.exp_eq_exp_iff_exists_int, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      exact ⟨-toIcoDiv Real.two_pi_pos 0 s, by push_cast; ring⟩
    rw [← h1]
    refine hρ'sub _ ?_ x _ ⟨hs.1, by linarith [hs.2]⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg v, mem_ball_zero_iff.1 hz.2, min_le_left ρ' 1]
  set μ : ι → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3)) := fun x z => π₀ (ν x (z.1, ρ • z.2))
  have hψμ : ∀ x, ∀ z ∈ univ ×ˢ ball (0 : ℂ) 1, ψ (μ x z) = ν x ((z : ℝ × ℂ).1, ρ • z.2) :=
    fun x z hz => hψπ _ (hnep x z hz)
  have hscaleC : ContDiff ℝ ∞ fun z : ℝ × ℂ => (z.1, ρ • z.2) :=
    contDiff_fst.prodMk (contDiff_snd.const_smul ρ)
  have hμc : ∀ x, ContDiffOn ℝ ∞ (μ x) (univ ×ˢ ball (0 : ℂ) 1) := fun x =>
    contMDiffOn_iff_contDiffOn.1
      (hπ₀.comp ((hν x).comp hscaleC.contMDiff.contMDiffOn hscale) (hnep x))
  have hμtubes : IsOpenTubes μ := by
    refine ⟨‹_›, hμc, fun x z hz => ?_, fun x x' z hz z' hz' => ?_⟩
    · have hμd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (μ x) z :=
        mdifferentiableAt_iff_differentiableAt.2 (((hμc x).contDiffAt
          ((isOpen_univ.prod isOpen_ball).mem_nhds hz)).differentiableAt (by simp))
      have hνd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ν x) (z.1, ρ • z.2) :=
        ((hν x).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          (hscale z hz))).mdifferentiableAt (by simp)
      have he : (ψ ∘ μ x) =ᶠ[𝓝 z] (ν x ∘ fun z : ℝ × ℂ => (z.1, ρ • z.2)) :=
        Filter.mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds hz) (hψμ x)
      have hc1 := mfderiv_comp z (hψ.mdifferentiableAt (by simp)) hμd
      rw [he.mfderiv_eq, mfderiv_comp z hνd
        (hscaleC.contMDiff.mdifferentiableAt (by simp))] at hc1
      have hsd : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
          (fun z : ℝ × ℂ => (z.1, ρ • z.2)) z) := by
        have hfd : Injective (fderiv ℝ (fun z : ℝ × ℂ => (z.1, ρ • z.2)) z) := by
          have h : HasFDerivAt (fun z : ℝ × ℂ => (z.1, ρ • z.2))
              ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ρ • ContinuousLinearMap.snd ℝ ℝ ℂ)) z :=
            ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ρ • ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
          rw [h.fderiv]
          intro a b hab
          exact Prod.ext (by simpa using congrArg Prod.fst hab)
            (smul_right_injective ℂ hρ.ne' (by simpa using congrArg Prod.snd hab))
        rw [mfderiv_eq_fderiv]
        exact hfd
      intro a b hab
      have hcomp := (hbij x _ (hscale z hz)).1.comp hsd
      apply hcomp
      have ha := DFunLike.congr_fun hc1 a
      have hb := DFunLike.congr_fun hc1 b
      have hab' : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (μ x) z a = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (μ x) z b := by
        rw [mfderiv_eq_fderiv]
        exact hab
      exact ha.trans ((congrArg _ hab').trans hb.symm)
    · rw [← hψinj.eq_iff, hψμ x z hz, hψμ x' z' hz',
        heq x x' _ (hscale z hz) _ (hscale z' hz'), (smul_right_injective ℂ hρ.ne').eq_iff]
  -- the function on the knots of space
  set F' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → α :=
    fun L => Φ (L.map ψ hψ hψinj hψd)
  have hcore : ∀ x t, ψ (μ x (t, 0)) = ν x (t, 0) := fun x t => by
    rw [hψμ x (t, 0) ⟨trivial, mem_ball_self one_pos⟩, smul_zero]
  have hoff : ∀ y, y ∉ Clasper.GraphClasper.tubeCores μ →
      ψ y ∉ Clasper.GraphClasper.tubeCores ν := by
    intro y hy hc
    obtain ⟨x, t, ht⟩ := mem_iUnion.1 hc
    exact hy (mem_iUnion.2 ⟨x, t, hψinj ((hcore x t).trans ht)⟩)
  have hF' : IsTurnInvariant μ F' := by
    refine ⟨fun G hG hGoff => hiso _ _ ⟨fun u => (G u).map ψ hψ hψinj hψd,
      hψ.comp (Knot.Link.contMDiff_prod_iff_contDiff.2 hG), rfl, rfl,
      fun u t => hoff _ (hGoff u t)⟩, fun L L' hL hL' hturnL => ?_⟩
    obtain ⟨x, θ, φ, l, r, a, b, ε, hε, hl, hlπ, hr, hr1, hab, hb, harc, hout⟩ := hturnL
    refine hturn _ _ (fun t => hoff _ (hL t)) (fun t => hoff _ (hL' t))
      ⟨x, θ, φ, l, ρ * r, a, b, ε, hε, hl, hlπ, mul_pos hρ hr, ?_, hab, hb, fun t ht => ?_,
        fun t ht => ⟨?_, fun y => ?_⟩⟩
    · nlinarith [min_le_right ρ' 1]
    · have hmem : ∀ (s w : ℝ), (s, (r : ℂ) * Circle.exp w) ∈ univ ×ˢ ball (0 : ℂ) 1 := fun s w =>
        ⟨trivial, by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr, Circle.norm_coe, mul_one]; exact hr1⟩
      simp only [Knot.Link.map_apply, (harc t ht).1, (harc t ht).2, hψμ x _ (hmem _ _),
        Complex.real_smul, Complex.ofReal_mul, mul_assoc, and_self]
    · simp only [Knot.Link.map_apply, (hout t ht).1]
    · rintro ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩
      have hw' : ρ⁻¹ • w ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ,
          inv_mul_le_iff₀ hρ]
        exact mem_closedBall_zero_iff.1 hw
      have hz : (s, ρ⁻¹ • w) ∈ univ ×ˢ ball (0 : ℂ) 1 :=
        ⟨trivial, closedBall_subset_ball hr1 hw'⟩
      refine (hout t ht).2 y ⟨(s, ρ⁻¹ • w), ⟨trivial, hw'⟩, hψinj ?_⟩
      rw [hψμ y _ hz, smul_inv_smul₀ hρ.ne']
      exact he
  obtain ⟨G, hG, hGF⟩ := Knot.Link.exists_isSmoothFamily_comp hπ₀
    (fun y hy z hz e => by rw [← hψπ y hy, ← hψπ z hz, e])
    (Knot.Link.injective_mfderiv_of_rightInverse hψ hπ₀ hψπ) hF fun u i t => by
      rw [Subsingleton.elim i 0]; exact hFp u t
  have hmap : ∀ u, (G u).map ψ hψ hψinj hψd = F u := fun u => by
    ext i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Knot.Link.map_apply, hGF, hψπ _ (hFp u t)]
  have hback : ∀ u, (∀ t, F u 0 t ∉ Clasper.GraphClasper.tubeCores ν) →
      ∀ t, G u 0 t ∉ Clasper.GraphClasper.tubeCores μ := by
    intro u hu t hc
    obtain ⟨x, s, hs⟩ := mem_iUnion.1 hc
    refine hu t (mem_iUnion.2 ⟨x, s, ?_⟩)
    rw [← hψπ _ (hFp u t), ← hGF, ← hs]
    exact (hcore x s).symm
  rw [← hmap 0, ← hmap 1]
  exact hF'.eq_of_family_apply hμtubes finrank_euclideanSpace_fin
    (Knot.Link.contMDiff_prod_iff_contDiff.1 (hG 0)) (hback 0 h₀) (hback 1 h₁)

end SkeinStructure.NullType

end
