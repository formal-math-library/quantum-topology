/-
The ribbons attached to moving coupons, in the coordinates of tubes.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Path
import Canon.Lemmas.RibbonGraph.Surface.Generic.Tube
import Canon.Lemmas.Manifold.ImplantFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Legs in tube coordinates

Along a path of diagrams a ribbon attached to a base of a coupon lies, near that end, in every
tube around the coupon, and there its coordinates `(x, y, z)` are smooth in the time and the
parameter, `z` vanishes at the end, and `y` leaves `[0, 1]` at a non-zero speed.

## Main statements

* `RibbonGraphB.exists_spaceDerivCLM`: the differential of a map into `M × ℝ` as a linear map.
* `RibbonGraphB.IsDiagramPath.exists_leg_coordinates`: the coordinates of a leg.
-/

open Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The differential at a point of a map into `M × ℝ` is a continuous linear map of triples. -/
theorem exists_spaceDerivCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → M × ℝ) (x : F) : ∃ L : F →L[ℝ] ℝ × ℝ × ℝ, ∀ v, L v = spaceDeriv g x v :=
  ⟨(ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
    (ContinuousLinearMap.prod (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y).1) x : F →L[ℝ] ℝ × ℝ)
      (fderiv ℝ (fun y => (g y).2) x)), fun _ => rfl⟩

variable {Γ : RibbonGraphB} {U : Opens M}
  {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ} {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- **Legs in tube coordinates.** In tubes around the coupons a leg has smooth coordinates near
its end, where `y` starts from the base at a non-zero speed, away from `[0, 1]`. -/
theorem IsDiagramPath.exists_leg_coordinates (hp : IsDiagramPath Γ U γ κ)
    {T : Fin Γ.coupons → ℝ × ℝ × ℝ × ℝ → M × ℝ} {W : Set (ℝ × ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hW0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (t, q.1, q.2, (0 : ℝ)) ∈ W)
    (hT : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W)
    (hT0 : ∀ c t x y, T c (t, x, y, 0) = κ t c (x, y))
    (hdet : ∀ c, ∀ w ∈ W, 0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1)))
    (hloc : ∀ c, ∀ w ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ (fun w => (w.1, T c w)) w)
    (hinj : ∀ c, InjOn (fun w => (w.1, T c w)) W)
    {c : Fin Γ.coupons} {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) :
    ∃ δ > 0, ∃ (O : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen O ∧ ContDiffOn ℝ ∞ u O ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level b.2| ≤ δ → (t, s) ∈ O) ∧
      (∀ p ∈ O, (p.1, u p) ∈ W ∧ T c (p.1, u p) = γ p.1 b.1 p.2 ∧ (u p).1 ∈ Ioo (0 : ℝ) 1 ∧
        (fderiv ℝ u p (0, 1)).2.1 ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (u (t, level b.2)).2.2 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| ≤ δ → s ≠ level b.2 →
        (u (t, s)).2.1 ∉ Icc (0 : ℝ) 1 := by
  set G : ℝ × ℝ × ℝ × ℝ → ℝ × M × ℝ := fun w => (w.1, T c w) with hG
  set O₀ : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1, γ p.1 b.1 p.2)) ⁻¹' (G '' W) with hO₀
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
      (fun p : ℝ × ℝ => (p.1, γ p.1 b.1 p.2)) :=
    contDiff_fst.contMDiff.prodMk (hp.strand_contMDiff b.1)
  have hO₀o : IsOpen O₀ := (Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hW
    (hloc c)).preimage hsm.continuous
  set w : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p => invFunOn G W (p.1, γ p.1 b.1 p.2) with hwdef
  have hwW : ∀ p ∈ O₀, w p ∈ W ∧ (w p).1 = p.1 ∧ T c (w p) = γ p.1 b.1 p.2 := by
    intro p hp'
    have h := invFunOn_eq (f := G) hp'
    exact ⟨invFunOn_mem hp', congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hws : ContDiffOn ℝ ∞ w O₀ := by
    refine fun p hp' => ContDiffAt.contDiffWithinAt ?_
    obtain ⟨v, hv, hvp⟩ := hp'
    have h1 := (Manifold.isLocalDiffeomorphAt_invFunOn hW (hinj c) hv (hloc c v hv)).contMDiffAt
    rw [show (v.1, T c v) = (p.1, γ p.1 b.1 p.2) from hvp] at h1
    exact contMDiffAt_iff_contDiffAt.1 (h1.comp p hsm.contMDiffAt)
  set u : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (w p).2 with hu
  have hus : ContDiffOn ℝ ∞ u O₀ := hws.snd
  have hTu : ∀ p ∈ O₀, (p.1, u p) ∈ W ∧ T c (p.1, u p) = γ p.1 b.1 p.2 := by
    intro p hp'
    obtain ⟨h1, h2, h3⟩ := hwW p hp'
    have e : (p.1, u p) = w p := Prod.ext h2.symm rfl
    exact ⟨e ▸ h1, e ▸ h3⟩
  -- the sign of the speed of `y`
  set σ : ℝ := -outward b.2 * outward top with hσ
  set O : Set (ℝ × ℝ) := (O₀ ∩ (fun p => ((u p).1, σ * (fderiv ℝ u p (0, 1)).2.1)) ⁻¹'
    (Ioo (0 : ℝ) 1 ×ˢ Ioi 0)) with hO
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hO₀o (isOpen_Ioo.prod isOpen_Ioi)
    have h1 := (hus.continuousOn_fderiv_of_isOpen hO₀o (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    exact (continuous_fst.comp_continuousOn hus.continuousOn).prodMk
      (continuousOn_const.mul ((continuous_fst.comp continuous_snd).comp_continuousOn h1))
  -- the end of the leg
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, (t, level b.2) ∈ O ∧
      (u (t, level b.2)).2.1 = level top ∧ (u (t, level b.2)).2.2 = 0 := by
    intro t ht
    obtain ⟨x, hx, hpos, a, d, hd, hvel⟩ := hp.leg t ht c top b hb
    have hw0 : (t, x, level top, (0 : ℝ)) ∈ W :=
      hW0 t ht (x, level top) ⟨Ioo_subset_Icc_self hx, by cases top <;> simp [level]⟩
    have hmem : (t, level b.2) ∈ O₀ :=
      ⟨(t, x, level top, 0), hw0, by simp only [hG, hT0, hpos]⟩
    have hwe : w (t, level b.2) = (t, x, level top, 0) := by
      refine hinj c (hwW _ hmem).1 hw0 ?_
      simp only [(hwW _ hmem).2.1, (hwW _ hmem).2.2, hT0, hpos]
    have hue : u (t, level b.2) = (x, level top, 0) := by simp only [hu, hwe]
    obtain ⟨L, hL⟩ := exists_spaceDerivCLM (fun v => T c (t, v)) (x, level top, 0)
    have hd0 := mdifferentiableAt_slice hW (hT c) hw0
    set D := fderiv ℝ u (t, level b.2) (0, 1) with hD
    have hus' : DifferentiableAt ℝ u (t, level b.2) :=
      (hus.contDiffAt (hO₀o.mem_nhds hmem)).differentiableAt (by simp)
    have hι : HasFDerivAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) (level b.2) :=
      hasFDerivAt_prodMk_right t (level b.2)
    have hus1 : HasFDerivAt (fun s => u (t, s))
        ((fderiv ℝ u (t, level b.2)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) (level b.2) :=
      hus'.hasFDerivAt.comp (f := fun s : ℝ => (t, s)) (level b.2) hι
    -- the velocity of the leg
    have hvel' : spaceDeriv (γ t b.1) (level b.2) 1 = L D := by
      have h1 : (fun s => T c (t, u (t, s))) =ᶠ[𝓝 (level b.2)] γ t b.1 := by
        filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds
          (hO₀o.mem_nhds hmem)] with s hs
        exact (hTu _ hs).2
      have h2 : spaceDeriv (γ t b.1) (level b.2) 1 =
          spaceDeriv (fun s => T c (t, u (t, s))) (level b.2) 1 := by
        have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ t b.1 y).1) (level b.2) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (T c (t, u (t, y))).1) (level b.2) :=
          Filter.EventuallyEq.mfderiv_eq (h1.mono fun y hy => congrArg Prod.fst hy.symm)
        have e2 : fderiv ℝ (fun y => (γ t b.1 y).2) (level b.2) =
            fderiv ℝ (fun y => (T c (t, u (t, y))).2) (level b.2) :=
          Filter.EventuallyEq.fderiv_eq (h1.mono fun y hy => congrArg Prod.snd hy.symm)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => (L 1).1) e1 :)
        · exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => (L 1).2) e1 :)
        · exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e2 :)
      rw [h2, spaceDeriv_comp_model (g := fun v => T c (t, v)) (ι := fun s => u (t, s))
        (by rw [hue]; exact hd0) hus1.differentiableAt, hue, ← hL, hus1.fderiv]
      rfl
    have hκ : ∀ v : ℝ × ℝ, spaceDeriv (κ t c) (x, level top) v = L (v.1, v.2, 0) := by
      intro v
      have hι₁ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0))
          (x, level top) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
      have := spaceDeriv_comp_model (g := fun v => T c (t, v))
        (ι := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (x := (x, level top)) hd0
        hι₁.differentiableAt v
      simp only [hT0, Prod.mk.eta, hι₁.fderiv] at this
      rw [hL]
      exact this
    have hLi : Injective L := by
      refine injective_of_det3_pos L ?_
      simp only [hL]
      exact hdet c (t, x, level top, 0) hw0
    have hDval : (-outward b.2) • D = (a, d * outward top, 0) := by
      refine hLi ?_
      rw [map_smul, ← hvel', hvel, hκ, hκ, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    refine ⟨⟨hmem, ?_, ?_⟩, congrArg (fun v => v.2.1) hue, congrArg (fun v => v.2.2) hue⟩
    · show (u (t, level b.2)).1 ∈ Ioo (0 : ℝ) 1
      rw [hue]
      exact hx
    · show 0 < σ * D.2.1
      have h1 : -outward b.2 * D.2.1 = d * outward top := congrArg (fun v => v.2.1) hDval
      have h2 : σ * D.2.1 = outward top * (-outward b.2 * D.2.1) := by rw [hσ]; ring
      rw [h2, h1]
      cases top <;> simp [outward, hd]
  obtain ⟨Qt, Qs, -, hQs, hQt, hQs0, hQ⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := level b.2)) hOo
    (by rintro ⟨t, s⟩ ⟨ht, rfl⟩; exact (hend t ht).1)
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hQs.mem_nhds (hQs0 (mem_singleton _)))
  have hmemO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level b.2| ≤ δ → (t, s) ∈ O := fun t ht s hs =>
    hQ (show (t, s) ∈ Qt ×ˢ Qs from ⟨hQt ht, hδs (by simpa [Real.dist_eq] using hs)⟩)
  refine ⟨δ, hδ, O, u, hOo, hus.mono inter_subset_left, hmemO, fun p hp' =>
    ⟨(hTu p hp'.1).1, (hTu p hp'.1).2, hp'.2.1, fun h0 => ?_⟩,
    fun t ht => (hend t ht).2.2, ?_⟩
  · have h1 : (0 : ℝ) < σ * (fderiv ℝ u p (0, 1)).2.1 := hp'.2.2
    rw [h0, mul_zero] at h1
    exact lt_irrefl _ h1
  intro t ht s hs hsd hne hy
  -- `σ y` is strictly increasing near the end
  set f : ℝ → ℝ := fun r => σ * (u (t, r)).2.1 with hf
  have hfd : ∀ r ∈ Icc (level b.2 - δ) (level b.2 + δ),
      HasDerivAt f (σ * (fderiv ℝ u (t, r) (0, 1)).2.1) r ∧
        0 < σ * (fderiv ℝ u (t, r) (0, 1)).2.1 := by
    intro r hr
    have hm := hmemO t ht r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    refine ⟨?_, hm.2.2⟩
    have h1 : HasDerivAt (fun r : ℝ => (t, r)) ((0, 1) : ℝ × ℝ) r :=
      (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    have h2 : HasFDerivAt u (fderiv ℝ u (t, r)) (t, r) :=
      ((hus.contDiffAt (hO₀o.mem_nhds hm.1)).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt r h1
    exact (((hasFDerivAt_fst.comp_hasDerivAt r
      (hasFDerivAt_snd.comp_hasDerivAt r h3)))).const_mul σ
  have hmono : StrictMonoOn f (Icc (level b.2 - δ) (level b.2 + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (hfd r hr).1.continuousAt.continuousWithinAt)
      fun r hr => by
        rw [interior_Icc] at hr
        rw [(hfd r (Ioo_subset_Icc_self hr)).1.deriv]
        exact (hfd r (Ioo_subset_Icc_self hr)).2
  obtain ⟨h1, h2⟩ := abs_le.1 hsd
  have he := (hend t ht).2.1
  have hmem : s ∈ Icc (level b.2 - δ) (level b.2 + δ) := ⟨by linarith, by linarith⟩
  have hmem0 : level b.2 ∈ Icc (level b.2 - δ) (level b.2 + δ) := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hmono hmem hmem0 hlt
    cases hbe : b.2 <;> rw [hbe] at hlt <;> simp only [level] at hlt
    · simp at hlt
      linarith [hs.1]
    · simp only [hf] at hlt'
      rw [he] at hlt'
      simp only [hσ, hbe, outward] at hlt'
      cases top <;> simp [level] at hlt' <;> linarith [hy.1, hy.2]
  · have hgt' := hmono hmem0 hmem hgt
    cases hbe : b.2 <;> rw [hbe] at hgt <;> simp only [level] at hgt
    · simp only [hf] at hgt'
      rw [he] at hgt'
      simp only [hσ, hbe, outward] at hgt'
      cases top <;> simp [level] at hgt' <;> linarith [hy.1, hy.2]
    · simp at hgt
      linarith [hs.2]

end RibbonGraphB

end
