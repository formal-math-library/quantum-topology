/-
Base forms of rests at distinct feet.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RestFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandBound

/-!
# Base forms at distinct feet

A squashed form with a reading of less than half the orders at a pair of distinct seam points is,
in charts of the seam, a squashed reading, so stable in windows.  If a rest and its differential
are such, the rest changed around the corner by a form joining the ends of the band which is small
like the square root of the width differs from the rest by a form small at distinct feet.  So it
does for the joining form of the primitive of the loop.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_hasSquashedReading`
* `QuantisationTheory.BVBFV.ClusterLimit.isSmallAtDistinctFeet_cornerExtension`
* `QuantisationTheory.BVBFV.ClusterLimit.isSmallAtDistinctFeet_cornerExtension_loopCorrection`
* `QuantisationTheory.BVBFV.ClusterLimit.isSmallAtDistinctFeet_cornerExtension_zero`
-/

open Set Filter Function Module Metric BVBFV
open Manifold
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n q N : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  {sm : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {pr : P.M → S} {t : P.M → ℝ} {δ δ' : ℝ}

/-- **A squashed form with a reading of less than half the orders is a squashed reading** in
charts of the seam near a pair of seam points. -/
theorem exists_hasSquashedReading (hC : IsSeamCollar (k := n + 1) sm V B pr t δ)
    {R : P.PairForm q} {a b : S}
    (hR : IsHalfSquashedReading V B pr t R (sm a, sm b)
      (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ)) :
    ∃ O ∈ 𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b), IsCompact O ∧
      O ⊆ (extChartAt (𝓡 (n + 1)) a).target ×ˢ (extChartAt (𝓡 (n + 1)) b).target ∧
      ∃ r > (0 : ℝ), HasSquashedReading O r (chartReading a b
        (Manifold.pullback (cornerModel (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (collarPoint B) R)) := by
  obtain ⟨d, φ, Ω, U, F, hΩ, hx₀, hφ, hmap, hF, hord, hread, hinv⟩ := hR
  set T := (extChartAt (𝓡 (n + 1)) a).target ×ˢ (extChartAt (𝓡 (n + 1)) b).target with hT
  have hTo : IsOpen T := (isOpen_extChartAt_target a).prod (isOpen_extChartAt_target b)
  set feet : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → S × S := fun v =>
    ((extChartAt (𝓡 (n + 1)) a).symm v.1, (extChartAt (𝓡 (n + 1)) b).symm v.2) with hfeet
  set raw : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ) →
      P.M × P.M := fun p => (B ((feet p.1).1, p.2.1), B ((feet p.1).2, p.2.2)) with hraw
  have hsymm : ∀ {x : S} {v : EuclideanSpace ℝ (Fin (n + 1))},
      v ∈ (extChartAt (𝓡 (n + 1)) x).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 (n + 1)) ∞
        (extChartAt (𝓡 (n + 1)) x).symm v := fun {x v} hv =>
    (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hv)
  have hrawd : ∀ p : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ),
      p.1 ∈ T → p.2.1 ∈ Ioo (-δ) δ → p.2.2 ∈ Ioo (-δ) δ →
      ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) ∞ raw p := by
    intro p hp h1 h2
    have hB : ∀ z ∈ (univ : Set S) ×ˢ Ioo (-δ) δ,
        ContMDiffAt ((𝓡 (n + 1)).prod 𝓘(ℝ)) (𝓡∂ (n + 2)) ∞ B z := fun z hz =>
      hC.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
    exact ((hB _ ⟨trivial, h1⟩).comp p
      (((hsymm hp.1).comp p (f := fun p => p.1.1) contDiffAt_fst.fst.contMDiffAt).prodMk
        (contDiffAt_snd.fst.contMDiffAt))).prodMk
      ((hB _ ⟨trivial, h2⟩).comp p
      (((hsymm hp.2).comp p (f := fun p => p.1.2) contDiffAt_fst.snd.contMDiffAt).prodMk
        (contDiffAt_snd.snd.contMDiffAt)))
  set v₀ := (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b)
  have hv₀ : v₀ ∈ T := ⟨mem_extChartAt_target a, mem_extChartAt_target b⟩
  have hraw₀ : raw (v₀, (0, 0)) = (sm a, sm b) := by
    simp [hraw, hfeet, v₀, hC.param_zero]
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hC.pos, hC.pos⟩
  set W : Set ((EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ)) :=
    (T ×ˢ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) ∩ raw ⁻¹' Ω
  have hrawc : ContinuousOn raw (T ×ˢ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)) := fun p hp =>
    (hrawd p hp.1 hp.2.1 hp.2.2).continuousAt.continuousWithinAt
  have hWo : IsOpen W :=
    hrawc.isOpen_inter_preimage (hTo.prod (isOpen_Ioo.prod isOpen_Ioo)) hΩ
  have hW₀ : ((v₀, (0, 0)) : _ × (ℝ × ℝ)) ∈ W :=
    ⟨⟨hv₀, hδ0, hδ0⟩, by rw [mem_preimage, hraw₀]; exact hx₀⟩
  -- the points and widths at which the squashing keeps the coordinates
  set g : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (ℝ × ℝ × ℝ) →
      (P.M × P.M) × ℝ := fun y => (raw (y.1, (y.2.1, y.2.2.1)), y.2.2.2) with hg
  have hgc : ContinuousAt g (v₀, (0, 0, 0)) := by
    refine ContinuousAt.prodMk ?_ (by fun_prop)
    exact ((hrawd (v₀, (0, 0)) hv₀ hδ0 hδ0).continuousAt).comp
      (f := fun y : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
        (ℝ × ℝ × ℝ) => (y.1, (y.2.1, y.2.2.1))) (x := (v₀, (0, 0, 0))) (by fun_prop)
  have hev : ∀ᶠ x in 𝓝[univ ×ˢ Ioi 0] ((sm a, sm b), (0 : ℝ)),
      φ (squashWidth V B pr t x) = φ x.1 ∧ squashWidth V B pr t x ∈ Ω :=
    hinv.and ((tendsto_squashWidth hC _).eventually (hΩ.mem_nhds hx₀))
  rw [eventually_nhdsWithin_iff] at hev
  have hg₀ : g (v₀, (0, 0, 0)) = ((sm a, sm b), 0) := Prod.ext hraw₀ rfl
  obtain ⟨ρ, hρ, hρsub⟩ := nhds_basis_ball.mem_iff.1
    ((hgc.tendsto.eventually (hg₀ ▸ hev)).and ((hWo.preimage (by fun_prop :
      Continuous fun y : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
        (ℝ × ℝ × ℝ) => (y.1, (y.2.1, y.2.2.1)))).mem_nhds (show _ ∈ W from hW₀)))
  set r := min (ρ / 2) (δ / 16)
  have hr : 0 < r := lt_min (half_pos hρ) (by linarith [hC.pos])
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  refine ⟨closedBall v₀ r, closedBall_mem_nhds _ hr, isCompact_closedBall _ _, fun v hv => ?_,
    r, hr, d, W, φ ∘ raw, U, F, hWo, ?_, ?_, ?_, hF, hord, ?_⟩
  · exact (hρsub (a := (v, (0, 0, 0))) (max_lt ((mem_closedBall.1 hv).trans_lt hrρ)
      (by rw [← Prod.zero_eq_mk, ← Prod.zero_eq_mk, dist_self]; exact hρ))).2.1.1
  · rintro ⟨v, h⟩ ⟨hv, hh⟩
    refine (hρsub (a := (v, (h.1, h.2, 0))) (max_lt ((mem_closedBall.1 hv).trans_lt hrρ) ?_)).2
    rw [← Prod.zero_eq_mk, ← Prod.zero_eq_mk, dist_zero_right]
    rw [mem_closedBall_zero_iff, norm_prod_le_iff] at hh
    exact lt_of_le_of_lt (b := r) (norm_prod_le_iff.2 ⟨hh.1, norm_prod_le_iff.2 ⟨hh.2, (norm_zero
      (E := ℝ)).trans_le hr.le⟩⟩) hrρ
  · refine fun p hp => (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (hφ.contMDiffAt (hΩ.mem_nhds hp.2)).comp p (hrawd p hp.1.1 hp.1.2.1 hp.1.2.2)
  · exact fun p hp => hmap hp.2
  intro v hv h h1 h2 h3 u
  have hδ4 : r ≤ δ / 16 := min_le_right _ _
  set D := heightDomain δ
  have hDopen := isOpen_heightDomain δ
  have hball : ((v, h) : _ × (ℝ × ℝ × ℝ)) ∈ ball (v₀, (0, 0, 0)) ρ := by
    refine max_lt ((mem_closedBall.1 hv).trans_lt hrρ) ?_
    rw [← Prod.zero_eq_mk, ← Prod.zero_eq_mk, dist_zero_right]
    exact (norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, by
      rw [Real.norm_eq_abs, abs_of_pos h3.1]; exact h3.2⟩⟩).trans_lt hrρ
  have hhD : h ∈ D := ⟨h1.trans_lt (by linarith [hC.pos]), h2.trans_lt (by linarith [hC.pos]),
    h3.1, h3.2.trans_lt (by linarith [hC.pos])⟩
  set pc : CornerCoordinates (n + 1) → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 (n + 1)) a).symm (extChartAt (𝓡 (n + 1)) b).symm) id
  set G : CornerCoordinates (n + 1) → EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ) := fun y =>
    ((φ ∘ raw) (y.1, (y.2.1, y.2.2.1)), squashedPair y.2) with hG
  set H : P.M × P.M → EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ) := fun y =>
    (φ y, fun i => (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ) i y) with hH
  have hat : ∀ y : CornerCoordinates (n + 1), y ∈ ball (v₀, (0, 0, 0)) ρ → y.2 ∈ D →
      collarPoint B (pc y) ∈ Ω ∧ H (collarPoint B (pc y)) = G y := by
    intro y hy hyD
    obtain ⟨hkeep, hyW⟩ := hρsub hy
    obtain ⟨hsq, hsqΩ⟩ := hkeep ⟨mem_univ _, hyD.2.2.1⟩
    obtain ⟨⟨-, -, hw1⟩, -, -, hw2⟩ := hC.collarPoint_coordinates (z := pc y) hyD
    obtain ⟨hb1, hp1, ht1⟩ := hC.param_mem ((feet y.1).1, y.2.1) ⟨trivial, hyW.1.2.1⟩
    obtain ⟨hb2, hp2, ht2⟩ := hC.param_mem ((feet y.1).2, y.2.2.1) ⟨trivial, hyW.1.2.2⟩
    have e : squashWidth V B pr t (g y) = collarPoint B (pc y) := by
      show Prod.map _ _ (B ((feet y.1).1, y.2.1), B ((feet y.1).2, y.2.2.1)) = _
      simp only [Prod.map, seamSquash, if_pos hb1, if_pos hb2, hp1, ht1, hp2, ht2]
      rfl
    rw [e] at hsq hsqΩ
    refine ⟨hsqΩ, Prod.ext hsq (funext fun i => ?_)⟩
    fin_cases i
    · exact hw1
    · exact hw2
  obtain ⟨hmem, hval⟩ := hat (v, h) hball hhD
  have hcp : MDifferentiableAt 𝓘(ℝ, CornerCoordinates (n + 1))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (fun y => collarPoint B (pc y)) (v, h) :=
    ((hC.contMDiffAt_collarPoint (z := pc (v, h)) hhD).comp (v, h)
      (contMDiffAt_pairChart (s := a) (s' := b) (hρsub hball).2.1.1 h)).mdifferentiableAt (by simp)
  have hHd : MDifferentiableAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ)) H (collarPoint B (pc (v, h))) :=
    ((hφ.contMDiffAt (hΩ.mem_nhds hmem)).prodMk_space (contMDiffAt_pi_space.2 fun i => by
      fin_cases i
      · exact (hC.contMDiff_height.comp contMDiff_fst).contMDiffAt
      · exact (hC.contMDiff_height.comp contMDiff_snd).contMDiffAt)).mdifferentiableAt (by simp)
  have hsq : DifferentiableAt ℝ squashedPair h :=
    (contDiffAt_squashedPair h3.1).differentiableAt (by simp)
  have hψ : DifferentiableAt ℝ (φ ∘ raw) (v, (h.1, h.2.1)) :=
    (contMDiffAt_iff_contDiffAt.1 ((hφ.contMDiffAt (hΩ.mem_nhds (hρsub hball).2.2)).comp _
      (hrawd (v, (h.1, h.2.1)) (hρsub hball).2.1.1 (hρsub hball).2.1.2.1
        (hρsub hball).2.1.2.2))).differentiableAt (by simp)
  have hGd : HasFDerivAt G (((fderiv ℝ (φ ∘ raw) (v, (h.1, h.2.1))).comp
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp
          (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))))).prod
      ((fderiv ℝ squashedPair h).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))) (v, h) :=
    (HasFDerivAt.comp (g := φ ∘ raw)
      (f := fun y : CornerCoordinates (n + 1) => (y.1, (y.2.1, y.2.2.1))) (v, h) hψ.hasFDerivAt
      ((ContinuousLinearMap.fst ℝ _ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            (ℝ × ℝ × ℝ)))).hasFDerivAt).prodMk
      (HasFDerivAt.comp (g := squashedPair) (f := Prod.snd) (v, h) hsq.hasFDerivAt hasFDerivAt_snd)
  have e : chartReading a b (Manifold.pullback (cornerModel (n + 1))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R) (v, h) =
      (show CornerCoordinates (n + 1) [⋀^Fin q]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, CornerCoordinates (n + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ)) G F (v, h)) := by
    refine (pullback_pullback_at (g := pc) (h := collarPoint B)
      ((hC.contMDiffAt_collarPoint (z := pc (v, h)) hhD).mdifferentiableAt (by simp))
      ((contMDiffAt_pairChart (s := a) (s' := b) (hρsub hball).2.1.1 h).mdifferentiableAt
        (by simp)) R).trans ?_
    refine (Manifold.pullback_apply_congr (I := 𝓘(ℝ, CornerCoordinates (n + 1)))
      (f := fun y => collarPoint B (pc y)) (x := (v, h)) (hread _ hmem)).trans
      ((Manifold.pullback_pullback_at (g := fun y => collarPoint B (pc y)) (x := (v, h)) hHd hcp
        F).trans (Manifold.pullback_eq_of_eventuallyEq F ?_))
    filter_upwards [(isOpen_ball.inter (hDopen.preimage continuous_snd)).mem_nhds
      (show (v, h) ∈ ball (v₀, (0, 0, 0)) ρ ∩ Prod.snd ⁻¹' D from ⟨hball, hhD⟩)] with y hy
    exact (hat y hy.1 hy.2).2
  rw [e]
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, hGd.fderiv]
  rfl

omit [CompactSpace S] in
/-- A form small on tame velocities over feet near each pair of distinct feet is small at distinct
feet. -/
theorem isSmallAtDistinctFeet_of_isTameSmall
    {D : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) z [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ a b : S, a ≠ b → ∃ O ∈ 𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b),
      O ⊆ (extChartAt (𝓡 (n + 1)) a).target ×ˢ (extChartAt (𝓡 (n + 1)) b).target ∧
      IsTameSmall O univ (fun _ => 1) (chartReading a b D)) :
    IsSmallAtDistinctFeet D := by
  intro a b hab
  obtain ⟨O, hO, hOt, hD⟩ := h a b hab
  refine ⟨O, by simpa [extChartAt_prod] using hO, fun C => ?_⟩
  set C' := max C 15
  obtain ⟨r₀, hr₀, κ, hκ, hb⟩ := exists_tendsto_bound_of_forall
    (fun a' : CornerCoordinates (n + 1) × (Fin q → CornerCoordinates (n + 1)) =>
      a'.1.1 ∈ O ∧ 0 < a'.1.2.2.2 ∧ a'.1.2 ∈ windowHeights C' a'.1.2.2.2 ∧
        IsTame C' a'.1.2.2.2 a'.2)
    (fun a' => a'.1.2.2.2) (fun a' => chartReading a b D a'.1 a'.2) fun ε hε => by
      obtain ⟨r, hr, hb⟩ := hD C' ε hε
      refine ⟨r, hr, fun a' ⟨hv, hw0, hh, hu⟩ hle => ?_⟩
      simpa using hb a'.1.1 hv a'.1.2.2.2 ⟨hw0, hle⟩ a'.1.2 hh trivial a'.2 hu
  refine ⟨r₀, hr₀, κ, hκ, fun r hr v hv h h' w hw hh hh' u hu => ?_⟩
  rw [formInChartB_eq_chartReading _ (hOt hv)]
  have h15 : 15 * w ≤ C' * w := mul_le_mul_of_nonneg_right (le_max_right _ _) hw.1.le
  exact hb r hr ((v, (h, h', w)), u)
    ⟨hv, hw.1, ⟨hh.trans h15, hh'.trans h15, rfl⟩, IsTame.mono hu (le_max_left _ _)⟩ hw.2

variable [T2Space S] {R : P.PairForm (q + 1)} {R' : P.PairForm (q + 1 + 1)}
  (hC : IsSeamCollar (k := n + 1) sm V B pr t δ) (hR : IsSeamRegular sm t R R')
  (hΘ : Manifold.IsSmoothFormOn (cornerModel (n + 1))
    {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
    (Manifold.pullback _ _ (collarPoint B) R'))
  (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
    Manifold.extDeriv (cornerModel (n + 1)) (Manifold.pullback _ _ (collarPoint B) R') z = 0)
  (hread : ∀ a b : S, a ≠ b → IsHalfSquashedReading V B pr t R (sm a, sm b)
    (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ))
  (hread' : ∀ a b : S, a ≠ b → IsHalfSquashedReading V B pr t R' (sm a, sm b)
    (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ))

include hC hR hΘ hdΘ hread hread' in
/-- **The base form is the rest up to a form small at distinct feet**, if the joining form is
small like the square root of the width near distinct feet wherever the loop is. -/
theorem isSmallAtDistinctFeet_cornerExtension (hδ' : δ' ∈ Ioc 0 δ)
    {J : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hJ : IsLoopCorrection δ' (Manifold.pullback _ _ (collarPoint B) R -
      referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')) J)
    (hJs : ∀ a b : S, ∀ O ∈ 𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b),
      O ⊆ (extChartAt (𝓡 (n + 1)) a).target ×ˢ (extChartAt (𝓡 (n + 1)) b).target →
      IsTameSmall O univ Real.sqrt (chartReading a b (loopIntegral
        (Manifold.pullback _ _ (collarPoint B) R -
          referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
            (Manifold.pullback _ _ (collarPoint B) R')))) →
      ∃ O' ∈ 𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b), O' ⊆ O ∧
        IsTameSmall O' wrongHeights Real.sqrt (chartReading a b J)) :
    IsSmallAtDistinctFeet (cornerExtension δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R') J -
      Manifold.pullback (cornerModel (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (collarPoint B) R) := by
  set Φ := Manifold.pullback (cornerModel (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
    (collarPoint B) R
  set Y := referencePrimitive δ Φ (Manifold.pullback _ _ (collarPoint B) R')
  obtain ⟨hs, hd⟩ := hC.isSmoothFormOn_pullback_collarPoint hR
  have hG := isClosedOffCorner_sub_referencePrimitive hs hd hΘ hdΘ
  have hoff : offCorner S δ' ⊆ offCorner S δ := fun z hz =>
    ⟨⟨hz.1.1.trans_le hδ'.2, hz.1.2.1.trans_le hδ'.2, hz.1.2.2.1,
      hz.1.2.2.2.trans_le (by linarith [hδ'.2])⟩, hz.2⟩
  have hG' : IsClosedOffCorner δ' (Φ - Y) := ⟨hG.1.mono hoff, fun z hz => hG.2 z (hoff hz)⟩
  refine isSmallAtDistinctFeet_of_isTameSmall fun a b hab => ?_
  obtain ⟨O₁, hO₁, hO₁c, hO₁t, r₁, hr₁, h₁⟩ := exists_hasSquashedReading hC (hread a b hab)
  obtain ⟨O₂, hO₂, hO₂c, hO₂t, r₂, hr₂, h₂⟩ := exists_hasSquashedReading hC (hread' a b hab)
  set T := (extChartAt (𝓡 (n + 1)) a).target ×ˢ (extChartAt (𝓡 (n + 1)) b).target
  set feet : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → S × S := fun v =>
    ((extChartAt (𝓡 (n + 1)) a).symm v.1, (extChartAt (𝓡 (n + 1)) b).symm v.2)
  have hne : {v | (feet v).1 ≠ (feet v).2} ∈
      𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b) := by
    have h1 := (continuousAt_extChartAt_symm (I := 𝓡 (n + 1)) a).comp
      (f := Prod.fst) (x := (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b))
      continuousAt_fst
    have h2 := (continuousAt_extChartAt_symm (I := 𝓡 (n + 1)) b).comp
      (f := Prod.snd) (x := (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b))
      continuousAt_snd
    exact (h1.prodMk h2).preimage_mem_nhds (t := {p : S × S | p.1 ≠ p.2})
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (by simpa using hab))
  set O := O₁ ∩ O₂ ∩ {v | (feet v).1 ≠ (feet v).2}
  have hO : O ∈ 𝓝 (extChartAt (𝓡 (n + 1)) a a, extChartAt (𝓡 (n + 1)) b b) :=
    inter_mem (inter_mem hO₁ hO₂) hne
  have hst : IsTameStable O (chartReading a b (Φ - Y)) := by
    rw [chartReading_sub]
    exact ((h₁.isTameStable hr₁ hO₁c).mono fun v hv => hv.1.1).sub
      ((hC.isTameStable_referencePrimitive hO₂c hO₂t hΘ h₂ hr₂).mono fun v hv => hv.1.2)
  obtain ⟨-, -, hloop⟩ := isTameSmall_routes hC.pos hG (fun v hv => hO₁t hv.1.1) (fun v hv => hv.2)
    hst
  obtain ⟨O', hO', hO'O, hJ'⟩ := hJs a b O hO (fun v hv => hO₁t hv.1.1) hloop
  refine ⟨O', hO', fun v hv => hO₁t (hO'O hv).1.1, ?_⟩
  have e : cornerExtension δ Φ (Manifold.pullback _ _ (collarPoint B) R') J - Φ =
      regularisedCorner (Φ - Y) J - (Φ - Y) := by
    rw [cornerExtension]
    abel
  rw [e]
  exact isTameSmall_regularisedCorner_sub hδ'.1 hG' hJ (fun v hv => hO₁t (hO'O hv).1.1)
    (fun v hv => (hO'O hv).2) (hst.mono hO'O) hJ'

include hC hR hΘ hdΘ hread hread' in
/-- **Without a joining form**, as for forms of degree one, it is small at distinct feet. -/
theorem isSmallAtDistinctFeet_cornerExtension_zero (hδ' : δ' ∈ Ioc 0 δ)
    (hJ : IsLoopCorrection δ' (Manifold.pullback _ _ (collarPoint B) R -
      referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R'))
      (0 : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) z [⋀^Fin q]→L[ℝ] ℝ)) :
    IsSmallAtDistinctFeet (cornerExtension δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')
        (0 : (z : (S × S) × (ℝ × ℝ × ℝ)) → TangentSpace (cornerModel (n + 1)) z [⋀^Fin q]→L[ℝ] ℝ) -
      Manifold.pullback (cornerModel (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (collarPoint B) R) := by
  refine isSmallAtDistinctFeet_cornerExtension hC hR hΘ hdΘ hread hread' hδ' hJ
    fun a b O hO _ _ => ⟨O, hO, subset_rfl, fun C ε hε => ⟨1, one_pos, fun v _ w _ h _ _ u _ => ?_⟩⟩
  show |(0 : ℝ)| ≤ ε * √w
  rw [abs_zero]
  positivity

omit hR hΘ hdΘ hread hread' in
include hC in
/-- **With the joining form of the primitive of the loop** it is small at distinct feet. -/
theorem isSmallAtDistinctFeet_cornerExtension_loopCorrection
    {R : P.PairForm (q + 1 + 1)} {R' : P.PairForm (q + 1 + 1 + 1)}
    (hR : IsSeamRegular sm t R R')
    (hΘ : Manifold.IsSmoothFormOn (cornerModel (n + 1))
      {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
      (Manifold.pullback _ _ (collarPoint B) R'))
    (hdΘ : ∀ z : (S × S) × (ℝ × ℝ × ℝ), z.2 ∈ heightDomain δ →
      Manifold.extDeriv (cornerModel (n + 1)) (Manifold.pullback _ _ (collarPoint B) R') z = 0)
    (hread : ∀ a b : S, a ≠ b → IsHalfSquashedReading V B pr t R (sm a, sm b)
      (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ))
    (hread' : ∀ a b : S, a ≠ b → IsHalfSquashedReading V B pr t R' (sm a, sm b)
      (![fun y => t y.1, fun y => t y.2] : Fin 2 → P.M × P.M → ℝ))
    {ι : S → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → S}
    {U₀ : Set (EuclideanSpace ℝ (Fin N))}
    {A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 (n + 1)) ∞ r U₀) (hι : ContMDiff (𝓡 (n + 1)) (𝓡 N) ∞ ι)
    (hrι : ∀ x, r (ι x) = x) (hA : IsCompact A) (hAU : A ⊆ U₀ ×ˢ U₀)
    (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ (Manifold.pullback (cornerModel (n + 1))
        ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (collarPoint B) R -
      referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')))
    {φ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {w₁ : ℝ} (hw₁ : w₁ ∈ Ioo 0 (δ / 10)) (hδ' : δ' ∈ Ioc 0 δ)
    (hK : Manifold.IsSmoothFormOn (cornerModel (n + 1)) (wrongQuadrant S δ')
      (loopPrimitive ι r φ A w₁ (Manifold.pullback _ _ (collarPoint B) R -
        referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
          (Manifold.pullback _ _ (collarPoint B) R'))))
    (hdK : ∀ z ∈ wrongQuadrant S δ', Manifold.extDeriv (cornerModel (n + 1))
      (loopPrimitive ι r φ A w₁ (Manifold.pullback _ _ (collarPoint B) R -
        referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
          (Manifold.pullback _ _ (collarPoint B) R'))) z =
      loopIntegral (Manifold.pullback _ _ (collarPoint B) R -
        referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
          (Manifold.pullback _ _ (collarPoint B) R')) z) :
    IsSmallAtDistinctFeet (cornerExtension δ (Manifold.pullback _ _ (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')
        (loopCorrection (loopPrimitive ι r φ A w₁ (Manifold.pullback _ _ (collarPoint B) R -
          referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
            (Manifold.pullback _ _ (collarPoint B) R')))) -
      Manifold.pullback (cornerModel (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (collarPoint B) R) := by
  obtain ⟨hs, hd⟩ := hC.isSmoothFormOn_pullback_collarPoint hR
  have hG := isClosedOffCorner_sub_referencePrimitive hs hd hΘ hdΘ
  refine isSmallAtDistinctFeet_cornerExtension hC hR hΘ hdΘ hread hread' hδ'
    (isLoopCorrection_loopCorrection hK hdK) fun a b O hO hOt hloop => ?_
  obtain ⟨O', hO', hO'O, hKs⟩ := exists_nhds_isTameSmall_loopPrimitive hC.pos hG hU₀ hr hι hrι hA
    hAU hιA hmild hφ hsupp hw₁ hO hloop
  exact ⟨O', hO', hO'O, isTameSmall_loopCorrection hδ'.1 hK hdK (hO'O.trans hOt) hKs
    (hloop.mono hO'O subset_rfl)⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
