/-
Pieces with coordinates in the circle times the plane less two points.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.MultiplicativeMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.CoordinateLift
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.EndTurn
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value

/-!
# Recognising a pair of pants times a circle

Let coordinates identify a piece with the circle times the plane less `0` and `1`, such that its
three ends are circles around `1`, around `0` and far out, the radius depending on the height along
the end alone, the circle parametrised by any diffeomorphism and the fibre with either sense on each
end.  Straightening the three punctured neighbourhoods and inverting the fibre if the orientations
need it gives a matching with the pair of pants times a circle which changes the coordinates of
the tori linearly and takes the fibre to the fibre up to sign.

## Main results

* `SeibergWitten.TorsionSide.Pants.exists_endMatching_of_coordinates`: the matching.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularHomology
open Manifold3.EightResolution (torusAxisFst torusAxisSnd circleGenerator)

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

attribute [local instance] finrank_real_complex_fact'

private theorem circleFlip_circleFlip (ε : Bool) (z : Circle) :
    circleFlip ε (circleFlip ε z) = z :=
  (circleFlip ε).symm_apply_apply z

private theorem circleFlip_mul (ε : Bool) (z w : Circle) :
    circleFlip ε (z * w) = circleFlip ε z * circleFlip ε w := by
  cases ε
  · rfl
  · exact mul_inv z w

private theorem circleFlip_one (ε : Bool) : circleFlip ε 1 = 1 := by
  cases ε
  · rfl
  · exact inv_one

private theorem circleFlip_xor (ε f : Bool) (z : Circle) :
    circleFlip f (circleFlip (ε ^^ f) z) = circleFlip ε z := by
  cases ε <;> cases f <;> first | rfl | exact inv_inv z

/-- Radii read in coordinates which are diffeomorphic on an end are smooth near the ray, with
derivative nowhere zero. -/
private theorem exists_radius {c : ℂ} {Φ : Torus × ℝ → Circle × ℂ}
    (hΦ : IsLocalDiffeomorph endModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Φ) {R : ℝ → ℝ}
    (hR : ∀ s, 0 ≤ s → 0 < R s) (k u : Circle)
    (h : ∀ s, 0 ≤ s → Φ (((1 : Circle), (1 : Circle)), s) = (k, c + R s • (u : ℂ))) :
    ∃ (R' : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ Ici 0 ⊆ W ∧ ContDiffOn ℝ ∞ R' W ∧
      (∀ s, 0 ≤ s → deriv R' s ≠ 0) ∧ ∀ s, 0 ≤ s → R' s = R s := by
  let ι : ℝ → Torus × ℝ := fun s => (((1 : Circle), (1 : Circle)), s)
  have hι : ContMDiff 𝓘(ℝ, ℝ) endModel ∞ ι := contMDiff_const.prodMk contMDiff_id
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (Φ ∘ ι) := hΦ.contMDiff.comp hι
  have hz : ContDiff ℝ ∞ fun s => ((Φ ∘ ι) s).2 - c :=
    (contMDiff_iff_contDiff.1 (contMDiff_snd.comp hγ)).sub contDiff_const
  set R' : ℝ → ℝ := fun s => ‖((Φ ∘ ι) s).2 - c‖
  have hEq : ∀ s, 0 ≤ s → R' s = R s := fun s hs => by
    show ‖(Φ (ι s)).2 - c‖ = R s
    rw [h s hs, add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (hR s hs)]
  refine ⟨R', {s | ((Φ ∘ ι) s).2 - c ≠ 0}, isOpen_ne_fun hz.continuous continuous_const,
    fun s hs h0 => (hR s hs).ne' ?_, hz.contDiffOn.norm ℝ fun s hs => hs, fun s hs h0 => ?_, hEq⟩
  · rw [← hEq s hs]
    exact norm_eq_zero.2 h0
  have hne : ((Φ ∘ ι) s).2 - c ≠ 0 := fun h0' => (hR s hs).ne' (by
    rw [← hEq s hs]
    exact norm_eq_zero.2 h0')
  have hR's : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) R' s :=
    ((hz.contDiffAt.norm ℝ hne).differentiableAt (by simp)).mdifferentiableAt
  let j : ℝ → Circle × ℂ := fun r => (k, c + r • (u : ℂ))
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) j (R' s) :=
    ((contMDiff_const (n := ∞)).prodMk (contDiff_const.add
      (contDiff_id.smul contDiff_const)).contMDiff).mdifferentiableAt (by simp)
  have hz0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) R' s = 0 := by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    exact h0
  have hjz : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (j ∘ R') s = 0 := by
    rw [mfderiv_comp s hj hR's, hz0]
    exact ContinuousLinearMap.comp_zero _
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici (0 : ℝ)) s :=
    ((uniqueDiffOn_Ici 0) s hs).uniqueMDiffWithinAt
  have hzero : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Φ ∘ ι) s = 0 := by
    refine Eq.trans ?_ hjz
    rw [← mfderivWithin_eq_mfderiv hu (MDifferentiableAt.comp s hj hR's),
      ← mfderivWithin_eq_mfderiv hu (hγ.mdifferentiableAt (by simp))]
    refine mfderivWithin_congr (fun r hr => ?_) ?_
    · show Φ (ι r) = (k, c + R' r • (u : ℂ))
      rw [hEq r hr]
      exact h r hr
    · show Φ (ι s) = (k, c + R' s • (u : ℂ))
      rw [hEq s hs]
      exact h s hs
  have hd := mfderiv_comp s ((hΦ (ι s)).mdifferentiableAt (by simp))
    (hι.mdifferentiableAt (by simp))
  have hker : mfderiv endModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) Φ (ι s)
      (mfderiv 𝓘(ℝ, ℝ) endModel ι s (1 : ℝ)) = 0 :=
    (DFunLike.congr_fun hd (1 : ℝ)).symm.trans (DFunLike.congr_fun hzero (1 : ℝ))
  have hone : mfderiv 𝓘(ℝ, ℝ) endModel ι s (1 : ℝ) = 0 :=
    ((hΦ (ι s)).mfderivToContinuousLinearEquiv (by simp)).injective
      (hker.trans (map_zero _).symm)
  have hιd : HasMFDerivAt 𝓘(ℝ, ℝ) endModel ι s _ :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 1).prod (𝓡 1))
      ((1 : Circle), (1 : Circle)) s).prodMk (hasMFDerivAt_id s)
  rw [hιd.mfderiv] at hone
  exact one_ne_zero (congrArg Prod.snd hone : (1 : ℝ) = 0)

/-- The inversion changes the sign of the generator. -/
private theorem exists_map_circleFlip (ε : Bool) :
    ∃ k : ℤ, IsUnit k ∧ integralH1.map ⟨circleFlip ε, (circleFlip ε).continuous⟩ circleGenerator =
      k • circleGenerator := by
  cases ε
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_smul]
    exact LinearMap.congr_fun (integralH1.map_id (X := Circle)) circleGenerator
  · refine ⟨-1, isUnit_one.neg, ?_⟩
    rw [show (⟨circleFlip true, (circleFlip true).continuous⟩ : C(Circle, Circle)) =
      Circle.zpowMap (-1) from ContinuousMap.ext fun z => (zpow_neg_one z).symm]
    apply Manifold3.EightResolution.circleH1Equiv.injective
    rw [map_zsmul, Manifold3.EightResolution.circleH1Equiv_zpow_generator,
      Manifold3.EightResolution.circleGenerator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The end over `1` in polar coordinates around `1`. -/
private theorem plane_tubeEnd_eq (a b : Circle) (s : ℝ) :
    plane (piece.torusEnd (endIndex (Sum.inl 0)) ((a, b), s)) =
      (a, (coreCoordinates ((a, b), Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2)).2 + 1) := by
  rw [plane_tubeEnd]
  refine Prod.ext rfl ?_
  show OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4) (Real.exp (-s) • (b : ℂ)) =
    Real.exp (-(Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2)) • (b : ℂ) + 1
  rw [OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hw : (1 / 4 : ℝ) • (OpenPartialHomeomorph.univUnitBall (E := ℂ)
      (Real.exp (-s) • (b : ℂ)) : ℂ) =
      Real.exp (-(Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2)) • (b : ℂ) := by
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, Real.abs_exp, smul_smul, smul_smul]
    congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4),
      Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_neg (Real.log _ / 2), Real.exp_half,
      Real.exp_log (by positivity : (0 : ℝ) < 1 + Real.exp (2 * s)),
      show (1 : ℝ) + Real.exp (2 * s) = Real.exp s ^ 2 * (1 + Real.exp (-s) ^ 2) by
        rw [Real.exp_neg, two_mul, Real.exp_add]; field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos s).le, Real.exp_neg]
    field_simp
  rw [← hw]
  simp [add_comm]

/-- The height of the end over `1`. -/
private theorem exists_tubeHeight :
    ContDiff ℝ ∞ (fun s => Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2) ∧
      (∀ s, 0 < deriv (fun s => Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2) s) ∧
      (∀ s, -Real.log (1 / 4) < Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2) ∧
      Tendsto (fun s => Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2) atTop atTop := by
  have hpos : ∀ s : ℝ, 0 < 1 + Real.exp (2 * s) := fun s => by positivity
  refine ⟨contDiff_const.add (((contDiff_const.add
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).log fun s => (hpos s).ne').div_const
      2), fun s => ?_, fun s => ?_, tendsto_atTop_mono (fun s => ?_) tendsto_id⟩
  · have h : HasDerivAt (fun s => Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2)
        (Real.exp (2 * s) * (2 * 1) / (1 + Real.exp (2 * s)) / 2) s :=
      (((((hasDerivAt_id s).const_mul 2).exp).const_add 1).log (hpos s).ne').div_const 2
        |>.const_add (Real.log 4)
    rw [h.deriv]
    positivity
  · rw [one_div, Real.log_inv, neg_neg]
    have := Real.log_pos (show 1 < 1 + Real.exp (2 * s) by linarith [Real.exp_pos (2 * s)])
    linarith
  · have h1 := Real.log_le_log (Real.exp_pos (2 * s))
      (show Real.exp (2 * s) ≤ 1 + Real.exp (2 * s) by linarith)
    have h4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [Real.log_exp] at h1
    show s ≤ _
    linarith

private theorem tendsto_atTop_of_range_eq_Ioi {f : ℝ → ℝ} (hf : StrictMono f) {a : ℝ}
    (h : range f = Ioi a) : Tendsto f atTop atTop :=
  tendsto_atTop_atTop_of_monotone hf.monotone fun y => by
    obtain ⟨s, hs⟩ := h.ge (show max y a + 1 ∈ Ioi a by
      show a < max y a + 1
      linarith [le_max_right y a])
    exact ⟨s, by linarith [le_max_left y a]⟩

private theorem exists_zeroHeight :
    ContDiff ℝ ∞ zeroHeight ∧ (∀ s, 0 < deriv zeroHeight s) ∧
      Tendsto zeroHeight atTop atTop := by
  have hd : ∀ s, 0 < deriv zeroHeight s := fun s => by
    show 0 < deriv (fun y => -Unknot.cylinderCoordinates.height 1 y) s
    rw [deriv.fun_neg, neg_pos]
    exact Unknot.cylinderCoordinates.deriv_height_neg s
  refine ⟨(Unknot.cylinderCoordinates.contDiff_height 1).neg, hd,
    tendsto_atTop_of_range_eq_Ioi (strictMono_of_deriv_pos hd) (a := Real.log 2) ?_⟩
  rw [show zeroHeight = Neg.neg ∘ Unknot.cylinderCoordinates.height 1 from rfl, range_comp,
    Unknot.cylinderCoordinates.range_height_lower, image_neg_Iio]
  exact congrArg Ioi (neg_neg _)

private theorem exists_farHeight :
    ContDiff ℝ ∞ (fun s => -farHeight s) ∧ (∀ s, 0 < deriv (fun s => -farHeight s) s) ∧
      Tendsto (fun s => -farHeight s) atTop atTop := by
  have he : (fun s => -farHeight s) = Unknot.cylinderCoordinates.height 0 :=
    funext fun s => neg_neg _
  rw [he]
  exact ⟨Unknot.cylinderCoordinates.contDiff_height 0,
    Unknot.cylinderCoordinates.deriv_height_pos,
    tendsto_atTop_of_range_eq_Ioi
      (strictMono_of_deriv_pos Unknot.cylinderCoordinates.deriv_height_pos)
      Unknot.cylinderCoordinates.range_height_upper⟩

private theorem snd_ne_of_forall_eq {H : Circle × ℂ → Circle × ℂ} (hH : Function.Injective H)
    {c : ℂ} (hfix : ∀ q, q.2 = c → H q = q) {q : Circle × ℂ} (hq : q.2 ≠ c) : (H q).2 ≠ c :=
  fun h => hq ((congrArg Prod.snd (hH (hfix (H q) h))).symm.trans h)

/-- **The three straightenings at once.** -/
private theorem exists_push (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (R : Fin 3 → ℝ → ℝ)
    (hR : ∀ i, ∃ W : Set ℝ, IsOpen W ∧ Ici 0 ⊆ W ∧ ContDiffOn ℝ ∞ (R i) W)
    (hR' : ∀ i s, 0 ≤ s → deriv (R i) s ≠ 0) (hpos : ∀ i s, 0 ≤ s → 0 < R i s)
    (hlt₀ : ∀ s, 0 ≤ s → R 0 s < 1 / 4) (hlim₀ : Tendsto (R 0) atTop (𝓝 0))
    (hlt₁ : ∀ s, 0 ≤ s → R 1 s < 1 / 2) (hlim₁ : Tendsto (R 1) atTop (𝓝 0))
    (hgt₂ : ∀ s, 0 ≤ s → 2 < R 2 s) (hlim₂ : Tendsto (R 2) atTop atTop) :
    ∃ (δ : Fin 3 → Bool) (H : Circle × ℂ → Circle × ℂ), Function.Bijective H ∧
      (∀ q, q.2 = 0 ∨ q.2 = 1 → H q = q) ∧
      (∀ q, q.2 ≠ 0 → q.2 ≠ 1 →
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ H q) ∧
      (∀ a b s, 0 ≤ s → H (b, 1 + R 0 s • (γ 0 a : ℂ)) =
        plane (piece.torusEnd (endIndex (Sum.inl 0)) ((b, circleFlip (δ 0) a), s))) ∧
      (∀ a b s, 0 ≤ s → H (b, R 1 s • (γ 1 a : ℂ)) =
        plane (piece.torusEnd (endIndex (Sum.inr 0)) ((b, circleFlip (δ 1) a), s))) ∧
      ∀ a b s, 0 ≤ s → H (b, R 2 s • (γ 2 a : ℂ)) =
        plane (piece.torusEnd (endIndex (Sum.inr 1)) ((circleFlip (δ 2) a, b), s)) := by
  choose W hW hWs hRs using hR
  obtain ⟨hv₀, hv₀', hv₀b, hv₀t⟩ := exists_tubeHeight
  obtain ⟨hv₁, hv₁', hv₁t⟩ := exists_zeroHeight
  obtain ⟨hv₂, hv₂', hv₂t⟩ := exists_farHeight
  obtain ⟨δ₀, H₀, hb₀, ho₀, hz₀, hl₀, he₀⟩ := exists_push_near (γ 0)
    (by norm_num : (0 : ℝ) < 1 / 4) (hW 0) (hWs 0) (hRs 0) (hR' 0) (hpos 0) hlt₀ hlim₀ hv₀ hv₀'
    hv₀b hv₀t
  obtain ⟨δ₁, H₁, hb₁, ho₁, hz₁, hl₁, he₁⟩ := exists_push_near (γ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (hW 1) (hWs 1) (hRs 1) (hR' 1) (hpos 1) hlt₁ hlim₁ hv₁ hv₁'
    (fun s => by rw [one_div, Real.log_inv, neg_neg]; exact log_two_lt_zeroHeight s) hv₁t
  obtain ⟨δ₂, H₂, hb₂, hi₂, hl₂, he₂⟩ := exists_push_far (γ 2) two_pos (hW 2) (hWs 2) (hRs 2)
    (hR' 2) hgt₂ hlim₂ hv₂ hv₂' (fun s => by linarith [farHeight_lt_neg_log_two s]) hv₂t
  -- the first one, moved over `1`
  let τ : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := fun q => (q.1, q.2 + 1)
      invFun := fun q => (q.1, q.2 - 1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd) }
  let G : Circle × ℂ → Circle × ℂ := τ ∘ H₀ ∘ τ.symm
  have hτ : ∀ q : Circle × ℂ, (τ.symm q).2 = q.2 - 1 := fun q => rfl
  have hGb : Function.Bijective G := τ.bijective.comp (hb₀.comp τ.symm.bijective)
  have hGo : ∀ q, 1 / 4 ≤ ‖q.2 - 1‖ → G q = q := fun q hq => by
    show τ (H₀ (τ.symm q)) = q
    rw [ho₀ _ ((hτ q).symm ▸ hq), τ.apply_symm_apply]
  have hG1 : ∀ q, q.2 = 1 → G q = q := fun q hq => by
    show τ (H₀ (τ.symm q)) = q
    rw [hz₀ _ ((hτ q).trans (by rw [hq, sub_self])), τ.apply_symm_apply]
  have hG0 : ∀ q, q.2 = 0 → G q = q := fun q hq => hGo q (by rw [hq]; norm_num)
  have h₂0 : ∀ q : Circle × ℂ, q.2 = 0 → H₂ q = q := fun q hq => hi₂ q (by rw [hq]; norm_num)
  have hGl : ∀ q : Circle × ℂ, q.2 ≠ 1 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ G q := fun q hq =>
    IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (τ.symm.isLocalDiffeomorph q)
        (hl₀ _ ((hτ q).symm ▸ sub_ne_zero.2 hq)))
      (τ.isLocalDiffeomorph _)
  refine ⟨![δ₀, δ₁, δ₂], H₂ ∘ H₁ ∘ G, hb₂.comp (hb₁.comp hGb), ?_, fun q h0 h1 => ?_,
    fun a b s hs => ?_, fun a b s hs => ?_, fun a b s hs => ?_⟩
  · rintro q (hq | hq)
    · show H₂ (H₁ (G q)) = q
      rw [hG0 q hq, hz₁ q hq, h₂0 q hq]
    · show H₂ (H₁ (G q)) = q
      rw [hG1 q hq, ho₁ q (by rw [hq]; norm_num), hi₂ q (by rw [hq]; norm_num)]
  · have hg : (G q).2 ≠ 0 := snd_ne_of_forall_eq hGb.injective hG0 h0
    exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (hGl q h1) (hl₁ _ hg))
      (hl₂ _ (snd_ne_of_forall_eq hb₁.injective hz₁ hg))
  · show H₂ (H₁ (τ (H₀ (b, 1 + R 0 s • (γ 0 a : ℂ) - 1)))) = _
    rw [add_sub_cancel_left, he₀ b a s hs, plane_tubeEnd_eq]
    set w := (coreCoordinates ((b, circleFlip δ₀ a),
      Real.log 4 + Real.log (1 + Real.exp (2 * s)) / 2)).2 with hw
    have hn : ‖w‖ < 1 / 4 := by
      rw [hw, norm_snd_coreCoordinates, ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4),
        Real.exp_lt_exp]
      linarith [hv₀b s]
    show H₂ (H₁ (b, w + 1)) = (b, w + 1)
    have h1 := norm_add_le w 1
    have h2 := norm_sub_norm_le (1 : ℂ) (-w)
    rw [norm_one] at h1 h2
    rw [norm_neg, sub_neg_eq_add, add_comm (1 : ℂ) w] at h2
    rw [ho₁ _ (show 1 / 2 ≤ ‖w + 1‖ by linarith), hi₂ _ (show ‖w + 1‖ ≤ 2 by linarith)]
  · have hn : ‖R 1 s • (γ 1 a : ℂ)‖ = R 1 s := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (hpos 1 s hs)]
    show H₂ (H₁ (G (b, R 1 s • (γ 1 a : ℂ)))) = _
    rw [hGo _ (by
      have := norm_sub_norm_le (1 : ℂ) (R 1 s • (γ 1 a : ℂ))
      rw [norm_one, norm_sub_rev, hn] at this
      show 1 / 4 ≤ ‖R 1 s • (γ 1 a : ℂ) - 1‖
      linarith [hlt₁ s hs]), he₁ b a s hs, plane_zeroEnd, hi₂ _ (by
      rw [norm_snd_coreCoordinates]
      linarith [exp_neg_zeroHeight_lt s])]
    rfl
  · have hn : ‖R 2 s • (γ 2 a : ℂ)‖ = R 2 s := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (hpos 2 s hs)]
    show H₂ (H₁ (G (b, R 2 s • (γ 2 a : ℂ)))) = _
    rw [hGo _ (by
      have := norm_sub_norm_le (R 2 s • (γ 2 a : ℂ)) 1
      rw [norm_one, hn] at this
      show 1 / 4 ≤ ‖R 2 s • (γ 2 a : ℂ) - 1‖
      linarith [hgt₂ s hs]), ho₁ _ (by
      show 1 / 2 ≤ ‖R 2 s • (γ 2 a : ℂ)‖
      linarith [hgt₂ s hs, hn]), he₂ b a s hs, plane_farEnd, neg_neg]
    rfl

/-- In coordinates an end leaves every compact set. -/
private theorem eventually_notMem_of_isCompact {E : TorusManifold} {Ψ : E.carrier → Circle × ℂ}
    (hΨ : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Ψ) (hinj : Function.Injective Ψ)
    (i : Fin E.numEnds) {K : Set (Circle × ℂ)} (hK : IsCompact K) (hKs : K ⊆ range Ψ) :
    ∀ᶠ s in atTop, ∀ q, Ψ (E.torusEnd i (q, s)) ∉ K := by
  have hC : IsCompact (Ψ ⁻¹' K ∩ E.torusEnd i '' {p | 0 ≤ p.2}) :=
    ((hΨ.isOpenEmbedding' hinj).isInducing.isCompact_iff.2
      (by rwa [image_preimage_eq_of_subset hKs])).inter_right (E.isClosed_image_torusEnd i)
  have hT : IsCompact (E.torusEnd i ⁻¹' (Ψ ⁻¹' K ∩ E.torusEnd i '' {p | 0 ≤ p.2})) :=
    (E.isOpenEmbedding_torusEnd i).isInducing.isCompact_iff.2
      (by rwa [image_preimage_eq_of_subset (inter_subset_right.trans (image_subset_range _ _))])
  obtain ⟨B, hB⟩ := (hT.image continuous_snd).bddAbove
  filter_upwards [eventually_gt_atTop B, eventually_ge_atTop 0] with s hs hs0 q hq
  exact hs.not_ge (hB ⟨(q, s), ⟨hq, (q, s), hs0, rfl⟩, rfl⟩)

/-- Bounded radii around a puncture tend to zero. -/
private theorem tendsto_radius_zero {E : TorusManifold} {Ψ : E.carrier → Circle × ℂ}
    (hΨ : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Ψ) (hinj : Function.Injective Ψ)
    (hrange : range Ψ = {q | q.2 ≠ 0 ∧ q.2 ≠ 1}) (i : Fin E.numEnds) {c : ℂ} {B : ℝ} {R : ℝ → ℝ}
    (hR : ∀ s, 0 ≤ s → 0 < R s ∧ R s < B) (k u : Circle)
    (h : ∀ s, 0 ≤ s → Ψ (E.torusEnd i (((1 : Circle), (1 : Circle)), s)) = (k, c + R s • (u : ℂ)))
    (hB : ∀ r, 0 < r → r ≤ B → c + r • (u : ℂ) ≠ 0 ∧ c + r • (u : ℂ) ≠ 1) :
    Tendsto R atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK : IsCompact ((fun r : ℝ => (k, c + r • (u : ℂ))) '' Icc ε B) :=
    isCompact_Icc.image (by fun_prop)
  filter_upwards [eventually_notMem_of_isCompact hΨ hinj i hK (by
    rintro _ ⟨r, hr, rfl⟩
    exact hrange.ge (hB r (hε.trans_le hr.1) hr.2)), eventually_ge_atTop 0] with s hs hs0
  rw [Real.dist_eq, sub_zero, abs_of_pos (hR s hs0).1]
  exact not_le.1 fun hε' => hs _ ⟨R s, ⟨hε', (hR s hs0).2.le⟩, (h s hs0).symm⟩

/-- Radii bounded away from the punctures tend to infinity. -/
private theorem tendsto_radius_atTop {E : TorusManifold} {Ψ : E.carrier → Circle × ℂ}
    (hΨ : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Ψ) (hinj : Function.Injective Ψ)
    (hrange : range Ψ = {q | q.2 ≠ 0 ∧ q.2 ≠ 1}) (i : Fin E.numEnds) {R : ℝ → ℝ}
    (hR : ∀ s, 0 ≤ s → 2 < R s) (k u : Circle)
    (h : ∀ s, 0 ≤ s → Ψ (E.torusEnd i (((1 : Circle), (1 : Circle)), s)) = (k, R s • (u : ℂ))) :
    Tendsto R atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hK : IsCompact ((fun r : ℝ => (k, r • (u : ℂ))) '' Icc 2 B) :=
    isCompact_Icc.image (by fun_prop)
  filter_upwards [eventually_notMem_of_isCompact hΨ hinj i hK (by
    rintro _ ⟨r, hr, rfl⟩
    have hn : ‖r • (u : ℂ)‖ = r := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (two_pos.trans_le hr.1)]
    exact hrange.ge ⟨fun h0 => by
      rw [show r • (u : ℂ) = 0 from h0, norm_zero] at hn
      linarith [hr.1], fun h1 => by
      rw [show r • (u : ℂ) = 1 from h1, norm_one] at hn
      linarith [hr.1]⟩), eventually_ge_atTop 0] with s hs hs0
  exact (not_le.1 fun hB => hs _ ⟨R s, ⟨(hR s hs0).le, hB⟩, (h s hs0).symm⟩).le

/-- **A piece with coordinates of a pair of pants times a circle is matched with it**: the change
of coordinates of the tori is linear, and a class which is a unit on the fibre of an end is a unit
on that of the pair of pants. -/
theorem exists_endMatching_of_coordinates (E : TorusManifold) (Ψ : E.carrier → Circle × ℂ)
    (hΨ : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Ψ) (hinj : Function.Injective Ψ)
    (hrange : range Ψ = {q | q.2 ≠ 0 ∧ q.2 ≠ 1}) (ends : Fin 3 ≃ Fin E.numEnds)
    (γ : Fin 3 → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (flip : Fin 3 → Bool) (R : Fin 3 → ℝ → ℝ)
    (hpos : ∀ i s, 0 ≤ s → 0 < R i s)
    (hlt₀ : ∀ s, 0 ≤ s → R 0 s < 1 / 4) (hlt₁ : ∀ s, 0 ≤ s → R 1 s < 1 / 2)
    (hgt₂ : ∀ s, 0 ≤ s → 2 < R 2 s)
    (hend : ∀ (i : Fin 3) (a b : Circle) (s : ℝ), 0 ≤ s →
      Ψ (E.torusEnd (ends i) ((a, b), s)) =
        (if flip i then b⁻¹ else b, (![1, 0, 0] i : ℂ) + R i s • (γ i a : ℂ))) :
    ∃ F : EndMatching E piece, (∃ L, F.IsLinear L) ∧ ∀ (φ : E.H →+ ℤ) (i : Fin 3),
      IsUnit (φ (E.classMap (integralH1.map (E.torus (ends i))
        (integralH1.map meridianCurve integralH1.circleGenerator)))) →
      IsUnit (φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) := by
  have hnorm : ∀ r : ℝ, 0 < r → ∀ u : Circle, ‖r • (u : ℂ)‖ = r := fun r hr u => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hlim₀ : Tendsto (R 0) atTop (𝓝 0) :=
    tendsto_radius_zero hΨ hinj hrange (ends 0) (fun s hs => ⟨hpos 0 s hs, hlt₀ s hs⟩)
      (if flip 0 then 1⁻¹ else 1) (γ 0 1) (fun s hs => hend 0 1 1 s hs) fun r hr hr' =>
        ⟨fun h => by
          have hn := hnorm r hr (γ 0 1)
          rw [eq_neg_of_add_eq_zero_right (a := (1 : ℂ)) h, norm_neg, norm_one] at hn
          linarith, fun h => by
          have hn := hnorm r hr (γ 0 1)
          rw [add_eq_left.1 (h : (1 : ℂ) + _ = 1), norm_zero] at hn
          linarith⟩
  have hlim₁ : Tendsto (R 1) atTop (𝓝 0) :=
    tendsto_radius_zero hΨ hinj hrange (ends 1) (fun s hs => ⟨hpos 1 s hs, hlt₁ s hs⟩)
      (if flip 1 then 1⁻¹ else 1) (γ 1 1) (fun s hs => hend 1 1 1 s hs) fun r hr hr' =>
        ⟨fun h => by
          have hn := hnorm r hr (γ 1 1)
          rw [show r • (γ 1 1 : ℂ) = 0 from (zero_add _).symm.trans h, norm_zero] at hn
          linarith, fun h => by
          have hn := hnorm r hr (γ 1 1)
          rw [show r • (γ 1 1 : ℂ) = 1 from (zero_add _).symm.trans h, norm_one] at hn
          linarith⟩
  have hlim₂ : Tendsto (R 2) atTop atTop :=
    tendsto_radius_atTop hΨ hinj hrange (ends 2) hgt₂
      (if flip 2 then 1⁻¹ else 1) (γ 2 1) fun s hs =>
        (hend 2 1 1 s hs).trans (Prod.ext rfl (zero_add _))
  choose R' W hW hWs hR' hdR' hEq using fun i : Fin 3 =>
    exists_radius (hΨ.comp' (E.isLocalDiffeomorph_torusEnd (ends i))) (hpos i)
      (if flip i then 1⁻¹ else 1) (γ i 1) fun s hs => hend i 1 1 s hs
  have hev : ∀ i, R i =ᶠ[atTop] R' i := fun i =>
    (eventually_ge_atTop 0).mono fun s hs => (hEq i s hs).symm
  obtain ⟨δ, H, hHb, hHfix, hHl, he₀, he₁, he₂⟩ :=
    exists_push γ R' (fun i => ⟨W i, hW i, hWs i, hR' i⟩) hdR'
      (fun i s hs => (hEq i s hs).symm ▸ hpos i s hs)
      (fun s hs => (hEq 0 s hs).trans_lt (hlt₀ s hs)) (hlim₀.congr' (hev 0))
      (fun s hs => (hEq 1 s hs).trans_lt (hlt₁ s hs)) (hlim₁.congr' (hev 1))
      (fun s hs => (hgt₂ s hs).trans_eq (hEq 2 s hs).symm) (hlim₂.congr' (hev 2))
  have hg : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (H ∘ Ψ) := fun x =>
    IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) (hΨ x)
      (hHl _ (hrange.le (mem_range_self x)).1 (hrange.le (mem_range_self x)).2)
  have hgr : range (H ∘ Ψ) = {q | q.2 ≠ 0 ∧ q.2 ≠ 1} := by
    rw [range_comp, hrange]
    refine Subset.antisymm (image_subset_iff.2 fun q hq =>
      ⟨snd_ne_of_forall_eq hHb.injective (fun p hp => hHfix p (Or.inl hp)) hq.1,
        snd_ne_of_forall_eq hHb.injective (fun p hp => hHfix p (Or.inr hp)) hq.2⟩) fun y hy => ?_
    obtain ⟨q, rfl⟩ := hHb.surjective y
    exact ⟨q, ⟨fun h => hy.1 (by rw [hHfix q (Or.inl h), h]),
      fun h => hy.2 (by rw [hHfix q (Or.inr h), h])⟩, rfl⟩
  obtain ⟨ε, D, hDo, hD⟩ := exists_diffeomorph_of_range (H ∘ Ψ) hg (hHb.injective.comp hinj) hgr
  let ρ : Fin 1 ⊕ Fin 2 → TorusDiffeomorph := Sum.elim
    (fun _ => (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).trans
      ((circleFlip (δ 0)).prodCongr (circleFlip (ε ^^ flip 0))))
    ![(Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).trans
        ((circleFlip (δ 1)).prodCongr (circleFlip (ε ^^ flip 1))),
      (circleFlip (δ 2)).prodCongr (circleFlip (ε ^^ flip 2))]
  have hH : ∀ (i : Fin 3) (a b : Circle) (s : ℝ), 0 ≤ s →
      plane (D (E.torusEnd (ends i) ((a, b), s))) =
        fibreFlip ε (H (circleFlip (flip i) b, (![1, 0, 0] i : ℂ) + R' i s • (γ i a : ℂ))) :=
    fun i a b s hs => by
      rw [hD, Function.comp_apply, hend i a b s hs, hEq i s hs]
      cases flip i <;> rfl
  have hfib : ∀ (b : Circle) (z : ℂ), fibreFlip ε (circleFlip ε b, z) = (b, z) := fun b _ =>
    Prod.ext (circleFlip_circleFlip ε b) rfl
  have hmatch : ∀ x q s, 0 ≤ s →
      D (E.torusEnd (ends (finSumFinEquiv x)) (ρ x q, s)) =
        piece.torusEnd (endIndex x) (q, s) := by
    rintro x ⟨a, b⟩ s hs
    refine injective_plane ?_
    rcases x with x | x
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      refine (hH 0 (circleFlip (δ 0) b) (circleFlip (ε ^^ flip 0) a) s hs).trans ?_
      rw [circleFlip_xor]
      show fibreFlip ε (H (circleFlip ε a, (1 : ℂ) + R' 0 s • (γ 0 (circleFlip (δ 0) b) : ℂ))) = _
      rw [he₀ _ _ s hs, circleFlip_circleFlip, plane_tubeEnd_eq, plane_tubeEnd_eq]
      exact hfib a _
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · refine (hH 1 (circleFlip (δ 1) b) (circleFlip (ε ^^ flip 1) a) s hs).trans ?_
      rw [circleFlip_xor]
      show fibreFlip ε (H (circleFlip ε a, (0 : ℂ) + R' 1 s • (γ 1 (circleFlip (δ 1) b) : ℂ))) = _
      rw [zero_add, he₁ _ _ s hs, circleFlip_circleFlip, plane_zeroEnd, plane_zeroEnd]
      exact hfib a _
    · refine (hH 2 (circleFlip (δ 2) a) (circleFlip (ε ^^ flip 2) b) s hs).trans ?_
      rw [circleFlip_xor]
      show fibreFlip ε (H (circleFlip ε b, (0 : ℂ) + R' 2 s • (γ 2 (circleFlip (δ 2) a) : ℂ))) = _
      rw [zero_add, he₂ _ _ s hs, circleFlip_circleFlip, plane_farEnd, plane_farEnd]
      exact hfib b _
  let F : EndMatching E piece :=
    { diffeo := D
      preserves := hDo
      ends := endIndex.symm.trans (finSumFinEquiv.trans ends)
      torusMap := fun j => ρ (endIndex.symm j)
      diffeo_torusEnd := fun j q s hs => by
        obtain ⟨x, rfl⟩ := endIndex.surjective j
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
        exact hmatch x q s hs }
  refine ⟨F, F.exists_isLinear_of_mul fun j p q => ?_, fun φ i hφ => ?_⟩
  · show ρ (endIndex.symm j) (p * q) = ρ (endIndex.symm j) p * ρ (endIndex.symm j) q
    rcases endIndex.symm j with x | x <;> fin_cases x <;>
      exact Prod.ext (circleFlip_mul _ _ _) (circleFlip_mul _ _ _)
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 1) (n := 2)).surjective i
  obtain ⟨η, hη⟩ : ∃ η, η = (ε ^^ flip (finSumFinEquiv x)) := ⟨_, rfl⟩
  obtain ⟨k, hk, hgen⟩ := exists_map_circleFlip η
  obtain ⟨axis, haxis, hclass⟩ : ∃ axis : C(Circle, Torus),
      (∀ w, ρ x (axis (circleFlip η w)) = (1, w)) ∧
      piece.classMap (integralH1.map (piece.torus (endIndex x))
        (integralH1.map axis circleGenerator)) = homologyEquiv.symm (0, 0, 1) := by
    subst hη
    rcases x with x | x <;> fin_cases x
    · exact ⟨torusAxisFst, fun w => Prod.ext (circleFlip_one _) (circleFlip_circleFlip _ w),
        classMap_tubeEnd_torusAxisFst⟩
    · exact ⟨torusAxisFst, fun w => Prod.ext (circleFlip_one _) (circleFlip_circleFlip _ w),
        classMap_zeroEnd_torusAxisFst⟩
    · exact ⟨torusAxisSnd, fun w => Prod.ext (circleFlip_one _) (circleFlip_circleFlip _ w),
        classMap_farEnd_torusAxisSnd⟩
  have hcurve : F.map.comp ((E.torus (ends (finSumFinEquiv x))).comp meridianCurve) =
      ((piece.torus (endIndex x)).comp axis).comp
        ⟨circleFlip η, (circleFlip η).continuous⟩ := ContinuousMap.ext fun w => by
    show D (E.torusEnd (ends (finSumFinEquiv x)) (((1 : Circle), w), 0)) =
      piece.torusEnd (endIndex x) (axis (circleFlip η w), 0)
    rw [← haxis w, hmatch x _ 0 le_rfl]
  have hz : F.homologyEquiv (E.classMap (integralH1.map (E.torus (ends (finSumFinEquiv x)))
      (integralH1.map meridianCurve integralH1.circleGenerator))) =
      k • homologyEquiv.symm (0, 0, 1) := by
    show TorusManifold.mapH F.map (E.classMap _) = _
    rw [TorusManifold.mapH_classMap, ← circleGenerator_eq, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply, ContinuousMap.comp_assoc, hcurve, integralH1.map_comp_apply,
      hgen,
      integralH1.map_comp_apply, map_zsmul, map_zsmul, map_zsmul, hclass]
  rw [← AddEquiv.eq_symm_apply, map_zsmul] at hz
  rw [hz, map_zsmul, smul_eq_mul, IsUnit.mul_iff] at hφ
  exact hφ.2

end SeibergWitten.TorsionSide.Pants

end
