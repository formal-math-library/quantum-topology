/-
The left boundary twist of a connected boundary is unique.
-/
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Direction
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Uniqueness of the boundary twist

The twist of a collar of a connected boundary does not depend on the collar, in any genus.

Route: two collars run round the circle in one direction, so after a reparametrisation, carried
out below the height where the twist moves anything and thus leaving the twist as it is, their
bottoms agree (`StableMappingClass.exists_collar_same_bottom`).  Their germs then differ by an
isotopy fixing the boundary (`StableMappingClass.exists_collar_isotopy`), and the twist of a
collar is isotopic to the twist of any lower part of it, so the two twists are conjugate by a
diffeomorphism isotopic to the identity.

## Main results

* `StableMappingClass.IsLeftBoundaryTwist.eq_of_isPreconnected`: there is at most one.
* `StableMappingClass.IsLeftBoundaryTwist.mem_center`: it is central.
-/

open Set Filter Topology Function Manifold Surface Surface.AnnulusTwist
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The half line goes onto the interval without its top. -/
theorem exists_halfLine_squash :
    ∃ ρ : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1, ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ρ ∧
      ρ (halfLineMk 0) = ⊥ ∧ Injective ρ ∧
      (∀ h, Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ h)) ∧
      (∀ h, 0 < halfLineCoord h → 0 < (ρ h : ℝ) ∧ (ρ h : ℝ) < 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s : Icc (0 : ℝ) 1, (s : ℝ) < δ →
        ∃ h, ρ h = s ∧ halfLineCoord h < ε := by
  let ρ : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1 := fun h =>
    projIcc 0 1 zero_le_one (halfLineCoord h / (1 + halfLineCoord h))
  have hv : ∀ h, (ρ h : ℝ) = halfLineCoord h / (1 + halfLineCoord h) := fun h => by
    have h0 : 0 ≤ halfLineCoord h := h.2
    exact congrArg Subtype.val (projIcc_of_mem _
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩)
  have hlt : ∀ h, (ρ h : ℝ) < 1 := fun h => by
    rw [hv, div_lt_one (by linarith [show 0 ≤ halfLineCoord h from h.2])]
    linarith
  refine ⟨ρ, ?_, ?_, fun h h' e => ?_, fun h => ?_, fun h hh => ⟨?_, hlt h⟩, fun ε hε =>
    ⟨ε / (1 + ε), by positivity, fun s hs => ?_⟩⟩
  · have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ halfLineCoord :=
      (EuclideanSpace.proj (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff
    have hq : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
        (fun h => halfLineCoord h / (1 + halfLineCoord h)) := fun h =>
      (((contDiffAt_id (𝕜 := ℝ) (n := ∞)).div (contDiffAt_const.add contDiffAt_id) (by
        have : 0 ≤ halfLineCoord h := h.2
        simp only [id]; simp only [halfLineCoord] at this ⊢; linarith)).contMDiffAt).comp h (hc h)
    refine contMDiffOn_projIcc.comp_contMDiff hq fun h => ?_
    rw [← hv h]
    exact (ρ h).2
  · exact Subtype.ext (by
      rw [hv, halfLineCoord_mk_of_nonneg le_rfl]
      simp)
  · have e1 : halfLineCoord h / (1 + halfLineCoord h) =
        halfLineCoord h' / (1 + halfLineCoord h') := by rw [← hv, ← hv, e]
    have h0 : 0 ≤ halfLineCoord h := h.2
    have h0' : 0 ≤ halfLineCoord h' := h'.2
    rw [div_eq_div_iff (by positivity) (by positivity)] at e1
    have e2 : halfLineCoord h = halfLineCoord h' := by linarith
    rw [← halfLineMk_coord h, e2, halfLineMk_coord]
  · have h0 : 0 ≤ halfLineCoord h := h.2
    have hd : HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 + halfLineCoord h) ^ 2)⁻¹
        (halfLineCoord h) := by
      refine ((hasDerivAt_id (halfLineCoord h)).div
        ((hasDerivAt_id (halfLineCoord h)).const_add 1) ?_).congr_deriv ?_
      · simp only [id]; linarith
      · simp only [id]; field_simp; ring
    rw [(hasMFDerivAt_halfLine_icc_of_lt (φ := fun t => t / (1 + t)) hv hd (hlt h)).mfderiv]
    have hne : ((1 + halfLineCoord h) ^ 2)⁻¹ ≠ (0 : ℝ) := by positivity
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) _ hne).bijective
  · rw [hv]
    positivity
  · have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) < 1 := hs.trans ((div_lt_one (by positivity)).2 (by linarith))
    refine ⟨halfLineMk ((s : ℝ) / (1 - s)), Subtype.ext ?_, ?_⟩
    · rw [hv, halfLineCoord_mk_of_nonneg (div_nonneg hs0 (by linarith))]
      rw [show 1 + (s : ℝ) / (1 - s) = 1 / (1 - s) by
        have : (1 : ℝ) - s ≠ 0 := by linarith
        field_simp
        ring]
      have : (1 : ℝ) - s ≠ 0 := by linarith
      field_simp
    · rw [halfLineCoord_mk_of_nonneg (div_nonneg hs0 (by linarith)), div_lt_iff₀ (by linarith)]
      rw [lt_div_iff₀ (by positivity)] at hs
      nlinarith

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {a b : Circle × Icc (0 : ℝ) 1 → S} {ρ : EuclideanHalfSpace 1 → Icc (0 : ℝ) 1}

omit [T2Space S] in
/-- An annulus collar read over the half line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfCollar (hρ : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ρ)
    (hρ0 : ρ (halfLineMk 0) = ⊥) (hρd : ∀ h, Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ h))
    (hρi : ∀ h, 0 < halfLineCoord h → 0 < (ρ h : ℝ) ∧ (ρ h : ℝ) < 1)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hor : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (hbd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun q : EuclideanHalfSpace 1 × Circle => a (q.2, ρ q.1)) := by
  have hκ : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) :=
    contMDiff_snd.prodMk (hρ.comp contMDiff_fst)
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hor
  intro q
  have hd : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (fun q : EuclideanHalfSpace 1 × Circle => a (q.2, ρ q.1)) q) := by
    set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡∂ 1) (𝓡∂ 1) ρ q.1
    have hκd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1))
        (fun q : EuclideanHalfSpace 1 × Circle => (q.2, ρ q.1)) q
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).prod
          (L.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 1))))) :=
      (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 1) q).prodMk
        (((hρ.mdifferentiableAt (by simp)).hasMFDerivAt).comp q
          (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 1) q))
    rw [show mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2)
      (fun q : EuclideanHalfSpace 1 × Circle => a (q.2, ρ q.1)) q = _ from
        (((has.mdifferentiableAt (by simp)).hasMFDerivAt).comp q hκd).mfderiv]
    refine (hbij _).comp ⟨fun u v h => ?_, fun u => ?_⟩
    · exact Prod.ext ((hρd q.1).1 (congrArg Prod.snd h)) (congrArg Prod.fst h)
    · obtain ⟨w, hw⟩ := (hρd q.1).2 u.2
      exact ⟨(w, u.1), Prod.ext rfl hw⟩
  rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
  · obtain ⟨h, z⟩ := q
    obtain rfl : h = halfLineMk 0 := by rw [h0, halfLineMk_coord]
    refine Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv (has.comp hκ) z hd
      (Eventually.of_forall fun b => hbd ⟨(b, ρ (halfLineMk 0)), ?_, rfl⟩)
    rw [hρ0]
    exact Icc.coe_bot (0 : ℝ) 1
  · have hi := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint has
      (AnnulusExtension.isInteriorPoint_annulus (p := (q.2, ρ q.1)) (hρi _ h0).1 (hρi _ h0).2)
      (hbij _)
    have hint : ((𝓡∂ 1).prod (𝓡 1)).IsInteriorPoint q := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      have hb' : q ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) := hb
      rw [ModelWithCorners.boundary_prod] at hb'
      rw [show (𝓡 1).boundary Circle = ∅ from ModelWithCorners.Boundaryless.boundary_eq_empty]
        at hb'
      obtain ⟨-, h⟩ | ⟨hb', -⟩ := hb'
      · exact h
      have := (𝓡∂ 1).isBoundaryPoint_iff.1 hb'
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at this
      exact h0.ne' this.symm
    exact AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint (has.comp hκ) hint hd

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The change of parameter between two bottoms is smooth. -/
theorem contMDiff_bottomParam (hca : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun q : EuclideanHalfSpace 1 × Circle => a (q.2, ρ q.1)))
    (hρ0 : ρ (halfLineMk 0) = ⊥) (hbs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    {β : Circle → Circle} (hβc : Continuous β) (hβ : ∀ z, a (β z, ⊥) = b (z, ⊥)) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ β := by
  intro z
  have hq := hca (halfLineMk 0, β z)
  have hbz : ContMDiffAt (𝓡 1) (𝓡∂ 2) ∞ (fun z => b (z, (⊥ : Icc (0 : ℝ) 1))) z :=
    (hbs.comp (contMDiff_id.prodMk contMDiff_const)) z
  have hloc : ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ hq.localInverse (b (z, ⊥)) := by
    have h := hq.localInverse_contMDiffAt
    simp only [hρ0, hβ] at h
    exact h
  refine (contMDiffAt_snd.comp z (hloc.comp z hbz)).congr_of_eventuallyEq ?_
  have hcont : Continuous fun z => ((halfLineMk 0, β z) : EuclideanHalfSpace 1 × Circle) :=
    continuous_const.prodMk hβc
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target)] with y hy
  have h := hq.localInverse_left_inv hy
  simp only [hρ0, hβ] at h
  exact (congrArg Prod.snd h).symm

omit [T2Space S] in
/-- Two bottoms through one point differ by an increasing smooth lift. -/
theorem exists_bottom_lift (ha : IsEmbedding a) (hb : IsEmbedding b)
    (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hao : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (habd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (hbs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbo : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (hbbd : b '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (hr : range (bottomCircle ha.continuous) = range (bottomCircle hb.continuous))
    (hab : a (1, ⊥) = b (1, ⊥)) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧
      (∀ (t : ℝ) (k : ℤ), D (t + k * (2 * Real.pi)) = D t + k * (2 * Real.pi)) ∧
      (∀ t, 0 < deriv D t) ∧ ∀ t, a (Circle.exp (D t), ⊥) = b (Circle.exp t, ⊥) := by
  obtain ⟨ρ, hρ, hρ0, -, hρd, hρi, -⟩ := exists_halfLine_squash
  have hca := isLocalDiffeomorph_halfCollar hρ hρ0 hρd hρi has hao habd
  have hcb := isLocalDiffeomorph_halfCollar hρ hρ0 hρd hρi hbs hbo hbbd
  have hA : IsEmbedding (bottomCircle ha.continuous) := ha.comp (isEmbedding_prodMkLeft ⊥)
  have hB : IsEmbedding (bottomCircle hb.continuous) := hb.comp (isEmbedding_prodMkLeft ⊥)
  let β : Circle ≃ₜ Circle :=
    (hB.toHomeomorph.trans (Homeomorph.setCongr hr.symm)).trans hA.toHomeomorph.symm
  have hβ : ∀ z, a (β z, ⊥) = b (z, ⊥) := fun z =>
    congrArg Subtype.val (hA.toHomeomorph.apply_symm_apply _)
  have hβ' : ∀ z, b (β.symm z, ⊥) = a (z, ⊥) := fun z => by
    rw [← hβ, β.apply_symm_apply]
  have hβ1 : β 1 = 1 := congrArg Prod.fst (ha.injective ((hβ 1).trans hab.symm))
  have hs := contMDiff_bottomParam hca hρ0 hbs β.continuous hβ
  have hs' := contMDiff_bottomParam hcb hρ0 has β.symm.continuous hβ'
  obtain ⟨L₀, hL₀⟩ := Circle.exists_lift (β : C(Circle, Circle))
  obtain ⟨M, hM⟩ := Circle.exists_lift (β.symm : C(Circle, Circle))
  let D : ℝ → ℝ := fun y => L₀ y - L₀ 0
  have hDc : Continuous D := by fun_prop
  have hD : ∀ y, Circle.exp (D y) = β (Circle.exp y) := fun y => by
    rw [Circle.exp_sub, hL₀, hL₀, Circle.exp_zero]
    simp [hβ1]
  have hD0 : D 0 = 0 := sub_self _
  have hDs : ContDiff ℝ ∞ D := Circle.contDiff_of_lift hs hDc hD
  have hMs : ContDiff ℝ ∞ M := Circle.contDiff_of_lift hs' M.continuous fun t => hM t
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t => M (D t)) (G := fun t => t)
    (M.continuous.comp hDc) continuous_id fun t => by
      rw [hM, hD]
      exact β.symm_apply_apply _
  have hne : ∀ t, deriv D t ≠ 0 := fun t h0 => by
    have h1 : HasDerivAt (fun t => M (D t)) (deriv M (D t) * deriv D t) t :=
      ((hMs.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
        ((hDs.differentiable (by simp)).differentiableAt.hasDerivAt)
    have h2 : HasDerivAt (fun t => M (D t)) 1 t := by
      rw [show (fun t => M (D t)) = fun t => t + m * (2 * Real.pi) from funext hm]
      exact (hasDerivAt_id t).add_const _
    have h4 := h1.unique h2
    rw [h0, mul_zero] at h4
    exact zero_ne_one h4
  have hxb : a (1, ⊥) ∈ (𝓡∂ 2).boundary S := habd ⟨(1, ⊥), Icc.coe_bot (0 : ℝ) 1, rfl⟩
  obtain ⟨c, c', hcc, hG, hG'⟩ := exists_bottom_speeds has hao hbs hbo rfl hab.symm hxb
  have h0 : 0 < deriv D 0 := by
    have hGD : (fun y => extChartAt (𝓡∂ 2) (a (1, ⊥)) (b (Circle.exp y, ⊥)) 1) =
        (fun y => extChartAt (𝓡∂ 2) (a (1, ⊥)) (a (Circle.exp y, ⊥)) 1) ∘ D :=
      funext fun y => by simp only [comp_apply, hD, hβ]
    rw [hGD] at hG'
    have hG0 : HasDerivAt (fun y => extChartAt (𝓡∂ 2) (a (1, ⊥)) (a (Circle.exp y, ⊥)) 1) c
        (D 0) := by rw [hD0]; exact hG
    have h1 := hG0.comp 0 ((hDs.differentiable (by simp)) 0).hasDerivAt
    have h2 := hG'.unique h1
    rw [h2, ← mul_assoc] at hcc
    exact (mul_pos_iff_of_pos_left (mul_self_pos.2 fun hc => by simp [hc] at hcc)).1 hcc
  have hpos : ∀ t, 0 < deriv D t := fun t => by
    refine (hne t).lt_or_gt.resolve_left fun hneg => ?_
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge (hDs.continuous_deriv (by simp))
      ⟨t, hneg.le⟩ ⟨0, h0.le⟩
    exact hne y hy
  have hdeg : Circle.degree (β : C(Circle, Circle)) = 1 := by
    refine (Circle.degree_homeomorph β).resolve_right fun h => ?_
    have h1 := Circle.lift_add_two_pi (f := (β : C(Circle, Circle))) hDc hD 0
    rw [h] at h1
    have h2 : D 0 < D (0 + 2 * Real.pi) :=
      strictMono_of_deriv_pos hpos (by linarith [Real.pi_pos])
    push_cast at h1
    linarith [Real.pi_pos]
  refine ⟨D, hDs, fun t k => ?_, hpos, fun t => by rw [hD, hβ]⟩
  have h1 := Circle.lift_add_int_mul (f := (β : C(Circle, Circle))) hDc hD t k
  rw [hdeg] at h1
  simpa using h1

/-- A collar may be reparametrised below the twisting height to take any increasing parameter of
its bottom. -/
theorem exists_annulus_reparam {D : ℝ → ℝ} (hDs : ContDiff ℝ ∞ D)
    (hDk : ∀ (t : ℝ) (k : ℤ), D (t + k * (2 * Real.pi)) = D t + k * (2 * Real.pi))
    (hDpos : ∀ t, 0 < deriv D t) :
    ∃ w : (Circle × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
        (Circle × Icc (0 : ℝ) 1),
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)) w ∧
      (∀ p, (w p).2 = p.2) ∧ (∀ p, 1 / 3 ≤ ((p.2 : Icc (0 : ℝ) 1) : ℝ) → w p = p) ∧
      ∀ t, w (Circle.exp t, ⊥) = (Circle.exp (D t), ⊥) := by
  have hKs := Circle.contDiff_straightLine hDs
  have hKk := Circle.straightLine_add_int_mul hDk
  obtain ⟨E, hEs, hKE, hEK⟩ := Circle.exists_contDiff_fibrewise_inverse hKs
    (Circle.fderiv_straightLine_pos hDs hDpos) fun s => Circle.surjective_of_add_int_mul
      (hKs.continuous.comp (Continuous.prodMk_right s)) fun t k => hKk s t k
  let u : ℝ × ℝ → ℝ × ℝ := fun q => (1 - 3 * q.1, q.2)
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  let K : ℝ × ℝ → ℝ := Circle.straightLine D ∘ u
  let K' : ℝ × ℝ → ℝ := E ∘ u
  have hK : ∀ (s θ : ℝ) (k : ℤ), K (s, θ + k * (2 * Real.pi)) = K (s, θ) + k * (2 * Real.pi) :=
    fun s θ k => hKk _ θ k
  have hK' : ∀ (s θ : ℝ) (k : ℤ),
      K' (s, θ + k * (2 * Real.pi)) = K' (s, θ) + k * (2 * Real.pi) := by
    intro s θ k
    have h1 := hKk (1 - 3 * s) (E (1 - 3 * s, θ)) k
    rw [hKE] at h1
    show E (1 - 3 * s, θ + k * (2 * Real.pi)) = E (1 - 3 * s, θ) + k * (2 * Real.pi)
    rw [← h1, hEK]
  have hswap : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.swap : Circle × Icc (0 : ℝ) 1 → _) := contMDiff_snd.prodMk contMDiff_fst
  have hswap' : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (Prod.swap : Icc (0 : ℝ) 1 × Circle → _) := contMDiff_snd.prodMk contMDiff_fst
  let w : (Circle × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
      (Circle × Icc (0 : ℝ) 1) :=
    { toFun := fun p => (Circle.levelTwist K p.swap).swap
      invFun := fun p => (Circle.levelTwist K' p.swap).swap
      left_inv := fun p => by
        simp only [Prod.swap_swap]
        rw [Circle.levelTwist_levelTwist hK',
          show (fun q : ℝ × ℝ => K' (q.1, K q)) = fun q => q.2 from
            funext fun q => hEK (1 - 3 * q.1) q.2, Circle.levelTwist_snd, Prod.swap_swap]
      right_inv := fun p => by
        simp only [Prod.swap_swap]
        rw [Circle.levelTwist_levelTwist hK,
          show (fun q : ℝ × ℝ => K (q.1, K' q)) = fun q => q.2 from
            funext fun q => hKE (1 - 3 * q.1) q.2, Circle.levelTwist_snd, Prod.swap_swap]
      contMDiff_toFun :=
        hswap'.comp ((Circle.contMDiff_levelTwist (hKs.comp hu) hK).comp hswap)
      contMDiff_invFun :=
        hswap'.comp ((Circle.contMDiff_levelTwist (hEs.comp hu) hK').comp hswap) }
  have hid : ∀ p : Circle × Icc (0 : ℝ) 1, 2 / 9 ≤ (p.2 : ℝ) → w p = p := fun p hp => by
    show (Circle.levelTwist K p.swap).swap = p
    rw [Circle.levelTwist_of_eq_snd fun θ => ?_, Prod.swap_swap]
    show θ + Circle.isotopyStep (1 - 3 * (p.2 : ℝ)) * (D θ - θ) = θ
    rw [Circle.isotopyStep_of_le (by linarith), zero_mul, add_zero]
  refine ⟨w, fun p => ?_, fun p => rfl, fun p hp => hid p (by linarith), fun t => ?_⟩
  · have htop : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
        (circleOrientation.prod (Manifold.Orientation.icc 0 1)) w ((1 : Circle), ⊤) := by
      refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((isOpen_lt continuous_const
          (continuous_subtype_val.comp continuous_snd)).mem_nhds
            (show (2 / 9 : ℝ) < ((⊤ : Icc (0 : ℝ) 1) : ℝ) by rw [Icc.coe_top]; norm_num))
          fun q hq => ?_)
      exact (hid q (le_of_lt hq)).symm
    exact htop.of_isPreconnected (U := univ) isPreconnected_univ
      (fun y _ => (w.contMDiff y).of_le (by simp))
      (fun y _ => ((w.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (mem_univ _) (mem_univ p)
  · show (Circle.levelTwist K (⊥, Circle.exp t)).swap = _
    rw [Circle.levelTwist_exp hK]
    refine Prod.ext ?_ rfl
    show Circle.exp (t + Circle.isotopyStep (1 - 3 * ((⊥ : Icc (0 : ℝ) 1) : ℝ)) * (D t - t)) = _
    rw [Icc.coe_bot, Circle.isotopyStep_of_ge (by norm_num), one_mul, add_sub_cancel]

/-- Of a second collar of the boundary there is a copy with the same twist and the bottom of the
first. -/
theorem exists_collar_same_bottom (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    (ha : IsEmbedding a) (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hao : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (habd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (hb : IsEmbedding b) (hbs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbo : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (hbbd : b '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    {f : S → S} (hfa : ∀ p, f (a p) = a (twist 1 p)) :
    ∃ a' : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding a' ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a' ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a' ∧
      range a' = range a ∧ (∀ p, f (a' p) = a' (twist 1 p)) ∧
      a' '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S ∧ ∀ z, a' (z, ⊥) = b (z, ⊥) := by
  have hra := range_bottomCircle_eq_boundary hc ha has hao habd
  have hrb := range_bottomCircle_eq_boundary hc hb hbs hbo hbbd
  obtain ⟨z₀, hz₀⟩ : b (1, ⊥) ∈ range (bottomCircle ha.continuous) := by
    rw [hra, ← hrb]
    exact ⟨1, rfl⟩
  obtain ⟨a₁, ha₁, ha₁s, ha₁o, ha₁r, ha₁b, hfa₁, ha₁x⟩ := exists_collar_at ha has hao hfa z₀
  have ha₁bd : a₁ '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S := ha₁b ▸ habd
  obtain ⟨D, hDs, hDk, hDpos, hD⟩ := exists_bottom_lift ha₁ hb ha₁s ha₁o ha₁bd hbs hbo hbbd
    ((range_bottomCircle_eq_boundary hc ha₁ ha₁s ha₁o ha₁bd).trans hrb.symm) (ha₁x.trans hz₀)
  obtain ⟨w, hwo, hw2, hwid, hwb⟩ := exists_annulus_reparam hDs hDk hDpos
  refine ⟨a₁ ∘ w, ha₁.comp w.toHomeomorph.isEmbedding, ha₁s.comp w.contMDiff,
    fun p => (ha₁o _).comp (hwo p) (ha₁s.mdifferentiableAt (by simp))
      (w.contMDiff.mdifferentiableAt (by simp)),
    (w.surjective.range_comp a₁).trans ha₁r, fun p => ?_, ?_, fun z => ?_⟩
  · show f (a₁ (w p)) = a₁ (w (twist 1 p))
    rw [hfa₁]
    refine congrArg a₁ ?_
    by_cases hp : 1 / 3 ≤ (p.2 : ℝ)
    · rw [hwid p hp, hwid (twist 1 p) hp]
    · have h1 : ∀ q : Circle × Icc (0 : ℝ) 1, (q.2 : ℝ) ≤ 1 / 3 → twist 1 q = q := fun q hq => by
        rw [twist_apply, profile_of_le hq]
        simp
      rw [h1 p (le_of_not_ge hp), h1 (w p) (by rw [hw2]; exact le_of_not_ge hp)]
  · rintro _ ⟨p, hp, rfl⟩
    exact ha₁bd ⟨w p, show ((w p).2 : ℝ) = 0 by rw [hw2]; exact hp, rfl⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    show a₁ (w (Circle.exp t, ⊥)) = _
    rw [hwb, hD]

/-- Collars of the whole boundary with one bottom differ near it by an isotopy fixing the
boundary. -/
theorem exists_collar_isotopy (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    (ha : IsEmbedding a) (has : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ a)
    (hao : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a)
    (habd : a '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (hb : IsEmbedding b) (hbs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbo : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (hbbd : b '' {p | (p.2 : ℝ) = 0} ⊆ (𝓡∂ 2).boundary S)
    (hab : ∀ z, a (z, ⊥) = b (z, ⊥)) :
    ∃ h : diffeoGroup o (∅ : Set S), (QuotientGroup.mk h : Mod o (∅ : Set S)) = 1 ∧
      ∃ δ > 0, ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) < δ → (h : S ≃ₜ S) (a p) = b p := by
  obtain ⟨ρ, hρ, hρ0, hρinj, hρd, hρi, hρδ⟩ := exists_halfLine_squash
  set c₁ := fun q : EuclideanHalfSpace 1 × Circle => a (q.2, ρ q.1) with hc₁def
  set c₂ := fun q : EuclideanHalfSpace 1 × Circle => b (q.2, ρ q.1) with hc₂def
  have hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₁ :=
    isLocalDiffeomorph_halfCollar hρ hρ0 hρd hρi has hao habd
  have hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₂ :=
    isLocalDiffeomorph_halfCollar hρ hρ0 hρd hρi hbs hbo hbbd
  have hi₁ : Injective c₁ := fun p q h => Prod.ext (hρinj (congrArg Prod.snd (ha.injective h)))
    (congrArg Prod.fst (ha.injective h) : p.2 = q.2)
  have hi₂ : Injective c₂ := fun p q h => Prod.ext (hρinj (congrArg Prod.snd (hb.injective h)))
    (congrArg Prod.fst (hb.injective h) : p.2 = q.2)
  have h0 : ∀ z, c₁ (halfLineMk 0, z) = c₂ (halfLineMk 0, z) := fun z => by
    simp only [hc₁def, hc₂def, hρ0, hab]
  set U := c₂ ⁻¹' range c₁
  set V := c₁ ⁻¹' range c₂
  set g := fun p => invFun c₁ (c₂ p)
  set k := fun p => invFun c₂ (c₁ p)
  have hg : ∀ p ∈ U, c₁ (g p) = c₂ p := fun p hp => invFun_eq hp
  have hk : ∀ q ∈ V, c₂ (k q) = c₁ q := fun q hq => invFun_eq hq
  have hUo : IsOpen U := hc₁.isOpen_range.preimage hc₂.contMDiff.continuous
  have hVo : IsOpen V := hc₂.isOpen_range.preimage hc₁.contMDiff.continuous
  have hU0 : ∀ z, (halfLineMk 0, z) ∈ U := fun z => ⟨(halfLineMk 0, z), h0 z⟩
  have hV0 : ∀ z, (halfLineMk 0, z) ∈ V := fun z => ⟨(halfLineMk 0, z), (h0 z).symm⟩
  have hgl : ∀ p ∈ U,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g p := fun p hp => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hi₁ (hc₁ (g p)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hc₂ p) ?_
    filter_upwards [hUo.mem_nhds hp] with p' hp'
    exact (hg p' hp').symm
  have hkl : ∀ q ∈ V,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ k q := fun q hq => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hi₂ (hc₂ (k q)) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hc₁ q) ?_
    filter_upwards [hVo.mem_nhds hq] with q' hq'
    exact (hk q' hq').symm
  obtain ⟨Φ, Ψ, ε, R, hε, hΦ, hΨ, hnear⟩ := exists_isCollarIsotopy_eq_germ hUo hVo hU0 hV0
    (g := g) (h := k)
    (fun p hp => by simp only [k, hg p hp]; exact leftInverse_invFun hi₂ p)
    (fun q hq => by simp only [g, hk q hq]; exact leftInverse_invFun hi₁ q) hgl hkl
    (fun z => hi₁ ((hg _ (hU0 z)).trans (h0 z).symm))
  have hcov : ∀ y ∈ (𝓡∂ 2).boundary S, ∃ z, c₁ (halfLineMk 0, z) = y := fun y hy => by
    rw [← range_bottomCircle_eq_boundary hc ha has hao habd] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, by simp only [hc₁def, hρ0]; rfl⟩
  obtain ⟨F, hFs, hF0, hFc⟩ := exists_isotopy_collarMap (o := o) hc₁ hi₁ hcov hΦ
  obtain ⟨G, hGs, hG0, hGc⟩ := exists_isotopy_collarMap (o := o) hc₁ hi₁ hcov hΨ
  have hone : ∀ K : ℝ → diffeoGroup o (∅ : Set S),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S => (K w.1 : S ≃ₜ S) w.2) →
      K 0 = 1 → (QuotientGroup.mk (K 1) : Mod o (∅ : Set S)) = 1 := fun K hK hK0 => by
    rw [← QuotientGroup.mk_one, eq_comm, Surface.Mod.mk_eq_mk_iff]
    exact ⟨fun t => (K t : S ≃ₜ S), fun t => (K t).2, hK, congrArg Subtype.val hK0, rfl⟩
  refine ⟨(G 1)⁻¹ * F 1, by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hone G hGs hG0, hone F hFs hF0, inv_one,
      one_mul], ?_⟩
  obtain ⟨δ₁, hδ₁, hδU⟩ := Manifold.exists_forall_halfLineCoord_lt_mem hUo hU0
  obtain ⟨δ, hδ, hρlow⟩ := hρδ _ (lt_min hε hδ₁)
  refine ⟨δ, hδ, fun p hp => ?_⟩
  obtain ⟨z, s⟩ := p
  obtain ⟨r, rfl, hr⟩ := hρlow s hp
  have hu : (r, z) ∈ U := hδU _ (hr.trans_le (min_le_right _ _))
  show (G 1 : S ≃ₜ S).symm ((F 1 : S ≃ₜ S) (c₁ (r, z))) = c₂ (r, z)
  rw [Homeomorph.symm_apply_eq, ← hg _ hu, hFc, hGc, Manifold.collarMap_apply hi₁,
    Manifold.collarMap_apply hi₁, hnear _ (hr.trans_le (min_le_left _ _))]

/-- **The left boundary twist of a connected boundary is unique**, whatever the collars and the
genus. -/
theorem IsLeftBoundaryTwist.eq_of_isPreconnected (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t t' : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) (ht' : IsLeftBoundaryTwist o t') :
    t = t' := by
  obtain ⟨a₀, f, ha₀, ha₀s, ha₀o, ha₀b, hfa₀, hfo, hft⟩ := isLeftBoundaryTwist_iff_right.1 ht
  obtain ⟨b, f', hb, hbs, hbo, hbb, hfb, hfo', hft'⟩ := isLeftBoundaryTwist_iff_right.1 ht'
  obtain ⟨a, ha, has, hao, har, hfa, hab, hbot⟩ :=
    exists_collar_same_bottom hc ha₀ ha₀s ha₀o ha₀b hb hbs hbo hbb hfa₀
  obtain ⟨h, hh, δ, hδ, hhab⟩ := exists_collar_isotopy hc ha has hao hab hb hbs hbo hbb hbot
  set β := min (1 : ℝ) (δ / 2) with hβdef
  have hβ : 0 < β := lt_min one_pos (by positivity)
  have hβ1 : 0 + β ≤ 1 := by rw [zero_add]; exact min_le_left _ _
  have hlow : ∀ p, (h : S ≃ₜ S) (a (AnnulusExtension.rescale 0 β p)) =
      b (AnnulusExtension.rescale 0 β p) := fun p => hhab _ (by
    rw [AnnulusExtension.coe_rescale_snd le_rfl hβ.le hβ1, zero_add]
    calc β * (p.2 : ℝ) ≤ β := mul_le_of_le_one_right hβ.le p.2.2.2
      _ ≤ δ / 2 := min_le_right _ _
      _ < δ := half_lt_self hδ)
  obtain ⟨fa, hfae, hfao, hfat⟩ := AnnulusExtension.exists_twist_rescale o ha.injective has
    (AnnulusExtension.bijective_mfderiv_of_preserves hao) (disjoint_empty _) hfa
    (fun x hx => hfo x (har ▸ hx)) le_rfl hβ hβ1
  obtain ⟨fb, hfbe, hfbo, hfbt⟩ := AnnulusExtension.exists_twist_rescale o hb.injective hbs
    (AnnulusExtension.bijective_mfderiv_of_preserves hbo) (disjoint_empty _) hfb hfo'
    le_rfl hβ hβ1
  have key : fb = h * fa * h⁻¹ := Subtype.ext (Homeomorph.ext fun x => by
    show (fb : S ≃ₜ S) x = (h : S ≃ₜ S) ((fa : S ≃ₜ S) ((h : S ≃ₜ S).symm x))
    by_cases hx : x ∈ range (b ∘ AnnulusExtension.rescale 0 β)
    · obtain ⟨p, rfl⟩ := hx
      simp only [comp_apply]
      rw [hfbe, ← hlow, ← hlow, Homeomorph.symm_apply_apply, hfae]
    · have hx' : (h : S ≃ₜ S).symm x ∉ range (a ∘ AnnulusExtension.rescale 0 β) := by
        rintro ⟨p, hp⟩
        refine hx ⟨p, ?_⟩
        simp only [comp_apply] at hp ⊢
        rw [← hlow, hp, Homeomorph.apply_symm_apply]
      rw [hfbo x hx, hfao _ hx', Homeomorph.apply_symm_apply])
  have hk : (QuotientGroup.mk fb : Mod o (∅ : Set S)) = QuotientGroup.mk fa := by
    rw [key, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh]
    simp
  exact inv_injective (hft.symm.trans (hfat.symm.trans (hk.symm.trans (hfbt.trans hft'))))

/-- The left boundary twist of a connected boundary commutes with every mapping class. -/
theorem IsLeftBoundaryTwist.mem_center (hc : IsPreconnected ((𝓡∂ 2).boundary S))
    {t : Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) :
    t ∈ Subgroup.center (Mod o (∅ : Set S)) := by
  refine Subgroup.mem_center_iff.2 fun φ => ?_
  suffices h : IsLeftBoundaryTwist o (φ * t * φ⁻¹) from
    mul_inv_eq_iff_eq_mul.1 (h.eq_of_isPreconnected hc ht)
  obtain ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩ := ht
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective φ
  have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (h : S ≃ₜ S) := h.2.1.1.1
  have h2 : o.Preserves o (h : S ≃ₜ S) := h.2.1.1.2.2
  refine ⟨(h : S ≃ₜ S) ∘ a, h * f * h⁻¹, (h : S ≃ₜ S).isEmbedding.comp ha, h1.comp has,
    fun p => (h2 _).comp (hor p) (h1.mdifferentiableAt (by simp))
      (has.mdifferentiableAt (by simp)), ?_, fun p => ?_, fun x hx => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hb := hbd ⟨p, hp, rfl⟩
    show (h : S ≃ₜ S) (a p) ∈ (𝓡∂ 2).boundary S
    rw [h.2.1.2 _ hb]
    exact hb
  · show (h : S ≃ₜ S) ((f : S ≃ₜ S) ((h : S ≃ₜ S).symm ((h : S ≃ₜ S) (a p)))) = _
    rw [Homeomorph.symm_apply_apply, hfa]
    rfl
  · show (h : S ≃ₜ S) ((f : S ≃ₜ S) ((h : S ≃ₜ S).symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, Homeomorph.apply_symm_apply]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk]

end StableMappingClass
