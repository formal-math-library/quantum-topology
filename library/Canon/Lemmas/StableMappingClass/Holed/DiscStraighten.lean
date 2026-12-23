/-
Diffeomorphisms and pushes of a filled surface realised on the surface.
-/
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.StableMappingClass.Holed.DiscIsotopy
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.PointPush.Unique

/-!
# Straightening about the disc of a filling

A diffeomorphism of the filled surface which fixes the centre is isotopic, through
diffeomorphisms fixing the centre, to the extension of a diffeomorphism of the surface.  So
filling is surjective on mapping classes, also on those of the filled surface relative to the
centre, and every loop at the centre is the track of an isotopy ending in an extension.

## Main results

* `StableMappingClass.DiscFilling.exists_isotopy_eq_extend`.
* `StableMappingClass.DiscFilling.exists_fixingIsotopy_eq_extend`: filling is surjective relative
  to the centre.
* `StableMappingClass.DiscFilling.fill_surjective`: filling is surjective.
* `StableMappingClass.DiscFilling.exists_push`: the pushes are extensions.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass

/-- Scaling of the closed unit ball by a factor in `(0, 1]` agrees near the ball with the end of a
family supported in any larger ball. -/
theorem exists_supportedFamily_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r R : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 < R) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (ball 0 R) Θ ∧
      ∀ᶠ z in 𝓝ˢ (closedBall (0 : E) 1), Θ 1 z = r • z := by
  set c : ℝ → ℝ := fun s => 1 + Real.smoothTransition s * (r - 1) with hc
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hcI : ∀ s, 0 < c s ∧ c s ≤ 1 := fun s => by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    constructor <;> simp only [c] <;> nlinarith
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending (f := fun s y => c s • y)
      (isCompact_closedBall (0 : E) 1) isOpen_univ (subset_univ _)
      ((hcs.comp contDiff_fst).smul contDiff_snd).contDiffOn
      (fun y _ => by simp [c, Real.smoothTransition.zero]) (isOpen_ball (x := (0 : E)) (ε := R))
      isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => (smul_right_injective E (hcI s).1.ne').injOn)
      (fun s _ y _ => by
        have hd : HasFDerivAt (fun y => c s • y) (c s • ContinuousLinearMap.id ℝ E) y :=
          (hasFDerivAt_id y).const_smul (c s)
        rw [hd.fderiv]
        exact ⟨smul_right_injective E (hcI s).1.ne',
          fun v => ⟨(c s)⁻¹ • v, by simp [inv_smul_smul₀ (hcI s).1.ne']⟩⟩)
      (fun s _ y hy => Or.inl (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hcI s).1.le]
        exact (mul_le_one₀ (hcI s).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 hy)).trans_lt hR))
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [hag] with y hy
  rw [hy 1, hτ1]
  simp [c, Real.smoothTransition.one]

/-- A supported family whose last stage fixes a point may be changed into one which fixes the
point all along and has the same last stage near a given compact set. -/
theorem exists_supportedFamily_fix_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O K : Set E} {Θ : ℝ → E → E} (hΘ : IsSupportedFamily O Θ) {c : E}
    (hc : Θ 1 c = c) (hK : IsCompact K) :
    ∃ Θ₁ : ℝ → E → E, IsSupportedFamily univ Θ₁ ∧ (∀ t, Θ₁ t c = c) ∧
      ∀ᶠ x in 𝓝ˢ K, Θ₁ 1 x = Θ 1 x := by
  set K' : Set E := uncurry Θ '' (Icc (0 : ℝ) 1 ×ˢ insert c K)
  obtain ⟨P, τ, hP, -, hτ, hτ0, hτ1, hτI, hag⟩ :=
    Manifold.exists_supportedFamily_extending (f := fun s y => y + (c - Θ s c))
      ((isCompact_Icc.prod (hK.insert c)).image hΘ.1.continuous : IsCompact K') isOpen_univ
      (subset_univ _)
      (contDiff_snd.add (contDiff_const.sub
        (hΘ.1.comp (contDiff_fst.prodMk contDiff_const)))).contDiffOn
      (fun y _ => by simp [hΘ.2.1]) isOpen_univ isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => (add_left_injective _).injOn)
      (fun s _ y _ => by
        rw [fderiv_add_const, fderiv_fun_id]
        exact bijective_id)
      (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨fun t x => P t (Θ (τ t) x),
    hP.comp ((hΘ.mono (subset_univ _)).reparam hτ hτ0), fun t => ?_, ?_⟩
  · have h : P t (Θ (τ t) c) = _ :=
      hag.self_of_nhdsSet _ ⟨(τ t, c), ⟨hτI t, mem_insert c K⟩, rfl⟩ t
    exact h.trans (add_sub_cancel _ _)
  · have hm : MapsTo (Θ 1) K K' := fun x hx =>
      ⟨(1, x), ⟨right_mem_Icc.2 zero_le_one, mem_insert_of_mem c hx⟩, rfl⟩
    filter_upwards [((hΘ.contDiff 1).continuous.tendsto_nhdsSet hm).eventually hag] with x hx
    simp only [hτ1, hx 1, hc, sub_self, add_zero]

namespace DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o')
  [T2Space S']

/-- **Straightening at the centre.**  A diffeomorphism fixing the centre becomes the identity near
the closed disc after composition with the end of an isotopy which fixes the centre. -/
theorem exists_isotopy_fix_disc (F : Surface.diffeoGroup o' (∅ : Set S'))
    (hF : (F : S' ≃ₜ S') Φ.centre = Φ.centre) :
    ∃ G : ℝ → Surface.diffeoGroup o' (∅ : Set S'),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => (G w.1 : S' ≃ₜ S') w.2) ∧
      G 0 = 1 ∧
      (∀ᶠ z in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ((G 1 * F : Surface.diffeoGroup o' (∅ : Set S')) : S' ≃ₜ S') (Φ.disc z) = Φ.disc z) ∧
      ∀ t, (G t : S' ≃ₜ S') Φ.centre = Φ.centre := by
  have hinj : InjOn Φ.disc univ := Φ.injective_disc.injOn
  have hFs := Surface.contMDiff_of_mem_diffeoGroup F.2
  set T : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun z => (F : S' ≃ₜ S') (Φ.disc z)) ⁻¹' range Φ.disc with hT
  have hTo : IsOpen T :=
    Φ.isOpen_range_disc.preimage (hFs.continuous.comp Φ.contMDiff_disc.continuous)
  have hT0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T := ⟨0, hF.symm⟩
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 hTo 0 hT0
  set r : ℝ := min 1 (ρ / 2) with hr_def
  have hr : 0 < r := lt_min one_pos (half_pos hρ)
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z => invFunOn Φ.disc univ ((F : S' ≃ₜ S') (Φ.disc z)) with hg
  have hgT : ∀ z ∈ T, Φ.disc (g z) = (F : S' ≃ₜ S') (Φ.disc z) := fun z hz => Φ.disc_invFun hz
  set W : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 2 with hW
  have hWT : ∀ z ∈ W, r • z ∈ T := fun z hz => hρT (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have h2 : r ≤ ρ / 2 := min_le_right _ _
    rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z])
  have hgd : ∀ z ∈ T, ContMDiffAt (𝓡 2) (𝓡 2) ∞ g z := fun z hz =>
    (Φ.contMDiffAt_invFun_disc hz).comp z
      ((hFs.comp Φ.contMDiff_disc).contMDiffAt)
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => g (r • z) with hψ
  have hψd : ∀ z ∈ W, ContDiffAt ℝ ∞ ψ z := fun z hz =>
    ContDiffAt.comp (g := g) (f := fun z => r • z) z
      (contMDiffAt_iff_contDiffAt.1 (hgd _ (hWT z hz))) (contDiff_const_smul r).contDiffAt
  have hψi : InjOn ψ W := fun z hz z' hz' h => by
    have h' : Φ.disc (g (r • z)) = Φ.disc (g (r • z')) := congrArg Φ.disc h
    rw [hgT _ (hWT z hz), hgT _ (hWT z' hz')] at h'
    exact smul_right_injective _ hr.ne' (Φ.injective_disc ((F : S' ≃ₜ S').injective h'))
  let DF : S' ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S' :=
    ⟨(F : S' ≃ₜ S').toEquiv, hFs, Surface.contMDiff_symm_of_mem_diffeoGroup F.2⟩
  have hgb : ∀ z ∈ T, Bijective (fderiv ℝ g z) := fun z hz => by
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (DF ∘ Φ.disc) z :=
      IsLocalDiffeomorphAt.comp (𝓡∂ 2) S' (Φ.isLocalDiffeomorphAt_disc z)
        (DF.isLocalDiffeomorph _)
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (invFunOn Φ.disc univ) (DF (Φ.disc z)) := by
      obtain ⟨w, hw⟩ := hz
      rw [show DF (Φ.disc z) = Φ.disc w from hw.symm]
      exact isLocalDiffeomorphAt_invFunOn isOpen_univ hinj (mem_univ w)
        (Φ.isLocalDiffeomorphAt_disc w)
    have h3 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g z :=
      IsLocalDiffeomorphAt.comp (𝓡 2) _ h1 (g := invFunOn Φ.disc univ) h2
    have := (h3.mfderivToContinuousLinearEquiv (by simp)).bijective
    rwa [show ⇑(h3.mfderivToContinuousLinearEquiv (by simp)) = ⇑(fderiv ℝ g z)
      from by rw [← mfderiv_eq_fderiv]; rfl] at this
  have hψder : ∀ z ∈ W, HasFDerivAt ψ
      ((fderiv ℝ g (r • z)).comp (r • ContinuousLinearMap.id ℝ _)) z := fun z hz =>
    HasFDerivAt.comp (g := g) z
      ((contMDiffAt_iff_contDiffAt.1 (hgd _ (hWT z hz))).differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_id z).const_smul r)
  have h0W : (0 : EuclideanSpace ℝ (Fin 2)) ∈ W := by simp [W]
  have hψb : ∀ z ∈ W, Bijective (fderiv ℝ ψ z) := fun z hz => by
    rw [(hψder z hz).fderiv]
    exact (hgb _ (hWT z hz)).comp ⟨smul_right_injective _ hr.ne',
      fun v => ⟨r⁻¹ • v, by simp [inv_smul_smul₀ hr.ne']⟩⟩
  have hg0 : g 0 = 0 := Φ.injective_disc ((hgT 0 hT0).trans hF)
  have hdg : 0 < (fderiv ℝ g 0).det := Φ.det_fderiv_pos F
    ((contMDiffAt_iff_contDiffAt.1 (hgd 0 hT0)).differentiableAt (by simp)) hg0 (by
      filter_upwards [hTo.mem_nhds hT0] with z hz using hgT z hz)
  have hdet : 0 < (fderiv ℝ ψ 0).det := by
    rw [(hψder 0 h0W).fderiv, smul_zero]
    change 0 < LinearMap.det ((fderiv ℝ g 0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ∘ₗ
      (r • LinearMap.id))
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact mul_pos hdg (pow_pos hr _)
  obtain ⟨Θψ, hΘψs, hΘψe⟩ := exists_supportedFamily_eqOn_ball (W := W) isOpen_ball
    (closedBall_subset_ball one_lt_two) (fun z hz => (hψd z hz).contDiffWithinAt) hψi hψb hdet
  obtain ⟨Θr, hΘrs, hΘre⟩ := exists_supportedFamily_smul (E := EuclideanSpace ℝ (Fin 2)) hr
    (min_le_left _ _) one_lt_two
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_self zero_le_one
  obtain ⟨Θ, hΘ, hΘc, hΘ1⟩ := exists_supportedFamily_fix_point hΘψs (c := 0)
    (by rw [hΘψe.self_of_nhdsSet 0 h0B]; simp [ψ, hg0]) (isCompact_closedBall 0 1)
  obtain ⟨Θ₀, hΘ₀, hΘ₀c, hΘ₀1⟩ := exists_supportedFamily_fix_point hΘrs (c := 0)
    (by rw [hΘre.self_of_nhdsSet 0 h0B, smul_zero]) (isCompact_closedBall 0 1)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hΘψ : ∀ᶠ z in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), Θ 1 z = ψ z :=
    hΘ1.and hΘψe |>.mono fun z hz => hz.1.trans hz.2
  have hΘ₀r : ∀ᶠ z in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), Θ₀ 1 z = r • z :=
    hΘ₀1.and hΘre |>.mono fun z hz => hz.1.trans hz.2
  obtain ⟨Q, hQs, hQ0, hQd, -⟩ := Φ.exists_isotopy_implant hΘ₀
  obtain ⟨R, hRs, hR0, hRd, -⟩ := Φ.exists_isotopy_implant hΘ'
  set G : ℝ → Surface.diffeoGroup o' (∅ : Set S') := fun t => R t * F * Q t * F⁻¹ with hG
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × S' => (G w.1 : S' ≃ₜ S') w.2) :=
    hRs.comp (contMDiff_fst.prodMk (hFs.comp (hQs.comp (contMDiff_fst.prodMk
      ((Surface.contMDiff_symm_of_mem_diffeoGroup F.2).comp contMDiff_snd)))))
  have hG0 : G 0 = 1 := by simp [G, hR0, hQ0]
  refine ⟨G, hsm, hG0, ?_, ?_⟩
  · filter_upwards [hΘψ, hΘ₀r, isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball
      (show (1 : ℝ) < 2 from one_lt_two))] with z hz hz0 hzW
    rw [show G 1 * F = R 1 * F * Q 1 by simp [G]]
    change (R 1 : S' ≃ₜ S') ((F : S' ≃ₜ S') ((Q 1 : S' ≃ₜ S') (Φ.disc z))) = Φ.disc z
    rw [hQd, hz0, ← hgT _ (hWT z hzW), hRd, show g (r • z) = Θ 1 z from hz.symm, (hinv 1 z).1]
  · intro t
    have hFs' : (F : S' ≃ₜ S').symm Φ.centre = Φ.centre :=
      (Homeomorph.symm_apply_eq _).2 hF.symm
    have hΘ'c : Θ' t 0 = 0 := by simpa [hΘc t] using (hinv t 0).1
    change (R t : S' ≃ₜ S') ((F : S' ≃ₜ S') ((Q t : S' ≃ₜ S')
      ((F : S' ≃ₜ S').symm Φ.centre))) = _
    rw [hFs', show Φ.centre = Φ.disc 0 from rfl, hQd, hΘ₀c,
      show Φ.disc 0 = Φ.centre from rfl, hF, show Φ.centre = Φ.disc 0 from rfl, hRd, hΘ'c]

variable [CompactSpace S'] [CompactSpace S]

/-- **A diffeomorphism fixing the centre is isotopic to an extension**, by an isotopy which fixes
the centre. -/
theorem exists_isotopy_eq_extend (F : Surface.diffeoGroup o' (∅ : Set S'))
    (hF : (F : S' ≃ₜ S') Φ.centre = Φ.centre) :
    ∃ (k : nearFixing o) (G : ℝ → Surface.diffeoGroup o' (∅ : Set S')),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => (G w.1 : S' ≃ₜ S') w.2) ∧
      G 0 = 1 ∧ G 1 * F = Φ.extend k ∧ ∀ t, (G t : S' ≃ₜ S') Φ.centre = Φ.centre := by
  obtain ⟨G, hGs, hG0, hG1, hGc⟩ := Φ.exists_isotopy_fix_disc F hF
  obtain ⟨R, hRs, hR0, hRK, hnear⟩ := exists_isotopy_mul_mem_nearFixing (G 1 * F)
    (K := Φ.disc '' closedBall 0 4)
    ((isCompact_closedBall _ _).image Φ.contMDiff_disc.continuous).isClosed
    fun b hb ⟨z, _, hz⟩ => Φ.disc_notMem_boundary z (hz.symm ▸ hb)
  set F' := R 1 * (G 1 * F) with hF'
  have hfixd : ∀ᶠ z in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (F' : S' ≃ₜ S') (Φ.disc z) = Φ.disc z := by
    filter_upwards [hG1, isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball
      (show (1 : ℝ) < 4 by norm_num))] with z hz hz4
    change (R 1 : S' ≃ₜ S') (((G 1 * F : Surface.diffeoGroup o' (∅ : Set S')) : S' ≃ₜ S')
      (Φ.disc z)) = _
    rw [hz, hRK 1 _ ⟨z, ball_subset_closedBall hz4, rfl⟩]
  obtain ⟨k, hk⟩ := Φ.exists_extend_eq F' (fun b hb => by
    have hm : Φ.map b ∈ Φ.map '' (𝓡∂ 2).boundary S := mem_image_of_mem _ hb
    rw [Φ.image_boundary] at hm
    rcases hm with hm | ⟨z, hz, hzb⟩
    · exact hnear.2 _ hm
    · obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.1
        (eventually_nhdsSet_iff_forall.1 hfixd z (sphere_subset_closedBall hz))
      rw [← hzb]
      filter_upwards [(Φ.isOpen_disc_image hUo).mem_nhds (mem_image_of_mem _ hzU)] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact hU w hw) fun y hy => by
    rw [Φ.range_map, notMem_compl_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hfixd.self_of_nhdsSet z (ball_subset_closedBall hz)
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun w : ℝ × S' => ((R w.1 * G w.1 : Surface.diffeoGroup o' (∅ : Set S')) : S' ≃ₜ S') w.2) :=
    hRs.comp (contMDiff_fst.prodMk hGs)
  have hc : ∀ t, (R t : S' ≃ₜ S') Φ.centre = Φ.centre := fun t =>
    hRK t _ ⟨0, by simp, rfl⟩
  refine ⟨k, fun t => R t * G t, hsm, by simp [hR0, hG0], by rw [hk, hF', mul_assoc],
    fun t => ?_⟩
  change (R t : S' ≃ₜ S') ((G t : S' ≃ₜ S') Φ.centre) = Φ.centre
  rw [hGc, hc]

/-- **Filling is surjective relative to the centre**: a diffeomorphism fixing the centre is
isotopic, through such diffeomorphisms, to an extension. -/
theorem exists_fixingIsotopy_eq_extend
    (F : Surface.diffeoGroup o' ({Φ.centre} : Set S')) :
    ∃ k : nearFixing o, Surface.SmoothIsotopicThrough (𝓡∂ 2)
      (Surface.diffeoGroup o' ({Φ.centre} : Set S')) (F : S' ≃ₜ S') (Φ.extend k : S' ≃ₜ S') := by
  have hFc : (F : S' ≃ₜ S') Φ.centre = Φ.centre := by
    have h : (F : S' ≃ₜ S') '' {Φ.centre} = {Φ.centre} := F.2.2
    rwa [image_singleton, singleton_eq_singleton_iff] at h
  obtain ⟨k, G, hGs, hG0, hG1, hGc⟩ :=
    Φ.exists_isotopy_eq_extend ⟨F, F.2.1, image_empty _⟩ hFc
  refine ⟨k, fun t => (G t : S' ≃ₜ S') * F,
    fun t => mul_mem ⟨(G t).2.1, image_singleton.trans (congrArg _ (hGc t))⟩ F.2,
    hGs.comp (contMDiff_fst.prodMk
      ((Surface.contMDiff_of_mem_diffeoGroup F.2).comp contMDiff_snd)), ?_, ?_⟩
  · simp only [hG0, OneMemClass.coe_one, one_mul]
  · exact congrArg Subtype.val hG1

/-- **Filling is surjective**: every class of the filled surface is the class of an extension. -/
theorem fill_surjective [T2Space S] [PreconnectedSpace S'] : Surjective Φ.fill := fun φ => by
  obtain ⟨F, rfl⟩ := QuotientGroup.mk_surjective φ
  have hx := Φ.isInteriorPoint_centre
  have hy : (𝓡∂ 2).IsInteriorPoint ((F : S' ≃ₜ S') Φ.centre) :=
    Surface.isInteriorPoint_apply_of_mem_diffeoGroup F.2 hx
  have : LocallyPathConnectedSpace S' :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S'
  have : ConnectedSpace S' := { toNonempty := ⟨Φ.centre⟩ }
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let q₀ := PathConnectedSpace.somePath Φ.centre ((F : S' ≃ₜ S') Φ.centre)
  obtain ⟨h, hc, h0, hhx, hint, hK⟩ :=
    Manifold.exists_interiorPush hx (isCompact_range q₀.continuous)
  let q₁ : Path Φ.centre (h (1, (F : S' ≃ₜ S') Φ.centre)) :=
    { toFun := fun t => h (1, q₀ t)
      continuous_toFun := hc.comp (continuous_const.prodMk q₀.continuous)
      source' := by rw [q₀.source, hhx]
      target' := by rw [q₀.target] }
  let q₂ : Path ((F : S' ≃ₜ S') Φ.centre) (h (1, (F : S' ≃ₜ S') Φ.centre)) :=
    { toFun := fun t => h (t, (F : S' ≃ₜ S') Φ.centre)
      continuous_toFun := hc.comp (continuous_id.prodMk continuous_const)
      source' := h0 _
      target' := rfl }
  have hqi : ∀ t, (𝓡∂ 2).IsInteriorPoint ((q₁.trans q₂.symm) t) := fun t => by
    have : (q₁.trans q₂.symm) t ∈ range (q₁.trans q₂.symm) := mem_range_self t
    rw [Path.trans_range, Path.symm_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact hK _ (mem_range_self s)
    · rw [← hs]
      exact hint s _ hy
  obtain ⟨L, p, hL, hLs, hL0, hp, -⟩ := Surface.exists_isotopy_tracking o' (q₁.trans q₂.symm) hqi
  have hL1 : L 1 Φ.centre = (F : S' ≃ₜ S') Φ.centre := by
    have := hp 1
    rw [p.target] at this
    exact this.symm
  obtain ⟨k, G, hGs, hG0, hG1, -⟩ := Φ.exists_isotopy_eq_extend (⟨L 1, hL 1⟩⁻¹ * F) (by
    change (L 1).symm ((F : S' ≃ₜ S') Φ.centre) = Φ.centre
    rw [Homeomorph.symm_apply_eq, hL1])
  refine ⟨classHom o k, ?_⟩
  rw [Φ.fill_mk, ← hG1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  have e1 : (QuotientGroup.mk (G 1) : Surface.Mod o' (∅ : Set S')) = 1 :=
    (Surface.Mod.mk_eq_mk_iff.2 (Surface.SmoothIsotopicThrough.symm
      ⟨fun t => (G t : S' ≃ₜ S'), fun t => (G t).2, hGs, by simp only [hG0], rfl⟩)).trans
      (QuotientGroup.mk_one _)
  have e2 : (QuotientGroup.mk (⟨L 1, hL 1⟩ : Surface.diffeoGroup o' (∅ : Set S')) :
      Surface.Mod o' (∅ : Set S')) = 1 :=
    (Surface.Mod.mk_eq_mk_iff.2 (Surface.SmoothIsotopicThrough.symm
      ⟨L, hL, hLs, hL0, rfl⟩)).trans (QuotientGroup.mk_one _)
  rw [e1, e2, inv_one, one_mul, one_mul]

/-- **Pushes are extensions.**  Every loop at the centre is, up to homotopy, the track of an
isotopy of the filled surface from the identity to an extension. -/
theorem exists_push (a : FundamentalGroup S' Φ.centre) :
    ∃ (k : nearFixing o) (F : ℝ → S' ≃ₜ S') (p : Path Φ.centre Φ.centre),
      (∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set S')) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun w : ℝ × S' => F w.1 w.2) ∧ F 0 = 1 ∧
      F 1 = (Φ.extend k : S' ≃ₜ S') ∧ (∀ t : I, p t = F t Φ.centre) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a := by
  obtain ⟨q, rfl⟩ := FundamentalGroup.exists_fromPath_mk a
  obtain ⟨q', hq', hqi⟩ :=
    Manifold.exists_path_homotopic_isInteriorPoint Φ.isInteriorPoint_centre q
  obtain ⟨L, p₁, hL, hLs, hL0, hp₁, hp₁q⟩ := Surface.exists_isotopy_tracking o' q' hqi
  have hL1 : L 1 Φ.centre = Φ.centre := by
    have := hp₁ 1
    rw [p₁.target] at this
    exact this.symm
  obtain ⟨k, G, hGs, hG0, hG1, hGc⟩ := Φ.exists_isotopy_eq_extend ⟨L 1, hL 1⟩ hL1
  obtain ⟨K, r, hK, hKs, hK0, hK1, hr, hrh⟩ :=
    Surface.exists_isotopy_trans o' (F := L) (L := fun t => (G t : S' ≃ₜ S')) hL hLs hL0
      (fun t => (G t).2) hGs (by simp only [hG0]; rfl) hp₁ (q := Path.refl Φ.centre)
      fun t => (hGc t).symm
  refine ⟨k, K, r, hK, hKs, hK0, ?_, hr, FundamentalGroup.fromPath_mk_eq_iff.2 ?_⟩
  · rw [hK1, ← hG1]
    rfl
  · refine hrh.trans (((Path.Homotopic.refl p₁).hcomp (Path.Homotopic.refl _)).trans ?_)
    exact Path.Homotopic.trans ⟨Path.Homotopy.transRefl p₁⟩ (hp₁q.trans hq')

end DiscFilling

end StableMappingClass
