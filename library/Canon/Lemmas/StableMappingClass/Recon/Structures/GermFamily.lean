/-
Extension of a family of germs over a compact convex set of parameters to diffeomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Bridge.FamilyGerm
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Extending families of germs

Let `F p`, for `p` in a compact convex set `K` of parameters, be a family of germs at the origin
of a finite-dimensional space, which fix the origin, have bijective differentials there and are
the identity for one parameter.  Then on a small ball they are restrictions of a smooth family of
diffeomorphisms which are the identity outside a given neighbourhood of the origin.

Route: the germs at the parameters moved towards the given one are an isotopy from the identity
on the product with the parameters; isotopy extension keeps every hyperplane of constant
coordinate of the parameter, so it keeps the parameters.

## Main results

* `StableMappingClass.Recon.exists_family_eqOn_ball_of_germs`: the extension.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A family of germs over a compact convex set extends to a family of diffeomorphisms.** -/
theorem exists_family_eqOn_ball_of_germs {F : (Fin N → ℝ) × E → E} {W₀ : Set ((Fin N → ℝ) × E)}
    (hW₀ : IsOpen W₀) (hF : ContDiffOn ℝ ∞ F W₀) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (h0W : ∀ p ∈ K, (p, (0 : E)) ∈ W₀) (hF0 : ∀ p ∈ K, F (p, 0) = 0)
    (hFd : ∀ p ∈ K, Injective (fderiv ℝ (fun z => F (p, z)) 0)) {p₀ : Fin N → ℝ} (hp₀ : p₀ ∈ K)
    (hid : ∀ z, (p₀, z) ∈ W₀ → F (p₀, z) = z) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (Θ Θ' : (Fin N → ℝ) × E → E) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ Θ ∧ ContDiff ℝ ∞ Θ' ∧
      (∀ p z, Θ' (p, Θ (p, z)) = z ∧ Θ (p, Θ' (p, z)) = z) ∧
      (∃ r < ρ, ∀ p z, r < ‖z‖ → Θ (p, z) = z) ∧
      ∀ p ∈ K, ∀ z, ‖z‖ < δ → (p, z) ∈ W₀ ∧ Θ (p, z) = F (p, z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- a tube on which the slices are injective immersions into the small ball
  let Φ : (Fin N → ℝ) × E → (Fin N → ℝ) × E := fun q => (q.1, F q)
  have hat : ∀ q ∈ W₀, ContDiffAt ℝ ∞ F q := fun q hq => hF.contDiffAt (hW₀.mem_nhds hq)
  have hΦ : ∀ q ∈ W₀, ContDiffAt ℝ ∞ Φ q := fun q hq => contDiffAt_fst.prodMk (hat q hq)
  let W₁ : Set ((Fin N → ℝ) × E) := {q | IsLocalDiffeomorphAt 𝓘(ℝ, (Fin N → ℝ) × E)
    𝓘(ℝ, (Fin N → ℝ) × E) ∞ Φ q}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨e, hye, he⟩ := hy
    exact mem_of_superset (e.open_source.mem_nhds hye) fun z hz => ⟨e, hz, he⟩
  have hK₀W₁ : K ×ˢ {(0 : E)} ⊆ W₁ := by
    rintro ⟨p, z⟩ ⟨hp, rfl⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hW₀.mem_nhds (h0W p hp)) fun q hq => (hΦ q hq).contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact (bijective_fderiv_prodMk_fst_iff ((hat _ (h0W p hp)).differentiableAt
      (by simp))).2 (hFd p hp)
  obtain ⟨T, hT, hTinj⟩ := InjOn.exists_mem_nhdsSet (f := Φ) (s := K ×ˢ {(0 : E)}) (by
      rintro ⟨p, z⟩ ⟨-, rfl⟩ ⟨p', z'⟩ ⟨-, rfl⟩ h
      obtain rfl : p = p' := congrArg Prod.fst h
      rfl) (hK.prod isCompact_singleton) (fun q hq => (hΦ q (by
        obtain ⟨p, z⟩ := q
        obtain ⟨hp, rfl⟩ := hq
        exact h0W p hp)).continuousAt) fun q hq => by
    obtain ⟨e, hqe, he⟩ := hK₀W₁ hq
    exact ⟨e.source, e.open_source.mem_nhds hqe,
      fun x hx y hy h => e.injOn hx hy (by rwa [← he hx, ← he hy])⟩
  obtain ⟨A, B, hA, hB, hKA, hB0, hAB⟩ := generalized_tube_lemma hK isCompact_singleton
    ((isOpen_interior.inter hW₁).inter (hF.continuousOn.isOpen_inter_preimage hW₀
      (isOpen_ball (x := (0 : E)) (ε := ρ / 2)))) (show K ×ˢ {(0 : E)} ⊆ _ from fun q hq =>
      ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hq, hK₀W₁ hq⟩, by
        obtain ⟨p, z⟩ := q
        obtain ⟨hp, rfl⟩ := hq
        exact ⟨h0W p hp, by rw [mem_preimage, hF0 p hp]; exact mem_ball_self (half_pos hρ)⟩⟩)
  obtain ⟨c, hc, hcA⟩ := hK.exists_thickening_subset_open hA hKA
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (hB0 rfl))
  have htube : ∀ p ∈ thickening c K, ∀ z : E, ‖z‖ < δ₀ →
      ((p, z) ∈ interior T ∧ (p, z) ∈ W₁) ∧ (p, z) ∈ W₀ ∧ F (p, z) ∈ ball (0 : E) (ρ / 2) :=
    fun p hp z hz => hAB ⟨hcA hp, hball (mem_ball_zero_iff.2 hz)⟩
  -- the isotopy: the parameter moves towards `p₀`
  let θ : ℝ → ℝ := Real.smoothTransition
  have hθI : ∀ s, θ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let m : ℝ → (Fin N → ℝ) → Fin N → ℝ := fun s p => p₀ + θ s • (p - p₀)
  have hm : ∀ (S : Set (Fin N → ℝ)), Convex ℝ S → p₀ ∈ S → ∀ s, ∀ p ∈ S, m s p ∈ S :=
    fun S hS h0 s p hp => hS.add_smul_sub_mem h0 hp (hθI s)
  let W : Set ((Fin N → ℝ) × E) := thickening c K ×ˢ ball (0 : E) δ₀
  have hWm : ∀ s, ∀ q ∈ W, (m s q.1, q.2) ∈ thickening c K ×ˢ ball (0 : E) δ₀ :=
    fun s q hq => ⟨hm _ (hKc.thickening c) (self_subset_thickening hc K hp₀) s _ hq.1, hq.2⟩
  let f : ℝ → (Fin N → ℝ) × E → (Fin N → ℝ) × E := fun s q => (q.1, F (m s q.1, q.2))
  have hmc : ContDiff ℝ ∞ fun r : ℝ × ((Fin N → ℝ) × E) => (m r.1 r.2.1, r.2.2) :=
    (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((contDiff_fst.comp contDiff_snd).sub contDiff_const))).prodMk
        (contDiff_snd.comp contDiff_snd)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (hF.comp hmc.contDiffOn fun r hr =>
        (htube _ (hWm r.1 r.2 hr.2).1 _ (mem_ball_zero_iff.1 hr.2.2)).2.1)
  have hKW : K ×ˢ closedBall (0 : E) (δ₀ / 2) ⊆ W :=
    prod_mono (self_subset_thickening hc K) (closedBall_subset_ball (by linarith))
  have hin : ∀ s, ∀ q ∈ K ×ˢ closedBall (0 : E) (δ₀ / 2), ((m s q.1, q.2) ∈ interior T ∧
      (m s q.1, q.2) ∈ W₁) ∧ (m s q.1, q.2) ∈ W₀ ∧ F (m s q.1, q.2) ∈ ball (0 : E) (ρ / 2) :=
    fun s q hq =>
      htube _ (hWm s q (hKW hq)).1 _ (by
        have := mem_closedBall_zero_iff.1 hq.2
        linarith)
  obtain ⟨G, τ, hG, hsides, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    (hK.prod (isCompact_closedBall (0 : E) (δ₀ / 2))) (isOpen_thickening.prod isOpen_ball) hKW
    hf (fun q hq => by
      have h0 : m 0 q.1 = p₀ := by simp [m, θ, Real.smoothTransition.zero_of_nonpos]
      change (q.1, F (m 0 q.1, q.2)) = q
      rw [h0, hid _ ((htube p₀ (self_subset_thickening hc K hp₀) _
        (mem_ball_zero_iff.1 hq.2)).2.1)])
    (isOpen_univ.prod (isOpen_ball (x := (0 : E)) (ε := ρ / 2))) isOpen_empty (V := ∅)
    (O := univ ×ˢ ball (0 : E) (ρ / 2)) (fun _ _ h => h.1.elim)
    (fun s _ q hq q' hq' h => by
      have h1 : q.1 = q'.1 := (congrArg Prod.fst h :)
      have h2 := hTinj (interior_subset (hin s q hq).1.1) (interior_subset (hin s q' hq').1.1)
        (Prod.ext (congrArg (m s) h1) (congrArg Prod.snd h :))
      exact Prod.ext h1 (congrArg Prod.snd h2 :))
    (fun s _ q hq => by
      obtain ⟨⟨-, hq1⟩, hq0, -⟩ := hin s q hq
      have hbij : Bijective (fderiv ℝ Φ (m s q.1, q.2)) := by
        obtain ⟨e, hye, he⟩ := hq1
        have hl : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin N → ℝ) × E) 𝓘(ℝ, (Fin N → ℝ) × E) ∞ Φ
          (m s q.1, q.2) := ⟨e, hye, he⟩
        have := (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
        rwa [show ⇑(hl.mfderivToContinuousLinearEquiv (by simp)) =
          ⇑(fderiv ℝ Φ (m s q.1, q.2)) from by rw [← mfderiv_eq_fderiv]; rfl] at this
      refine (bijective_fderiv_prodMk_fst_iff
        (φ := fun q' : (Fin N → ℝ) × E => F (m s q'.1, q'.2)) (DifferentiableAt.comp q (g := F)
          (f := fun q' : (Fin N → ℝ) × E => (m s q'.1, q'.2))
          ((hat _ hq0).differentiableAt (by simp))
          (((differentiableAt_const p₀).add ((differentiableAt_fst.sub
            (differentiableAt_const p₀)).const_smul (θ s))).prodMk differentiableAt_snd))).2 ?_
      have hd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ _ E).prod
          (fderiv ℝ F (m s q.1, q.2))) (m s q.1, q.2) :=
        hasFDerivAt_fst.prodMk ((hat _ hq0).differentiableAt (by simp)).hasFDerivAt
      have hs : HasFDerivAt (fun z => F (m s q.1, z))
          ((fderiv ℝ F (m s q.1, q.2)).comp (ContinuousLinearMap.inr ℝ _ E)) q.2 :=
        HasFDerivAt.comp (g := F) (f := fun z => (m s q.1, z)) q.2
          ((hat _ hq0).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right _ _)
      rw [hs.fderiv, injective_iff_map_eq_zero]
      intro v hv
      rw [hd.fderiv] at hbij
      exact congrArg Prod.snd ((injective_iff_map_eq_zero _).1 hbij.1 (0, v) (Prod.ext rfl hv)))
    (fun s _ q hq => Or.inl ⟨mem_univ _, (hin s q hq).2.2⟩)
  -- the parameters are kept
  have hlev : ∀ t q, (G t q).1 = q.1 := fun t q => funext fun i => by
    let ℓ : (Fin N → ℝ) × E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) E)
    have hℓ : ‖ℓ‖ ≤ 1 := ℓ.opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact (norm_le_pi_norm x.1 i).trans (norm_fst_le x)
    have he : ‖((Pi.single i 1, 0) : (Fin N → ℝ) × E)‖ ≤ 1 := by
      simp [Prod.norm_def, Pi.norm_single]
    have h := hsides ℓ (q.1 i) (Pi.single i 1, 0) (by simp [ℓ])
      (mul_le_one₀ hℓ (norm_nonneg _) he) (fun _ _ _ _ => Iff.rfl) t q
    simp only [ℓ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply, sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h
    exact h
  obtain ⟨hGc, -, ⟨G', hG', hinv⟩, C, hC, hCO, hfix⟩ := id hG
  have hlev' : ∀ t q, (G' t q).1 = q.1 := fun t q => by
    have := hlev t (G' t q)
    rw [(hinv t q).2] at this
    exact this.symm
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ p ∈ K, ∀ z : E, ‖z‖ < δ → G 1 (p, z) = f 1 (p, z) := by
    refine ⟨δ₀ / 2, half_pos hδ₀, fun p hp z hz => ?_⟩
    have h := (eventually_nhdsSet_iff_forall.1 hag (p, z)
      ⟨hp, mem_closedBall_zero_iff.2 hz.le⟩).self_of_nhds 1
    rwa [hτ1] at h
  refine ⟨fun q => (G 1 q).2, fun q => (G' 1 q).2, min δ δ₀, lt_min hδ hδ₀,
    contDiff_snd.comp (hGc.comp (contDiff_const.prodMk contDiff_id)),
    contDiff_snd.comp (hG'.comp (contDiff_const.prodMk contDiff_id)), fun p z => ?_,
    ⟨ρ / 2, half_lt_self hρ, fun p z hz => ?_⟩, fun p hp z hz => ?_⟩
  · constructor
    · change (G' 1 (p, (G 1 (p, z)).2)).2 = z
      rw [show (p, (G 1 (p, z)).2) = G 1 (p, z) from Prod.ext (hlev 1 (p, z)).symm rfl,
        (hinv 1 _).1]
    · change (G 1 (p, (G' 1 (p, z)).2)).2 = z
      rw [show (p, (G' 1 (p, z)).2) = G' 1 (p, z) from Prod.ext (hlev' 1 (p, z)).symm rfl,
        (hinv 1 _).2]
  · refine congrArg Prod.snd (hfix 1 (p, z) fun h => ?_)
    have := mem_ball_zero_iff.1 (hCO h).2
    linarith
  · refine ⟨(htube p (self_subset_thickening hc K hp) z (hz.trans_le (min_le_right _ _))).2.1, ?_⟩
    have h1 : m 1 p = p := by
      simp [m, θ, Real.smoothTransition.one_of_one_le le_rfl]
    change (G 1 (p, z)).2 = _
    rw [hδG p hp z (hz.trans_le (min_le_left _ _))]
    change F (m 1 p, z) = _
    rw [h1]

end StableMappingClass.Recon
