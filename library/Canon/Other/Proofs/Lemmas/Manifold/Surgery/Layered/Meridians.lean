import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DiscTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Slide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Untwist

/-!
# Two meridians

Let the core of `a` bound a disc below and cross that of `e` once. Two letters `a` of the sign of
`e` above a lowest letter `e` turn it into its inverse: the slides make of `e` its image under
the two twists, and that is undone below the disc at the cost of two turns of the framing.

## Main results

* `LayerCollar.equivalent_inverse_of_meetsOnce`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace SignedBand

/-- The band in the coordinates `(σ t + f s, σ s)`. -/
def sheared (b : SignedBand F) (σ : ℤˣ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : SignedBand F where
  band q := b.band (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2)
  isAnnularBand :=
    have hs : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
    have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2) :=
      ((contDiff_const.mul contDiff_fst).add (hf.comp contDiff_snd)).prodMk
        (contDiff_const.mul contDiff_snd)
    { contMDiff := b.isAnnularBand.contMDiff.comp hG.contMDiff
      periodic := fun x s => by
        show b.band (((σ : ℤ) : ℝ) * (x + 1) + f s, _) = b.band (((σ : ℤ) : ℝ) * x + f s, _)
        rw [mul_add, mul_one, add_right_comm, b.isAnnularBand.apply_add_int]
      injective_mod := fun p q h => by
        obtain ⟨h2, m, hm⟩ := b.isAnnularBand.injective_mod _ _ h
        have h2' : p.2 = q.2 := mul_left_cancel₀ hs h2
        simp only [h2'] at hm
        refine ⟨h2', (σ : ℤ) * m, ?_⟩
        rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hm ⊢ <;> linarith
      bijective_mfderiv := fun q => by
        rw [show (fun q : ℝ × ℝ => b.band (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2)) =
          b.band ∘ fun q : ℝ × ℝ => (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2) from rfl,
          mfderiv_comp q (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
            (hG.differentiable (by simp) q).mdifferentiableAt, mfderiv_eq_fderiv]
        refine (b.isAnnularBand.bijective_mfderiv _).comp ?_
        set G := fun q : ℝ × ℝ => (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2)
        have hA : ∀ v, fderiv ℝ G q v =
            (((σ : ℤ) : ℝ) * v.1 + deriv f q.2 * v.2, ((σ : ℤ) : ℝ) * v.2) := fun v => by
          have hd : HasFDerivAt G _ q :=
            ((hasFDerivAt_fst.const_mul _).add
              (((hf.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q
                (hasFDerivAt_snd (p := q)))).prodMk
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul _)
          rw [hd.fderiv]
          simp
        have hbij : Bijective (fderiv ℝ G q) := by
          rw [show ⇑(fderiv ℝ G q) = fun v : ℝ × ℝ =>
            (((σ : ℤ) : ℝ) * v.1 + deriv f q.2 * v.2, ((σ : ℤ) : ℝ) * v.2) from funext hA]
          refine bijective_iff_has_inverse.2 ⟨fun w : ℝ × ℝ =>
            (((σ : ℤ) : ℝ) * (w.1 - deriv f q.2 * (((σ : ℤ) : ℝ) * w.2)), ((σ : ℤ) : ℝ) * w.2),
            fun v => ?_, fun w => ?_⟩ <;>
            rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
        exact hbij }
  sign := b.sign

variable {b : SignedBand F} {σ : ℤˣ} {f : ℝ → ℝ} {hf : ContDiff ℝ ∞ f}

theorem sheared_core_range : (b.sheared σ hf).core.range = b.core.range := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨((σ : ℤ) : ℝ) * t + f 0, by simp [sheared, core]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨((σ : ℤ) : ℝ) * (t - f 0), ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [sheared, core]

variable [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F}

/-- A positive band stays positive in the sheared coordinates. -/
theorem IsPositive.sheared (h : b.IsPositive o) : (b.sheared σ hf).IsPositive o := by
  refine b.isAnnularBand.isOrientationPreserving_comp
    (prodOrientation realOrientation realOrientation) h
    (G := fun q : ℝ × ℝ => (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2))
    (((contDiff_const.mul contDiff_fst).add (hf.comp contDiff_snd)).prodMk
      (contDiff_const.mul contDiff_snd)) fun q => ?_
  have hd : HasFDerivAt (fun q : ℝ × ℝ =>
      (((σ : ℤ) : ℝ) * q.1 + f q.2, ((σ : ℤ) : ℝ) * q.2)) _ q :=
    ((hasFDerivAt_fst.const_mul _).add
      (((hf.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q
        (hasFDerivAt_snd (p := q)))).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul _)
  rw [hd.fderiv, det_of_apply_fst (a := ((σ : ℤ) : ℝ)) (by simp)]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

variable [T2Space F]

omit [T2Space F] in
/-- A positive band squeezed by a positive factor is positive. -/
theorem IsPositive.thin (h : b.IsPositive o) {w : ℝ} (hw : 0 < w) :
    (b.thin hw.ne').IsPositive o := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine b.isAnnularBand.isOrientationPreserving_comp
    (prodOrientation realOrientation realOrientation) h (G := L) L.contDiff fun q => ?_
  rw [L.fderiv, det_of_apply_fst (a := 1) (by simp [L])]
  simp [L, hw]

end SignedBand

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [T2Space F] in
/-- Of two positive bands whose cores cross once, the first may be changed so that the core of
the second, suitably traversed, runs along one of its fibres about the parameter `1/8`. -/
private theorem exists_fibre {o : ManifoldOrientation (𝓡 2) F} {a e : SignedBand F}
    (ha : a.IsPositive o) (he : e.IsPositive o) (hm : a.core.MeetsOnce e.core) :
    ∃ (a₁ e₁ : SignedBand F) (g : ℝ → ℝ) (η : ℝ), (a₁.IsPositive o ∧ e₁.IsPositive o) ∧
      (a₁.core.range = a.core.range ∧ e₁.core.range = e.core.range) ∧
      (a₁.sign = a.sign ∧ e₁.sign = e.sign) ∧ (0 < η ∧ η ≤ 1 / 16) ∧ ContDiff ℝ ∞ g ∧
      g (1 / 8) = 0 ∧ (∀ u, |u - 1 / 8| < η → 0 < deriv g u) ∧
      (∀ u, |u - 1 / 8| < η → e₁.band (u, 0) = a₁.band (0, g u)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, η / 2 ≤ |u - 1 / 8| → e₁.band (u, 0) ∉ a₁.core.range := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hm.2
  obtain ⟨⟨t₁, ht₁ : a.band (t₁, 0) = p⟩, s₁, hs₁ : e.band (s₁, 0) = p⟩ :
      p ∈ a.core.range ∩ e.core.range := hp.symm ▸ mem_singleton p
  have hat : a.band (t₁, 0) = e.band (s₁, 0) := ht₁.trans hs₁.symm
  obtain ⟨L, hLs, hL0, hLev⟩ := (a.isAnnularBand.isBandOn one_pos).exists_lift
    (q := (t₁, 0)) (z := s₁) (g := e.core.toFun) (mk_zero_mem_strip one_pos t₁)
    e.core.contMDiff_toFun hat
  -- the lift crosses the axis
  have hL2 : (deriv L s₁).2 ≠ 0 := fun h0 => by
    have hLd : HasDerivAt L (deriv L s₁) s₁ := (hLs.differentiableAt (by simp)).hasDerivAt
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) a.band (t₁, 0)
    have hva : a.core.velocity t₁ = D (1, 0) := by
      have hd : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) t₁ :=
        (hasDerivAt_id t₁).prodMk (hasDerivAt_const _ _)
      rw [SimpleClosedCurve.velocity, show a.core.toFun = a.band ∘ fun u : ℝ => (u, 0) from rfl,
        mfderiv_comp t₁ (a.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      change D ((1 : ℝ) • (1, 0)) = _
      rw [one_smul]
    have hve : e.core.velocity s₁ = (deriv L s₁).1 • D (1, 0) := by
      have hev : e.core.toFun =ᶠ[𝓝 s₁] a.band ∘ L := hLev.mono fun u hu => hu.2.symm
      rw [SimpleClosedCurve.velocity, hev.mfderiv_eq, mfderiv_comp s₁
        (a.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
        hLd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hLd.hasFDerivAt.fderiv]
      rw [hL0]
      change D ((1 : ℝ) • deriv L s₁) = (deriv L s₁).1 • D (1, 0)
      rw [one_smul, ← map_smul]
      exact congrArg D (Prod.ext (by simp) (by simp [h0]))
    have hspan := hm.1 t₁ s₁ hat
    rw [hva, hve] at hspan
    have hle : Submodule.span ℝ {(D (1, 0) : EuclideanSpace ℝ (Fin 2)),
        (deriv L s₁).1 • D (1, 0)} ≤ Submodule.span ℝ {(D (1, 0) : EuclideanSpace ℝ (Fin 2))} :=
      Submodule.span_le.2 fun v hv => by
        rcases hv with rfl | rfl
        · exact Submodule.mem_span_singleton_self _
        · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have h1 := Submodule.finrank_mono (hspan.ge.trans hle)
    have h2 := finrank_span_le_card (R := ℝ) ({D (1, 0)} : Set (EuclideanSpace ℝ (Fin 2)))
    simp at h1 h2
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * (deriv L s₁).2 := by
    rcases lt_or_gt_of_ne hL2 with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  set κ : ℝ := s₁ - ((σ : ℤ) : ℝ) / 8 with hκ
  set e₁ := e.sheared σ (f := fun _ => κ) contDiff_const
  set ι : ℝ → ℝ := fun u => ((σ : ℤ) : ℝ) * u + κ
  have hι : ι (1 / 8) = s₁ := by simp [ι, hκ]; ring
  have hιc : ContDiff ℝ ∞ ι := (contDiff_const.mul contDiff_id).add contDiff_const
  have hM : ∀ᶠ u in 𝓝 (1 / 8 : ℝ),
      ContDiffAt ℝ ∞ (L ∘ ι) u ∧ e₁.band (u, 0) = a.band (L (ι u)) := by
    have htend : Tendsto ι (𝓝 (1 / 8)) (𝓝 s₁) := hι ▸ hιc.continuous.tendsto _
    filter_upwards [htend.eventually hLev] with u hu
    exact ⟨hu.1.comp u hιc.contDiffAt, (show e₁.band (u, 0) = e.band (ι u, 0) by
      simp [e₁, ι, SignedBand.sheared]).trans hu.2.symm⟩
  obtain ⟨U, hUM, hU, hmemU⟩ := _root_.eventually_nhds_iff.1 hM
  obtain ⟨g, hg, -, hgeq⟩ := Cone.exists_contDiff_eventuallyEq (ι := Unit)
    (x := fun _ => (1 / 8 : ℝ)) (fun _ _ _ => rfl) (ℓ := fun _ u => (L (ι u)).2)
    (U := fun _ => U) (fun _ => hU) (fun _ => hmemU)
    (fun _ u hu => ((hUM u hu).1.snd).contDiffWithinAt)
  replace hgeq := hgeq ()
  have hg0 : g (1 / 8) = 0 := by
    rw [hgeq.self_of_nhds]
    show (L (ι (1 / 8))).2 = 0
    rw [hι, hL0]
  have hgd : 0 < deriv g (1 / 8) := by
    rw [hgeq.deriv_eq]
    have hd : HasDerivAt (fun u => (L (ι u)).2) (((σ : ℤ) : ℝ) * (deriv L s₁).2) (1 / 8) := by
      have hιd : HasDerivAt ι ((σ : ℤ) : ℝ) (1 / 8) := by
        simpa [ι] using ((hasDerivAt_id (1 / 8 : ℝ)).const_mul ((σ : ℤ) : ℝ)).add_const κ
      have := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s₁
        (hLs.differentiableAt (by simp)).hasDerivAt)
      have h2 := HasDerivAt.scomp (𝕜 := ℝ) (1 / 8 : ℝ) (hι.symm ▸ this) hιd
      rw [hι, smul_eq_mul] at h2
      exact h2
    rwa [hd.deriv]
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.1
    (((hU.eventually_mem hmemU).and hgeq).and
      ((hg.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hgd)))
  set J : Set ℝ := Ioo (1 / 8 - η₁) (1 / 8 + η₁)
  have hJ : ∀ {u}, u ∈ J → (u ∈ U ∧ g u = (L (ι u)).2) ∧ 0 < deriv g u := fun {u} hu =>
    hball (show dist u (1 / 8) < η₁ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmemJ : (1 / 8 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hmono : StrictMonoOn g J :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg.continuous.continuousOn fun u hu => by
      rw [interior_Ioo] at hu; exact (hJ hu).2
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ g (1 / 8 : ℝ) :=
    isLocalDiffeomorphAt_of_injOn isOpen_Ioo hg.contMDiff.contMDiffOn hmono.injOn
      (fun u hu => by
        rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
        show Bijective fun x : ℝ => x * deriv g u
        exact (Equiv.mulRight₀ _ (hJ hu).2.ne').bijective) hmemJ
  have hW : IsOpen (hl.localInverse.source ∩ hl.localInverse ⁻¹' J) :=
    hl.contmdiffOn_localInverse.continuousOn.isOpen_inter_preimage hl.localInverse.open_source
      isOpen_Ioo
  have h0W : (0 : ℝ) ∈ hl.localInverse.source ∩ hl.localInverse ⁻¹' J := by
    rw [← hg0]
    exact ⟨hl.localInverse_mem_source, by
      rw [mem_preimage, hl.localInverse_left_inv hl.localInverse_mem_target]; exact hmemJ⟩
  obtain ⟨τ, hτ, -, hτeq⟩ := Cone.exists_contDiff_eventuallyEq (ι := Unit)
    (x := fun _ => (0 : ℝ)) (fun _ _ _ => rfl) (ℓ := fun _ s => (L (ι (hl.localInverse s))).1)
    (U := fun _ => hl.localInverse.source ∩ hl.localInverse ⁻¹' J) (fun _ => hW) (fun _ => h0W)
    (fun _ s hs => ((hUM _ (hJ hs.2).1.1).1.fst.comp s
      ((contMDiffOn_iff_contDiffOn.1 hl.contmdiffOn_localInverse).contDiffAt
        (hl.localInverse.open_source.mem_nhds hs.1))).contDiffWithinAt)
  replace hτeq := hτeq ()
  set a₁ := a.sheared 1 hτ
  have hfib : ∀ᶠ u in 𝓝 (1 / 8 : ℝ), 0 < deriv g u ∧ e₁.band (u, 0) = a₁.band (0, g u) := by
    have htend : Tendsto g (𝓝 (1 / 8)) (𝓝 0) := hg0 ▸ hg.continuous.tendsto _
    filter_upwards [Ioo_mem_nhds hmemJ.1 hmemJ.2, htend.eventually hτeq,
      hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target] with u hu hτu hut
    obtain ⟨⟨huU, hgu⟩, hgu'⟩ := hJ hu
    refine ⟨hgu', (hUM u huU).2.trans ?_⟩
    show a.band (L (ι u)) = a.band (((1 : ℤˣ) : ℤ) * 0 + τ (g u), ((1 : ℤˣ) : ℤ) * g u)
    rw [hτu, hl.localInverse_left_inv hut]
    simp [hgu]
  obtain ⟨η₂, hη₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hfib
  have hη : ∀ {u}, |u - 1 / 8| < min η₂ (1 / 16) →
      0 < deriv g u ∧ e₁.band (u, 0) = a₁.band (0, g u) := fun hu =>
    hball₂ (by rw [Real.dist_eq]; exact hu.trans_le (min_le_left _ _))
  refine ⟨a₁, e₁, g, min η₂ (1 / 16), ⟨ha.sheared, he.sheared⟩,
    ⟨SignedBand.sheared_core_range, SignedBand.sheared_core_range⟩, ⟨rfl, rfl⟩,
    ⟨lt_min hη₂ (by norm_num), min_le_right _ _⟩, hg, hg0, fun u hu => (hη hu).1,
    fun u hu => (hη hu).2, fun u hu hge hmem => ?_⟩
  have hpu : e₁.band (u, 0) = e₁.band (1 / 8, 0) := by
    have h1 : e₁.band (u, 0) ∈ a.core.range ∩ e.core.range :=
      ⟨(SignedBand.sheared_core_range (b := a) (σ := 1) (hf := hτ)) ▸ hmem,
        (SignedBand.sheared_core_range (b := e) (σ := σ) (f := fun _ => κ)
          (hf := contDiff_const)) ▸ (⟨u, rfl⟩ : e₁.band (u, 0) ∈ e₁.core.range)⟩
    rw [hp, mem_singleton_iff] at h1
    rw [h1, ← hs₁, ← hι]
    simp [e₁, ι, SignedBand.sheared]
  obtain ⟨-, m, hm'⟩ := e₁.isAnnularBand.injective_mod _ _ hpu.symm
  have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
    simp only at hm'
    constructor <;> linarith [hu.1, hu.2]
  obtain rfl : m = 0 := by
    obtain ⟨h1, h2⟩ := this
    have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  simp only [Int.cast_zero, add_zero] at hm'
  rw [hm'] at hge
  simp at hge
  linarith [lt_min hη₂ (show (0 : ℝ) < 1 / 16 by norm_num)]

namespace LayerCollar

variable (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Equal vectors of thickened bands at one point have equal directions on the surface. -/
private theorem differential_eq_of_fderiv_eq {b b' : SignedBand F} {q q' : ℝ × ℝ}
    (hpt : b.band q = b'.band q') {v w : (ℝ × ℝ) × ℝ}
    (h : fderiv ℝ (c.thickBand b 0) (q, 0) v = fderiv ℝ (c.thickBand b' 0) (q', 0) w) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band q v.1 =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band q' w.1 := by
  rw [c.fderiv_thickBand_apply, c.fderiv_thickBand_apply] at h
  generalize hx : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (q, (0 : ℝ)).1 v.1 = x at h
  generalize hy : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b'.band (q', (0 : ℝ)).1 w.1 = y at h
  simp only at h hx hy
  rw [hpt] at h
  exact hx.trans
    ((Prod.ext_iff.1 ((bijective_differential (c.isLocalDiffeomorph _) (by simp)).1 h)).1.trans
      hy.symm)

/-- The rule of the two meridians. -/
theorem equivalent_inverse_of_meetsOnce (v : List (SignedBand F))
    {o : ManifoldOrientation (𝓡 2) F} {a e : SignedBand F} (ha : a.IsPositive o)
    (he : e.IsPositive o) (hs : a.sign = e.sign) (hm : a.core.MeetsOnce e.core)
    (hd : c.BoundsDiscBelow a.core) : c.Equivalent (e :: a :: a :: v) (e.inverse :: v) := by
  obtain ⟨a₁, e₁, g, η, ⟨ha₁, he₁⟩, ⟨hca, hce⟩, ⟨hsa, hse⟩, ⟨hη, hη'⟩, hg, hg0, hgd, hfib,
    hoff⟩ := exists_fibre ha he hm
  have hbd : ∀ b : SignedBand F, b.core.range = a.core.range → c.BoundsDiscBelow b.core :=
    fun b hb => by unfold BoundsDiscBelow; rw [hb]; exact hd
  -- away from the crossing the core of the second misses a strip about that of the first
  obtain ⟨ρ, hρ, hstrip⟩ : ∃ ρ > 0, ∀ t s, |s| ≤ ρ → a₁.band (t, s) ∈
      ((fun u => e₁.band (u, 0)) '' (Icc (0 : ℝ) 1 ∩ {u | η / 2 ≤ |u - 1 / 8|}))ᶜ := by
    refine IsAnnularBand.exists_pos_forall_strip_mem a₁.isAnnularBand
      (IsCompact.isClosed ?_).isOpen_compl fun x => ?_
    · exact (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image
        (e₁.isAnnularBand.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    · rintro ⟨u, ⟨hu, hge⟩, hux⟩
      exact hoff u hu hge ⟨x, hux.symm⟩
  have hrest : ∀ u ∈ Icc (0 : ℝ) 1, η / 2 ≤ |u - 1 / 8| → ∀ t, ∀ s ∈ Icc (-ρ) ρ,
      e₁.band (u, 0) ≠ a₁.band (t, s) := fun u hu hge t s hs hux =>
    hstrip t s (abs_le.2 hs) ⟨u, ⟨hu, hge⟩, hux⟩
  -- positivity fixes the sense of the crossing
  have hsense : ∀ u, |u - 1 / 8| < η → ∀ w, fderiv ℝ (c.thickBand e₁ 0) ((u, 0), 0) ((0, 1), 0) =
      fderiv ℝ (c.thickBand a₁ 0) ((0, g u), 0) w → w.1.1 < 0 := fun u hu w hw => by
    have hev : ∀ᶠ x in 𝓝 u, e₁.band (x, 0) = a₁.band (0, g x) := by
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := u))
        |>.eventually (gt_mem_nhds (show |id u - 1 / 8| < η from hu))] with x hx
      exact hfib x hx
    have h1 : fderiv ℝ (c.thickBand e₁ 0) ((u, 0), 0) ((1, 0), 0) =
        fderiv ℝ (c.thickBand a₁ 0) ((0, g u), 0) ((0, deriv g u), 0) := by
      have hc : HasDerivAt (fun x => c.thickBand a₁ 0 ((0, g x), 0))
          (fderiv ℝ (c.thickBand a₁ 0) ((0, g u), 0) ((0, deriv g u), 0)) u :=
        ((c.contDiff_thickBand a₁ 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
          (((hasDerivAt_const u (0 : ℝ)).prodMk
            (hg.differentiable (by simp) u).hasDerivAt).prodMk (hasDerivAt_const u (0 : ℝ)))
      refine (c.hasDerivAt_thickBand e₁ 0 u).unique (hc.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with x hx
      simp [thickBand, hx]
    have hpt : e₁.band (u, 0) = a₁.band (0, g u) := hfib u hu
    have hdet := he₁.det_pos ha₁ hpt (c.differential_eq_of_fderiv_eq hpt h1)
      (c.differential_eq_of_fderiv_eq hpt hw)
    simp only [zero_mul, zero_sub] at hdet
    nlinarith [hgd u hu]
  obtain ⟨h, hh, hiso⟩ := c.exists_isIsotopic_untwist v (hbd a₁ hca) hη hη' hg hg0 hgd hfib hρ
    hrest hsense (hsa.trans (hs.trans hse.symm))
  set a₂ := a₁.thin hh.ne'
  have ha₂ : a₂.IsPositive o := ha₁.thin hh
  have hca₂ : a₂.core.range = a.core.range := (a₁.thin_core_range hh.ne').trans hca
  -- exchange the bands
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_exchange [] (a :: a :: v) he he₁ hce.symm hse.symm) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_exchange [e₁] (a :: v) ha ha₂ hca₂.symm hsa.symm) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_exchange [e₁, a₂] v ha ha₂ hca₂.symm hsa.symm) ?_
  -- slide twice and remove the meridians
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_slide o [] (a₂ :: v) e₁ a₂) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_cons_of_boundsDiscBelow a₂ _ (hbd a₂ hca₂)) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_slide o [] v (e₁.map a₂.twist) a₂) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_cons_of_boundsDiscBelow a₂ _ (hbd a₂ hca₂)) ?_
  refine Relation.EqvGen.trans _ _ _
    (c.equivalent_of_isIsotopicVia hiso.choose_spec) ?_
  exact c.equivalent_exchange [] v (b := e₁.inverse) (b' := e.inverse) he₁ he hce
    (congrArg Neg.neg hse)

end LayerCollar

end Canon
