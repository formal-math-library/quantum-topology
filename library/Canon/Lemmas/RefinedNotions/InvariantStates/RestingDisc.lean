/-
Diffeomorphisms of a standard marked sphere that rest on a disc around the first point.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.FirstPoint

/-!
# Resting discs

A diffeomorphism that fixes the first point with its direction is isotopic to one that rests near
this point.  An isotopy that blows up the neighbourhood makes it rest on any given disc that misses
the other points.

## Main results

* `RefinedNotions.InvariantStates.exists_isotopic_resting`
-/

open BordismB BordismB.MarkedSurface Filter Function Set Topology
open scoped Manifold ContDiff

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace RefinedNotions.InvariantStates

variable {e : ℂ → (ClosedOrientedManifold.sphere 2).carrier}

/-- Families supported in an embedded plane extend over the sphere. -/
theorem exists_embeddedFamily (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hemb : IsOpenEmbedding e)
    (hd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily univ Θ) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧ (∀ t z, Φ t (e z) = e (Θ t z)) ∧
        ∀ t, ∀ p ∉ range e, ∀ᶠ q in 𝓝 p, Φ t q = q := by
  obtain ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, -, hid⟩ := hΘ
  have hid' : ∀ t, ∀ z ∉ C, Θ' t z = z := fun t z hz => by
    conv_lhs => rw [← hid t z hz]
    exact (hinv t z).1
  have hsF := Port.contMDiff_extendById he hemb hd (g := Θ) hs hC hid
  have hsH := Port.contMDiff_extendById he hemb hd (g := Θ') hs' hC hid'
  have hcomp : ∀ (f g : ℂ → ℂ), (∀ z, g (f z) = z) →
      ∀ p, Port.extendById e g (Port.extendById e f p) = p := fun f g hfg p => by
    by_cases hp : p ∈ range e
    · obtain ⟨z, rfl⟩ := hp
      rw [Port.extendById_apply hemb.injective, Port.extendById_apply hemb.injective, hfg]
    · have h : ∀ k : ℂ → ℂ, Port.extendById e k p = p := fun k =>
        Function.extend_apply' _ _ _ hp
      rw [h, h]
  refine ⟨fun t =>
    { toFun := Port.extendById e (Θ t)
      invFun := Port.extendById e (Θ' t)
      left_inv := hcomp _ _ fun z => (hinv t z).1
      right_inv := hcomp _ _ fun z => (hinv t z).2
      contMDiff_toFun := hsF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsH.comp (contMDiff_const.prodMk contMDiff_id) }, hsF, hsH, ?_,
    fun t z => Port.extendById_apply hemb.injective _ z, fun t p hp => ?_⟩
  · refine Diffeomorph.ext fun p => ?_
    show Port.extendById e (Θ 0) p = p
    by_cases hp : p ∈ range e
    · obtain ⟨z, rfl⟩ := hp
      rw [Port.extendById_apply hemb.injective, h0]
    · exact Function.extend_apply' _ _ _ hp
  · filter_upwards [(hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
      (fun h => hp (image_subset_range _ _ h))] with q hq
    exact Port.extendById_of_notMem hemb hid hq

/-- The plane can be blown up near its origin. -/
theorem exists_blowUp {r a : ℝ} (ha : 0 < a) :
    ∃ (Θ : ℝ → ℂ → ℂ) (c : ℝ → ℝ), Manifold.IsSupportedFamily univ Θ ∧ (∀ t, 0 < c t) ∧
      (∀ t, ∀ᶠ z in 𝓝 (0 : ℂ), Θ t z = c t • z) ∧ ∀ z, ‖z‖ ≤ r → Θ 1 z = a • z := by
  have hmix {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * (a - 1) := by
    rcases hs.2.lt_or_eq with h | h
    · nlinarith [hs.1]
    · rw [h]
      linarith
  have hd (s : ℝ) (y : ℂ) : HasFDerivAt (fun z : ℂ => (1 + s * (a - 1)) • z)
      ((1 + s * (a - 1)) • ContinuousLinearMap.id ℝ ℂ) y :=
    ((1 + s * (a - 1)) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  obtain ⟨Θ, τ, hΘ, -, -, -, -, -, hτ1, hτI, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := Metric.closedBall (0 : ℂ) (max r 0))
      (W := univ) (O := univ) (V := ∅) (f := fun s z => (1 + s * (a - 1)) • z)
      (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_snd).contDiffOn
      (fun y _ => by simp) isOpen_univ isOpen_empty (fun _ y hy => (hy.1 : False).elim)
      (fun s hs y _ z _ h => smul_right_injective ℂ (hmix hs).ne' h)
      (fun s hs y _ => by
        rw [(hd s y).fderiv]
        exact ⟨fun u v h => smul_right_injective ℂ (hmix hs).ne' h, fun v =>
          ⟨(1 + s * (a - 1))⁻¹ • v, smul_inv_smul₀ (hmix hs).ne' v⟩⟩)
      (fun _ _ _ _ => .inl (mem_univ _)) (A₀ := ∅) isClosed_empty
      (fun _ _ _ hy => (hy.1 : False).elim) (fun _ _ _ _ h => h.elim)
  refine ⟨Θ, fun t => 1 + τ t * (a - 1), hΘ, fun t => hmix (hτI t), fun t => ?_, fun z hz => ?_⟩
  · have h := nhds_le_nhdsSet (Metric.mem_closedBall_self (le_max_right r 0) :
      (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (max r 0)) hag
    filter_upwards [h] with z hz using hz t
  · have h := hag.self_of_nhdsSet z (by simpa using Or.inl hz) 1
    rw [h, hτ1]
    congr 1
    ring

variable {m : ℕ}

/-- **A diffeomorphism that fixes the first point can be made to rest on a disc around it.** -/
theorem exists_isotopic_resting (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hemb : IsOpenEmbedding e)
    (hd : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (h0 : e 0 = standardPoint (m + 1) 0)
    (hne : ∀ l : Fin m, standardPoint (m + 1) l.succ ∉ range e) (R : ℝ)
    (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (hφ : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Morphism.Isotopic φ ψ ∧ ∀ z, ‖z‖ ≤ R → ψ.1 (e z) = e z := by
  obtain ⟨χ, hχ, hfix⟩ := exists_isotopic_eventually_eq φ hφ
  obtain ⟨r, hr, hrχ⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → χ.1 (e z) = e z := by
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), χ.1 (e z) = e z :=
      (he.continuous.tendsto' 0 _ h0).eventually hfix
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos hr, fun z hz => h (by rw [dist_zero_right]; linarith)⟩
  have ha : 0 < max R 1 / r := div_pos (lt_max_of_lt_right one_pos) hr
  obtain ⟨Θ, c, hΘ, hc, hΘ0, hΘ1⟩ := exists_blowUp (r := r) ha
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦe, hΦid⟩ := exists_embeddedFamily he hemb hd hΘ
  have hpres : ∀ t, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ t) :=
    fun t => (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Φ hΦ hΦ0 t
  have hmark (t : ℝ) :
      Morphism.IsMarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) (Φ t) := by
    refine isMarkedDiffeo_of_carriesNorth (σ := id) (Φ t) (hpres t) injective_id fun j => ?_
    induction j using Fin.cases with
    | zero =>
      have hz : Θ t 0 = 0 := (hΘ0 t).self_of_nhds.trans (smul_zero _)
      have hfix₀ : Φ t (standardPoint (m + 1) 0) = standardPoint (m + 1) 0 := by
        rw [← h0, hΦe, hz]
      let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e 0
      obtain ⟨u, hu⟩ : ∃ u, D u = standardVector (m + 1) 0 := (hd 0).2 _
      refine ⟨hfix₀, c t, hc t, ?_⟩
      have hev : (fun z => Φ t (e z)) =ᶠ[𝓝 (0 : ℂ)] e ∘ fun z => c t • z := by
        filter_upwards [hΘ0 t] with z hz
        rw [hΦe, hz]
        rfl
      have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Φ t (e z)) 0 u : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡 2) (𝓡 2) (Φ t) (standardPoint (m + 1) 0) (standardVector (m + 1) 0) := by
        refine (mfderiv_comp_apply (0 : ℂ) ((Φ t).contMDiff.mdifferentiableAt (by simp))
          (he.mdifferentiableAt (by simp)) u).trans ?_
        exact congrArg₂ (fun p v => (mfderiv (𝓡 2) (𝓡 2) (Φ t) p :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v) h0 hu
      have hs : HasFDerivAt (fun z : ℂ => c t • z) (c t • ContinuousLinearMap.id ℝ ℂ) 0 :=
        (c t • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
      have e2 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e ∘ fun z => c t • z) 0 u : EuclideanSpace ℝ (Fin 2)) =
          c t • D u := by
        refine (mfderiv_comp_apply (0 : ℂ) (he.mdifferentiableAt (by simp))
          hs.differentiableAt.mdifferentiableAt u).trans ?_
        exact (congrArg₂ (fun p v => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e p :
          ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) v) (smul_zero (c t)) (congrArg (fun L : ℂ →L[ℝ] ℂ =>
            L u) hs.hasMFDerivAt.mfderiv)).trans (D.map_smul (c t) u)
      have e3 : @Eq (EuclideanSpace ℝ (Fin 2))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => Φ t (e z)) 0 u)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e ∘ fun z => c t • z) 0 u) := by
        rw [hev.mfderiv_eq]
        rfl
      exact e1.symm.trans (e3.trans (e2.trans (congrArg (c t • ·) hu)))
    | succ l =>
      have h1 : CarriesNorth (n := m + 1) id l.succ l.succ :=
        ⟨rfl, 1, one_pos, by rw [mfderiv_id, one_smul]; rfl⟩
      exact h1.congr (hΦid t _ (hne l))
  let G (t : ℝ) : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) :=
    Morphism.MarkedDiffeo.trans (S₂ := standardSphere (m + 1)) ⟨(Φ t).symm, (hmark t).symm⟩
      (χ.trans ⟨Φ t, hmark t⟩)
  have hG (t x) : (G t).1 x = Φ t (χ.1 ((Φ t).symm x)) := rfl
  have hiso : Morphism.Isotopic χ (G 1) := by
    refine ⟨G, ?_, Morphism.MarkedDiffeo.ext_apply fun x => ?_, rfl⟩
    · exact hΦ.comp (contMDiff_fst.prodMk (χ.1.contMDiff.comp hΦ'))
    · rw [hG, hΦ0]
      rfl
  refine ⟨G 1, hχ.trans hiso, fun z hz => ?_⟩
  have hn : ‖(max R 1 / r)⁻¹ • z‖ ≤ r := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_iff₀ ha,
      div_mul_cancel₀ _ hr.ne']
    exact hz.trans (le_max_left _ _)
  have hw : Φ 1 (e ((max R 1 / r)⁻¹ • z)) = e z := by
    rw [hΦe, hΘ1 _ hn, smul_inv_smul₀ ha.ne']
  have hs : (Φ 1).symm (e z) = e ((max R 1 / r)⁻¹ • z) := by
    rw [← hw]
    exact (Φ 1).symm_apply_apply _
  exact (hG 1 _).trans ((congrArg (fun x => Φ 1 (χ.1 x)) hs).trans
    ((congrArg (Φ 1) (hrχ _ hn)).trans hw))

end RefinedNotions.InvariantStates
