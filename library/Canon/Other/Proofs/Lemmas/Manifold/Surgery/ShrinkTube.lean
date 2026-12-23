import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Thin tubes inside the tubes of a surgery

Squeezing the plane radially into a disc gives, inside given tubes, thin tubes with the same
framings, along which the same manifold is the result of surgery. The framing vectors of tubes
are the transversal velocities at the cores of their longitudes.

## Main results

* `Canon.Link.IsSurgeryGluing.shrink`
* `Canon.Link.HasTubeFramings.hasPushOffLinking`, `Canon.Link.hasTubeFramings_of_hasPushOffLinking`
* `Canon.Link.IsOpenTubeFamily.exists_thin`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

/-- The plane squeezed radially into the disc of radius `δ`. -/
def squeeze (δ : ℝ) : ℂ → ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) δ

lemma squeeze_zero (δ : ℝ) : squeeze δ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _

lemma squeeze_eq {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    squeeze δ z = (δ * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
  rw [squeeze, OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) +ᵥ (0 : ℂ) = _
  simp [Complex.real_smul, mul_assoc]

lemma norm_squeeze_lt {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖squeeze δ z‖ < δ := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) δ).map_source (x := z)
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  rw [OpenPartialHomeomorph.univBall_target _ hδ] at h
  exact mem_ball_zero_iff.1 h

lemma squeeze_injective {δ : ℝ} : Function.Injective (squeeze δ) := fun a b h =>
  (OpenPartialHomeomorph.univBall (0 : ℂ) δ).injOn
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
    (by rw [OpenPartialHomeomorph.univBall_source]; trivial) h

/-- Squeezing each fibre is a local diffeomorphism of the open solid torus. -/
lemma isLocalDiffeomorphAt_squeeze {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × ℂ => (q.1, squeeze δ q.2)) p := by
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) δ with hb
  have ht : b.target = Metric.ball (0 : ℂ) δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ :=
    { toPartialEquiv := ((PartialEquiv.refl ℝ).prod b.toPartialEquiv)
      open_source := isOpen_univ.prod b.open_source
      open_target := isOpen_univ.prod b.open_target
      contMDiffOn_toFun := (contDiff_fst.prodMk
        (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        refine (ContDiffOn.prodMk contDiffOn_fst
          ((OpenPartialHomeomorph.contDiffOn_univBall_symm).comp contDiffOn_snd
            fun q hq => ?_)).contMDiffOn
        have := hq.2
        rwa [ht] at this }
  exact ⟨Φ, ⟨mem_univ _, by rw [show (p.2 ∈ b.source) = True by rw [hs]; simp]; trivial⟩,
    fun q _ => rfl⟩

/-- A periodic continuous tube has a thinner one missing any closed set which its core misses. -/
theorem exists_radius_notMem {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X} (hf : Continuous f)
    (hp : ∀ t z, f (t + 1, z) = f (t, z)) {C : Set X} (hC : IsClosed C)
    (hd : ∀ t, f (t, 0) ∉ C) : ∃ δ > 0, ∀ t z, ‖z‖ < δ → f (t, z) ∉ C := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, f (t, z) ∉ C :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hf.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_mem
        (hC.isOpen_compl.mem_nhds (by exact hd t))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun t z hz => ?_⟩
  have hper : Function.Periodic (fun t => f (t, z)) 1 := fun t => hp t z
  have e : f (Int.fract t, z) = f (t, z) := by
    simpa [Int.self_sub_floor] using hper.sub_int_mul_eq ⌊t⌋ (x := t)
  rw [← e]
  exact hball (by simpa using hz) _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

namespace Link

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- Squeezed tubes are tubes. -/
theorem IsOpenTubeFamily.shrink (h : L.IsOpenTubeFamily τ) {δ : Fin L.numComponents → ℝ}
    (hδ : ∀ i, 0 < δ i) :
    L.IsOpenTubeFamily fun i p => τ i (p.1, squeeze (δ i) p.2) where
  smooth i := (h.smooth i).comp
    (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))
  periodic i t z := h.periodic i t _
  deriv_bijective i p := by
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2) :=
      contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
    have hb := bijective_differential (isLocalDiffeomorphAt_squeeze (hδ i) p) (by simp)
    have hd : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2)) p =
        fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2)) p := mfderiv_eq_fderiv
    rw [hd] at hb
    have hc : fderiv ℝ (fun q : ℝ × ℂ => τ i (q.1, squeeze (δ i) q.2)) p =
        (fderiv ℝ (τ i) (p.1, squeeze (δ i) p.2)).comp
          (fderiv ℝ (fun q : ℝ × ℂ => (q.1, squeeze (δ i) q.2)) p) :=
      fderiv_comp p ((h.smooth i).differentiable (by simp) _) (hs.differentiable (by simp) p)
    rw [hc]
    exact (h.deriv_bijective i _).comp hb
  eq_imp i j p q e := by
    obtain ⟨rfl, hz, hk⟩ := h.eq_imp i j _ _ e
    exact ⟨rfl, squeeze_injective hz, hk⟩
  core i t := by simp [squeeze_zero, h.core]

/-- Thin enough tubes inside given ones miss any closed set missed by the cores. -/
theorem IsOpenTubeFamily.exists_thin (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) (hd : ∀ t, L.curve i t ∉ C) :
    ∃ δ > 0, ∀ t z, ‖z‖ < δ → τ i (t, z) ∉ C :=
  exists_radius_notMem (h.smooth i).continuous (h.periodic i) hC fun t => by
    rw [h.core]; exact hd t

/-- A point of a tube off the core is off the link. -/
lemma IsOpenTubeFamily.apply_notMem_image (hτ : L.IsOpenTubeFamily τ) {m : Fin L.numComponents}
    (u : ℝ) {z : ℂ} (hz : z ≠ 0) : τ m (u, z) ∉ L.image := by
  intro h
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
  rw [← hτ.core] at ht
  exact hz (hτ.eq_imp j m _ _ ht).2.1.symm

/-- The longitude at any positive radius inside the tube keeps off the core. -/
lemma IsOpenTubeFamily.areDisjointLoops (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    {c : ℝ} (hc : c ≠ 0) :
    AreDisjointLoops (L.curve i) fun t => τ i (t, (c : ℂ)) :=
  ⟨(L.smooth i).of_le (by simp),
    ((h.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
    L.periodic i, fun t => h.periodic i t _, fun s t e => by
      rw [← h.core i s] at e
      exact hc (by simpa using (h.eq_imp _ _ _ _ e).2.1.symm)⟩

/-- Longitudes of all positive radii link the core equally. -/
lemma IsOpenTubeFamily.gaussLinkingIntegral_eq (h : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gaussLinkingIntegral (L.curve i) (fun t => τ i (t, (a : ℂ))) =
      gaussLinkingIntegral (L.curve i) (fun t => τ i (t, (b : ℂ))) := by
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioi (a := (0 : ℝ)))
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => τ i (q.2, (q.1 : ℂ)) :=
    (h.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hdc : Continuous fun q : ℝ × ℝ => deriv (fun t => τ i (t, (q.1 : ℂ))) q.2 := by
    have := contDiff_deriv_snd (f := fun x t => τ i (t, (x : ℂ))) hs
    exact this.continuous
  exact gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : Ioi (0 : ℝ) => L.curve i)
    (Δ := fun x t => τ i (t, (x.1 : ℂ))) ((L.smooth i).continuous.comp continuous_snd)
    (((contDiff_infty_iff_deriv.1 (L.smooth i)).2.continuous).comp continuous_snd)
    (hs.continuous.comp (f := fun q : Ioi (0 : ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop))
    (hdc.comp (f := fun q : Ioi (0 : ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop))
    (fun x => h.areDisjointLoops i x.2.ne') ⟨a, ha⟩ ⟨b, hb⟩

/-- The velocity of a tube across its core, towards the longitude. -/
def tubeVector (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (τ i) (t, 0) (0, 1)

/-- The velocities of tubes across their cores in a fixed direction are framings. -/
theorem IsOpenTubeFamily.isFraming_transversal (h : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) {a : ℂ} (ha : a ≠ 0) :
    IsFraming (L.curve i) (fun t => fderiv ℝ (τ i) (t, 0) (0, a)) where
  smooth := (((h.smooth i).fderiv_right (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  periodic t := by
    have e : (fun p : ℝ × ℂ => τ i (p + (1, 0))) = τ i := funext fun p => by
      show τ i (p.1 + 1, p.2 + 0) = _
      rw [add_zero, h.periodic]
    have := fderiv_comp_add_right (f := τ i) (x := ((t, 0) : ℝ × ℂ)) (𝕜 := ℝ) ((1 : ℝ), (0 : ℂ))
    rw [e] at this
    show fderiv ℝ (τ i) (t + 1, 0) (0, a) = fderiv ℝ (τ i) (t, 0) (0, a)
    rw [this]
    simp
  ne_smul_deriv t c e := by
    have hd : deriv (L.curve i) t = fderiv ℝ (τ i) (t, 0) (1, 0) := by
      have h1 := ((h.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      rw [show (τ i ∘ fun x => (id x, (0 : ℂ))) = L.curve i from funext (h.core i)] at h1
      exact h1.deriv
    have := (h.deriv_bijective i (t, 0)).1
      (show fderiv ℝ (τ i) (t, 0) (0, a) = fderiv ℝ (τ i) (t, 0) (c, 0) by
        rw [show ((c, 0) : ℝ × ℂ) = c • ((1 : ℝ), (0 : ℂ)) by simp, map_smul, ← hd]
        exact e)
    exact ha (congrArg Prod.snd this)

/-- The transversal velocities of tubes are framings. -/
theorem IsOpenTubeFamily.isFraming_tubeVector (h : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) : IsFraming (L.curve i) (tubeVector τ i) :=
  h.isFraming_transversal i one_ne_zero

lemma IsOpenTubeFamily.eventually_longitude_eq (h : L.IsOpenTubeFamily τ)
    (i : Fin L.numComponents) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, gaussLinkingIntegral (L.curve i) (fun t => τ i (t, (ε : ℂ))) =
      gaussLinkingIntegral (L.curve i) (fun t => L.curve i t + ε • tubeVector τ i t) := by
  have hι : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, ((q.1 : ℝ) : ℂ)) :=
    contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  refine eventually_gaussLinkingIntegral_eq_of_family (Φ := fun q => τ i (q.2, (q.1 : ℂ)))
    ((h.smooth i).comp hι) (fun ε t => h.periodic i t _) (fun t => by simpa using h.core i t)
    (fun t => ?_) (h.isFraming_tubeVector i) (fun s t e => (L.eq_imp i i s t e).2)
    (L.deriv_ne_zero i)
  have h1 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ))) (tubeVector τ i t) 0 := by
    have hc : HasDerivAt (fun x : ℝ => (t, (x : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have := ((h.smooth i).differentiable (by simp) (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt
      0 hc
    simpa [tubeVector, Function.comp_def] using this
  have h2 := ((((h.smooth i).comp hι).differentiable (by simp) ((0 : ℝ), t)).hasFDerivAt
    ).comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
  exact h2.unique h1

/-- Tubes with framings `f` have transversal velocities linking `f` times. -/
theorem HasTubeFramings.hasPushOffLinking {f : Fin L.numComponents → ℤ}
    (h : L.HasTubeFramings τ f) (i : Fin L.numComponents) :
    HasPushOffLinking (L.curve i) (tubeVector τ i) (f i) := by
  obtain ⟨hd, hl⟩ := h.2 i
  filter_upwards [h.1.eventually_longitude_eq i, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  rw [← hε, h.1.gaussLinkingIntegral_eq i hε0 one_pos, Complex.ofReal_one]
  obtain ⟨k, hk⟩ := hd.exists_int_gaussLinkingIntegral
  rw [← hl, Canon.linkingNumber, hk, round_intCast]

/-- Tubes whose transversal velocities link `f` times have framings `f`. -/
theorem hasTubeFramings_of_hasPushOffLinking (h : L.IsOpenTubeFamily τ)
    {f : Fin L.numComponents → ℤ}
    (hf : ∀ i, HasPushOffLinking (L.curve i) (tubeVector τ i) (f i)) :
    L.HasTubeFramings τ f := by
  refine ⟨h, fun i => ⟨by simpa using h.areDisjointLoops i (c := 1) one_ne_zero, ?_⟩⟩
  obtain ⟨ε, ⟨hε, hfε⟩, hε0 : 0 < ε⟩ :=
    (((h.eventually_longitude_eq i).and (hf i)).and self_mem_nhdsWithin).exists
  have hone : gaussLinkingIntegral (L.curve i) (fun t => τ i (t, 1)) = f i := by
    rw [← hfε, ← hε, h.gaussLinkingIntegral_eq i hε0 one_pos, Complex.ofReal_one]
  rw [Canon.linkingNumber, hone, round_intCast]

/-- Squeezed tubes have the framings of the given ones. -/
theorem HasTubeFramings.shrink {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings τ f)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) :
    L.HasTubeFramings (fun i p => τ i (p.1, squeeze (δ i) p.2)) f := by
  refine ⟨h.1.shrink hδ, fun i => ?_⟩
  obtain ⟨hd, hl⟩ := h.2 i
  have hc : 0 < δ i * (√2)⁻¹ := mul_pos (hδ i) (by positivity)
  have e : (fun t => τ i (t, squeeze (δ i) 1)) = fun t => τ i (t, ((δ i * (√2)⁻¹ : ℝ) : ℂ)) := by
    funext t
    rw [squeeze_eq (hδ i)]
    simp [Complex.real_smul, one_add_one_eq_two]
  refine ⟨by simpa [e] using h.1.areDisjointLoops i hc.ne', ?_⟩
  rw [Canon.linkingNumber]
  simp only [e]
  rw [h.1.gaussLinkingIntegral_eq i hc one_pos, Complex.ofReal_one]
  exact hl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Squeezing the tubes and the new solid tori alike keeps a surgery gluing. -/
theorem IsSurgeryGluing.shrink (g : L.IsSurgeryGluing o τ ψ σ)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) :
    L.IsSurgeryGluing o (fun i p => τ i (p.1, squeeze (δ i) p.2)) ψ
      (fun i p => σ i (p.1, squeeze (δ i) p.2)) where
  tubes := g.tubes.shrink hδ
  exterior_localDiffeomorph := g.exterior_localDiffeomorph
  exterior_injective := g.exterior_injective
  exterior_oriented := g.exterior_oriented
  solid_localDiffeomorph i p :=
    (isLocalDiffeomorphAt_squeeze (hδ i) p).comp (hg := g.solid_localDiffeomorph i _)
  solid_periodic i t z := g.solid_periodic i t _
  gluing i t u r hr := by
    have hs : ∀ v : ℝ, squeeze (δ i) ((r : ℂ) * unitPoint v) =
        ((δ i * (√(1 + r ^ 2))⁻¹ * r : ℝ) : ℂ) * unitPoint v := fun v => by
      have hn : ‖(r : ℂ) * unitPoint v‖ = r := by
        rw [unitPoint, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg hr.le]
      rw [squeeze_eq (hδ i), hn]
      simp [Complex.real_smul, mul_assoc]
    simp only [hs]
    exact g.gluing i t u _ (mul_pos (mul_pos (hδ i) (by positivity)) hr)
  core_eq_imp i j s t e := g.core_eq_imp i j s t (by simpa [squeeze_zero] using e)
  core_notMem i t := by simpa [squeeze_zero] using g.core_notMem i t
  cover x := by simpa [squeeze_zero] using g.cover x

end Link

end Canon
