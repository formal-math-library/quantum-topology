import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFrameStage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantSetup
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ScaledTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreCollarFields

/-!
# The collar of a shift of the cores and its finite stages

Let a homeomorphism shift the new cores of a surgery along their tubes onto a subcomplex. The
fields along and across the shifted tubes are collar fields of the shift there, and on narrow
enough tubes they are read in space as the fixed fields. At each finite stage of the shift the first
of them changes near the cores to a continuous field, adapted to the narrow tubes of the gluing of
the stage and without a zero on its segment to the first.

## Main results

* `Canon.SmoothTriangulation.continuous_coreShift_of_collar`
* `Canon.Link.IsSurgeryGluing.eqOn_pullVector_comp_collarField`,
  `Canon.Link.IsSurgeryGluing.eqOn_pullVector_comp_collarRadial`
* `Canon.Link.IsSurgeryGluing.exists_shiftCollar`
* `Canon.Link.IsSurgeryGluing.exists_collarStage`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

namespace SmoothTriangulation

omit [T2Space M] in
/-- A shifted field is continuous if the inner collar field is and the outer one is off the
subcomplex. -/
theorem continuous_coreShift_of_collar [Nonempty M] {T' : SmoothTriangulation 3 M}
    {D : Finset (Fin T'.numVertices)} {e : ℝ} (he : 0 < e)
    {b R X : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : Continuous fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
    (hR : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hX : Continuous fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q => (⟨q, T'.coreShift D e b R X q⟩ : TangentBundle (𝓡 3) M) := by
  have hw : Continuous (T'.offWeight D) := continuous_offWeight D
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge (T'.offWeight D q) e with h | h
  · refine hb.continuousAt.congr ?_
    filter_upwards [hw.continuousAt.eventually (Iio_mem_nhds h)] with y hy
    rw [coreShift_of_le he (le_of_lt hy)]
  · have hopen : IsOpen {y | 0 < T'.offWeight D y} := isOpen_lt continuous_const hw
    exact (continuousOn_iff_continuous_domRestrict.2 (continuous_coreShift_family
      (p := fun y : {y | 0 < T'.offWeight D y} => (y : M)) (X := fun _ => X)
      continuous_subtype_val (hb.comp continuous_subtype_val)
      (continuousOn_iff_continuous_domRestrict.1 hR) (hX.comp continuous_subtype_val))
        ).continuousAt (hopen.mem_nhds (he.trans_le h))

end SmoothTriangulation

namespace Link.IsSurgeryGluing

open SphereThree SmoothTriangulation

variable {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

omit [T2Space M] in
/-- A field equal to the adapted direction on the images of punctured new solid tori under a local
diffeomorphism is read in space through it as the fixed field of the collar. -/
theorem eqOn_pullVector_comp_collarField (g : L.IsSurgeryGluing o τ ψ σ) {k : M → M}
    {X : ∀ x : M, TangentSpace (𝓡 3) x} {r : ℝ}
    (hk : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < r →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k (σ i p))
    (hX : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < r → (X (k (σ i p)) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (k ∘ σ i) p (1, 0)) :
    EqOn (pullVector (k ∘ ψ ∘ toSphereThree) X) (collarField τ) (thinCollar τ r) := by
  rintro _ ⟨i, ⟨u, z⟩, hz, hzr, rfl⟩
  obtain ⟨p, hp, e, hA, -⟩ := g.differential_tube i u hz
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hp ▸ norm_pos_iff.2 hz)
  have hpr : ‖p.2‖ < r := hp.trans_lt hzr
  have hψ := g.isLocalDiffeomorphAt_exterior (g.tubes.apply_notMem_image (m := i) u hz)
  have hk' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k ((ψ ∘ toSphereThree) (τ i (u, z))) := by
    simpa only [comp_apply, e] using hk i p hp0 hpr
  rw [g.tubes.collarField_apply]
  refine pullVector_eq_of_differential (hψ.comp (hg := hk')) ?_
  have hc1 := (hk'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp _
    (hψ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc2 := ((hk i p hp0 hpr).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((g.solid_localDiffeomorph i p).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [map_smul]
  change -tubeSign (τ i) • _ = (X (k (ψ (toSphereThree (τ i (u, z))))) : (EuclideanSpace ℝ (Fin 3)))
  rw [e, hX i p hp0 hpr]
  refine congrArg (-tubeSign (τ i) • ·) ?_
  refine (DFunLike.congr_fun hc1.mfderiv _).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun hc2.mfderiv _).symm
  change (mfderiv (𝓡 3) (𝓡 3) k (ψ (toSphereThree (τ i (u, z))))
    (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i (u, z)) _) : (EuclideanSpace ℝ (Fin 3))) = _
  rw [hA, e]
  rfl

omit [T2Space M] in
/-- A field equal to the radial direction on the images of punctured new solid tori under a local
diffeomorphism is read in space through it as the fixed radial field of the collar. -/
theorem eqOn_pullVector_comp_collarRadial (g : L.IsSurgeryGluing o τ ψ σ) {k : M → M}
    {X : ∀ x : M, TangentSpace (𝓡 3) x} {r : ℝ} (hr : r ≤ 3 / 4)
    (hk : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < r →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k (σ i p))
    (hX : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < r → (X (k (σ i p)) : (EuclideanSpace ℝ (Fin 3))) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (k ∘ σ i) p (0, p.2)) :
    EqOn (pullVector (k ∘ ψ ∘ toSphereThree) X) (collarRadial τ) (thinCollar τ r) := by
  rintro _ ⟨i, ⟨u, z⟩, hz, hzr, rfl⟩
  obtain ⟨p, hp, e, -, hB⟩ := g.differential_tube i u hz
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (hp ▸ norm_pos_iff.2 hz)
  have hpr : ‖p.2‖ < r := hp.trans_lt hzr
  have hψ := g.isLocalDiffeomorphAt_exterior (g.tubes.apply_notMem_image (m := i) u hz)
  have hk' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k ((ψ ∘ toSphereThree) (τ i (u, z))) := by
    simpa only [comp_apply, e] using hk i p hp0 hpr
  rw [g.tubes.collarRadial_apply, min_eq_left (by linarith only [hzr, hr]),
    max_eq_right zero_le_one, one_smul]
  refine pullVector_eq_of_differential (hψ.comp (hg := hk')) ?_
  have hc1 := (hk'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp _
    (hψ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc2 := ((hk i p hp0 hpr).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    ((g.solid_localDiffeomorph i p).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  change _ = (X (k (ψ (toSphereThree (τ i (u, z))))) : (EuclideanSpace ℝ (Fin 3)))
  rw [e, hX i p hp0 hpr]
  refine (DFunLike.congr_fun hc1.mfderiv _).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun hc2.mfderiv _).symm
  change (mfderiv (𝓡 3) (𝓡 3) k (ψ (toSphereThree (τ i (u, z))))
    (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (τ i (u, z)) _) : (EuclideanSpace ℝ (Fin 3))) = _
  rw [hB, e]
  rfl

variable [CompactSpace M] [ConnectedSpace M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

/-- For cores shifted along their tubes onto a subcomplex there are parts, a reading, a width and
collar fields as the comparison of shifted singular fields asks, on narrow enough tubes. -/
theorem exists_shiftCollar (g : L.IsSurgeryGluing o τ ψ σ) (hF : T.IsFlagSubdivision T' F)
    (S : Fin L.numComponents → ShiftedTube M) (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hloc : ∀ x ∉ tubeCores σ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (hK : h '' tubeCores σ = T.simplex C) (hne : (tubeCores σ).Nonempty) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {P : M → Prop}
    (hP : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ q,
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q = w →
      ∃ q', T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q' = w ∧ P q') :
    let D := Finset.univ.filter fun v => ¬F v ⊆ C
    ∃ (A B : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)) (ε : ℝ)
      (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (δ e c : ℝ) (b R : ∀ q : M, TangentSpace (𝓡 3) q),
      T.IsShiftRegions T' C F A B θ χ ε ∧ 0 < e ∧ 4 * e < ε ∧ 4 * e ≤ ε₀ ∧ e < δ ∧ 0 < c ∧
      c ≤ 1 / 8 ∧
      P (φ (h (ψ northPole))) ∧
      IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ ∧
      (∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y) ∧
      (∀ s ∈ T.complex.faces, ¬s ⊆ C → φ (h (ψ northPole)) ∉ A s ∪ B s) ∧
      T'.offWeight D (φ (h (ψ northPole))) < 1 / 4 ∧
      (∀ x ∈ L.complement,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h ∘ ψ ∘ toSphereThree) x) ∧
      InjOn (φ ∘ h ∘ ψ ∘ toSphereThree) L.complement ∧
      (φ ∘ h ∘ ψ ∘ toSphereThree) '' L.complement =
        {q | 0 < T'.offWeight D q} \ {φ (h (ψ northPole))} ∧
      (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
          (EuclideanSpace ℝ (Fin 3))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
          ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1))) ∧
      (∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0) ∧
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ β : ℝ, β ≠ 0 ∧ b ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((β, 0, 0) : ℝ × ℝ × ℝ)) ∧
      (∀ i, ∀ p ∈ ShiftedTube.logDomain, ∃ γ : ℝ, 0 < γ ∧ R ((S i).logTube p) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (S i).logTube p ((0, 0, γ) : ℝ × ℝ × ℝ)) ∧
      (∀ A' : Set M, (∀ i t, (S i).tube (t, (S i).curve t) ∈ A' →
          ∃ v, HasStrictDerivAt (S i).curve v t ∧
            Tendsto (fun x : ℝ × ℝ => deriv (fun t => (S i).family (x.1, t)) x.2)
              (𝓝[{x | 0 < x.1}] (0, t)) (𝓝 v)) →
        Continuous fun q : A' => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) ∧
      ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
        {q | 0 < T'.offWeight D q} ∧
      ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
        {q | 0 < T'.offWeight D q} ∧
      (∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0) ∧
      (∀ q, T'.offWeight D q < e → b q ≠ 0) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e) ∧
      (∀ x ∈ thinCollar (fun i => τ i ∘ tubeScale c) (3 / 4),
        T'.offWeight D (φ (h (ψ (toSphereThree x)))) ≤ e) ∧
      EqOn (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) b)
        (collarField fun i => τ i ∘ tubeScale c)
        (thinCollar (fun i => τ i ∘ tubeScale c) (3 / 4)) ∧
      ∀ d ∈ Ioc 0 c, EqOn (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) R)
        (collarRadial fun i => τ i ∘ tubeScale d)
        (thinCollar (fun i => τ i ∘ tubeScale d) (3 / 4)) := by
  intro D
  obtain ⟨A, B, θ, χ, ε, φ, δ, hR, hδ, hPφ, hφ, hfix, hq₀, hqw, hf, hinj, him, -⟩ :=
    g.exists_isShiftRegions_reading hF h hloc hK hne hP
  have hcurve : ∀ i t, h (σ i (t, 0)) = (S i).tube (t, (S i).curve t) := fun i t => by
    rw [← hS, hh, ShiftedTube.shift_apply, norm_zero, (S i).family_zero, zero_add]
  have hzero : ∀ q, T'.offWeight D q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q := fun q => by
    rw [hF.offWeight_eq_zero_iff C q, ← hK]
    simp only [tubeCores, image_iUnion, ← range_comp, mem_iUnion, mem_range, comp_apply, hcurve]
  have heq : ∀ i j p q, (S i).tube p = (S j).tube q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i j p q e =>
    g.solid_eq_imp (by rw [← hS, ← hS]; exact e)
  obtain ⟨b, R, hb, hb0, hlb, hlR, hR₁, hRc, hbc⟩ := ShiftedTube.exists_collarFrame S
    (fun i j p q _ _ e => (heq i j p q e).1)
    (fun i => neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i))
  have hK' : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      (T'.offWeight D ((S i).tube p) = 0 ↔ p.2 = (S i).curve p.1) := fun i p _ => by
    rw [hzero]
    refine ⟨fun ⟨j, t, e⟩ => ?_, fun e => ⟨i, p.1, by rw [← e]⟩⟩
    obtain ⟨rfl, hz, k, hk⟩ := heq j i _ _ e
    have hper := (S j).periodic_curve.int_mul k t
    rw [mul_one] at hper
    rw [hz, hk]
    exact hper.symm
  obtain ⟨δ₂, hδ₂, hseg⟩ := ShiftedTube.exists_width_collar_segments_ne_zero S hK'
    (fun q hq => (hzero q).1 hq) hlb hlR
  set e := min (min ε ε₀) (min δ δ₂) / 8 with he_def
  have hm := lt_min (lt_min hR.pos hε₀) (lt_min hδ hδ₂)
  have he : 0 < e := by positivity
  have hm₁ := min_le_left (min ε ε₀) (min δ δ₂)
  have hm₂ := min_le_right (min ε ε₀) (min δ δ₂)
  have h4ε : 4 * e < ε := by linarith [min_le_left ε ε₀]
  have h4ε₀ : 4 * e ≤ ε₀ := by linarith [min_le_right ε ε₀]
  have heδ : e < δ := by linarith [min_le_left δ δ₂]
  have h4δ₂ : 4 * e ≤ δ₂ := by linarith [min_le_right δ δ₂]
  have hσc : ∀ i, Continuous (σ i) := fun i => continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  choose r hr hre using fun i => exists_radius_notMem (hσc i) (g.solid_periodic i)
    (C := {q | e ≤ T'.offWeight D (h q)})
    (isClosed_le continuous_const ((continuous_offWeight D).comp h.continuous)) fun t => by
      simp [(hzero _).2 ⟨i, t, (hcurve i t).symm⟩, he]
  obtain ⟨c, ⟨hc8, hcr⟩, hc⟩ := ((((eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).and
    (eventually_all.2 fun i => eventually_lt_nhds (hr i))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hw : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e := fun i p hp =>
    lt_of_not_ge (hre i p.1 p.2 (hp.trans_lt (hcr i)))
  have hφh : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → φ ∘ h =ᶠ[𝓝 (σ i p)] h := fun i p hp =>
    h.continuous.continuousAt.eventually (hfix _ ((hw i p hp).trans heδ))
  have hcp : ∀ {z : ℂ}, ‖z‖ < c * (3 / 4) → ‖z‖ ≤ c := fun {z} h => by linarith [hc.le]
  have hoff : ∀ {i} {p : ℝ × ℂ}, p.2 ≠ 0 → σ i p ∉ tubeCores σ := fun {i p} hp hm => by
    obtain ⟨j, t, e'⟩ := mem_iUnion.1 hm
    exact hp (g.solid_eq_imp e').2.1
  refine ⟨A, B, θ, χ, ε, φ, δ, e, c, b, R, hR, he, h4ε, h4ε₀, heδ, hc, hc8.le, hPφ, hφ, hfix, hq₀,
    hqw.2.trans_le (min_le_right _ _), hf, hinj, him, hb, hb0, hlb, hlR, hbc,
    continuousOn_iff_continuous_domRestrict.2 (hbc _ fun i t ht => absurd
      ((hzero _).2 ⟨i, t, rfl⟩) (ne_of_gt ht)),
    continuousOn_iff_continuous_domRestrict.2 (hRc _ fun i t ht => ne_of_gt ht
      ((hzero _).2 ⟨i, t, rfl⟩)),
    fun q hq hq4 => hseg q hq (hq4.trans_le h4δ₂), fun q hq => ?_, hw, ?_, ?_, fun d hd => ?_⟩
  · rcases (offWeight_nonneg D q).eq_or_lt with h0 | h0
    · obtain ⟨i, t, rfl⟩ := (hzero q).1 h0.symm
      have hst : (S i).shift (t, 0) = (t, (S i).curve t) := by
        rw [ShiftedTube.shift_apply, norm_zero, (S i).family_zero, zero_add]
      intro hb0'
      have hcast : ∀ q, q = (S i).tube ((S i).shift (t, 0)) → b q = 0 →
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift (t, 0))
            ((-tubeSign (τ i) * collarCutoff ‖(0 : ℂ)‖) •
              ((1 : ℝ), deriv (fun t' => (S i).family (‖(0 : ℂ)‖, t')) t)) :
                  (EuclideanSpace ℝ (Fin 3))) = 0 :=
        fun q hq h => (hb i (t, 0) (by norm_num)).symm.trans (hq ▸ h)
      have h1 := congrArg Prod.fst ((((S i).tube_localDiffeomorph
        ((S i).shift (t, 0))).mfderivToContinuousLinearEquiv (by simp)).injective
          ((hcast _ (by rw [hst]) hb0').trans (map_zero _).symm) :)
      simp [collarCutoff_of_le] at h1
      exact neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i) h1
    · have h4 : T'.offWeight D q < δ₂ := by linarith
      simpa using (hseg q h0 h4 0 (left_mem_Icc.2 zero_le_one)).1
  · rw [thinCollar_scale hc]
    rintro _ ⟨i, ⟨u, z⟩, hz, hzr, rfl⟩
    obtain ⟨p, hp, e', -, -⟩ := g.differential_tube i u hz
    have hpc : ‖p.2‖ ≤ c := hp.trans_le (hcp hzr)
    rw [e', show φ (h (σ i p)) = h (σ i p) from (hφh i p hpc).self_of_nhds]
    exact (hw i p hpc).le
  · rw [thinCollar_scale hc, g.tubes.collarField_scale hc]
    refine g.eqOn_pullVector_comp_collarField (k := φ ∘ h) (fun i p hp0 hp =>
      (hloc _ (hoff hp0)).congr_of_eventuallyEq (hφh i p (hcp hp))) fun i p hp0 hp => ?_
    have hpc : ‖p.2‖ ≤ c := hcp hp
    have hev : (φ ∘ h) ∘ σ i =ᶠ[𝓝 p] (S i).tube ∘ (S i).shift := by
      filter_upwards [(hσc i).continuousAt.eventually (hφh i p hpc)] with y hy
      exact hy.trans (by rw [← hS]; exact hh i y)
    have hcomp := ((((S i).tube_localDiffeomorph ((S i).shift p)).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp p
        (((S i).contDiffAt_shift hp0).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
      ).congr_of_eventuallyEq hev
    have hcast : ∀ q, q = (S i).tube ((S i).shift p) →
        (b q : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift p)
          ((-tubeSign (τ i) * collarCutoff ‖p.2‖) •
            ((1 : ℝ), deriv (fun t => (S i).family (‖p.2‖, t)) p.1)) := fun q hq =>
      hq ▸ hb i p (by linarith)
    refine (hcast _ hev.self_of_nhds).trans ?_
    rw [collarCutoff_of_le (hpc.trans hc8.le), mul_one,
      ← (S i).fderiv_shift_apply_one hp0]
    refine Eq.trans (map_smul _ _ _) (congrArg (-tubeSign (τ i) • ·) ?_)
    exact (DFunLike.congr_fun hcomp.mfderiv _).symm
  · have hdp : ∀ {p : ℝ × ℂ}, ‖p.2‖ < 3 / 4 → ‖(tubeScale d p).2‖ ≤ c := fun {p} hp => by
      rw [norm_tubeScale_snd hd.1.le]
      exact (mul_le_of_le_one_right hd.1.le (by linarith)).trans hd.2
    refine (g.scale hd.1).eqOn_pullVector_comp_collarRadial (k := φ ∘ h) le_rfl
      (fun i p hp0 hp => (hloc _ (hoff (smul_ne_zero hd.1.ne' hp0))).congr_of_eventuallyEq
        (hφh i _ (hdp hp))) fun i p hp0 hp => ?_
    set q := tubeScale d p with hq
    have hq0 : q.2 ≠ 0 := smul_ne_zero hd.1.ne' hp0
    have hqc : ‖q.2‖ ≤ c := hdp hp
    have hev : (φ ∘ h) ∘ σ i =ᶠ[𝓝 q] (S i).tube ∘ (S i).shift := by
      filter_upwards [(hσc i).continuousAt.eventually (hφh i q hqc)] with y hy
      exact hy.trans (by rw [← hS]; exact hh i y)
    have hcomp := ((((S i).tube_localDiffeomorph ((S i).shift q)).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp q
        (((S i).contDiffAt_shift hq0).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
      ).congr_of_eventuallyEq hev
    have hcast : ∀ y, y = (S i).tube ((S i).shift q) →
        (R y : (EuclideanSpace ℝ (Fin 3))) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift q)
          (fderiv ℝ (S i).shift q (0, collarCutoff ‖q.2‖ • q.2)) := fun y hy =>
      hy ▸ hR₁ i q (by linarith)
    refine (hcast _ hev.self_of_nhds).trans ?_
    rw [collarCutoff_of_le (hqc.trans hc8.le), one_smul]
    refine Eq.trans ?_ (differential_comp_tubeScale (f := (φ ∘ h) ∘ σ i) (c := d) (p := p)
      hcomp.mdifferentiableAt _).symm
    rw [show tubeScale d ((0 : ℝ), p.2) = (0, q.2) by simp [hq]]
    exact (DFunLike.congr_fun hcomp.mfderiv _).symm

/-- Next to the cores a finite stage of the shift has a continuous field, equal to the field along
the shifted lines away from them and without a zero on the segment to it, which after a collar
shift is adapted to the narrow tubes of the stage. -/
theorem exists_collarStage (g : L.IsSurgeryGluing o τ ψ σ)
    (S : Fin L.numComponents → ShiftedTube M) (hS : ∀ i, (S i).tube = σ i) (h : M ≃ₜ M)
    (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (hnear : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
      ∃ (U : Set M) (H : M → M), IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H h Nᶜ ∧ H '' N = h '' N ∧
        ∀ i x, ∃ z, H (σ i x) = σ i (x.1, z))
    {D : Finset (Fin T'.numVertices)} {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {δ e c : ℝ} (he : 0 < e)
    (heδ : e < δ) (hfix : ∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y) (hc : 0 < c)
    (hc8 : c ≤ 1 / 8) (hw : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ c → T'.offWeight D (h (σ i p)) < e)
    {b : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
        (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x)
        ((-tubeSign (τ i) * collarCutoff ‖x.2‖) •
          ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1)))
    (hb0 : ∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0)
    {N₀ : Set M} (hN₀ : IsOpen N₀) (hsub : tubeCores σ ⊆ N₀) :
    ∃ (U : Set M) (H : M → M) (bH : ∀ q : M, TangentSpace (𝓡 3) q),
      IsIsotopicToIdIn (𝓡 3) U H ∧ EqOn H h N₀ᶜ ∧
      (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ q, e ≤ T'.offWeight D q → bH q = b q) ∧
      (∀ x ∉ closure N₀, bH (φ (h x)) = b (φ (h x))) ∧
      (∀ q, b q ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b q + r • bH q ≠ 0) ∧
      ∀ (R X : ∀ q : M, TangentSpace (𝓡 3) q) i (p : ℝ × ℂ), ‖p.2‖ < 1 →
        (T'.coreShift D e bH R X (φ (H (σ i (tubeScale c p)))) : (EuclideanSpace ℝ (Fin 3))) =
          -tubeSign (τ i) •
            differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ H ∘ σ i ∘ tubeScale c) p (1, 0) := by
  classical
  let V : Set M := ⋃ i, σ i '' {q | ‖q.2‖ < 1 / 4}
  have hV : IsOpen V := isOpen_iUnion fun i =>
    (IsLocalDiffeomorph.isOpenMap fun p => g.solid_localDiffeomorph i p) _
      (isOpen_lt continuous_snd.norm continuous_const)
  have hmemV : ∀ i t, σ i (t, 0) ∈ V := fun i t =>
    mem_iUnion.2 ⟨i, (t, 0), by norm_num, rfl⟩
  have hw' : Continuous fun x => T'.offWeight D (h x) :=
    (continuous_offWeight D).comp h.continuous
  obtain ⟨N, hN, hcN, hclN⟩ := normal_exists_closure_subset
    g.isTubeSystem_solid.isCompact_tubeCores.isClosed
    ((hN₀.inter hV).inter (isOpen_lt hw' continuous_const))
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨hsub hx, hmemV i t⟩, hw i (t, 0) (by simpa using hc.le)⟩)
  obtain ⟨U, H, hH, hHh, hHN, htime⟩ := hnear N hN fun i t =>
    hcN (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨Hd, rfl⟩ := hH.exists_diffeomorph
  have heq : ∀ i j p q, (S i).tube p = (S j).tube q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i j p q e =>
    g.solid_eq_imp (by rw [← hS, ← hS]; exact e)
  obtain ⟨bH, hbHc, hbHout, hbHin, hbHseg⟩ := ShiftedTube.exists_stageField heq
    (fun i => neg_ne_zero.2 (g.tubes.tubeSign_ne_zero i)) hb hb0 h hh Hd
    (fun i x => by simpa only [hS] using htime i x)
    (N := N) (fun i t => by rw [hS]; exact hcN (mem_iUnion.2 ⟨i, t, rfl⟩)) hHh
  have hwN : ∀ x ∈ closure N, T'.offWeight D (h x) < e := fun x hx => (hclN hx).2
  have himage : Hd '' closure N = h '' closure N := by
    rw [h.image_closure, ← hHN]
    exact Hd.toHomeomorph.image_closure N
  refine ⟨U, Hd, bH, hH, fun x hx => hHh fun hxN => hx (hclN (subset_closure hxN)).1.1, hbHc,
    fun q hq => ?_, fun x hx => ?_, fun q hq r hr => ?_, fun R X i p hp => ?_⟩
  · have hout : h.symm q ∉ closure N := fun hm => (hwN _ hm).not_ge (by simpa using hq)
    have e1 := hbHout _ hout
    rwa [h.apply_symm_apply] at e1
  · by_cases hm : h.symm (φ (h x)) ∈ closure N
    · have hlt : T'.offWeight D (φ (h x)) < δ := by
        simpa using (hwN _ hm).trans heδ
      have e1 : φ (h x) = h x := φ.injective (hfix _ hlt).self_of_nhds
      rw [e1, h.symm_apply_apply] at hm
      exact absurd (subset_closure (hclN hm).1.1) hx
    · have e1 := hbHout _ hm
      rwa [h.apply_symm_apply] at e1
  · by_cases hm : h.symm q ∈ closure N
    · obtain ⟨i, x, hx, hxq⟩ := mem_iUnion.1 (hclN hm).1.2
      have hq' : q ∈ Hd '' closure N := himage ▸ ⟨_, hm, h.apply_symm_apply q⟩
      obtain ⟨y, hy, hyq⟩ := hq'
      obtain ⟨j, z, hz, hzy⟩ := mem_iUnion.1 (hclN hy).1.2
      have e1 : (S i).tube ((S i).shift x) = q := by
        rw [← hh, hS, hxq, h.apply_symm_apply]
      have e2 := hbHseg i x j z hx hz (by rw [e1, hS, hzy, hyq]) r hr
      rwa [e1] at e2
    · have e1 := hbHout _ hm
      rw [h.apply_symm_apply] at e1
      rw [e1, ← add_smul, sub_add_cancel, one_smul]
      exact hq
  · set y := tubeScale c p
    have hy : ‖y.2‖ ≤ c := by
      rw [norm_tubeScale_snd hc.le]
      exact mul_le_of_le_one_right hc.le hp.le
    have hwy : T'.offWeight D (Hd (σ i y)) < e := by
      by_cases hyN : σ i y ∈ N
      · obtain ⟨x, hx, e1⟩ := hHN.subset (mem_image_of_mem Hd hyN)
        exact e1 ▸ hwN x (subset_closure hx)
      · rw [hHh hyN]
        exact hw i y hy
    have hφ := hfix _ (hwy.trans heδ)
    have hσy : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) y :=
      (g.solid_localDiffeomorph i y).contMDiffAt.mdifferentiableAt (by simp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ Hd ∘ σ i) y :=
      (φ.contMDiff.mdifferentiableAt (by simp)).comp y
        ((Hd.contMDiff.mdifferentiableAt (by simp)).comp y hσy)
    have hev : φ ∘ Hd ∘ σ i =ᶠ[𝓝 y] Hd ∘ σ i := by
      filter_upwards [(Hd.continuous.continuousAt.comp hσy.continuousAt).eventually hφ] with x hx
      exact hx
    rw [hφ.self_of_nhds, coreShift_of_le he hwy.le]
    refine Eq.trans ?_ (congrArg (-tubeSign (τ i) • ·)
      (differential_comp_tubeScale (f := φ ∘ Hd ∘ σ i) (c := c) (p := p) hd _).symm)
    rw [show tubeScale c ((1 : ℝ), (0 : ℂ)) = (1, 0) by simp]
    have e1 : (bH (Hd (σ i y)) : (EuclideanSpace ℝ (Fin 3))) = -tubeSign (τ i) •
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Hd ∘ σ i) y (1, 0) := by
      have hcast : ∀ q, q = Hd ((S i).tube y) → (bH q : (EuclideanSpace ℝ (Fin 3))) = -tubeSign
          (τ i) •
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Hd ∘ (S i).tube) y (1, 0) := fun q hq =>
        hq ▸ hbHin i y (hy.trans hc8)
      rw [hcast _ (by rw [hS]), hS]
    refine e1.trans (congrArg (-tubeSign (τ i) • ·) ?_)
    change _ = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ Hd ∘ σ i) y _
    simp only [differential, hev.mfderiv_eq]

end Link.IsSurgeryGluing

end Canon

end
