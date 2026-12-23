import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeTwist.Circles
import Canon.Lemmas.Links3.Proofs.Manifold3.ChargeTwist.Transverse
import Canon.Lemmas.Manifold.TangentSection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence

/-!
# Charges are translated by twice the image of the linking matrix

On a surgery presentation the adapted field of a charge and the transverse field are twisted in the
new solid tori. The first stays homotopic to itself and adapted to narrower tori, while the second
gets new zeros, which are parallels of the components of the link. Their linking numbers translate
the charge by twice any combination of the rows of the linking matrix.

## Main results

* `Published3.Links.ChargeTwist.exists_isChargeField`: the twisted fields.
* `Published3.Links.ChargeTwist.hasCharge_add`: the translated charges.
-/

noncomputable section

open Set Function Filter Topology Metric Canon Canon.Link
open scoped Manifold ContDiff Real

namespace Published3.Links.ChargeTwist

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The zeros of the transverse field in the new solid torus. -/
theorem apply_parallel (g : L.IsSurgeryGluing o τ ψ σ) (m : Fin L.numComponents → ℤ)
    (i : Σ j, Fin (2 * (m j).natAbs)) (t : ℝ) :
    ψ (toSphereThree (parallel τ m i t)) = σ i.1 (zeroAngle (m i.1) i.2,
      ((9 / 8 : ℝ) : ℂ) * unitPoint (((sense (m i.1) : ℤ) : ℝ) * t)) :=
  (g.gluing i.1 _ _ _ (by norm_num)).symm

/-- The fields of a charge for wide tubes are twisted in the tubes. -/
theorem exists_isChargeField (g : L.IsSurgeryGluing o τ ψ σ) (hpos : ∀ i, tubeSign (τ i) = 1)
    {v : NonsingularVectorField 3 M} {w : ∀ x : M, TangentSpace (𝓡 3) x} {C : Link}
    (hc : L.IsChargeField (fun i => τ i ∘ tubeScale 3) ψ (fun i => σ i ∘ tubeScale 3) v w C)
    (m : Fin L.numComponents → ℤ) :
    ∃ (v' : NonsingularVectorField 3 M) (w' : ∀ x : M, TangentSpace (𝓡 3) x)
      (h : ∀ j t, (parallels g.tubes m).curve j t ∉ C.image),
      AreHomotopicOn univ v.toFun v'.toFun ∧
        L.IsChargeField τ ψ σ v' w' (C.withLocus (parallels g.tubes m) h) := by
  have := g.t2Space
  obtain ⟨hw, hv, hr, hC, hz, hind, htr⟩ := hc
  have hsys := g.isTubeSystem_solid
  let vv : M → EuclideanSpace ℝ (Fin 3) := fun q => v q
  let ww : M → EuclideanSpace ℝ (Fin 3) := fun q => w q
  let dσ : Fin L.numComponents → ℝ × ℂ → (ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun i p =>
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p
  have hinj : ∀ i p, Injective (dσ i p) := fun i p =>
    (bijective_differential (g.solid_localDiffeomorph i p) (by simp)).1
  -- the fields in the wide tubes
  have hd : ∀ i p a, differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i ∘ tubeScale 3) p a =
      dσ i (tubeScale 3 p) (tubeScale 3 a) := fun i p a => differential_comp_tubeScale
    ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp)) a
  have hlt : ∀ p : ℝ × ℂ, ‖p.2‖ < 3 → ‖(tubeScale 3⁻¹ p).2‖ < 1 := fun p hp => by
    rw [norm_tubeScale_snd (by norm_num)]
    linarith
  have hrep : ∀ p, tubeScale 3 (tubeScale 3⁻¹ p) = p := tubeScale_tubeScale_inv (by norm_num)
  have hv3 : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 → vv (σ i p) = -dσ i p (1, 0) := fun i p hp => by
    have h := hv i _ (hlt p hp)
    rw [hd, g.tubes.tubeSign_scale (by norm_num), hpos, hrep,
      show tubeScale 3 (1, 0) = (1, 0) by simp, neg_one_smul] at h
    exact (congrArg (fun p => vv (σ i p)) (hrep p)).symm.trans h
  have hw3 : ∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 → ww (σ i p) = dσ i p (0, p.2) := fun i p hp => by
    have h := hr i _ (hlt p hp)
    rw [hd, hrep, show tubeScale 3 (0, (tubeScale 3⁻¹ p).2) = (0, p.2) by simp] at h
    exact (congrArg (fun p => ww (σ i p)) (hrep p)).symm.trans h
  -- the zeros lie off the wide tubes
  have hCoff : ∀ j t i (p : ℝ × ℂ), ‖p.2‖ < 3 → σ i p ≠ ψ (toSphereThree (C.curve j t)) := by
    intro j t i p hp e
    have h0 : ww (σ i p) = 0 := (congrArg ww e).trans (hz j t)
    rw [hw3 i p hp] at h0
    have h1 : p.2 = 0 := congrArg Prod.snd (hinj i p (h0.trans (map_zero _).symm))
    refine g.core_notMem i p.1 ⟨_, ?_, e.symm.trans (congrArg (σ i) (Prod.ext rfl h1))⟩
    rintro ⟨y, hy, e⟩
    exact hC j t (toSphereThree_injective e ▸ hy)
  have hn : ∀ t, ‖((9 / 8 : ℝ) : ℂ) * unitPoint t‖ = 9 / 8 := fun t => by
    rw [norm_mul, norm_unitPoint, Complex.norm_real, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hdisj : ∀ j t, (parallels g.tubes m).curve j t ∉ C.image := fun j t h => by
    obtain ⟨l, s, e⟩ := mem_iUnion.1 h
    refine hCoff l s _ _ ?_ ((congrArg (ψ ∘ toSphereThree) e).trans (apply_parallel g m _ t)).symm
    exact (hn _).trans_lt (by norm_num)
  -- the twisted fields
  obtain ⟨H, hHc, hH, hHu⟩ := hsys.exists_field_extension (X := unitInterval)
    (u := fun x => (0 : TangentSpace (𝓡 3) x)) (Bundle.Trivialization.continuous_zeroSection ℝ)
    (fun i (q : unitInterval × ℝ × ℂ) =>
      ((1 : ℝ), (0 : ℂ)) - axisVector (m i) q.2.1 (‖q.2.2‖ + 2 * q.1))
    (fun i => continuous_const.sub ((continuous_axisVector (m i)).comp
      (f := fun q : unitInterval × ℝ × ℂ => (q.2.1, ‖q.2.2‖ + 2 * (q.1 : ℝ))) (by fun_prop)))
    (fun i s t z => by simp only [axisVector_add_one]) fun i s p hp => by
      have h1 : axisVector (m i) p.1 (‖p.2‖ + 2 * s) = (1, 0) :=
        axisVector_of_ge (by have := s.2.1; linarith)
      simp only [h1, sub_self]
      exact map_zero _
  obtain ⟨G, hGc, hG, hGu⟩ := hsys.exists_field_extension (X := Unit)
    (u := fun x => (0 : TangentSpace (𝓡 3) x)) (Bundle.Trivialization.continuous_zeroSection ℝ)
    (fun i (q : Unit × ℝ × ℂ) => discVector (m i) q.2 - (0, q.2.2))
    (fun i => ((continuous_discVector (m i)).comp continuous_snd).sub (by fun_prop))
    (fun i s t z => by simp only [discVector_add_one]) fun i s p hp => by
      simp only [discVector_of_ge (m := m i) (p := p) (by linarith), sub_self]
      exact map_zero _
  let V : unitInterval → M → EuclideanSpace ℝ (Fin 3) := fun s q => vv q + H s q
  let W : M → EuclideanSpace ℝ (Fin 3) := fun q => ww q + G () q
  have hVc : Continuous fun q : unitInterval × M => (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡 3) M) := by
    have h := Manifold.continuous_tangent_smul_add_smul (I := 𝓡 3) (p := Prod.snd)
      (σ := fun q : unitInterval × M => v q.2) (τ := fun q => H q.1 q.2)
      (v.continuous_toFun.comp continuous_snd) hHc (continuous_const (y := (1 : ℝ)))
      (continuous_const (y := (1 : ℝ)))
    refine h.congr fun q => ?_
    show (⟨q.2, ((1 : ℝ) • vv q.2 + (1 : ℝ) • H q.1 q.2 : EuclideanSpace ℝ (Fin 3))⟩ :
      TangentBundle (𝓡 3) M) = _
    rw [one_smul, one_smul]
  have hWc : Continuous fun q => (⟨q, W q⟩ : TangentBundle (𝓡 3) M) := by
    have h := Manifold.continuous_tangent_smul_add_smul (I := 𝓡 3) (p := id)
      (σ := fun q : M => w q) (τ := fun q => G () q)
      hw (hGc.comp (continuous_const.prodMk continuous_id)) (continuous_const (y := (1 : ℝ)))
      (continuous_const (y := (1 : ℝ)))
    refine h.congr fun q => ?_
    show (⟨q, ((1 : ℝ) • ww q + (1 : ℝ) • G () q : EuclideanSpace ℝ (Fin 3))⟩ :
      TangentBundle (𝓡 3) M) = _
    rw [one_smul, one_smul]
  have hVσ : ∀ s i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 →
      V s (σ i p) = -dσ i p (axisVector (m i) p.1 (‖p.2‖ + 2 * s)) := fun s i p hp => by
    show vv (σ i p) + H s (σ i p) = _
    rw [hv3 i p (by linarith), hH i s p hp]
    show -dσ i p (1, 0) + dσ i p _ = _
    rw [map_sub]
    abel
  have hWσ : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → W (σ i p) = dσ i p (discVector (m i) p) :=
    fun i p hp => by
    show ww (σ i p) + G () (σ i p) = _
    rw [hw3 i p (by linarith), hG i () p hp]
    show dσ i p (0, p.2) + dσ i p _ = _
    rw [map_sub]
    abel
  have hVo : ∀ s q, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ q) → V s q = vv q := fun s q hq => by
    show vv q + H s q = _
    rw [hHu s q hq]
    exact add_zero _
  have hWo : ∀ q, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ q) → W q = ww q := fun q hq => by
    show ww q + G () q = _
    rw [hGu () q hq]
    exact add_zero _
  have hV0 : ∀ s q, V s q ≠ 0 := fun s q => by
    by_cases hq : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ σ i p = q
    · obtain ⟨i, p, hp, rfl⟩ := hq
      rw [hVσ s i p hp.le]
      exact neg_ne_zero.2 fun e => axisVector_ne_zero _ _ _ (hinj i p (e.trans (map_zero _).symm))
    · push Not at hq
      rw [hVo s q hq]
      exact v.ne_zero q
  let v' : NonsingularVectorField 3 M :=
    ⟨fun q => V 0 q, hVc.comp (continuous_const.prodMk continuous_id), hV0 0⟩
  have hhom : AreHomotopicOn univ v'.toFun v.toFun := by
    refine ⟨fun s x => V s x,
      hVc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
      fun s x => hV0 s x, fun x => rfl, fun x => ?_⟩
    show V 1 x.1 = vv x.1
    by_cases hq : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ σ i p = x.1
    · obtain ⟨i, p, hp, e⟩ := hq
      rw [← e, hVσ 1 i p hp.le, hv3 i p (by linarith), axisVector_of_ge]
      have := norm_nonneg p.2
      simp only [Icc.coe_one]
      linarith
    · push Not at hq
      exact hVo 1 _ hq
  have hVσ0 : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 2 → V 0 (σ i p) = -dσ i p (axisVector (m i) p.1 ‖p.2‖) :=
    fun i p hp => by simpa using hVσ 0 i p hp
  have hcurve : ∀ P : (ℝ → EuclideanSpace ℝ (Fin 3)) → Prop, (∀ j, P (C.curve j)) →
      (∀ j, P (parallel τ m j)) → ∀ j, P ((C.withLocus (parallels g.tubes m) hdisj).curve j) := by
    intro P h1 h2 j
    induction j using Fin.addCases with
    | left j => rw [withLocus_curve_castAdd]; exact h1 j
    | right j => rw [withLocus_curve_natAdd]; exact h2 _
  have hpar : ∀ a, ∃ j, (C.withLocus (parallels g.tubes m) hdisj).curve j = parallel τ m a :=
    fun a => ⟨Fin.natAdd _ (Fintype.equivFin _ a : Fin (parallels g.tubes m).numComponents),
      (withLocus_curve_natAdd _ _).trans
        (congrArg (parallel τ m) ((Fintype.equivFin _).symm_apply_apply a))⟩
  -- the closed tubes
  let T : Set M := ⋃ i, σ i '' (Icc 0 1 ×ˢ closedBall 0 2)
  have hTo : IsOpen Tᶜ := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_closedBall 0 2)).image
      (hsys.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl
  have hT : ∀ q, q ∈ T ↔ ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 2 ∧ σ i p = q := fun q => by
    refine ⟨fun hq => ?_, fun ⟨i, p, hp, hq⟩ => ?_⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact ⟨i, p, mem_closedBall_zero_iff.1 hp.2, rfl⟩
    · refine mem_iUnion.2 ⟨i, (Int.fract p.1, p.2),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp⟩, ?_⟩
      have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 := fun t => g.solid_periodic i t p.2
      have h1 := hP.sub_int_mul_eq ⌊p.1⌋ (x := p.1)
      rw [mul_one] at h1
      exact h1.trans hq
  have hCo : ∀ j t i (p : ℝ × ℂ), ‖p.2‖ < 2 → σ i p ≠ ψ (toSphereThree (C.curve j t)) :=
    fun j t i p hp => hCoff j t i p (by linarith)
  refine ⟨v', fun q => (W q : TangentSpace (𝓡 3) q), hdisj, hhom.symm, hWc, fun i p hp => ?_,
    fun i p hp => ?_, hcurve (fun c => ∀ t, c t ∉ L.image) hC fun j t => ?_,
    hcurve (fun c => ∀ t, W (ψ (toSphereThree (c t))) = 0) (fun j t => ?_) fun j t => ?_,
    fun q h1 h2 => ?_, hcurve (fun c => ∀ t, ∃ (v₀ : EuclideanSpace ℝ (Fin 3))
      (W₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (c t) v₀ = V 0 (ψ (toSphereThree (c t))) ∧
      (∀ᶠ y in 𝓝 (c t), differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y (W₀ y) =
        W (ψ (toSphereThree y))) ∧ DifferentiableAt ℝ W₀ (c t) ∧
      ∀ a b, 0 < tripleProduct (deriv c t) a b →
        0 < tripleProduct v₀ (fderiv ℝ W₀ (c t) a) (fderiv ℝ W₀ (c t) b)) (fun j t => ?_)
      fun j t => ?_⟩
  · show V 0 (σ i p) = _
    rw [hVσ0 i p (by linarith), axisVector_of_le (by linarith), hpos, neg_one_smul]
  · show W (σ i p) = _
    rw [hWσ i p (by linarith), discVector_of_le hp.le]
  · exact g.tubes.apply_notMem_image _ (norm_ne_zero_iff.1 (by rw [hn]; norm_num))
  · exact (hWo _ (hCo j t)).trans (hz j t)
  · rw [apply_parallel g, hWσ _ _ ((hn _).trans_le (by norm_num)), discVector_eq_zero (hn _)
      (unitPoint_zeroAngle (ne_zero_of_fin j.2) _), map_zero]
  · show LinearIndependent ℝ ![V 0 q, W q]
    by_cases hq : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ σ i p = q
    · obtain ⟨i, p, hp, rfl⟩ := hq
      have key : LinearIndependent ℝ ![axisVector (m i) p.1 ‖p.2‖, discVector (m i) p] := by
        rcases le_total (5 / 4) ‖p.2‖ with h | h
        · exact linearIndependent_of_ge h
        · refine linearIndependent_of_le h (fun h0 => h1 i p.1 (congrArg (σ i) (Prod.ext rfl h0)))
            fun ⟨h3, h4⟩ => ?_
          have hm : m i ≠ 0 := fun hm => by
            rw [hm] at h4
            norm_num [unitPoint] at h4
          obtain ⟨k, hk, h5⟩ := exists_zeroAngle hm h4
          obtain ⟨n, hn'⟩ := exists_int_of_unitPoint_eq h5
          obtain ⟨j, hj⟩ := hpar ⟨i, k, hk⟩
          refine h2 j (((sense (m i) : ℤ) : ℝ) * (p.2.arg / (2 * π))) ?_
          rw [hj, apply_parallel g]
          simp only [sense_mul_self]
          rw [← h3, norm_mul_unitPoint_arg, hn']
          have hP : Function.Periodic (fun t => σ i (t, p.2)) 1 := fun t => g.solid_periodic i t p.2
          have h7 := hP.int_mul n p.1
          rw [mul_one] at h7
          exact h7.symm
      rw [hVσ0 i p hp.le, hWσ i p hp.le]
      rw [LinearIndependent.pair_iff] at key ⊢
      intro s t hst
      rw [smul_neg, ← neg_smul, ← map_smul, ← map_smul, ← map_add] at hst
      have := key _ _ (hinj i p (hst.trans (map_zero _).symm))
      exact ⟨neg_eq_zero.1 this.1, this.2⟩
    · push Not at hq
      rw [hVo 0 q hq, hWo q hq]
      refine hind q (fun i t => by simpa using h1 i t) fun j t => ?_
      have := h2 (Fin.castAdd _ j) t
      rwa [withLocus_curve_castAdd] at this
  · obtain ⟨v₀, W₀, e1, e2, e3, e4⟩ := htr j t
    refine ⟨v₀, W₀, e1.trans (hVo 0 _ (hCo j t)).symm, ?_, e3, e4⟩
    have hc : ContinuousAt (ψ ∘ toSphereThree) (C.curve j t) :=
      (g.isLocalDiffeomorphAt_exterior (hC j t)).contMDiffAt.continuousAt
    have hq : (ψ ∘ toSphereThree) (C.curve j t) ∈ Tᶜ := fun h => by
      obtain ⟨i, p, hp, e⟩ := (hT _).1 h
      exact hCoff j t i p (by linarith) e
    filter_upwards [e2, hc.eventually_mem (hTo.mem_nhds hq)] with y h1 h2
    exact h1.trans (hWo _ fun i p hp e => h2 ((hT _).2 ⟨i, p, hp.le, e⟩)).symm
  · set a : Σ j, Fin (2 * (m j).natAbs) := j
    rw [(hasDerivAt_parallel g.tubes m a t).deriv]
    refine exists_transverse (v := v'.toFun) (w := fun q => (W q : TangentSpace (𝓡 3) q)) g
      (hpos a.1) (m := m a.1) ?_ (unitPoint_zeroAngle (ne_zero_of_fin a.2) _)
      (fun p hp => ?_) (fun p hp => hWσ a.1 p (by linarith)) _ rfl
    · have h1 : (0 : ℤ) < sense (m a.1) * m a.1 := by
        rw [sense_mul]
        exact abs_pos.2 (ne_zero_of_fin a.2)
      exact_mod_cast h1
    · exact (hVσ0 a.1 p (by linarith)).trans (by rw [axisVector_of_le hp])

/-- The linking number depends on the curves alone. -/
theorem linkingNumber_congr {c c' d : ℝ → EuclideanSpace ℝ (Fin 3)} (e : c = c')
    (h : AreDisjointLoops c d) (h' : AreDisjointLoops c' d) :
    Canon.linkingNumber h = Canon.linkingNumber h' := by
  subst e
  rfl

/-- A charge of the presentation with wide tubes becomes a charge of the presentation after a
translation by twice any combination of the rows of the linking matrix. -/
theorem hasCharge_add [ConnectedSpace M] {F : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {σ : Fin F.numComponents → ℝ × ℂ → M} (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hpos : ∀ i, tubeSign (τ i) = 1)
    {u : NonsingularVectorField 3 M} {k : Fin F.numComponents → ℤ}
    (h : F.toLink.HasCharge o (fun i => τ i ∘ tubeScale 3) ψ (fun i => σ i ∘ tubeScale 3) u k)
    (m : Fin F.numComponents → ℤ) :
    F.toLink.HasCharge o τ ψ σ u fun i => k i + 2 * ∑ j, F.linkingMatrix j i * m j := by
  obtain ⟨-, v, w, C, hl, ⟨p, huv⟩, hc, hk⟩ := h
  obtain ⟨v', w', hd, hvv, hc'⟩ := exists_isChargeField g hpos hc m
  have hl' : ∀ i j, AreDisjointLoops ((C.withLocus (parallels g.tubes m) hd).curve j)
      (F.toLink.curve i) := fun i j =>
    ⟨((C.withLocus _ hd).smooth j).of_le (by simp), (F.toLink.smooth i).of_le (by simp),
      (C.withLocus _ hd).periodic j, F.toLink.periodic i,
      fun s t e => hc'.2.2.2.1 j s (mem_iUnion.2 ⟨i, t, e.symm⟩)⟩
  have hp : ∀ i j, AreDisjointLoops ((parallels g.tubes m).curve j) (F.toLink.curve i) :=
    fun i j => areDisjointLoops_parallel g.tubes _ _
      (norm_ne_zero_iff.1 (by rw [norm_mul, norm_unitPoint]; norm_num)) _
  refine ⟨g, v', w', _, hl', ⟨p, huv.trans (hvv.mono (subset_univ _))⟩, hc', fun i => ?_⟩
  beta_reduce
  rw [hk i, locusCharge, locusCharge, ← sum_linkingNumber_parallels hτ m i (hp i)]
  refine Eq.symm ((Fin.sum_univ_add _).trans (congrArg₂ (· + ·) ?_ ?_))
  · exact Finset.sum_congr rfl fun j _ =>
      linkingNumber_congr (withLocus_curve_castAdd hd j) _ _
  · exact Finset.sum_congr rfl fun j _ =>
      linkingNumber_congr (withLocus_curve_natAdd hd j) _ _

end Published3.Links.ChargeTwist
