import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.FrameChange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLoops
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldFamily

/-!
# The frame along a longitude of a carried core

Along a longitude of a carried core the frame of the charge of its space counts linking numbers,
and the frame of the charge it comes from is that of the carried framing. The homotopy of the two
fields changes the one into the other by a winding.

## Main results

* `Canon.Link.IsSurgeryGluing.intCast_linking_longitude_eq`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace Link.IsSurgeryGluing

variable {L L' C C' : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {τ' : Fin L'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin L'.numComponents → ℝ × ℂ → M}
  {v v' : NonsingularVectorField 3 M} {w w' : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A carried torus has period one along its core. -/
lemma coreMap_add_one (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o τ' ψ' σ')
    (i : Fin L'.numComponents) (t : ℝ) (z : ℂ) :
    g.coreMap g' i (t + 1, z) = g.coreMap g' i (t, z) := by
  show g.exteriorCoord (σ' i (-tubeSign (τ' i) * (t + 1), z)) =
    g.exteriorCoord (σ' i (-tubeSign (τ' i) * t, z))
  rcases (g'.tubes.tubeSign_mul_tripleProduct_pos i (0, 0)).1 with h | h
  · rw [h, show -(1 : ℝ) * t = -1 * (t + 1) + 1 by ring, g'.solid_periodic]
  · rw [h, show - -(1 : ℝ) * (t + 1) = - -1 * t + 1 by ring, g'.solid_periodic]

/-- The derivative of a carried torus has period one along its core. -/
lemma fderiv_coreMap_add_one (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (i : Fin L'.numComponents) (t : ℝ) (z : ℂ) :
    fderiv ℝ (g.coreMap g' i) (t + 1, z) = fderiv ℝ (g.coreMap g' i) (t, z) := by
  have e : (fun p : ℝ × ℂ => g.coreMap g' i (p + (1, 0))) = g.coreMap g' i := funext fun p => by
    show g.coreMap g' i (p.1 + 1, p.2 + 0) = _
    rw [add_zero, g.coreMap_add_one g']
  have h := fderiv_comp_add_right (f := g.coreMap g' i) (x := ((t, z) : ℝ × ℂ)) (𝕜 := ℝ)
    ((1 : ℝ), (0 : ℂ))
  rw [e] at h
  simpa using h.symm

/-- Along the longitude of a carried core the linking numbers with the link and the zeros have
the parity of one plus the framing of the carried core plus the winding of the moved field. -/
theorem intCast_linking_longitude_eq (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (hc : L.IsChargeField τ ψ σ v w C)
    (hc' : L'.IsChargeField τ' ψ' σ' v' w' C') {p : M} (hp : p = ψ' northPole)
    {H : unitInterval → ∀ x : ({p}ᶜ : Set M), TangentSpace (𝓡 3) (x : M)}
    (hH : Continuous fun z : unitInterval × ({p}ᶜ : Set M) =>
      (⟨z.2, H z.1 z.2⟩ : TangentBundle (𝓡 3) M))
    (hH0 : ∀ x : ({p}ᶜ : Set M), H 0 x = v' x) (hH1 : ∀ x : ({p}ᶜ : Set M), H 1 x = v x)
    (hd' : ∀ i t, σ i (t, 0) ∈ exteriorDomain ψ' σ') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hin : ∀ i t (z : ℂ), ‖z‖ ≤ δ → σ i (t, z) ∈ exteriorDomain ψ' σ')
    (hT : (g'.coresLink g hd').IsOpenTubeFamily fun i q => g'.coreMap g i (q.1, squeeze δ q.2))
    (hav : ∀ i t (z : ℂ), ‖z‖ ≤ δ → ∀ j u, σ i (t, z) ≠ ψ' (toSphereThree (C'.curve j u)))
    {B : ℝ × E3 → E3} (hB : ContinuousOn B (univ ×ˢ (L'.image ∪ C'.image)ᶜ))
    (hB0 : ∀ y ∉ L'.image ∪ C'.image, B (0, y) = pullVector (ψ' ∘ toSphereThree) w' y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![pullVector (ψ' ∘ toSphereThree) (punctureField H s) y, B (s, y)])
    (l : Fin L.numComponents)
    (hX : ∀ j, AreDisjointLoops ((g'.coresLink g hd').curve l) (L'.curve j))
    (hY : ∀ j, AreDisjointLoops ((g'.coresLink g hd').curve l) (C'.curve j)) {k : ℤ}
    (hk : HasLogShift (fun t =>
      acrossCoord (pullVector (ψ' ∘ toSphereThree) (fun q => v q)
          (g'.coreMap g l (t, squeeze δ 1)))
        (pullVector (ψ' ∘ toSphereThree) w (g'.coreMap g l (t, squeeze δ 1)))
        (B (1, g'.coreMap g l (t, squeeze δ 1)))) k) :
    (∑ j, (Canon.linkingNumber (hX j) : ZMod 2)) + ∑ j, (Canon.linkingNumber (hY j) : ZMod 2) =
      1 + (hT.framedTubes.linkingMatrix l l : ZMod 2) + k := by
  classical
  set G := g'.coreMap g l with hG
  set ρ : ℝ := δ * (√2)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  have hsq : squeeze δ (1 : ℂ) = (ρ : ℂ) := by
    have := squeeze_unitPoint hδ 0; rwa [unitPoint_zero, mul_one] at this
  have hn : ‖squeeze δ (1 : ℂ)‖ < δ := norm_squeeze_lt hδ _
  have hρδ : ρ < δ := by rwa [hsq, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hn
  let γ : ℝ → E3 := fun t => G (t, squeeze δ 1)
  have hdom : ∀ (t : ℝ) (x : ℝ), 0 ≤ x → x ≤ ρ →
      σ l (-tubeSign (τ l) * t, (x : ℂ)) ∈ exteriorDomain ψ' σ' := fun t x hx0 hx =>
    hin l _ _ (by rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith)
  -- the loop
  have hγs : ContDiff ℝ 1 γ :=
    ((hT.smooth l).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hγp : Periodic γ 1 := fun t => hT.periodic l t 1
  have hoff : ∀ t (z : ℂ), g'.coreMap g l (t, squeeze δ z) ∉ L'.image ∧
      g'.coreMap g l (t, squeeze δ z) ∉ C'.image := fun t z => by
    obtain ⟨h1, h2, -⟩ := g'.exteriorCoord_spec (hin l (-tubeSign (τ l) * t) _
      (norm_squeeze_lt hδ z).le)
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    refine hav l (-tubeSign (τ l) * t) _ (norm_squeeze_lt hδ z).le j u ?_
    rw [hu]
    exact h2.symm
  have hγQ : ∀ t, γ t ∈ (L'.withLocus C' hc'.2.2.2.1).complement := fun t h =>
    ((mem_image_withLocus _).1 h).elim (hoff t 1).1 (hoff t 1).2
  obtain ⟨c, hct⟩ := exists_circleLoop (S := (L'.withLocus C' hc'.2.2.2.1).complement)
    hγs.continuous hγp hγQ
  have hdis : ∀ (J : Link), (∀ t, γ t ∉ J.image) → ∀ i, AreDisjointLoops γ (J.curve i) :=
    fun J h i => ⟨hγs, (J.smooth i).of_le (by simp), hγp, J.periodic i,
      fun t u e => h t (mem_iUnion.2 ⟨i, u, e.symm⟩)⟩
  have hdL := hdis L' fun t => (hoff t 1).1
  have hdC := hdis C' fun t => (hoff t 1).2
  -- linking numbers of the longitude
  have hlL : ∀ j, Canon.linkingNumber (hdL j) = Canon.linkingNumber (hX j) := fun j =>
    hT.linkingNumber_longitude_eq l (hX j) (hdL j) fun x _ t u e =>
      (hoff t (x : ℂ)).1 (mem_iUnion.2 ⟨j, u, e.symm⟩)
  have hlC : ∀ j, Canon.linkingNumber (hdC j) = Canon.linkingNumber (hY j) := fun j =>
    hT.linkingNumber_longitude_eq l (hY j) (hdC j) fun x _ t u e =>
      (hoff t (x : ℂ)).2 (mem_iUnion.2 ⟨j, u, e.symm⟩)
  -- the parity counts linking numbers
  obtain ⟨κ, hκ⟩ := hc'.exists_frameParity_eq g'
  have hκ1 : ∀ m, κ m = 1 := fun m => by
    have hs : tubeSign (τ' m) ≠ 0 := by
      rcases (g'.tubes.tubeSign_mul_tripleProduct_pos m (0, 0)).1 with h | h <;> simp [h]
    obtain ⟨c', γ', hdL', hdC', hcγ, hodd, hlkL, hlkC⟩ := hc'.exists_tube_meridian g' hs
    have e := (hκ c' γ' hdL' hdC' hcγ).symm.trans hodd
    simpa [hlkL, hlkC] using e
  have hval : hc'.frame g' (loopHomologyClass c) =
      ∑ j, (Canon.linkingNumber (hX j) : ZMod 2) + ∑ j, (Canon.linkingNumber (hY j) : ZMod 2) := by
    rw [hκ c γ hdL hdC hct]
    simp [hκ1, hlL, hlC]
  rw [← hval]
  -- the three frames
  have hcm : ∀ z, (c z : E3) ∉ L'.image ∪ C'.image := fun z h =>
    (c z).2 ((mem_image_withLocus _).2 h)
  have hloop : ∀ {f : E3 → E3}, (∀ y ∉ L'.image, ContinuousAt f y) →
      Continuous fun z => f (c z) := fun hf => continuous_iff_continuousAt.2 fun z =>
    (hf _ fun h => hcm z (.inl h)).comp (f := fun z => (c z : E3))
      (continuous_subtype_val.comp c.continuous).continuousAt
  let fv : C(Circle, E3) := ⟨fun z => pullVector (ψ' ∘ toSphereThree) (fun q => v q) (c z),
    hloop fun y hy => continuousAt_pullVector (g'.isLocalDiffeomorphAt_exterior hy)
      v.continuous_toFun⟩
  let fw : C(Circle, E3) := ⟨fun z => pullVector (ψ' ∘ toSphereThree) w (c z),
    hloop fun y hy => continuousAt_pullVector (g'.isLocalDiffeomorphAt_exterior hy) hc.1⟩
  have hBc : Continuous fun y : unitInterval × Circle => B ((y.1 : ℝ), (c y.2 : E3)) :=
    hB.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))
      fun y => ⟨mem_univ _, hcm y.2⟩
  let fB : C(Circle, E3) := ⟨fun z => B ((1 : unitInterval), (c z : E3)),
    hBc.comp (continuous_const.prodMk continuous_id)⟩
  have hvB : ∀ z, LinearIndependent ℝ ![fv z, fB z] := fun z => by
    have h := (hB0 _ (hcm z)).2 1 ⟨zero_le_one, le_rfl⟩
    have e : pullVector (ψ' ∘ toSphereThree) (punctureField H 1) (c z) = fv z :=
      g'.pullVector_punctureField_of_apply (s := 1) hp hH1 fun h => hcm z (.inl h)
    rwa [e] at h
  -- the fields on the carried torus
  have hpull : ∀ t, pullVector (ψ' ∘ toSphereThree) (fun q => v q) (γ t) =
        fderiv ℝ G (t, squeeze δ 1) (1, 0) ∧
      pullVector (ψ' ∘ toSphereThree) w (γ t) = fderiv ℝ G (t, squeeze δ 1) (0, squeeze δ 1) :=
    fun t => g'.pullVector_coreMap g hc (p := (t, squeeze δ 1))
      (hin l _ _ hn.le) (hn.trans hδ1)
  have hbij : ∀ t x, 0 ≤ x → x ≤ ρ → Bijective (fderiv ℝ G (t, (x : ℂ))) := fun t x h0 h1 =>
    (g'.contDiffAt_coreMap g (p := (t, (x : ℂ))) (hdom t x h0 h1)).2
  have hvw : ∀ z, LinearIndependent ℝ ![fv z, fw z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    show LinearIndependent ℝ ![pullVector _ _ _, pullVector _ _ _]
    rw [hct, (hpull t).1, (hpull t).2, hsq]
    refine linearIndependent_pair_map _ (hbij t ρ hρ.le le_rfl).1 ?_
    refine linearIndependent_coords fun a b e1 e2 e3 => ?_
    simp [hρ.ne'] at e1 e2
    exact ⟨e1, e2⟩
  have hstep : hc'.frame g' (loopHomologyClass c) =
      SpinBall.parity (loopHomologyClass (spacePairMap fv fB hvB)) := by
    rw [IsChargeField.frame, frameParity_loopHomologyClass]
    refine frameParity_eq_of_family
      ⟨fun y => pullVector (ψ' ∘ toSphereThree) (punctureField H (y.1 : ℝ)) (c y.2),
        (g'.continuousOn_pullVector_punctureField hp hH).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp (c.continuous.comp continuous_snd)))
          fun y => ⟨mem_univ _, fun h => hcm y.2 (.inl h)⟩⟩
      ⟨_, hBc⟩ (fun y => (hB0 _ (hcm y.2)).2 _ y.1.2) _ _ _ _ _ _ (fun z => ⟨?_, ?_⟩)
      fun z => ⟨?_, rfl⟩
    · exact g'.pullVector_punctureField_of_apply hp hH0 fun h => hcm z (.inl h)
    · exact (hB0 _ (hcm z)).1
    · exact g'.pullVector_punctureField_of_apply hp hH1 fun h => hcm z (.inl h)
  rw [hstep, frameParity_eq_add_winding fv fw fB hvw hvB (k := k) (by
    refine cast (congrArg (fun f => HasLogShift f k) (funext fun t => ?_)) hk
    show _ = acrossCoord (pullVector _ _ _) (pullVector _ _ _) (B (_, _))
    rw [hct]
    rfl)]
  congr 1
  -- the frame of the torus turns into the framing
  have hK : ∀ t, deriv ((g'.coresLink g hd').curve l) t = fderiv ℝ G (t, 0) (1, 0) := fun t => by
    have h := ((g'.contDiffAt_coreMap g (p := (t, 0)) (hd' l _)).1.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    exact h.deriv
  have hV : ∀ t, tubeVector (fun i q => g'.coreMap g i (q.1, squeeze δ q.2)) l t =
      fderiv ℝ G (t, 0) (0, (δ : ℂ)) := fun t => by
    have h1 := ((hT.smooth l).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have h2 := ((g'.contDiffAt_coreMap g (p := (t, 0)) (hd' l _)).1.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_squeeze_ofReal hδ))
        (by simp [squeeze_zero])
    exact h1.unique h2
  let x : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (y.2, (((1 - (y.1 : ℝ)) * ρ : ℝ) : ℂ)), by
    fun_prop⟩
  let P : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (1 - (y.1 : ℝ), (((y.1 : ℝ) * δ : ℝ) : ℂ)), by
    fun_prop⟩
  let Q : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y =>
    ((y.1 : ℝ), ⟨(1 - (y.1 : ℝ)) * ρ, (y.1 : ℝ) * (1 - (y.1 : ℝ))⟩), by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩
  have hx : ∀ y : unitInterval × ℝ, 0 ≤ (1 - (y.1 : ℝ)) * ρ ∧ (1 - (y.1 : ℝ)) * ρ ≤ ρ := fun y =>
    ⟨mul_nonneg (sub_nonneg.2 y.1.2.2) hρ.le, mul_le_of_le_one_left hρ.le (by linarith [y.1.2.1])⟩
  have hD : Continuous fun y => fderiv ℝ G (x y) := continuous_iff_continuousAt.2 fun y =>
    ((g'.contDiffAt_coreMap g (p := x y) (hdom _ _ (hx y).1 (hx y).2)).1.continuousAt_fderiv
      (by simp)).comp x.continuous.continuousAt
  have hPQ : ∀ y, LinearIndependent ℝ ![P y, Q y] := fun y =>
    linearIndependent_coords fun a b e1 e2 e3 => by
      simp at e1 e2 e3
      rcases e3 with rfl | h | h
      · simp at e1 e2
        rcases eq_or_ne (y.1 : ℝ) 1 with h | h
        · simp [hδ.ne'] at e2
          exact ⟨e2.resolve_right fun h0 => by simp [h0] at h, rfl⟩
        · exact ⟨e1.resolve_right (sub_ne_zero.2 h.symm), rfl⟩
      · simp [h, hρ.ne'] at e1 e2
        exact ⟨e1, e2⟩
      · have hs : (y.1 : ℝ) = 1 := by linarith
        simp [hs, hδ.ne'] at e1 e2
        exact ⟨e2, e1⟩
  obtain ⟨a', ha'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun y => tubeVector (fun i q => g'.coreMap g i (q.1, squeeze δ q.2)) l y.2,
      ((hT.isFraming_tubeVector l).smooth.continuous).comp continuous_snd⟩
    fun _ => (hT.isFraming_tubeVector l).periodic
  obtain ⟨b', hb'⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    ⟨fun y => deriv ((g'.coresLink g hd').curve l) y.2,
      (((g'.coresLink g hd').smooth l).continuous_deriv (by simp)).comp continuous_snd⟩
      fun _ t => by
        show deriv _ (t + 1) = deriv _ t
        rw [hK, hK, hG, g'.fderiv_coreMap_add_one g]
  let A₁ : C(unitInterval × ℝ, E3) := ⟨_, hD.clm_apply P.continuous⟩
  let B₁ : C(unitInterval × ℝ, E3) := ⟨_, hD.clm_apply Q.continuous⟩
  have hAB : ∀ y, LinearIndependent ℝ ![A₁ y, B₁ y] := fun y =>
    linearIndependent_pair_map _ (hbij _ _ (hx y).1 (hx y).2).1 (hPQ y)
  have hper : ∀ s t, fderiv ℝ G (x (s, t + 1)) = fderiv ℝ G (x (s, t)) := fun s t =>
    g'.fderiv_coreMap_add_one g l t _
  have h1A : ∀ t, A₁ (1, t) = tubeVector (fun i q => g'.coreMap g i (q.1, squeeze δ q.2)) l t ∧
      B₁ (1, t) = deriv ((g'.coresLink g hd').curve l) t := fun t => by
    rw [hV, hK]
    refine ⟨?_, ?_⟩ <;> simp [A₁, B₁, x, P, Q, Complex.mk_eq_add_mul_I]
  let a₁ : C(Circle, E3) := a'.comp ⟨fun z => ((), z), by fun_prop⟩
  let b₁ : C(Circle, E3) := b'.comp ⟨fun z => ((), z), by fun_prop⟩
  have h' : ∀ z, LinearIndependent ℝ ![a₁ z, b₁ z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    have h := hAB (1, t)
    rw [(h1A t).1, (h1A t).2] at h
    show LinearIndependent ℝ ![a' ((), _), b' ((), _)]
    rw [ha', hb']
    exact h
  rw [frameParity_eq_of_periodic_family hvw h' A₁ B₁ (fun s t => ?_) (fun s t => ?_) hAB
    (fun t => ?_) fun t => ⟨(h1A t).1.trans (ha' () t).symm, (h1A t).2.trans (hb' () t).symm⟩]
  · rw [(hT.framedKnot l).parity_frame_eq rfl ⟨0, Nat.one_pos⟩ a₁ b₁ h' (fun t => ha' () t)
      fun t => hb' () t]
    congr 2
    refine ((hT.framedKnot l).framingNumber_eq_of_hasPushOffLinking ⟨0, Nat.one_pos⟩
      (hT.hasTubeFramings_framedTubes.hasPushOffLinking l)).trans ?_
    simp [SpatialFramedLink.linkingMatrix]
    exact fun h => (h rfl).elim
  · simp [A₁, P, hper]
  · simp [B₁, Q, hper]
  · show _ = pullVector _ _ _ ∧ _ = pullVector _ _ _
    rw [hct, (hpull t).1, (hpull t).2]
    simp [A₁, B₁, x, P, Q, hsq, Complex.mk_eq_add_mul_I]

end Link.IsSurgeryGluing

end Canon

end
