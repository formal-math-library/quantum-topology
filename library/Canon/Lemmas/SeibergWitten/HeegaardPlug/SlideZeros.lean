/-
The zeros of lines that stay at a sliding generator.
-/
import Canon.Lemmas.Manifold.IsotopyClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideFall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedBounds

/-!
# Zeros at a sliding generator

A line of a generator slides slowly in the neck of a handle. The solutions that stay at this
generator have their zeros near the lines that are carried along.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_hasZeroLimit_slide`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open SymmetricProductSpace Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The velocity of a line that is run through three times as fast. -/
private theorem eq_three_smul (K : ExactField o) {f h : ℝ → M} {s : ℝ}
    (hf : f =ᶠ[𝓝 s] fun s => h (3 * s - 2))
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) h (3 * s - 2)) {u z : Fin 3 → ℝ}
    (hu : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ) = K.vector u (f s))
    (hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h (3 * s - 2) (1 : ℝ) = K.vector z (h (3 * s - 2))) :
    u = (3 : ℝ) • z := by
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 3 * s - 2) s _ :=
    (((hasDerivAt_id' s).const_mul (3 : ℝ)).sub_const 2).hasFDerivAt.hasMFDerivAt
  have h5 := ((hh.hasMFDerivAt.comp s h3).congr_of_eventuallyEq hf).mfderiv
  have h6 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ)) =
      (3 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h (3 * s - 2) (1 : ℝ)) := by
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h5).trans ?_
    refine Eq.trans ?_ (map_smul (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h (3 * s - 2)) (3 : ℝ) (1 : ℝ))
    exact congrArg (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) h (3 * s - 2))
      (show (1 : ℝ) • ((3 : ℝ) * 1) = (3 : ℝ) • (1 : ℝ) by simp)
  have h7 := hf.self_of_nhds
  refine (K.coord_vector (f s) _).symm.trans ((congrArg (K.coord (f s))
    (hu.symm.trans (h6.trans (congrArg ((3 : ℝ) • ·) hz)))).trans ?_)
  rw [h7]
  exact (map_smul _ _ _).trans (congrArg _ (K.coord_vector _ _))

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {J : Type*}
  {q : J → SymmetricProductSpace S g} [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
  (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
include hD hF hw hA hd hd1 hqT ht hpos hshort

/-- **The zeros of lines that stay at a sliding generator** tend to the moved lines of this
generator, for slow clocks. -/
theorem exists_forall_hasZeroLimit_slide (x : J) (C₀ : PageFunction c → ℝ)
    (x' : Fin g ⊕ Fin g → ℝ) (hx' : ∀ j, P j (x' j) ∈ points (q x)) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n _ _ _ _} η N =>
        ∀ G, N.IsStill η x' G → ∀ (j : Fin g ⊕ Fin g) (E : Slide) (Θ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
          (K : ℝ → ExactField o), N.IsSlide j E Θ K → N.LeadsToSlide j E (x' j) G (K 0) Ψ →
          (∀ y ∉ A n, (K 0).form y = (F n).form y) →
        let f (p : ℂ × ℝ) : M := N.neck j (p.1 + E.curve (0, p.2), p.2)
        ∀ (Z : ℝ → M → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField o), ζ ∈ Ioc 0 (1 / 4) →
          IsSlidingLine K Θ Z f E.first E.last ζ → IsSpeedFamily K Θ Z f E.first E.last ζ Γ →
        ∃ κ > 0, ∀ (c' : ℝ → ℝ) (t₁ t₂ : ℝ) (Y : Set M), ContDiff ℝ ∞ c' →
          (∀ᶠ t in atBot, c' t = t₁) → (∀ᶠ t in atTop, c' t = t₂) →
          (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ) →
          N.RunsForward (K 0).frame Y (fun t => Γ (c' t) (deriv c' t)) →
        ∀ (v : (y : M) → TangentSpace (𝓡 3) y), direction (K 0).isFrame v = d → ∀ (k : ℕ)
          (E' : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ) (Q : PathSequence o),
          (F n).FollowDisc (A n) d ε₀ c₀ D₀ E' q C₀ V (.const _ (q x)) (x, k) (x, k) Q →
        ∀ z : ℕ → ℝ → MonopoleFloer.Field M,
          (∀ i, Q.path i = scaledPath (Q.strength i) (z i)) →
          let W (i : ℕ) (t : ℝ) := Q.strength i • stoppedField (fun t => Γ (c' t) (deriv c' t))
            (K t₁) (K t₂) (Real.log (Q.strength i) ^ 2) t
          (∀ i, IsFlowOn (K 0).isFrame v (fun t _ => (W i t, 0)) univ (z i)) →
          (∀ i s t, s ≤ t → ∫ t in s..t, fieldNorm (K 0).frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤
            D₀ * Q.strength i) →
        ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs (K 0).frame σ →
          (∀ t, ∀ y ∈ N.stillLines (q x) x', σ t (Θ (c' t) (Ψ 1 y)) = 0) →
          (k ≠ 0 → ∀ s t, σ s ((F n).short (t, 0)) = 0) →
            HasZeroLimit (K 0).isFrame v D₀ Q.strength W σ z := by
  have hδ₀ := hA.pos
  obtain ⟨r₀, hr₀, hP⟩ := hA.exists_hasCollar
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasZeroLimit_moved hD hF hw hA hd hd1 hqT ht hpos hshort x
    C₀ (∑ j, |x' j|)
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hfine c₀ D₀ hc => ?_⟩
  filter_upwards [h1 ε₀ hε₀ hfine c₀ D₀ hc, hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hP]
    with ρ h1 hline
  filter_upwards [h1, hline] with δ₁ ⟨V, hV, h1⟩ hline
  have h5 : HoldsInBalls F w A P ν ε δ ρ δ₁ fun {n l H μ B} η N =>
      0 < η ∧ 2 < l ∧ 0 < μ ∧ 0 < δ n ∧ ε n ∈ Ioo 0 (1 / 2) ∧ H.radius (l + 1) + 1 ≤ B ∧
      (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n) ∧
      ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 l → neckPoint w H.radius p ∈ ball 0 B := by
    refine ⟨0, 3, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
    filter_upwards [hA.eventually_isProductAt, hA.tendsto.eventually_lt_const one_half_pos]
      with n hFA hεn
    rw [← hF.page_eq n] at hFA
    refine .of_forall fun α H' hH' _ => ?_
    filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1),
      eventually_gt_atTop (H'.radius d + w * 1 / (Real.pi * H'.core ^ 2))] with B hB hB' ℓ _ κ _ k _
    filter_upwards [self_mem_nhdsWithin] with η hη
    refine .of_forall fun C => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N _
    exact ⟨hη, by linarith, hμ, hA.pos_right n, ⟨hA.pos_left n, hεn⟩, hB,
      fun q hq hq2 => (hFA q hq hq2).1, fun p hp hp' =>
        mem_ball_zero_iff.2 ((H'.norm_neckPoint_le hw.le hp' hp).trans_lt hB')⟩
  refine ⟨V, hV, (h1.and (hline.and h5)).mono fun {n l H μ B} η N _
    ⟨h1, hline, hη, hl, hμ, hδ, hε, hB, hFA, hneck⟩ => ?_⟩
  intro G hG j E Θ Ψ K hK hΨ hKF f Z ζ Γ hζ hZ hΓ
  obtain ⟨m, hm, h1⟩ := h1 x' G (fun j => ⟨hx' j, Finset.single_le_sum
    (fun i _ => abs_nonneg (x' i)) (Finset.mem_univ j)⟩) hG
  have hE := hK.isFlat
  have hζ0 := hζ.1
  have hEB : E.part H ⊆ ball 0 B :=
    hE.part_subset (by linarith [H.strictMono_radius (lt_add_one l)])
  have hs (i) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) : p ∈ (N.handle i).source :=
    (N.isScaled i).source_eq ▸ hp
  have h34 : H.radius (3 / 4) < H.radius 1 := H.strictMono_radius (by norm_num)
  have hB34 : H.radius (3 / 4) < B := by
    linarith [H.strictMono_radius (by linarith : (3 / 4 : ℝ) < l + 1)]
  -- the part of the handle where something moves
  obtain ⟨C₂, hC₂B, hC₂, hC₂0, hrest⟩ := hΨ.exists_isCompact
  let D : Set (ℂ × ℝ) := closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)
  let n' (p : ℂ × ℝ) := neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2)
  have hDt {p : ℂ × ℝ} (hp : p ∈ D) :
      |(p.1 + (E.curve (0, p.2) : ℂ)).im| ≤ 1 ∧ 7 / 8 ≤ p.2 ∧ p.2 ≤ l := by
    have h2 := mem_closedBall_zero_iff.1 hp.1
    refine ⟨?_, by linarith [hp.2.1, hE.one_le, hζ.2], by linarith [hp.2.2, hE.le_sub, hζ.2]⟩
    simpa using (abs_im_le_norm p.1).trans (h2.trans (by linarith [hζ.2]))
  let C : Set (EuclideanSpace ℝ (Fin 3)) := C₂ ∪ E.part H ∪ n' '' D
  have hCB : C ⊆ ball 0 B := by
    rintro _ ((hp | hp) | ⟨p, hp, rfl⟩)
    exacts [hC₂B hp, hEB hp, hneck _ (hDt hp).1 ⟨by linarith [(hDt hp).2.1], (hDt hp).2.2⟩]
  have hC : IsCompact C := by
    refine (hC₂.union ?_).union (((isCompact_closedBall _ _).prod
      isCompact_Icc).image_of_continuousOn fun p hp => ContinuousAt.continuousWithinAt ?_)
    · refine isCompact_of_isClosed_isBounded (IsClosed.inter ?_ ?_) (isBounded_ball.subset hEB)
      · exact isClosed_Icc.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) =>
          √(p 0 ^ 2 + p 1 ^ 2)) (by fun_prop)
      · exact isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 2|) (by fun_prop)
          continuous_const
    · have h2 : Continuous fun p : ℂ × ℝ => (p.1 + (E.curve (0, p.2) : ℂ), p.2) :=
        (continuous_fst.add (continuous_ofReal.comp (hE.contDiff_curve.continuous.comp
          (continuous_const.prodMk continuous_snd)))).prodMk continuous_snd
      exact ContinuousAt.comp (g := neckPoint w H.radius) (contDiffAt_neckPoint w H.contDiff_radius
        (H.radius_pos (by linarith [(hDt hp).2.1])).ne').continuousAt h2.continuousAt
  have hC0 (p) (hp : p ∈ C) (hp0 : p 2 = 0) : H.radius (3 / 4) < ‖p‖ := by
    obtain (hp | hp) | ⟨p, hp, rfl⟩ := hp
    · exact h34.trans_le ((hC₂0 p hp).2 hp0)
    · have h2 : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg p), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp0]
        simp
      rw [h2]
      exact (H.strictMono_radius (by linarith [hE.one_le])).trans_le hp.1.1
    · exact (H.strictMono_radius (by linarith [(hDt hp).2.1])).trans_le
        (H.radius_le_norm_neckPoint _ (by linarith [(hDt hp).2.1]))
  have hCc : IsClosed (N.handle j '' C) :=
    (hC.image_of_continuousOn ((N.handle j).continuousOn.mono fun p hp => hs j (hCB hp))).isClosed
  have hoff {y : M} (hy : y ∉ N.handle j '' C) : Ψ 1 y = y ∧ (∀ s, Θ s y = y) ∧
      (∀ k, (K 0).frame k y = N.frame k y) ∧ y ∉ f '' D := by
    have h2 := hK.eq_of_notMem y fun h => hy (image_mono (fun p hp => .inl (.inr hp)) h)
    refine ⟨hrest y fun h => hy (image_mono (fun p hp => .inl (.inl hp)) h), h2.1, h2.2, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hy ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩
  -- the isotopy
  let u := Real.smoothTransition
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff
  let Φ (s : ℝ) : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := (Ψ (u (2 * s))).trans (Θ ((3 * s - 2) * u (4 * s - 1)))
  have hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ := hΨ.isIsotopy.trans hK.isIsotopy
    (hu.comp (contDiff_const.mul contDiff_id)) (((contDiff_const.mul contDiff_id).sub
      contDiff_const).mul (hu.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    (by simp [u]) (by simp [u, Real.smoothTransition.zero_of_nonpos])
  have hΦs {s : ℝ} (h : 1 / 2 ≤ s) (y : M) : Φ s y = Θ (3 * s - 2) (Ψ 1 y) := by
    change Θ ((3 * s - 2) * u (4 * s - 1)) (Ψ (u (2 * s)) y) = _
    rw [show u (4 * s - 1) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show u (2 * s) = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  let U (s : ℝ) (y : M) : Fin 3 → ℝ :=
    (K 0).coord y (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s' => Φ s' ((Φ s).symm y)) s (1 : ℝ))
  have hU (s : ℝ) (y : M) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ) =
      (K 0).vector (U s (Φ s y)) (Φ s y) := by
    have h2 : (fun s' => Φ s' ((Φ s).symm (Φ s y))) = fun s' => Φ s' y := by
      simp only [(Φ s).symm_apply_apply]
    refine Eq.trans ?_ (congrArg (fun f : ℝ → M => (K 0).vector ((K 0).coord (Φ s y)
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ))) (Φ s y)) h2.symm)
    exact ((K 0).vector_coord _ _).symm
  have hUZ {s : ℝ} (h : 1 / 2 < s) (y : M) : U s (Φ s y) = (3 : ℝ) • Z (3 * s - 2) (Φ s y) := by
    have h2 : (fun s' => Φ s' y) =ᶠ[𝓝 s] (fun s => Θ s (Ψ 1 y)) ∘ fun s => 3 * s - 2 :=
      (lt_mem_nhds h).mono fun s' h' => hΦs (le_of_lt h') y
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s (Ψ 1 y)) (3 * s - 2) :=
      (hK.isIsotopy.1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    refine eq_three_smul (K 0) h2 h3 (hU s y) ((hZ.velocity_eq _ _).trans ?_)
    rw [← hΦs h.le]
  obtain ⟨δ', hδ', h1⟩ := h1 (N.handle j '' C) hCc (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨j, p, hCB hp, rfl, hC0 p hp⟩) (K 0).frame (K 0).isPositiveFrame
      (fun y hy => (hoff hy).2.2.1) Φ U hΦ fun s _ y => hU s y
  obtain ⟨κ, hκ, D', hD'⟩ := hK.exists_forall_dotProduct_le hneck hEB hΨ hCB
    (fun κ hκ => hm.exists_forall_le hw hδ hμ hη hl hB34 hε hFA (hline j) hC hCB hC0 hκ) hζ hZ hΓ
      hδ'
  refine ⟨κ, hκ, ?_⟩
  have hCA : N.handle j '' C ⊆ A n := by
    rintro _ ⟨p, hp, rfl⟩
    exact N.handle_subset j ((N.handle j).map_source (hs j (hCB hp)))
  have hΘA (s : ℝ) (y : M) (hy : y ∉ A n) : Θ s y = y := (hoff fun h => hy (hCA h)).2.1 s
  have hfA : f '' D ⊆ A n := by
    rintro _ ⟨p, hp, rfl⟩
    exact hCA ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩
  intro c' t₁ t₂ Y hc' hc₁ hc₂ hc hrun v hv k E' Q hQ z hzQ W hz hzE σ hσ hσ0 hσs
  have h8 (t : ℝ) : 3 * ((t + 2) / 3) - 2 = t := by ring
  have h9 (t : ℝ) : 1 / 2 < (c' t + 2) / 3 := by linarith [(hc t).1.1]
  have hΦc (t : ℝ) (y : M) : Φ ((c' t + 2) / 3) y = Θ (c' t) (Ψ 1 y) :=
    (hΦs (h9 t).le y).trans (by rw [h8])
  have hdc (t : ℝ) : deriv (fun t => (c' t + 2) / 3) t = deriv c' t / 3 := by
    rw [deriv_div_const, deriv_add_const]
  have h2 := h1 (fun u => K (3 * u - 2)) (fun t => Γ (c' t) (deriv c' t)) (fun t => (c' t + 2) / 3)
    ![(t₁ + 2) / 3, (t₂ + 2) / 3] Y
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h8, hdc] at h2
  refine h2 ?_ hrun ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨D', ?_⟩ v hv k E' Q hQ z hzQ hz hzE σ hσ ?_ hσs
  · exact hΓ.isMovingField hZ (hA.isClosed n) hΘA hfA hc' hc₁ hc₂
  · exact fun y hy => (hZ.form_eq (hA.isClosed n) hΘA t₁ hy).trans (hKF y hy)
  · exact (hc'.add contDiff_const).div_const _
  · exact fun t => ⟨by linarith [(hc t).1.1], by linarith [(hc t).1.2]⟩
  · intro i
    fin_cases i
    exacts [hc₁.mono fun t ht => by simp [ht], hc₂.mono fun t ht => by simp [ht]]
  · refine fun t => ⟨hK.frame_eq _, fun y => ?_⟩
    rw [show (Φ ((c' t + 2) / 3) : M → M) = Θ (c' t) ∘ Ψ 1 from funext (hΦc t),
      pullback_comp ((Θ (c' t)).contMDiff.mdifferentiable (by simp))
        ((Ψ 1).contMDiff.mdifferentiable (by simp)), hZ.pullback_form, hΨ.extDeriv_pullback]
  · intro t y hy
    obtain ⟨h3, h4, h5, h6⟩ := hoff hy
    refine ⟨?_, by rw [hΦc, h3, h4]⟩
    have h7 : ∀ᶠ x in 𝓝 y, x ∉ N.handle j '' C := hCc.isOpen_compl.mem_nhds hy
    have h11 : ∀ᶠ x in 𝓝 y, pullback (𝓡 3) (𝓡 3) (Ψ 1) (K 0).form x = (K 0).form x := by
      filter_upwards [h7.eventually_nhds] with x hx
      have h9 : (Ψ 1 : M → M) =ᶠ[𝓝 x] id := hx.mono fun x hx => (hoff hx).1
      rw [pullback_congr h9]
      ext v
      rw [pullback_apply, mfderiv_id]
      rfl
    have h10 : ∀ᶠ x in 𝓝 y, (Γ (c' t) (deriv c' t)).form x = (K 0).form x := by
      filter_upwards [h7] with x hx
      have h9 := hΓ.form_eq (c' t) (deriv c' t) x (hoff hx).2.2.2
      rw [(hoff hx).2.1] at h9
      exact h9.trans (hZ.form_eq hCc (fun s z hz => (hoff hz).2.1 s) _ hx)
    funext k
    rw [ExactField.field_apply, ExactField.field_apply, extDeriv_congr_of_eventuallyEq h10,
      ← extDeriv_congr_of_eventuallyEq h11, hΨ.extDeriv_pullback, hΓ.frame_eq, h5, h5, hG.frame_eq]
  · rintro _ ⟨p, hp, rfl⟩
    have h3 (t : ℝ) : (Γ (c' t) (deriv c' t)).field (N.handle j p) ≠ 0 := fun h3 => by
      by_cases h4 : N.handle j p ∈ Y
      · obtain ⟨f, -, -, -, r, hr, h5⟩ := hrun.exists_function
        have h6 := h5 t _ h4
        rw [h3, dotProduct_zero] at h6
        exact h6.not_gt hr
      · rw [hrun.field_eq t h4] at h3
        obtain ⟨i, h5⟩ := N.exists_handle_eq ((H.le_radius (3 / 4) (by norm_num)).trans_lt hB34) h3
        have h6 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 B :=
          mem_ball_self ((H.radius_pos (by norm_num)).trans hB34)
        obtain rfl | hij := eq_or_ne i j
        · obtain rfl := (N.handle i).injOn (hs i h6) (hs i (hCB hp)) h5
          exact (hC0 _ hp rfl).not_gt (by simpa using H.radius_pos (by norm_num : (0 : ℝ) ≤ 3 / 4))
        · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hs i h6)))
            (.inl (h5 ▸ (N.handle j).map_source (hs j (hCB hp))))
    have h4 {t s : ℝ} (h : c' =ᶠ[𝓝 t] fun _ => s) : (K s).field (N.handle j p) ≠ 0 := by
      have h5 := h3 t
      rwa [h.deriv_eq, deriv_const, h.self_of_nhds, hΓ.eq_static] at h5
    obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 hc₁
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 hc₂
    have h5 := h4 (s := t₁) ((gt_mem_nhds (sub_one_lt R₁)).mono fun t ht => hR₁ t (le_of_lt ht))
    have h6 := h4 (s := t₂) ((lt_mem_nhds (lt_add_one R₂)).mono fun t ht => hR₂ t (le_of_lt ht))
    rw [← h8 t₁] at h5
    rw [← h8 t₂] at h6
    refine ⟨fun i => ?_, h3⟩
    fin_cases i
    exacts [h5, h6]
  · rintro t _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr, h3⟩ := hD' (c' t) (hc t).1 (deriv c' t) (hc t).2 p hp
    refine ⟨r, hr, ?_⟩
    rwa [hUZ (h9 t), hΦc, h8, map_smul, LinearMap.smul_apply, smul_smul,
      div_mul_cancel₀ _ three_ne_zero]
  · exact fun t y hy => (congrArg (σ t) (hΦc t y)).trans (hσ0 t y hy)

end SeibergWitten.HeegaardPlug
