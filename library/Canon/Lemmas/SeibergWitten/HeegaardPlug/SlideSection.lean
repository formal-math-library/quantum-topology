/-
Sections along lines that slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FilledLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpeedUnits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillSlide
import Canon.Lemmas.SeibergWitten.VortexEnd.SectionAtRest

/-!
# Sections along lines that slide

A line of a generator slides in the neck of a handle. For slow clocks the surface of the moving
lines has a section, and its ends are generators.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_hasSurface`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The ring of a slide is a closed part of the handle. It contains the moving part of the line. -/
private theorem AlignedField.IsSlide.isClosed_ring {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K' : ℝ → ExactField o} (hK : N.IsSlide j E Θ K')
    (hB : H.radius (d + 1) + 1 ≤ B) : IsClosed (N.handle j '' E.ring H) ∧
      N.handle j '' E.ring H ⊆ (N.handle j).target ∧
      N.handle j '' E.part H ⊆ N.handle j '' E.ring H := by
  have hE := hK.isFlat
  have hR := H.strictMono_radius
  have h1 : E.ring H ⊆ ball 0 B := fun p hp => by
    have h1 : 0 < H.radius (d + 1) := H.radius_pos (by linarith [hE.one_le, hE.lt, hE.le_sub])
    have h2 : √(p 0 ^ 2 + p 1 ^ 2) < H.radius (d + 1) :=
      hp.1.2.trans_lt (hR (by linarith [hE.le_sub]))
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h3 := (Real.sqrt_lt (by positivity) h1.le).1 h2
    have h4 := (sq_le_one_iff_abs_le_one _).2 hp.2
    nlinarith
  have h2 : E.ring H ⊆ (N.handle j).source := (N.isScaled j).source_eq ▸ h1
  refine ⟨(((isCompact_closedBall 0 B).of_isClosed_subset ?_
    (h1.trans ball_subset_closedBall)).image_of_continuousOn
      ((N.handle j).continuousOn.mono h2)).isClosed, ?_, image_mono fun p hp =>
        ⟨Icc_subset_Icc (hR.monotone (by linarith)) (hR.monotone (by linarith)) hp.1, hp.2⟩⟩
  · exact (isClosed_Icc.preimage (f := fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2))
      (by fun_prop)).inter (isClosed_le (f := fun p : EuclideanSpace ℝ (Fin 3) => |p 2|)
        (by fun_prop) continuous_const)
  · rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source (h2 hp)

variable [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
  {r₀ l₀ η₀ δ' : ℝ} (hr₀ : 1 ≤ r₀) (hη₀ : 0 < η₀) (hl₀ : 16 ≤ η₀ * l₀)
  (hk : ∀ r ≥ r₀, H.speed r = 1) (hm : ∀ r ≤ r₀ + l₀ + 3, H.rate r = 1)
  {r₁ : ℝ} (hr₁ : r₀ + l₀ + 2 ≤ r₁) (hH₁ : r₁ + 2 ≤ H.tubeLength)
  (hH₂ : H.toExactField.IsFlatRay 1 1 (r₀ + l₀ + 3) (1 / 2) H.speed H.rate spacePoint)
  (hδ' : ∀ r, deriv H.speed r ≤ δ' / 40 * H.rate r) {u₀ : (x : M) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u₀))
  (hn1 : ∀ y, direction N.isFrame u₀ y ⬝ᵥ direction N.isFrame u₀ y = 1)
  {n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ}
  (hn₀ : ∀ j, ∀ y ∈ (N.handle j).target, direction N.isFrame u₀ y = n₀ j)
  {x₀ : Fin g ⊕ Fin g → ℍ[ℝ]}
  (hx₀ : ∀ j, ‖x₀ j‖ = 1 ∧ imQ ![zeroSign j, 0, 0] * x₀ j = -(x₀ j * imQ (n₀ j)))
  (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 4)) (hμε : μ ≤ ε)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
    ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2))
  (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
  (huT : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u₀ y = ![-1, 0, 0])
  {x : SymmetricProductSpace S g} {K κ ℓ η : ℝ} {G₁ : ExactField o}
  {ξ₁ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {X₁ : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (hG₁ : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G₁) ξ₁ X₁) {k : ℕ} {s : M → ℍ[ℝ]}
  (hs : ∀ y, G₁.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
    imQ ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) * s y =
      s y * imQ (direction N.isFrame u₀ y) ∧
    (s y = 0 ↔ (0, y) ∈ N.surface (fun _ => x) ξ₁ ∨ (k ≠ 0 ∧ ∃ t, y = F.short (t, 0))))
  (hsS : ∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
    IsSectionAt N.isFrame u₀ (fun y => (√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y)
      (fun _ : Unit => F.short.congr hFN) (fun _ => k)
      (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ₁}) (fun _ => s) (0, y))
  (hsD : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
    ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), G₁.field y ≠ 0 → s y =
      alphaPart ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) (n₀ j) ((2 * μ) • x₀ j))
  {i₀ : ℤ} (hsT : ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius / 2 →
    s (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1) * p.2 ^ k))

include hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε huT hG₁ hs hsS hsD hD hw hμε
  hH hsT

/-- **The set where nothing moves, and the surface of lines that slide.** At the place `s₁` the
slide has the static field `G₁`, up to a change far from its lines. -/
theorem AlignedField.IsSlide.exists_hasSurface (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hℓ : 0 < ℓ)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hξ₁ : ξ₁ = fun j => (N.guide j fun _ => x' j).curve) {E : Slide} {j : Fin g ⊕ Fin g}
    (hP : ∀ p : ℂ × ℝ, p.1 ≠ 0 → spacePoint p ∈ ball 0 B →
      N.handle j (spacePoint p) ∈ F.page.target)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0)
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K' : ℝ → ExactField o} (hK : N.IsSlide j E Θ K') {s₁ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 1) (hKG : N.IsStillAt j E K' x x' G₁ s₁) {E₀ μ₀ : ℝ}
    (hKv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (K' s) E₀ μ₀)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : direction (K' 0).isFrame u = direction N.isFrame u₀)
    (hFK : ∀ y ∈ F.short.image F.short.radius, ∀ k, (K' 0).frame k y = F.frame k y)
    {f : ℂ × ℝ → M} (hf : f = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2))
    {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (1 / 4)) (hwζ : w * ζ ≤ 1)
    (hfN : MapsTo f (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K' Θ Z f E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K' Θ Z f E.first E.last ζ Γ) :
    ∃ κ' > 0, ∃ (ρ : ℝ) (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) (V : Set M)
      (St : StillSet (K' 0).isFrame u (Fin g ⊕ Fin g)) (χ : Fin g ⊕ Fin g → M → ℝ),
      (∀ y ∈ St.carrier ∪ St.domain, ∀ s r, (Γ s r).field y = St.field y) ∧
      (∀ j, ∀ y ∈ (St.chart j).toFun '' closure (St.chart j).region,
        y ∈ (N.handle j).target ∧ St.field y = N.field y ∧ ∀ k, (K' 0).frame k y = N.frame k y) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), y ∈ (N.handle j).target ∧
          G₁.field y = N.field y ∧ (∀ s r, (Γ s r).field y = N.field y) ∧
          St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∃ W, IsOpen W ∧ St.carrier ⊆ W ∧ Disjoint W (N.handle j '' E.part H) ∧
        (∀ y ∈ N.stillLines x x', y ∈ W →
          ∃ j, ∃ r ∈ Icc 0 (r₀ + l₀ / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = y) ∧
        ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) ∧
      St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → HasCompactSupport (deriv c) →
        (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ κ') →
        ∃ (v : ℝ → M → Fin 3 → ℝ) (l : ℝ → M → ℝ) (σ : ℝ → M → ℍ[ℝ]),
          (∀ t, (Γ (c t) (deriv c t)).IsFilled V (v t) (l t)) ∧
          St.HasSurface v l (fun _ : Unit => (F.short.congr hFK).shrink hρ hρF) (fun _ => k)
            (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V
            {p | p.2 ∈ (fun y => Θ (c p.1) ((Θ s₁).symm y)) '' N.stillLines x x'}
            (fun _ _ _ => 0) (fun _ _ _ => 0) σ ∧
          (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
            ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), y ∉ V → ∀ t, σ t y = s y) ∧
          ((∀ t, c t = c 0) → ∀ t, v t = v 0 ∧ l t = l 0 ∧ σ t = σ 0) ∧
          ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ s₀, Tendsto (fun t => c (ς * t)) atTop (𝓝 s₀) →
            ∃ s', F.IsLabelSection (K' s₀) (direction (K' 0).isFrame u) x k s' ∧
              St.IsEndSection v l σ ς (K' s₀).field s' := by
  subst hξ₁
  have hl₀' : 0 < l₀ := (mul_pos_iff_of_pos_left hη₀).1 (by linarith)
  have hR := H.strictMono_radius
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hE := hK.isFlat
  have hB' : H.radius d + 1 ≤ B := by linarith [hR (lt_add_one d)]
  have hS₁ := hG₁.isMovingCurve_const hD hA hF hx hℓ hμ hε' hd hB
  -- the ring in which the line slides
  obtain ⟨hDc, hDt, hpart⟩ := hK.isClosed_ring hB
  have hDw (y : M) (hy : ‖F.winding y‖ < 1 / 2) : y ∉ N.handle j '' E.ring H :=
    fun h => (hH j y (hDt h)).1.not_gt hy
  have hΘD (s : ℝ) (y : M) (hy : y ∉ N.handle j '' E.ring H) : Θ s y = y :=
    (hK.eq_of_notMem y fun h => hy (hpart h)).1 s
  have hfD : f '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2)) ⊆
      N.handle j '' E.ring H := by
    rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
    have h0 : 0 < H.radius p.2 := H.radius_pos (by linarith [hp'.1, hζ.2, hE.one_le])
    subst hf
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [neckPoint_sq_add_sq, Real.sqrt_sq h0.le]
      exact ⟨hR.monotone (by linarith [hp'.1, hζ.2]), hR.monotone (by linarith [hp'.2, hζ.2])⟩
    · have h3 : neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2) 2 =
          w * p.1.im / (π * H.radius p.2 ^ 2) := by
        rw [neckPoint_eq]
        simp
      have h4 := (abs_im_le_norm p.1).trans (mem_closedBall_zero_iff.1 hp)
      have h5 : 1 ≤ H.radius p.2 := by
        linarith [H.le_radius p.2 (by linarith [hp'.1, hζ.2, hE.one_le]), H.tubeLength_le_core]
      rw [h3, abs_div, abs_mul, abs_of_pos hw,
        abs_of_pos (by positivity : 0 < π * H.radius p.2 ^ 2)]
      refine div_le_one_of_le₀ ?_ (by positivity)
      have h6 : w * |p.1.im| ≤ w * (ζ / 2) := mul_le_mul_of_nonneg_left h4 hw.le
      nlinarith [Real.pi_gt_three]
  -- the surface that rests
  obtain ⟨ρ, hρ, hρF, V, V₁, W, v, l, s', i, St, χ, hV, hVD, hV₁V, hv, hV₁a, hStV, hStf, hStc, hStr,
    hStx, hStD, hbox, hW, hStW, hWV, hWx, hWF, hSt1, hSt2, hχ, hρD, hVρ, hvρ, hs'T, hsurf⟩ :=
      hK.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hD hw hδ hε hμε
      hH hFN huT hG₁ hs hsS hsD hsT hS₁ rfl hP hKG hu hFK hDc.isOpen_compl fun t => hDw _ (by
        rw [(F.winding_eq_zero_iff _).2 ⟨t, rfl⟩, norm_zero]
        norm_num)
  -- the unit fields
  obtain ⟨κ', hκ', v', l', hv', hl', hv'D, hl'c, hfill, hst⟩ :=
    hΓ.exists_isFilled hZ hDc hΘD hfD hζ.1 hv (hVD.mono_left hV₁V)
  have hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (K' 0).isFrame u) := hu ▸ hn
  have hn1' (y : M) : direction (K' 0).isFrame u y ⬝ᵥ direction (K' 0).isFrame u y = 1 :=
    hu ▸ hn1 y
  -- the moved lines
  let L (s : ℝ) : Set M := (fun y => Θ s ((Θ s₁).symm y)) '' N.stillLines x x'
  have hL₁ : L s₁ = N.stillLines x x' := by simp [L]
  have hLD (s : ℝ) (y : M) (hy : y ∉ N.handle j '' E.ring H) : y ∈ L s ↔ y ∈ N.stillLines x x' := by
    have h1 : (Θ s₁).symm y = y := by
      conv_lhs => rw [← hΘD s₁ y hy]
      exact (Θ s₁).symm_apply_apply y
    refine ⟨fun ⟨z, hz, h2⟩ => ?_, fun h => ⟨y, h, by beta_reduce; rw [h1, hΘD s y hy]⟩⟩
    have h3 : (Θ s₁).symm z = (Θ s₁).symm y :=
      (Θ s).injective (h2.trans (h1.symm ▸ (hΘD s y hy).symm))
    rwa [← (Θ s₁).symm.injective h3]
  have hst₁ := hsurf ρ hρ le_rfl
  have hZT : Disjoint (N.stillLines x x') (F.short.image ρ) := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨p, hp, rfl⟩
    have h1 : F.short p ∉ V₁ := fun h => disjoint_left.1 hVρ (hV₁V h) ⟨p, hp, rfl⟩
    have h2 := (hst₁.isMovingSectionAt (0, F.short p) h1).eventually_eq_zero_iff.self_of_nhds.2
      (.inl ⟨trivial, hy⟩)
    have h3 := congrArg norm ((hs'T p hp).symm.trans h2)
    rw [norm_orbitSpinor, norm_zero, norm_mul, norm_pow, mul_eq_zero, or_iff_right
      (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)), pow_eq_zero_iff', norm_eq_zero] at h3
    exact hst₁.ne_core (0, F.short p) ⟨trivial, hy⟩ () p.1 h3.2
      (congrArg F.short (Prod.ext rfl h3.1))
  have hLT (s : ℝ) : Disjoint (L s) (F.short.image ρ) := disjoint_left.2 fun y hy hy' =>
    disjoint_left.1 hZT ((hLD s y (hρD hy')).1 hy) hy'
  have hLc (s : ℝ) : IsClosed (L s) :=
    ((Θ s₁).symm.toHomeomorph.trans (Θ s).toHomeomorph).isClosedMap _
      (hG₁.isClosed_slice hD hF hμ hε hd hB hx hℓ)
  -- the surfaces of slow clocks
  let T₀ (_ : Unit) : LinearTube (K' 0).frame := (F.short.congr hFK).shrink hρ hρF
  have hvT (s r : ℝ) (i : Unit) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T₀ i).radius) :
      v' s r (T₀ i p) = ![1, 0, 0] ∧ l' s r (T₀ i p) = 1 := by
    have h1 := hv'D s r (T₀ i p) (hρD ⟨p, hp, rfl⟩)
    rw [h1.1, h1.2]
    exact ⟨(hst₁.isAdapted i 0).field_eq p hp, hst₁.length_eq_one i 0 p hp⟩
  have hprod : N.surface (fun _ => x) (fun j => (N.guide j fun _ => x' j).curve) =
      univ ×ˢ N.stillLines x x' := AlignedField.surface_eq_prod fun j s t _ => by
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  have hclock (c : ℝ → ℝ) (hc : IsSlowClock κ' c) :
      IsSteady (K' 0).frame (fun t => v' (c t) (deriv c t)) ∧
      IsSteady (K' 0).frame (fun t => l' (c t) (deriv c t)) ∧
      (∀ t y, v' (c t) (deriv c t) y ⬝ᵥ v' (c t) (deriv c t) y = 1) ∧
      ∀ p : ℝ × M, p.2 ∉ V₁ → (∃ τ, IsMovingSectionAt (K' 0).isFrame u T₀ (fun _ => k)
        {p | p.2 ∈ L (c p.1)} (fun t => v' (c t) (deriv c t)) τ p) ∧
        (p.2 ∈ L (c p.1) → l' (c p.1) (deriv c p.1) p.2 = 1 ∧
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
            (fun q : ℝ × M => l' (c q.1) (deriv c q.1) q.2) p = 0) := by
    have h1 (t : ℝ) := hfill (c t) (hc.mem_Icc t) (deriv c t) (hc.abs_deriv_le t)
    obtain ⟨h2, h3⟩ := hst c hc
    have h4 := hK.isMovingCurve hKG hμ hδ hB' hε' (fun q hq hq' => (hF q hq hq').1) hline
      (hG₁.frame_eq 0) (hprod ▸ hS₁) hf ⟨hζ.1, by linarith [hζ.2]⟩ hfN hZ hΓ hc.contDiff
    refine ⟨h2, h3, fun t => (h1 t).dotProduct_self, fun p hp => ?_⟩
    have h5 : p ∈ N.offAxes := fun i r hr hr1 h =>
      hp (h ▸ hV₁a i r ⟨hr, le_of_not_ge fun h5 => hr1.ne (hk r h5)⟩)
    refine ⟨?_, fun hpL => ExactField.IsFilled.length_eq_one h1 h3.contMDiff hp
      (h4.dotProduct_self p ⟨hpL, h5⟩) (h4.mfderiv_dotProduct_self p ⟨hpL, h5⟩)⟩
    by_cases hpL : p.2 ∈ L (c p.1)
    · refine (h4.isCurveAt p ⟨hpL, h5⟩).exists_isMovingSectionAt hn' hn1' h2.contMDiff
        (fun t => (h1 t).dotProduct_self) (fun t => hΓ.frame_eq _ _) ?_ fun _ t _ h =>
          disjoint_left.1 (hLT (c p.1)) hpL ⟨(t, 0), by simpa using hρ, h.symm⟩
      filter_upwards [continuousAt_snd.eventually (hv.isClosed.isOpen_compl.mem_nhds hp)]
        with q hq _
      exact ⟨_, ((h1 q.1).pos q.2).ne', (h1 q.1).field_eq q.2 hq⟩
    · refine exists_isMovingSectionAt_of_notMem hn' hn1' h2.contMDiff
        (fun t => (h1 t).dotProduct_self) (fun i t p hp => ⟨(hvT _ _ i p hp).1,
          (hst₁.isAdapted i 0).direction_eq p hp⟩) (fun i j h => (h rfl).elim) ?_
      have h6 : p ∉ {p | p.2 ∈ L (c p.1)} ∪ N.offAxesᶜ := fun h => h.elim hpL fun h => h h5
      filter_upwards [h4.isClosed.isOpen_compl.mem_nhds h6] with q hq h7 using hq (.inl h7)
  have hΓD (s r : ℝ) (y : M) (hy : y ∈ V) : (Γ s r).field y = (K' s₁).field y :=
    hΓ.field_eq_of_notMem hZ hDc hΘD hfD s r s₁ fun h => disjoint_left.1 hVD hy h
  have hsurf' (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) : St.HasSurface (fun _ => v' s₁ 0)
      (fun _ => l' s₁ 0) (fun _ : Unit => (F.short.congr hFK).shrink hr (hrρ.trans hρF))
      (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0) V₁ (univ ×ˢ L s₁)
      (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => s' := by
    rw [hv', hl', hL₁]
    exact hsurf r hr hrρ
  have hρ2 : ρ / 2 ≤ ρ := half_le_self hρ.le
  -- the boxes about the rays
  let Q : Set M := ⋃ j, N.handle j '' (spacePoint ''
    {p | p.1.re ∈ Icc (-1 / 2) r₁ ∧ p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16})
  have hrB : r₁ + 2 ≤ B := by
    linarith [H.le_radius (d + 1) (by linarith), H.tubeLength_le_core]
  have hQs (j : Fin g ⊕ Fin g) {p : ℂ × ℝ} (hp : p.1.re ∈ Icc (-1 / 2) r₁)
      (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) : spacePoint p ∈ (N.handle j).source := by
    rw [(N.isScaled j).source_eq, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
      norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
    nlinarith [hp.1, hp.2]
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun j => (((isCompact_setOf_re_mem r₁).image
    isBoundedLinearMap_spacePoint.continuous).image_of_continuousOn
      ((N.handle j).continuousOn.mono (image_subset_iff.2 fun p hp => hQs j hp.1 hp.2))).isClosed
  have hQV : Q ⊆ V := iUnion_subset fun j => image_subset_iff.2 <| image_subset_iff.2 fun p hp =>
    (hbox j p hp.1 hp.2).self_of_nhds.1
  refine ⟨κ', hκ', ρ / 2, half_pos hρ, hρ2.trans hρF, V₁, St, χ, fun y hy s r => ?_, hStc, hStr,
    hStx, hStD, fun i p hp hp' => ((hbox i p hp hp').and ((N.handle i).open_target.mem_nhds
      ((N.handle i).map_source (hQs i hp hp')))).mono fun y ⟨hy, h⟩ =>
        ⟨h, hy.2.1, fun s r => (hΓD s r y hy.1).trans hy.2.2.1, hy.2.2.2.1⟩,
    ⟨W, hW, hStW, hVD.mono hWV hpart, hWx, hWF⟩, hSt1, hSt2, hχ, fun c hc hcs hcκ => ?_⟩
  · rw [hΓD s r y (hStV hy), hStf]
  have hcc : IsSlowClock κ' c := ⟨hc, hcs, fun t => (hcκ t).1, fun t => (hcκ t).2⟩
  obtain ⟨σ, hσ, hσQ⟩ := (hsurf' ρ hρ le_rfl).exists_clock (T := T₀) (O := V) (L := L) (v := v')
    (μ := l') hn' hn1' (ρ := fun _ => ρ / 2) (fun _ => half_pos hρ) (fun _ => hρ2) (fun _ => le_rfl)
    (hsurf' (ρ / 2) (half_pos hρ) hρ2) (d := fun _ => i) (fun _ p hp => hs'T p hp) hκ' hs₁ hV hStV
    hQ hQV (fun _ => hVρ) hLc (fun s y hy => by
      have h1 := disjoint_left.1 hVD hy
      rw [hLD s y h1, hLD s₁ y h1]) (fun s _ => hLT s) hl'c (fun s r y hy => by
      have h1 := disjoint_left.1 hVD hy
      rw [(hv'D s r y h1).1, (hv'D s r y h1).2, hv', hl']
      exact ⟨rfl, rfl⟩) hvT hclock hcc
  have hfill' (t : ℝ) := hfill (c t) (hcκ t).1 (deriv c t) (hcκ t).2
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ := hσ.exists_rest hn' hn1' (hLc (c 0)) fun _ => (hLT (c 0)).mono_right
    (image_mono fun _ hp => lt_of_lt_of_le hp hρ2)
  refine ⟨_, _, σ, hfill', hσ, fun i p hp hp' => ?_, fun h0 t => ?_, fun ς hς s₀ hs₀ => ?_⟩
  · filter_upwards [hbox i p hp hp', eventually_nhdsSet_iff_forall.1 hσQ _ (mem_iUnion.2
      ⟨i, _, ⟨p, ⟨hp, hp'⟩, rfl⟩, rfl⟩)] with y hy h1 hyV t
        using (hσ₀ y _ h1 t).trans (hy.2.2.2.2 hyV)
  · have h1 (t : ℝ) : deriv c t = 0 := by rw [funext h0, deriv_const]
    simp only [h1, h0 t, true_and]
    exact hσ₁ (fun t => by simp only [h1, h0 t, mem_ofPred_eq, implies_true, and_self]) t
  -- the ends
  obtain ⟨τ, rfl⟩ : ∃ τ : ℤˣ, ((τ : ℤ) : ℝ) = ς := by
    rcases hς with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  have h1 : ∀ᶠ t : ℝ in atTop, c ((τ : ℤ) * t) = s₀ ∧ deriv c ((τ : ℤ) * t) = 0 := by
    obtain ⟨b, hb, hb'⟩ := hcc.exists_eq
    obtain ⟨s₂, h1⟩ : ∃ s₂, ∀ᶠ t : ℝ in atTop, c ((τ : ℤ) * t) = s₂ := by
      obtain rfl | rfl := Int.units_eq_one_or τ
      · exact ⟨c b, (eventually_ge_atTop b).mono fun t ht => by simpa using hb' t ht⟩
      · exact ⟨c (-b), (eventually_ge_atTop b).mono fun t ht => by
          simpa using hb (-t) (neg_le_neg ht)⟩
    obtain rfl : s₀ = s₂ := tendsto_nhds_unique hs₀
      (tendsto_const_nhds.congr' (h1.mono fun t ht => ht.symm))
    have h2 : ∀ᶠ t in cocompact ℝ, deriv c t = 0 := by
      rw [← coclosedCompact_eq_cocompact]
      exact hasCompactSupport_iff_eventuallyEq.1 hcs
    refine h1.and ?_
    obtain rfl | rfl := Int.units_eq_one_or τ
    · simpa using h2.filter_mono atTop_le_cocompact
    · simpa using tendsto_neg_atTop_atBot.eventually (h2.filter_mono atBot_le_cocompact)
  have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨t, ht⟩ := h1.exists
    exact ht.1 ▸ (hcκ _).1
  refine hK.exists_isEndSection hD hA hF hμ hε hd hB hx hℓ hG₁ hKG hn' hn1' hFK (hKv s₀ hs₀')
    (hρF := hρ2.trans hρF) hσ (fun y hy => ?_) (fun i y hy => (hStc i y hy).1)
    (fun q hq hq' h => hWF q hq hq' (hStW h)) hfill'
    (h1.mono fun t ht => by rw [ht.1, ht.2, hΓ.eq_static]) (h1.mono fun t ht y => by
      rw [mem_ofPred_eq, ht.1])
  rw [hStf, ← hΓD s₀ 0 y (hStV (.inr hy)), hΓ.eq_static]

end SeibergWitten.HeegaardPlug
