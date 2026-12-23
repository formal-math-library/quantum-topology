/-
The set where nothing moves, for a line that slides.
-/
import Canon.Lemmas.SeibergWitten.FieldTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideOutside
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStillSet
import Canon.Lemmas.SeibergWitten.VortexEnd.TurnedSet

/-!
# The set where nothing moves, for a line that slides

A slide passes a static field with the lines of a generator. The static section of the generator
gives a set where nothing moves, far from the part of the handle where the line slides, and a
surface that rests. We turn both into the field and the frame of the slide.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_stillSet`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates near a ray lie in a ball about its beginning. -/
private theorem IsRayChart.image_subset {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {f : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u f}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ μ l δ : ℝ} (h : IsRayChart Z φ k σ μ l δ)
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) (hl : 1 / 4 ≤ l) (hδ : 0 ≤ δ) :
    Z.toFun '' closure Z.region ⊆ φ '' closedBall 0 (l + δ) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [h.region_eq] at hp
  obtain ⟨h1, h2⟩ := closure_rayBox_subset hp
  refine ⟨_, mem_closedBall_zero_iff.2 (le_of_sq_le_sq ?_ (by linarith)), (h.toFun_eq p).symm⟩
  have h3 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h4 : (σ * p.1) ^ 2 ≤ (μ * l) ^ 2 := sq_le_sq' (by nlinarith [h1.1]) h1.2
  have h5 : p.2.re * p.2.re + p.2.im * p.2.im ≤ (μ * δ) ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_spacePoint_sq, norm_div, norm_real, Real.norm_of_nonneg hμ.le, div_pow, div_pow,
    ← normSq_eq_norm_sq, normSq_apply, ← add_div, div_le_iff₀ (by positivity), mul_pow σ p.2.im, h3]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
  nlinarith [mul_nonneg hδ (by linarith : 0 ≤ l), sq_nonneg μ]

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The ring about the third axis of a handle in which a line slides, a little longer. -/
def Slide.ring (E : Slide) {w d : ℝ} (H : Handle w d) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc (H.radius (E.first - 1 / 2)) (H.radius (E.last + 1 / 2)) ∧
    |p 2| ≤ 1}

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

/-- **The set where nothing moves, and the surface that rests**, for a slide that passes the static
field `G₁` at the place `s₁`. The set `V` does not meet the ring in which the line slides. -/
theorem AlignedField.IsSlide.exists_stillSet
    (hS₁ : IsMovingCurve (fun _ => G₁) N.offAxes (N.surface (fun _ => x) ξ₁))
    {x' : Fin g ⊕ Fin g → ℝ} (hξ₁ : ξ₁ = fun j => (N.guide j fun _ => x' j).curve) {E : Slide}
    {j : Fin g ⊕ Fin g} (hP : ∀ p : ℂ × ℝ, p.1 ≠ 0 → spacePoint p ∈ ball 0 B →
      N.handle j (spacePoint p) ∈ F.page.target)
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K' : ℝ → ExactField o} (hK : N.IsSlide j E Θ K') {s₁ : ℝ}
    (hKG : N.IsStillAt j E K' x x' G₁ s₁) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : direction (K' 0).isFrame u = direction N.isFrame u₀)
    (hFK : ∀ y ∈ F.short.image F.short.radius, ∀ k, (K' 0).frame k y = F.frame k y) {O : Set M}
    (hO : IsOpen O) (hOF : ∀ t, F.short (t, 0) ∈ O) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (hρF : ρ ≤ F.short.radius) (V V₁ W : Set M) (v : M → Fin 3 → ℝ)
      (l : M → ℝ) (s' : M → ℍ[ℝ]) (i : ℤ) (St : StillSet (K' 0).isFrame u (Fin g ⊕ Fin g))
      (χ : Fin g ⊕ Fin g → M → ℝ),
      IsOpen V ∧ Disjoint V (N.handle j '' E.ring H) ∧ V₁ ⊆ V ∧ (K' s₁).IsFilled V₁ v l ∧
      (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ∈ V₁) ∧ St.carrier ∪ St.domain ⊆ V ∧
      St.field = (K' s₁).field ∧
      (∀ j, ∀ y ∈ (St.chart j).toFun '' closure (St.chart j).region,
        y ∈ (N.handle j).target ∧ St.field y = N.field y ∧ ∀ k, (K' 0).frame k y = N.frame k y) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), y ∈ V ∧ G₁.field y = N.field y ∧
          (K' s₁).field y = N.field y ∧
          St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y ∧ (y ∉ V₁ → s' y = s y)) ∧
      IsOpen W ∧ St.carrier ⊆ W ∧ W ⊆ V ∧ (∀ y ∈ N.stillLines x x', y ∈ W →
        ∃ j, ∃ r ∈ Icc 0 (r₀ + l₀ / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = y) ∧
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) ∧
      St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      F.short.image ρ ⊆ O ∧ Disjoint V (F.short.image ρ) ∧
      (∀ y ∈ F.short.image ρ, (K' s₁).field y = ![1, 0, 0]) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < ρ →
        s' (F.short p) = orbitSpinor (exp (2 * π * I * i * p.1 / F.short.period) * p.2 ^ k)) ∧
      ∀ (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ), St.HasSurface (fun _ => v) (fun _ => l)
        (fun _ : Unit => (F.short.congr hFK).shrink hr (hrρ.trans hρF)) (fun _ => k) (fun _ => k)
        (fun _ => k) (fun _ => F.short.rotation 0) V₁ (univ ×ˢ N.stillLines x x') (fun _ _ _ => 0)
        (fun _ _ _ => 0) fun _ => s' := by
  subst hξ₁
  have hl₀' : 0 < l₀ := (mul_pos_iff_of_pos_left hη₀).1 (by linarith)
  have hR := H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)
  have hR1 : H.tubeLength ≤ H.core := H.tubeLength_le_core
  have hR2 : H.core ≤ H.radius 0 := H.le_radius 0 le_rfl
  have hR3 : H.radius 0 < H.radius 1 := H.strictMono_radius one_pos
  have hF : 0 < F.short.radius := F.short.radius_pos
  have hε' : ε ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hE := hK.isFlat
  obtain ⟨κ₀, hκ₀, V, V₀, n, m, hV, hVE, hV₀, hN, hV₀1, hV₀2, hnV⟩ :=
    N.exists_isFilled_disjoint hD hw hd hδ hμ hB hε' hμε hH hG₁.mem_lineDomain j hP
      (t₁ := E.first - 1 / 2) (t₂ := E.last + 1 / 2) (by linarith [hE.one_le])
      (by linarith [hE.le_sub]) (r₀ := r₀) (r₁ := r₀ + l₀ / 2 + 1) (r := r₁ + 1 / 2)
      (r' := r₁ + 1) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hG₁V (y : M) (hy : y ∈ V) : G₁.field y = N.field y :=
    (hG₁.eq_of_mem hV hμ hδ hε' (by linarith) (by linarith) 0 y hy).2.1
  -- the tube
  have hw0 : IsOpen {y | ‖F.winding y‖ < 1 / 2} :=
    isOpen_lt F.contMDiff_winding.continuous.norm continuous_const
  obtain ⟨ρ₁, hρ₁, hVρ, hGρ⟩ := hG₁.exists_field_short hμ (by linarith)
    (fun j x hx => (hH j x hx).1) hFN hκ₀ (V := V)
    fun x hx => hV.lt_norm_winding x (subset_closure hx)
  obtain ⟨ρ₂, hρ₂, hOρ⟩ := F.short.exists_image_subset (hO.inter hw0) fun t => ⟨hOF t, by
    rw [mem_ofPred_eq, (F.winding_eq_zero_iff _).2 ⟨t, rfl⟩, norm_zero]
    positivity⟩
  let ρ := min (min ρ₁ ρ₂) (F.short.radius / 2)
  have hρ : 0 < ρ := lt_min (lt_min hρ₁.1 hρ₂.1) (half_pos hF)
  have hρF : ρ ≤ F.short.radius := (min_le_right _ _).trans (half_le_self hF.le)
  have himage {r r' : ℝ} (h : r ≤ r') : F.short.image r ⊆ F.short.image r' :=
    image_mono fun p hp => lt_of_lt_of_le (show ‖p.2‖ < r from hp) h
  have h1ρ : F.short.image ρ ⊆ F.short.image ρ₁ :=
    himage ((min_le_left _ _).trans (min_le_left _ _))
  have h2ρ : F.short.image ρ ⊆ F.short.image ρ₂ :=
    himage ((min_le_left _ _).trans (min_le_right _ _))
  -- the static section
  obtain ⟨v, l, V₁, V₂, V', s', St, χ, hv, hvn, hV₁, hV₀₁, hV₁₂, hV₂, hV', hs', hs'v, hs's, hs'0,
    hSt, hStv, hStj, hStc, hStx, hStD, -, -, hStr, hStV, hSt1, hSt2, hχ, h1⟩ :=
      hG₁.exists_stillSet hμ hd hB hr₀ hη₀ hl₀ hk hm hr₁ hH₁ hH₂ hδ' hn hn1 hn₀ hx₀ hδ hε hFN huT hs
        hsS hsD hκ₀ hV
      (fun _ _ p _ => notMem_empty p) (fun _ _ _ => notMem_empty _) hV₀ hN hV₀1 hV₀2 hnV
  have h2 (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) :
      s' (F.short p) = orbitSpinor (exp (2 * π * I * i₀ * p.1 / F.short.period) * p.2 ^ k) := by
    rw [(hs's _ fun h => disjoint_right.1 hVρ (h1ρ ⟨p, hp, rfl⟩) (hV' (subset_closure (hV₂
      (hV₁₂ h))))).1, hsT p (lt_of_lt_of_le hp (min_le_right _ _)), F.short_period, ofReal_one,
      div_one]
  obtain ⟨i₁, hi₁⟩ := F.short_rotation
  obtain ⟨c₀, hc₀, hl0⟩ := isCompact_univ.exists_forall_le'
    hv.contMDiff_length.continuous.continuousOn fun x _ => hv.pos x
  have hsurf (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) : St.HasSurface (fun _ => v) (fun _ => l)
      (fun _ : Unit => (F.short.congr hFN).shrink hr (hrρ.trans hρF)) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) V₂ (univ ×ˢ N.stillLines x x') (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => s' := by
    have h3 := isSurfaceSection_const
      (T := fun _ : Unit => (F.short.congr hFN).shrink hr (hrρ.trans hρF))
      (k := fun _ => k) (ν := fun _ => F.short.rotation 0) (V := V₁)
      (Z := N.stillLines x x') hn hv.contMDiff_unit hv.dotProduct_self
      hs' hs'v (fun y hy => isMovingSectionAt_shrink (hs's y hy).2 _ _) hs'0
      (fun y hy i t _ =>
        hG₁.ne_short_of_mem_surface hD.lt hD.irrational hμ hd (by linarith) hε.1 hy t)
      (fun i => ⟨i₀, fun p hp => h2 p (lt_of_lt_of_le hp hrρ)⟩)
      fun i hi t => ⟨(hi₁ t).trans (hi₁ 0).symm, F.short_shear t⟩
    exact h1 h3 (G := fun _ => G₁) (l := fun _ => l) (fun _ _ _ => rfl) (fun _ => hv)
      (fun _ => hvn) (.const N.isFrame hv.contMDiff_length) ⟨c₀, hc₀, fun _ y => hl0 y trivial⟩
      (fun p hp => hS₁.dotProduct_self_const ⟨hp.1.2, hp.2⟩)
      (hVρ.mono_right ((himage hrρ).trans h1ρ)) fun t y hy => hGρ t y (h1ρ (himage hrρ hy))
  -- the turn
  let U := interior {y | (K' s₁).field y = G₁.field y ∧ ∀ k, (K' 0).frame k y = N.frame k y}
  have hcU : N.calm x x' j ⊆ U := subset_interior_iff_mem_nhdsSet.2 hKG.eventually_eq
  obtain ⟨r, l', hr, hl', hrl⟩ := SeibergWitten.exists_turn G₁.contMDiff (K' s₁).contMDiff (U := U)
    isOpen_interior (fun y hy => (interior_subset hy).1) fun y hy t ht h => by
      obtain ⟨i, rfl⟩ := hG₁.exists_handle_eq (by linarith) 0 (hKG.eq_zero y t ht h)
      exact hy (hcU (.inl (.inl (.inr ⟨i, 0, ⟨le_rfl, by linarith⟩, by rw [spacePoint_zero]⟩))))
  have hUr (y : M) (hy : y ∈ U) : (∀ k, (K' 0).frame k y = N.frame k y) ∧ r y = 1 ∧ l' y = 1 :=
    ⟨(interior_subset hy).2, (hrl y).2.2.2 (interior_subset hy).1⟩
  have hρU (y : M) (hy : y ∈ F.short.image ρ) : y ∈ U :=
    hcU (.inr fun h => (hH j y h).1.not_gt (hOρ (h2ρ hy)).2)
  have hchart (i : Fin g ⊕ Fin g) : (St.chart i).toFun '' closure (St.chart i).region ⊆ U := by
    refine fun y hy => hcU ?_
    obtain rfl | hij := eq_or_ne i j
    · exact .inl (.inr (image_mono (closedBall_subset_closedBall (by linarith))
        ((hStc i).image_subset (zeroSign_eq i) hμ (by linarith) (by norm_num) hy)))
    · exact .inr fun h => disjoint_left.1 (N.disjoint hij) (.inl (hStj i hy)) (.inl h)
  have hbox (i : Fin g ⊕ Fin g) (p : ℂ × ℝ) (hp : p.1.re ∈ Icc (-1 / 2) r₁)
      (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) : N.handle i (spacePoint p) ∈ V ∩ U := by
    have h3 : spacePoint p ∈ closedBall 0 (H.radius 0) := by
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq,
        ← normSq_eq_norm_sq, normSq_apply]
      nlinarith [hp.1, hp.2]
    refine ⟨hV.box_mem i p ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩,
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2]) (by norm_num),
      abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1.im]) (by norm_num)⟩, hcU ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · exact .inl (.inr ⟨_, h3, rfl⟩)
    · exact .inr fun h => disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source
        ((N.isScaled i).source_eq ▸ closedBall_subset_ball (by linarith) h3))) (.inl h)
  have hpart : E.part H ⊆ E.ring H := fun p hp => ⟨Icc_subset_Icc
    (H.strictMono_radius.monotone (by linarith)) (H.strictMono_radius.monotone (by linarith)) hp.1,
    hp.2⟩
  have hVK (y : M) (hy : y ∈ V) : ∀ k, (K' 0).frame k y = N.frame k y :=
    (hK.eq_of_notMem y fun h => disjoint_left.1 hVE hy (image_mono hpart h)).2
  have hStd : St.domain ⊆ V := subset_union_right.trans hStV
  have hSti (i : Fin g ⊕ Fin g) : (St.chart i).toFun '' closure (St.chart i).region ⊆ V :=
    (subset_union_of_subset_right (subset_iUnion
      (fun i => (St.chart i).toFun '' closure (St.chart i).region) i) _).trans hStd
  have ht : St.IsTurn (K' 0).isFrame u (K' s₁).field r l' :=
    { direction_eq := hu
      contMDiff_field := (K' s₁).contMDiff
      contMDiff_turn := hr
      contMDiff_factor := hl'
      norm_eq_one := fun y => (hrl y).1
      pos := fun y => (hrl y).2.1
      eventually_eq := mem_of_superset (hV.isOpen.mem_nhdsSet.2 hStd) fun y hy =>
        ⟨hVK y hy, by rw [hSt, ← hG₁V y hy]; exact (hrl y).2.2.1⟩
      eventually_eq_one := fun i => mem_of_superset ((hV.isOpen.inter isOpen_interior).mem_nhdsSet.2
        (subset_inter (hSti i) (hchart i))) fun y hy =>
          ⟨by rw [hSt, ← hG₁V y hy.1]; exact (interior_subset hy.2).1, (hUr y hy.2).2⟩ }
  -- the unit field
  have hrr (y : M) : star (r y) * r y = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, (hrl y).1, one_mul,
      Quaternion.coe_one]
  have hrr' (y : M) : r y * star (r y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, (hrl y).1, one_mul,
      Quaternion.coe_one]
  let v' (y : M) : Fin 3 → ℝ := conjVec (star (r y)) (v y)
  have hv'r (y : M) : imQ (v' y) * r y = r y * imQ (v y) := by
    rw [imQ_conjVec, star_star, mul_assoc, hrr, mul_one]
  have hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' := fun y => by
    have h3 := contMDiff_star_quaternion hr
    exact (imVecCLM.contMDiff _).comp y (contMDiffAt_mul (contMDiffAt_mul
      (contMDiff_star_quaternion h3 y) (imQCLM.contMDiff.comp hv.contMDiff_unit y)) (h3 y))
  obtain ⟨V₃, hV₃, hV₂₃, hV₃St⟩ := normal_exists_closure_subset (hsurf ρ hρ le_rfl).isClosed
    isOpen_interior (hsurf ρ hρ le_rfl).subset_interior
  have hfill : (K' s₁).IsFilled (closure V₃) v' fun y => l' y * l y :=
    { isClosed := isClosed_closure
      contMDiff_unit := hv'
      contMDiff_length := hl'.mul hv.contMDiff_length
      dotProduct_self := fun y => by
        rw [conjVec_dotProduct_conjVec, hv.dotProduct_self, Quaternion.normSq_star,
          Quaternion.normSq_eq_norm_mul_self, (hrl y).1]
        norm_num
      pos := fun y => mul_pos (hrl y).2.1 (hv.pos y)
      field_eq := fun y hy => by
        have h3 := congrArg (fun q => imVec (q * star (r y))) (hrl y).2.2.1
        beta_reduce at h3
        rw [mul_assoc, hrr', mul_one, imVec_imQ, hv.field_eq y fun h =>
          hy (subset_closure (hV₂₃ (hV₁₂ (hV₀₁ h)))), imQ_smul, mul_smul_comm, smul_smul,
          smul_mul_assoc, imVec_smul] at h3
        rw [h3]
        change _ = _ • imVec (star (star (r y)) * _ * _)
        rw [star_star] }
  obtain ⟨W, hW, hStW, hWx, hWF⟩ := hG₁.exists_isOpen hV hμ hδ hε' (by linarith) (by linarith)
    (r₁ := r₀ + l₀ / 2 + 3 / 2) (by linarith) (subset_union_left.trans hStV)
    fun j r hr => hStr j r ⟨by linarith [hr.1], hr.2⟩
  refine ⟨ρ, hρ, hρF, V, closure V₃, W ∩ V, v', fun y => l' y * l y, fun y => r y * s' y, i₀,
    St.turned ht, χ, hV.isOpen, hVE, ?_, hfill, ?_, hStV, rfl, ?_, ?_, hStx, ⟨hStD.1, hStD.2⟩,
    fun i p hp hp' => ?_, hW.inter hV.isOpen, ?_, inter_subset_right, ?_, ?_, hSt1.turned ht,
    hSt2.turned ht, hχ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hV₃St.trans (interior_subset.trans (subset_union_left.trans hStV))
  · exact fun i t ht =>
      subset_closure (hV₂₃ (hV₁₂ (hV₀₁ (interior_subset (hV₀1 i t ht)))))
  · exact fun i y hy => ⟨hStj i hy, (interior_subset (hchart i hy)).1.trans (hG₁V y (hSti i hy)),
      (hUr y (hchart i hy)).1⟩
  · exact fun i => ⟨(hStc i).rate_eq, (hStc i).length_eq, (hStc i).toFun_eq, (hStc i).region_eq⟩
  · filter_upwards [(hV.isOpen.inter isOpen_interior).mem_nhds (hbox i p hp hp')] with y hy
    obtain ⟨-, h3, h4⟩ := hUr y hy.2
    refine ⟨hy.1, hG₁V y hy.1, (interior_subset hy.2).1.trans (hG₁V y hy.1), ?_, fun h5 => ?_⟩
    · rw [← hStv, StillSet.turned]
      simp [h3, h4]
    · rw [h3, one_mul, (hs's y fun h => h5 (subset_closure (hV₂₃ (hV₁₂ h)))).1]
  · exact subset_inter hStW (subset_union_left.trans hStV)
  · exact fun y hy hyW => hWx (0, y) hy hyW.1
  · exact fun x hx hx' h => hWF x hx hx' h.1
  · exact fun y hy => (hOρ (h2ρ hy)).1
  · exact hVρ.mono_right h1ρ
  · exact fun y hy => (interior_subset (hρU y hy)).1.trans (hGρ 0 y (h1ρ hy))
  · intro p hp
    beta_reduce
    rw [(hUr _ (hρU _ ⟨p, hp, rfl⟩)).2.1, one_mul, h2 p hp]
  · intro t ht0 htρ
    have h3 := hsurf t ht0 htρ
    refine h3.turned ht hn hv' hv'r isOpen_interior hUr (fun y hy hy0 => ?_)
      (fun _ y hy => hρU y (himage htρ hy))
      (fun _ => ⟨i₀, fun p hp => h2 p (lt_of_lt_of_le hp htρ)⟩)
      isClosed_closure (hV₂₃.trans (interior_maximal subset_closure hV₃)) hV₃St
    obtain h4 | ⟨i, t, -, h4⟩ :=
      (h3.isMovingSectionAt (0, y) hy).eventually_eq_zero_iff.self_of_nhds.1 hy0
    · exact hcU (.inl (.inl h4.2))
    · exact hρU y ⟨(t, 0), by simpa using hρ, h4.symm⟩

end SeibergWitten.HeegaardPlug
