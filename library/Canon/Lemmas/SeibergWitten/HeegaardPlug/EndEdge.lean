/-
Charts of the surface of a holomorphic disc behind the edges of a page, in the coordinate of the
strip.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallChange
import Canon.Lemmas.SeibergWitten.DiscSurface.WallParts
import Canon.Lemmas.SeibergWitten.DiscSurface.WallUnion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame

/-!
# Charts behind the edges in the coordinate of the strip

The surface of a holomorphic disc has charts behind both edges of the pages. At the ends of the disc
they are parts of one chart. We give them in its coordinate.

## Main definition

* `SeibergWitten.HeegaardPlug.EdgeAxis.IsCommon`: the charts of all discs have the same functions on
  the axis of a handle.

## Main result

* `SeibergWitten.HeegaardPlug.exists_endEdge`: **charts behind the edges**.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- The change from the coordinate of the strip to that behind an edge. -/
private theorem exists_edgeScale {ε μ σ : ℝ} (hμ : 0 < μ) (hμε : μ ≤ ε)
    (hε : ε ≤ 1 / 4) : ∃ l ∈ Icc (1 / 2 : ℝ) 1, l * (1 - 2 * ε + 2 * μ) = 1 - 2 * ε ∧ ∀ z : ℂ,
      let c₂ : ℝ := 1 - 2 * ε + 2 * μ
      ((l * (1 + σ) / 2 : ℝ) : ℂ) + l * reSign (-σ) z = l * edgeCoord σ z ∧
      edgeCoord σ (((1 - 2 * ε : ℝ) * z + μ) / c₂) = l * edgeCoord σ z + μ / c₂ := by
  have hc : 0 < 1 - 2 * ε + 2 * μ := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = μ / (1 - 2 * ε + 2 * μ) := ⟨_, rfl⟩
  have hn' : n * (1 - 2 * ε + 2 * μ) = μ := by rw [hn, div_mul_cancel₀ _ hc.ne']
  have hc₂ : ((1 - 2 * ε + 2 * μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  refine ⟨1 - 2 * n, ⟨by nlinarith, by nlinarith⟩, by linear_combination -2 * hn', fun z => ?_⟩
  intro c₂
  constructor
  · apply Complex.ext
    · simp [reSign_apply, edgeCoord]
      ring
    · simp [reSign_apply, edgeCoord]
  · have h1 : ((1 - 2 * ε : ℝ) * z + μ) / c₂ = (1 - 2 * n : ℝ) * z + n := by
      rw [div_eq_iff hc₂]
      have h2 : ((n * (1 - 2 * ε + 2 * μ) : ℝ) : ℂ) = μ := congrArg _ hn'
      push_cast at h2 ⊢
      linear_combination (2 * z - 1) * h2
    rw [h1, ← ofReal_div, ← hn]
    apply Complex.ext
    · simp [edgeCoord]
      ring
    · simp [edgeCoord]

/-- The part behind an edge in both scales. -/
private theorem mul_mem_edge {l μ ℓ x₁ x : ℝ} (hl : l ∈ Icc (1 / 2) 1) (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hx : x ∈ Ioo (x₁ / l - 8 * μ) (ℓ / 2)) : l * x ∈ Ioo (x₁ - 8 * μ) (ℓ / 2) := by
  have hl0 : 0 < l := by linarith [hl.1]
  have h1 : l * (x₁ / l - 8 * μ) = x₁ - l * (8 * μ) := by field_simp
  constructor <;> nlinarith [hx.1, hx.2, hl.2]

/-- The coefficients of the wall in both scales. -/
theorem edgeMass_mul (l c d μ D : ℝ) (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ)
    (U : ℝ × ℂ × ℝ → ℂ × ℝ) (z : ℂ) : edgeTime c (l * z) = edgeTime (l * c) z ∧
      l * edgeMass c d μ D ν ξ U (l * z) = edgeMass (l * c) d μ D ν ξ U z ∧
      l * edgeShear c ν ξ (l * z) = edgeShear (l * c) ν ξ z := by
  have h1 (z : ℂ) : edgeTime c (l * z) = edgeTime (l * c) z := by
    simp only [edgeTime, re_ofReal_mul, im_ofReal_mul]
    exact Prod.ext (by ring) (by ring)
  have h2 : fderiv ℝ (fun z => (guideField ξ U (edgeTime (l * c) z)).2) z 1 =
      l * fderiv ℝ (fun z => (guideField ξ U (edgeTime c z)).2) (l * z) 1 := by
    simp only [← h1, ← real_smul]
    rw [fderiv_comp_smul (f := fun z => (guideField ξ U (edgeTime c z)).2)]
    rfl
  refine ⟨h1 z, ?_, ?_⟩
  · simp only [edgeMass, h2, h1]
    ring
  · simp only [edgeShear, h1]
    ring

/-- The operator behind an edge in the coordinate of the strip. -/
private theorem edgeOperator {K K' κ ℓ μ σ l κ' : ℝ} {p₁ p₂ u : ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} {J : Set ℝ}
    (h : ∀ (J : Set ℝ) (κ' : ℝ), (∀ x ∈ J, K * Real.exp (-κ / 2 * |x|) ≤ κ') →
      IsWallOperator K κ' (ℓ / 2) (2 * μ) σ 1 (-1) {z | z.im ∈ J ∧ z.re < ℓ / 2} B m c A A' C)
    (hσ : σ = -1 ∧ u * p₁ = conj u ∨ σ = 1 ∧ u * p₂ = conj u) (hK : 1 ≤ K) (hK' : 2 * K ≤ K')
    (hκ : 0 < κ) (hℓ : ℓ ∈ Ioc 0 1) (hμ : 0 < μ) (hl : l ∈ Icc (1 / 2) 1) (hu : u ≠ 0)
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hJ : IsOpen J) (hκ' : 0 ≤ κ')
    (hJκ : ∀ x ∈ J, K' * Real.exp (-κ / 4 * |x|) ≤ κ') :
    let W (z : ℂ) : ℂ := (l * (1 + σ) / 2 : ℝ) + l * reSign (-σ) z
    let n (u : ℂ) : ℂ →L[ℝ] ℂ := .mul ℝ ℂ u
    IsWallOperator K' κ' 1 (4 * μ) (-1) p₁ p₂ {z | z.im ∈ J ∧ (edgeCoord σ z).re < ℓ / 4}
      {x | l * (1 + σ) / 2 + l * (-σ * x) ∈ B} (fun z => l * m (W z)) (fun z => -σ * l * c (W z))
      (fun z => n u⁻¹ ∘L A (W z) ∘L n u) (fun z => -σ • A' (W z))
      fun z => (-σ * l) • n u⁻¹ ∘L C (W z) ∘L n u := by
  intro W n
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> norm_num [h.1]
  have hl0 : 0 < l := by linarith [hl.1]
  have h6 : ∀ x ∈ {x | x / l ∈ J}, K * Real.exp (-κ / 2 * |x|) ≤ κ' := fun x hx => by
    refine le_trans ?_ (hJκ _ hx)
    have h7 : |x / l| ≤ 2 * |x| := by
      rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
      nlinarith [abs_nonneg x, hl.1]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (by linarith)
  have h2 := (h {x | x / l ∈ J} κ' h6).mono (K' := K' / 2) subset_rfl (by linarith) (by positivity)
    le_rfl fun z hz => ⟨hz.2.le, hκ'⟩
  have h3 : IsOpen {z : ℂ | z.im ∈ {x | x / l ∈ J} ∧ z.re < ℓ / 2} :=
    (hJ.preimage (continuous_im.div_const l)).inter (isOpen_lt continuous_re continuous_const)
  have h5 (z : ℂ) (hz : z.im ∈ J ∧ (edgeCoord σ z).re < ℓ / 4) :
      ((l * (1 + σ) / 2 : ℝ) : ℂ) + l * reSign (-σ) z ∈
        {z : ℂ | z.im ∈ {x | x / l ∈ J} ∧ z.re < ℓ / 2} ∧
      (z.re ∈ Icc 0 1 → l * (1 + σ) / 2 + l * (-σ * z.re) ∈ Icc 0 (ℓ / 2)) ∧
      (z.re ∉ Icc 0 1 → l * (1 + σ) / 2 + l * (-σ * z.re) < 0) ∧
      (z.re < 0 → -σ = 1 ∧ u * p₁ = conj u) ∧ (1 < z.re → -σ = -1 ∧ u * p₂ = conj u) := by
    obtain ⟨x, hx⟩ : ∃ x, x = (edgeCoord σ z).re := ⟨_, rfl⟩
    have hx' : l * (1 + σ) / 2 + l * (-σ * z.re) = l * x := by rw [hx, edgeCoord]; ring
    have hxℓ : x < ℓ / 4 := hx ▸ hz.2
    have hlx : l * x < ℓ / 2 := by
      rcases le_total x 0 with h | h
      · nlinarith [hℓ.1]
      · nlinarith [hl.2]
    have hℓ1 := hℓ.2
    rw [hx']
    refine ⟨⟨?_, ?_⟩, fun h0 => ⟨mul_nonneg hl0.le ?_, hlx.le⟩,
      fun h0 => mul_neg_of_pos_of_neg hl0 ?_, fun h0 => ?_, fun h0 => ?_⟩
    · change (((l * (1 + σ) / 2 : ℝ) : ℂ) + l * reSign (-σ) z).im / l ∈ J
      have h5 : (((l * (1 + σ) / 2 : ℝ) : ℂ) + l * reSign (-σ) z).im = l * z.im := by
        simp [reSign_apply]
      rw [h5, mul_div_cancel_left₀ _ hl0.ne']
      exact hz.1
    · have h5 : (((l * (1 + σ) / 2 : ℝ) : ℂ) + l * reSign (-σ) z).re = l * x := by
        rw [← hx', add_re, ofReal_re, re_ofReal_mul, reSign_apply]
      rwa [h5]
    all_goals rw [edgeCoord] at hx
    all_goals obtain ⟨rfl, hp⟩ | ⟨rfl, hp⟩ := hσ
    · linarith [h0.1]
    · linarith [h0.2]
    · by_contra h5
      exact h0 ⟨by linarith, by linarith⟩
    · by_contra h5
      exact h0 ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, hp⟩
    · linarith
    · linarith
    · exact ⟨by norm_num, hp⟩
  have h4 := h2.affine (τ := -σ) (t := l * (1 + σ) / 2) (l := l) (p := p₁) (q := p₂) h3
    (by linarith) hκ' (by positivity) (by rw [neg_sq, hσ2]) hl hu hp₁ hp₂
    (V' := {z | z.im ∈ J ∧ (edgeCoord σ z).re < ℓ / 4}) h5
  have i1 : 2 * (K' / 2) = K' := by ring
  have i2 : 2 * (2 * μ) = 4 * μ := by ring
  have i3 : -σ * σ = -1 := by linear_combination -hσ2
  rw [i1, i2, i3] at h4
  exact h4

/-- Behind the edge of a page at the handle `j` the surfaces of all discs have charts in the
coordinate of the strip. On the axis of the handle the points, the frames and the walls are those of
`Γ`, and on the ray of the handle they are explicit. -/
structure EdgeAxis.IsCommon (o : Manifold.Orientation (𝓡 3) M) (ι : S → M)
    (a b : Fin g → Circle → S) (c : OpenPartialHomeomorph S ℂ) (T L : ℝ) (H : Handle w d)
    (a₀ a₁ b₁ : ℝ) (j : Fin g ⊕ Fin g) (Γ : EdgeAxis w d) : Prop
    extends EdgeAxis.IsAxis H a₁ b₁ j Γ where
  exists_chart :
    ∀ {K κ ℓ δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {q : ℂ → SymmetricProductSpace S g} {X : ℂ → ℂ} {u p₁ p₂ : ℂ}, 1 ≤ K → 0 < κ → 0 < ℓ →
    ℓ ≤ 1 → ℓ ≤ δ → (∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) → IsSqueeze w δ (P j) (ν j) →
    ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ} → (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) →
    (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩)) → u ≠ 0 →
    ‖p₁‖ = 1 → ‖p₂‖ = 1 →
    (zeroSign j = -1 ∧ u * p₁ = conj u ∨ zeroSign j = 1 ∧ u * p₂ = conj u) →
    ∃ K' α₀ : ℝ, 1 ≤ K' ∧ ∃ μ₀ > 0, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H' : Handle w d} {ε μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
      {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
      {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : ℝ → M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ → μ ≤ ε →
      ε ≤ 1 / 4 → H.IsRaised H' a₁ b₁ → H.radius (d + 1) + 1 ≤ B →
      N.IsGuided K κ ℓ η q G ξ V →
      (∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
      (∀ t y, v t y ⬝ᵥ v t y = 1) →
      (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
        ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) →
      let c₁ : ℝ := 1 - 2 * ε
      let e := edgeCoord (zeroSign j)
      ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Set ℝ) (m c' : ℂ → ℝ)
        (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (y₀ y₁ : ℝ),
        IsSurfaceChart N.isFrame v K' {z | (e z).re ∈ Ioo (y₁ - 8 * μ) (ℓ / 2)} F₁ E A₁ A₁' Q ∧
        (∀ (J : Set ℝ) (K₀ κ' : ℝ), IsOpen J → K' ≤ K₀ → 0 ≤ κ' →
          (∀ x ∈ J, K₀ * Real.exp (-κ / 4 * |x|) ≤ κ') →
          IsWallOperator K₀ κ' 1 (4 * μ) (-1) p₁ p₂ {z | z.im ∈ J ∧ (e z).re < ℓ / 4} B₁ m c'
            A₁ A₁' Q) ∧
        (∀ α : ℝ, 0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, H'.rate t →
          ∀ {V' : Set ℂ} {B' : Set ℝ} {m' : ℂ → ℝ}, (∀ x ∈ B', x < 0 → (e x).re ∈ B₁) →
            (∀ z ∈ V', ∀ x : ℝ, x ≤ 0 → m' (x + z.im * I) = m (e (x + z.im * I))) →
            IsBarrier α (4 * μ) V' B' m' y₀ y₁) ∧
        -- in the page
        (∀ z : ℂ, (e z).re ∈ Ico 0 (ℓ / 2) →
          F₁ z = F.pageMap (ε + c₁ * z, P j (X (e ((c₁ * z + μ) / (c₁ + 2 * μ : ℝ)))))) ∧
        (∀ {y₀ : S} {O : Set ℂ} {f k : ℂ → ℂ}, IsOpen O →
          (∀ ζ ∈ O, let φ := chartAt ℂ y₀
            (e ζ).re ∈ Ioo 0 ℓ ∧ P j (X (e ζ)) ∈ φ.source ∧ φ (P j (X (e ζ))) = f ζ ∧
            DifferentiableAt ℂ f ζ ∧ DifferentiableAt ℝ k ζ ∧ k ζ ≠ 0 ∧ ∀ y : ℂ,
              fderiv ℝ (fun z => φ (P j z)) (X (e ζ)) (collarFrame (ν j) (X (e ζ)) (u * y)) =
                k ζ * y) →
          ∀ z : ℂ, (e z).re ∈ Ioo 0 (ℓ / 2) → let ζ := (c₁ * z + μ) / (c₁ + 2 * μ : ℝ)
            ζ ∈ O → MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
              (F.pageChart ε (chartAt ℂ y₀)) (z, f ζ) →
            Q z = (c₁ / (c₁ + 2 * μ)) • .mul ℝ ℂ ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) ∧
            ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ y₀))
              (z, f ζ) ((0 : ℂ), k ζ * y) = tangentVector N.frame (F₁ z) (E z y)) ∧
        -- the points behind the edge
        (∀ s : ℝ, ∀ t ∈ Ico 0 (N.delay j), y₀ < -t / c₁ ∧
          F₁ (e ((-t + s * I) / c₁)) = (s, N.line j (ξ j (s, t), t))) ∧
        (∀ s : ℝ, ∀ r ∈ Icc a₁ (H.radius 0), ∃ x ∈ Icc y₁ 0, (b₁ < r → y₀ < x) ∧
          F₁ (e (x + s / c₁ * I)) = (s, N.handle j (spacePoint (r, 0)))) ∧
        (∀ z : ℂ, (e z).re ∈ Ioo (y₁ - 8 * μ) 0 → (F₁ z).2 ∈
          (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Ioc a₀ (H.radius 0) ∪
            N.line j '' lineDomain δ μ 0 (N.delay j)) ∧
        (∀ z : ℂ, (e z).re ∈ Ioo (y₁ - 8 * μ) (ℓ / 2) → (F₁ z).1 = c₁ * z.im ∧
          F₁ z ∈ N.surface q ξ ∧ ∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧
        -- on the lines
        (∀ z : ℂ, (e z).re ∈ Ioo (-N.delay j / c₁) (ℓ / 2) → let q := edgeTime c₁ (e z)
          let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
            else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
          F₁ z = (q.1, N.line j (ξ j q, q.2)) ∧
          m z = edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁ (e z) ∧
          c' z = -zeroSign j * edgeShear c₁ (N.turn j) (ξ j) (e z) ∧ ∀ y : ℂ,
            tangentVector N.frame (F₁ z) (E z y) =
              ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (ξ j q, q.2)
                (guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ q (u * y), (0 : ℝ))) :
                  ℝ × EuclideanSpace ℝ (Fin 3))) ∧
        -- on the axis
        y₀ < -N.delay j / c₁ ∧ -(N.delay j + K' * μ) ≤ c₁ * (y₁ - 8 * μ) ∧
        Γ.point ((N.delay j + c₁ * y₀) / μ) = b₁ ∧
        Γ.point ((N.delay j + c₁ * y₁) / μ) = a₁ ∧
        ∀ z : ℂ, (e z).re ∈ Ioc (y₁ - 8 * μ) (-N.delay j / c₁) →
          let τ := (N.delay j + c₁ * (e z).re) / μ
          F₁ z = (c₁ * z.im, N.handle j (spacePoint (Γ.point τ, 0))) ∧ m z = c₁ / μ * Γ.mass H' τ ∧
          c' z = -zeroSign j * (c₁ / μ * Γ.shear H' τ) ∧ ∀ y : ℂ, A₁ z y = I * y ∧ A₁' z y = -y ∧
            Q z y = c' z * (y - u⁻¹ * conj (u * y)) + zeroSign j * m z * I * (u⁻¹ * conj (u * y)) ∧
            tangentVector N.frame (F₁ z) (E z y) = let y' := Γ.frame H' τ ((μ⁻¹ : ℝ) * (u * y))
              ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint (Γ.point τ, 0))
                (spacePoint (y'.re * I, y'.im))) : ℝ × EuclideanSpace ℝ (Fin 3))

/-- **Charts behind the edges of a page** in the coordinate of the strip. On the axes of the handles
they are the same for all discs, and the points of the axes are the same for all handles. -/
theorem exists_endEdge [T2Space M] {a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    (hH : ∀ t ≥ a₀, H.speed t = 1) (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) :
    ∃ Γ : Fin g ⊕ Fin g → EdgeAxis w d, (∀ i j, (Γ i).point = (Γ j).point) ∧
      ∀ j, (Γ j).IsCommon o ι a b c T L H a₀ a₁ b₁ j := by
  obtain ⟨Γ, hΓ, key⟩ := exists_edgeChart (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T)
    (L := L) hw hd H ha₀ ha₁ hab hb₁ hH hH1
  refine ⟨Γ, hΓ, fun j => ⟨(key j).1, fun {K κ ℓ δ P ν q X u p₁ p₂} hK hκ hℓ hℓ1 hℓδ hP hν hX hXK
    hXq hu hp₁ hp₂ hup => ?_⟩⟩
  obtain ⟨K₁, α₀, N₀, G₀, J₀, hK₁, hS, hN₀, hG₀, μ₁, hμ₁, h27⟩ :=
    (key j).2 hK hκ hℓ hℓ1 hℓδ hP hν hX hXK hXq
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = zeroSign j := ⟨_, rfl⟩
  have hσ2 : σ ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [hσ, h]
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = max 2 (max ‖u‖ ‖u‖⁻¹) := ⟨_, rfl⟩
  have hK₂2 : 2 ≤ K₂ := hK₂ ▸ le_max_left _ _
  have hK₂u : ‖u‖ ≤ K₂ ∧ ‖u‖⁻¹ ≤ K₂ := hK₂ ▸ max_le_iff.1 (le_max_right _ _)
  have hG₀' (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : (z, 0) ∈ N₀ ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (X z) ∧ G₀ (z, 0) = (edgeCoord σ z, P j (X z)) ∧
      ∀ y : ℂ, (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0)
        ((0 : ℂ), y)) = (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (X z) (collarFrame (ν j) (X z) y)) := by
    obtain ⟨h1, h2⟩ := hG₀ z hz
    refine ⟨(hN₀ z).2 hz, (hP _ ?_).1.mdifferentiableAt (by simp), hσ ▸ h1, fun y => (h2 y).2.2⟩
    linarith [(hXK z hz).1]
  refine ⟨K₂ * K₁, α₀, by nlinarith, min μ₁ (ℓ / 16), by positivity, ?_⟩
  intro thin F A H' ε μ B η N G ξ V v hμ hμ₀ hμε hε hH' hB hN hξ hv1 hGv c₁ e
  obtain ⟨F₁, E, B₁, m, c', A₁, A₁', Q, x₀, x₁, hF₁, hW, hα, hpage, hline, haxis, hback, hall, hln,
    hx₀D, hx₁D, hx₀, hx₁, hax⟩ := h27 hμ (hμ₀.trans (min_le_left _ _)) hμε hε hH' hB hN hξ hv1 hGv
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 1 - 2 * ε + 2 * μ := ⟨_, rfl⟩
  obtain ⟨l, hl, hlc, hle⟩ := exists_edgeScale (σ := σ) hμ hμε hε
  have hl0 : 0 < l := one_half_pos.trans_le hl.1
  have hlC : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0.ne'
  have hlc' : c₁ = l * c₂ := hc₂ ▸ hlc.symm
  have hc₁ : c₁ = 1 - 2 * ε := rfl
  rw [← hc₂] at hlc hle hpage hline haxis hall hln hx₀D hx₁D hx₀ hx₁ hax
  have hc₂0 : 0 < c₂ := by linarith only [hε, hμ, hc₂]
  let t : ℝ := l * (1 + σ) / 2
  let W (z : ℂ) : ℂ := t + l * reSign (-σ) z
  have he (z : ℂ) : e z = edgeCoord σ z := by rw [hσ]
  have hWe (z : ℂ) : W z = l * e z := he z ▸ (hle z).1
  have hee (z : ℂ) : e (e z) = z := by rw [he, he, edgeCoord_edgeCoord hσ2]
  have hec : Continuous e := continuous_iff_continuousAt.2 fun z =>
    (hasFDerivAt_edgeCoord _ z).continuousAt
  have hWI (z : ℂ) (hz : (e z).re ∈ Ioo (x₁ / l - 8 * μ) (ℓ / 2)) :
      (W z).re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2) := by
    rw [hWe, re_ofReal_mul]
    exact mul_mem_edge hl hμ hℓ hz
  refine ⟨fun z => F₁ (W z), fun z => E (W z) ∘L .mul ℝ ℂ u, {x | t + l * (-σ * x) ∈ B₁},
    fun z => l * m (W z), fun z => -σ * l * c' (W z),
    fun z => .mul ℝ ℂ u⁻¹ ∘L A₁ (W z) ∘L .mul ℝ ℂ u, fun z => -σ • A₁' (W z),
    fun z => (-σ * l) • .mul ℝ ℂ u⁻¹ ∘L Q (W z) ∘L .mul ℝ ℂ u, x₀ / l, x₁ / l, ?_,
    fun J K₀ κ' hJ hK₀ hκ' hJκ => ?_, fun α h0 hα' V' B' m' hB' hm' => ?_,
    fun z hz => ?_, fun {y₀ O f k} hO hfk z hz hζ hd => ?_, fun s t ht => ?_, fun s r hr => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · have h1 : l ≤ K₂ ∧ l⁻¹ ≤ K₂ := ⟨hl.2.trans (one_le_two.trans hK₂2),
      (inv_le_of_inv_le₀ two_pos (by simpa using hl.1)).trans hK₂2⟩
    exact (hF₁.affine (τ := -σ) (l := l) (k := K₂) (by rw [neg_sq, hσ2]) hl0 t hu
      (zero_le_one.trans hK₁) h1 hK₂u).mono (isOpen_Ioo.preimage (continuous_re.comp hec)) hWI
      le_rfl
  · have h1 := edgeOperator (hσ ▸ hW) (hσ ▸ hup) hK₁ ((mul_le_mul_of_nonneg_right hK₂2
      (zero_le_one.trans hK₁)).trans hK₀) hκ ⟨hℓ, hℓ1⟩ hμ hl hu hp₁ hp₂ hJ hκ' hJκ
    simp only [he]
    exact h1
  · have h1 : 4 * μ = 2 * (2 * μ) := by ring
    rw [h1]
    refine (hα α h0 hα').scale (by positivity) hl0 (fun x hx hx0 => ?_) fun z hz =>
      ⟨⟨(l * z.im : ℝ) * I, ?_, by simp⟩, fun x hx => ?_⟩
    · have h2 : t + l * (-σ * (e x).re) ∈ B₁ := hB' x hx hx0
      have h3 : t + l * (-σ * (e x).re) = l * x := by
        have h3 := congrArg re (hWe (e x))
        rw [hee] at h3
        simpa [W, reSign_apply] using h3
      rwa [← h3]
    · simpa using hℓ
    · rw [hm' z hz x hx]
      change l * m (W (e _)) = _
      rw [hWe, hee]
      push_cast
      ring_nf
  · have h3 : (c₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₂0.ne'
    have hζe : e ((c₁ * z + μ) / (c₁ + 2 * μ : ℝ)) = W z + μ / c₂ := by
      rw [hWe, he, he, show c₁ + 2 * μ = c₂ from hc₂.symm]
      exact (hle z).2
    have hn : μ / c₂ ∈ Ioo 0 (ℓ / 2) := ⟨div_pos hμ hc₂0, by
      rw [div_lt_iff₀ hc₂0]
      nlinarith only [hμ₀.trans (min_le_right _ _), hε, hc₂, hℓ, hμ]⟩
    have hz' : (W z + μ / c₂).re ∈ Ioo 0 ℓ := by
      rw [add_re, ← ofReal_div, ofReal_re, hWe, re_ofReal_mul]
      have h1 := mul_le_of_le_one_left hz.1 hl.2
      exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hl0.le hz.1) hn.1,
        by linarith only [h1, hz.2, hn.2]⟩
    rw [hζe]
    rcases hz.1.eq_or_lt with h0 | h0
    · have h1 := (hline (c₁ * z.im) 0 ⟨le_rfl, N.delay_pos hμ (by linarith only [hd]) j⟩).2
      have h2 : (-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₂ = W z := by
        rw [hWe, hlc']
        apply Complex.ext
        · simp [← h0]
        · simp [e, edgeCoord]
          field_simp
      have h4 : (μ - (0 : ℝ) + (c₁ * z.im : ℝ) * I) / (1 - 2 * ε + 2 * μ : ℝ) = W z + μ / c₂ := by
        rw [← h2, ← hc₂]
        simp
        ring
      rw [hξ _ 0 ⟨neg_lt_zero.2 hℓ, le_rfl⟩, h2, h4] at h1
      refine h1.trans ((N.discMap_eq j ?_ (c₁ * z.im) ?_).symm.trans ?_)
      · exact (hXK _ hz').1.trans_lt (half_lt_self (hℓ.trans_le hℓδ))
      · exact ⟨neg_lt_zero.2 (hℓ.trans_le hℓδ), by positivity⟩
      · refine congrArg (fun y => F.pageMap (y, P j (X (W z + μ / c₂)))) (Complex.ext ?_ ?_)
        · have h5 : 0 = 1 / 2 + σ * (1 / 2 - z.re) := by rw [h0, he]; rfl
          rw [← hσ]
          simp [hc₁]
          linear_combination -(1 - 2 * ε) * (σ * h5 - (z.re - 1 / 2) * hσ2)
        · simp
    · have hz1 : (W z).re ∈ Ioo 0 (ℓ / 2) := by
        rw [hWe, re_ofReal_mul]
        exact ⟨mul_pos hl0 h0, (mul_le_of_le_one_left h0.le hl.2).trans_lt hz.2⟩
      refine (hpage (W z) hz1).1.trans (congrArg F.pageMap ?_)
      rw [(hG₀' _ hz').2.2.1, ← hζe, ← he, hee]
      refine Prod.ext ?_ rfl
      simp only [narrowPoint]
      rw [show c₁ + 2 * μ = c₂ from hc₂.symm, mul_div_cancel₀ _ h3, ofReal_sub]
      ring
  · have hz1 : (W z).re ∈ Ioo 0 (ℓ / 2) := by
      rw [hWe, re_ofReal_mul]
      exact ⟨mul_pos hl0 hz.1, (mul_le_of_le_one_left hz.1.le hl.2).trans_lt hz.2⟩
    have hc₂' : c₁ + 2 * μ = c₂ := hc₂.symm
    rw [hc₂'] at hζ hd ⊢
    obtain ⟨ζ, hζ'⟩ : ∃ ζ : ℂ, ζ = (c₁ * z + μ) / c₂ := ⟨_, rfl⟩
    have hζe : edgeCoord σ ζ = W z + μ / c₂ := by rw [hζ', hWe, he]; exact (hle z).2
    rw [← hζ'] at hζ hd ⊢
    simp only [he] at hfk
    obtain ⟨h1, h2⟩ := hS.pageMap_eq (o := o) (ι := ι) (a := a) (b := b) (c := c) (thin := thin)
      (T := T) (L := L) hσ2 hG₀' hO hu hfk hζ
    rw [hζe] at h1 h2
    have h3 : (c₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₂0.ne'
    obtain ⟨-, h5⟩ := h2 F (μ := μ) (x := z) (by linarith only [hε]) (by
      rw [← hc₂, hζ', mul_div_cancel₀ _ h3, ofReal_sub ε μ]
      change _ = (ε : ℂ) + (c₁ : ℝ) * z
      ring) hd
    obtain ⟨h6, h7, h8⟩ := hpage (W z) hz1
    refine ⟨?_, fun y => ?_⟩
    · have h9 : c₁ / c₂ = l := by rw [div_eq_iff hc₂0.ne']; exact hlc.symm
      rw [h9]
      ext1 b
      have h10 : Q (W z) (u * b) = _ := congrArg (· (u * b)) (h7.trans h1)
      have h11 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      have h12 := inv_mul_cancel₀ hu
      simp [h10]
      linear_combination (l * ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) * b) * h11 +
        (σ ^ 2 * l * ((I * fderiv ℝ k ζ 1 - fderiv ℝ k ζ I) / k ζ) * b) * h12
    · rw [← h5]
      change _ = tangentVector N.frame (F₁ (W z)) (E (W z) (u * y))
      rw [h6]
      exact h8 (u * y)
  · obtain ⟨h1, h2⟩ := hline s t ht
    have h3 : -t / c₁ = -t / c₂ / l := by rw [hlc']; field_simp
    refine ⟨by rw [h3]; exact div_lt_div_of_pos_right h1 hl0, ?_⟩
    change F₁ (W (e _)) = _
    rw [hWe, hee, ← h2, hlc']
    congr 1
    push_cast
    field_simp
  · obtain ⟨x, hx, hx', h1⟩ := haxis s r hr
    refine ⟨x / l, ⟨div_le_div_of_nonneg_right hx.1 hl0.le, div_nonpos_of_nonpos_of_nonneg hx.2
      hl0.le⟩, fun h => div_lt_div_of_pos_right (hx' h) hl0, ?_⟩
    change F₁ (W (e _)) = _
    rw [hWe, hee, ← h1, hlc']
    congr 1
    push_cast
    field_simp
  · have h1 := hWI z ⟨hz.1, hz.2.trans (half_pos hℓ)⟩
    refine hback (W z) ⟨h1.1, ?_⟩
    rw [hWe, re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hl0 hz.2
  · obtain ⟨h1, h2⟩ := hall (W z) (hWI z hz)
    refine ⟨?_, h2⟩
    change (F₁ (W z)).1 = _
    rw [h1, hWe, im_ofReal_mul, hlc']
    change c₂ * (l * z.im) = _
    ring
  · have h1 : -N.delay j / c₂ = l * (-N.delay j / c₁) := by
      rw [hlc']
      field_simp
    have h2 := hln (W z) (by
      rw [hWe, re_ofReal_mul, h1]
      exact ⟨mul_lt_mul_of_pos_left hz.1 hl0, by
        rcases le_total (e z).re 0 with h3 | h3
        · exact (mul_nonpos_of_nonneg_of_nonpos hl0.le h3).trans_lt (half_pos hℓ)
        · exact (mul_le_of_le_one_left h3 hl.2).trans_lt hz.2⟩)
    have h3 := edgeMass_mul l c₂ d μ (N.delay j) (N.turn j) (ξ j) (fun x => if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x) (e z)
    rw [← hlc', ← hWe] at h3
    dsimp only at h2
    rw [h3.1] at h2
    refine ⟨h2.1, ?_, ?_, fun y => h2.2.2.2 (u * y)⟩
    · rw [← h3.2.1, ← h2.2.1]
    · rw [← h3.2.2, ← h2.2.2.1, ← hσ]
      ring
  · rw [div_lt_iff₀ hl0]
    refine hx₀D.trans_eq ?_
    rw [hlc']
    field_simp
  · have h1 : c₁ * (x₁ / l) = c₂ * x₁ := by
      rw [hlc']
      field_simp
    have h2 := mul_le_mul_of_nonneg_right hK₂2 (mul_pos (zero_lt_one.trans_le hK₁) hμ).le
    have h3 := mul_le_of_le_one_left (mul_pos hc₂0 hμ).le hl.2
    rw [mul_sub, h1, hlc']
    nlinarith [mul_pos (zero_lt_one.trans_le hK₁) hμ]
  · have h1 : c₁ * (x₀ / l) = c₂ * x₀ := by
      rw [hlc']
      field_simp
    rw [h1, hx₀]
  · have h1 : c₁ * (x₁ / l) = c₂ * x₁ := by
      rw [hlc']
      field_simp
    rw [h1, hx₁]
  · have h1 : -N.delay j / c₂ = l * (-N.delay j / c₁) := by
      rw [hlc']
      field_simp
    have h2 := hax (W z) (by
      rw [hWe, re_ofReal_mul, h1]
      refine ⟨?_, mul_le_mul_of_nonneg_left hz.2 hl0.le⟩
      have h3 := mul_lt_mul_of_pos_left hz.1 hl0
      have h4 : l * (x₁ / l - 8 * μ) = x₁ - l * (8 * μ) := by field_simp
      nlinarith only [h3, h4, hl.2, hμ])
    have h3 : c₂ * (W z).re = c₁ * (e z).re := by
      rw [hWe, re_ofReal_mul, hlc']
      ring
    have h4 : c₂ * (W z).im = c₁ * z.im := by
      rw [hWe, im_ofReal_mul, hlc']
      change c₂ * (l * z.im) = _
      ring
    dsimp only at h2
    rw [h3, h4] at h2
    have h5 (y : ℂ) := h2.2.2.2 (u * y)
    refine ⟨h2.1, ?_, ?_, fun y => ⟨?_, ?_, ?_, (h5 y).2.2.2⟩⟩
    · change l * m (W z) = _
      rw [h2.2.1, hlc']
      ring
    · change -σ * l * c' (W z) = _
      rw [h2.2.2.1, ← hσ, hlc']
      ring
    · change u⁻¹ * A₁ (W z) (u * y) = _
      rw [(h5 y).1]
      field_simp
    · change (-σ : ℝ) • A₁' (W z) y = _
      rw [(h2.2.2.2 y).2.1, ← hσ, real_smul]
      push_cast
      linear_combination -y * (by exact_mod_cast hσ2 : (σ : ℂ) ^ 2 = 1)
    · change (-σ * l : ℝ) • (u⁻¹ * Q (W z) (u * y)) =
        ((-σ * l * c' (W z) : ℝ) : ℂ) * (y - u⁻¹ * conj (u * y)) +
          zeroSign j * ((l * m (W z) : ℝ) : ℂ) * I * (u⁻¹ * conj (u * y))
      rw [(h5 y).2.2.1, h2.2.1, h2.2.2.1, ← hσ, real_smul]
      push_cast
      field_simp
      ring

end SeibergWitten.HeegaardPlug
