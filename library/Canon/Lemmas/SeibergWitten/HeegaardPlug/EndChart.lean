/-
Charts of the surface of a holomorphic disc at its ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.VortexSurface.ThreeParts

/-!
# The ends of a disc

For late and for early times the sheets of a holomorphic disc are near the points where the curves
of the diagram meet. There each sheet is a strip between two edges. We put the charts behind the
edges and those of the pages together.

## Main results

* `SeibergWitten.HeegaardPlug.exists_stripChart`: **the chart of a strip** between two edges.
* `SeibergWitten.HeegaardPlug.exists_endChart`: **charts at the ends of a disc**.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- The points of a sheet in the pages. -/
private theorem pagePoint {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (hε : ε ∈ Ioc 0 (1 / 4))
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {q : ℂ → SymmetricProductSpace S g} (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) {s : S} {z : ℂ}
    (hz : z.re ∈ Icc 0 1) (hs : ∃ j, ∃ x : ℂ, |x.im| < δ ∧ P j x = s) (hsc : s ≠ c.symm 0)
    (hq : s ∈ points (q (((1 - 2 * ε : ℝ) * z + μ) / (1 - 2 * ε + 2 * μ : ℝ)))) {x : ℝ × M}
    (hx : x = F.pageMap (ε + (1 - 2 * ε : ℝ) * z, s)) :
    let c₁ : ℝ := 1 - 2 * ε
    x.1 = c₁ * z.im ∧ x ∈ N.surface q ξ ∧ ‖F.winding x.2‖ = 1 ∧ (z.re ∈ Ioo 0 1 → x.2 ∉ A) ∧
      x.2 = F.page (s, 2 - ε - c₁ * z.re) ∧ (s, 2 - ε - c₁ * z.re) ∈ F.page.source := by
  obtain ⟨j, x', hx', rfl⟩ := hs
  intro c₁
  have hc₁ : 0 < c₁ := by simp only [c₁]; linarith [hε.2]
  have hc₁z : c₁ * z.re ∈ Icc 0 c₁ := ⟨mul_nonneg hc₁.le hz.1, mul_le_of_le_one_right hc₁.le hz.2⟩
  have h1 : x = (c₁ * z.im, F.page (P j x', 2 - ε - c₁ * z.re)) := by
    rw [hx]
    refine Prod.ext ?_ (congrArg F.page (Prod.ext rfl ?_))
    · simp [PlugField.pageMap, discMap, N.height_eq_zero j x' hx', c₁]
    · simp
      ring
  have h2 : (P j x', 2 - ε - c₁ * z.re) ∈ F.page.source := by
    rw [F.page_source]
    have h2 : 1 < 2 - ε - c₁ * z.re ∧ 2 - ε - c₁ * z.re < 2 := by
      constructor <;> linarith [hc₁z.1, hc₁z.2, hε.1]
    exact ⟨hsc, ⟨by linarith, by linarith⟩, fun h => absurd h (by linarith),
      fun h => absurd h (by linarith)⟩
  refine ⟨by rw [h1], .inl (.inl ⟨ε + c₁ * z, ?_, P j x', ?_, hsc, hx.symm⟩), ?_, fun hz' => ?_,
    by rw [h1], h2⟩
  · simp
    constructor <;> linarith [hc₁z.1, hc₁z.2]
  · rw [narrowDisc]
    convert hq using 3
    simp [c₁]
  · rw [h1, F.winding_page _ h2, N.height_eq_zero j x' hx', norm_exp]
    simp
  · rw [h1]
    refine hA _ h2 ?_
    have h3 := mul_pos hc₁ hz'.1
    have h4 := mul_pos hc₁ (sub_pos.2 hz'.2)
    constructor <;> linarith

/-- The coordinate of the disc and that of its chart. -/
private theorem scaledPoint {ε μ : ℝ} {z : ℂ} (hμ : 0 < μ) (hε : ε ≤ 1 / 4) (hz : z.re ∈ Icc 0 1) :
    let W : ℂ := ((1 - 2 * ε : ℝ) * z + μ) / (1 - 2 * ε + 2 * μ : ℝ)
    W.im = (1 - 2 * ε) * z.im / (1 - 2 * ε + 2 * μ) ∧ W.re ∈ Ioo 0 1 ∧ W.re ≤ z.re + 2 * μ ∧
      1 - W.re ≤ 1 - z.re + 2 * μ := by
  intro W
  have hc : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have h1 : (1 - 2 * ε + 2 * μ) * W.re = (1 - 2 * ε) * z.re + μ := by
    simp only [W, div_ofReal_re]
    rw [mul_div_cancel₀ _ hc.ne']
    simp
  refine ⟨by simp only [W, div_ofReal_im]; simp, ⟨?_, ?_⟩, ?_, ?_⟩
  · by_contra h4
    nlinarith [hz.1]
  · by_contra h4
    nlinarith [hz.2]
  · by_contra h4
    nlinarith [hz.1, hz.2]
  · by_contra h4
    nlinarith [hz.1, hz.2]

/-- Late times of a chart are late times of the disc. -/
private theorem lt_scaledTime {ε μ R R₁ ς x : ℝ} (hμ : 0 < μ) (hμε : μ ≤ ε) (hε : ε ≤ 1 / 4)
    (hR : 2 * |R₁| ≤ R) (h : R < ς * x) : R₁ < ς * ((1 - 2 * ε) * x / (1 - 2 * ε + 2 * μ)) := by
  rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
  nlinarith [le_abs_self R₁, abs_nonneg R₁]

/-- The points of the surface behind an edge. -/
private theorem edgeRegion {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B a₀ r₀ : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g} (hδ : 0 < δ) (hμ : 0 < μ)
    (ha₀ : 0 ≤ a₀) (hr₀ : r₀ < B) {x : M}
    (hx : x ∈ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Ioc a₀ r₀ ∪
      N.line j '' lineDomain δ μ 0 (N.delay j)) :
    x ∈ A ∧ x ∈ (N.handle j).target ∪ N.line j '' lineDomain δ μ (-δ) (N.delay j) ∧
      ‖F.winding x‖ = 1 := by
  have h1 {z : ℂ} {t : ℝ} (hz : |z.im| < δ) (ht : (P j z, t) ∈ F.page.source) :
      ‖F.winding (F.page (P j z, t))‖ = 1 := by
    rw [F.winding_page _ ht, N.height_eq_zero j z hz, norm_exp]
    simp
  obtain ⟨r, hr, rfl⟩ | ⟨p, hp, rfl⟩ := hx
  · have h2 := (N.handle j).map_source (N.axis_mem_source j (r := r)
      (by rw [abs_of_pos (ha₀.trans_lt hr.1)]; exact hr.2.trans_lt hr₀))
    obtain ⟨t, ht, h3⟩ := N.exists_page_eq_axis j r ⟨ha₀.trans_lt hr.1, hr.2.trans_lt hr₀⟩
    exact ⟨N.handle_subset j h2, .inl h2, by simpa only [h3] using h1 (by simpa using hδ) ht⟩
  · have h2 : p ∈ lineDomain δ μ (-δ) (N.delay j) :=
      ⟨⟨(neg_lt_zero.2 hδ).trans hp.1.1, hp.1.2⟩, hp.2⟩
    obtain ⟨t, ht, h3⟩ := N.exists_page_eq_line j p h2
    exact ⟨N.line_mem j p h2 hp.1.1, .inr ⟨p, h2, rfl⟩,
      h3 ▸ h1 (hp.2.trans_le (mul_exp_max_le hδ.le hμ _)) ht⟩

/-- The points of an axis that belong to a strip. -/
private theorem axisPoint {γ : ℝ → ℝ} {a₀ a₁ b₁ l D c₁ μ y₁ y : ℝ} (hμ : 0 < μ) (hc₁ : 0 < c₁)
    (hc₁1 : c₁ ≤ 1) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ l) (hγ : StrictMono γ)
    (hray : ∀ τ, γ τ ≤ l - 1 / 2 → ∀ τ' ≤ τ, γ τ' = γ τ + (τ' - τ))
    (hy₁ : γ ((D + c₁ * y₁) / μ) = a₁) (hy : y ∈ Ioc (y₁ - 8 * μ) (-D / c₁)) :
    γ ((D + c₁ * y) / μ) ∈ Ioc a₀ (γ 0) := by
  refine ⟨?_, hγ.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ.le)⟩
  · rcases le_total ((D + c₁ * y₁) / μ) ((D + c₁ * y) / μ) with h | h
    · linarith [hγ.monotone h]
    · rw [hray _ (by linarith) _ h, hy₁]
      have h1 : (D + c₁ * y₁) / μ - (D + c₁ * y) / μ ≤ 8 := by
        rw [← sub_div, div_le_iff₀ hμ]
        nlinarith [hy.1]
      linarith
  · have h1 := (le_div_iff₀ hc₁).1 hy.2
    linarith

variable [RiemannSurface S]

/-- Two frames with the same vectors, at different times. -/
theorem frame_eq_of_tangentVector_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p p' : ℝ × M}
    (hp : p'.2 = p.2) {E E' : ℂ →L[ℝ] ℍ[ℝ]} {f : ℂ → ℝ × EuclideanSpace ℝ (Fin 3)}
    (h : ∀ y, tangentVector e p (E y) = f y) (h' : ∀ y, tangentVector e p' (E' y) = f y) :
    E' = E := by
  obtain ⟨s, x⟩ := p
  obtain ⟨s', x'⟩ := p'
  obtain rfl : x' = x := hp
  exact ContinuousLinearMap.ext fun y =>
    injective_tangentVector he (p := (s, x')) ((h' y).trans (h y).symm)

/-- **The chart of a strip** between two edges: a sheet of a disc that is near a point of the
surface, with a frame of its tangent planes that is given by the collars at both edges. Behind the
edges the sheet goes on along the lines and the axes of two handles. The linearised equation has
walls with barriers there. -/
theorem exists_stripChart (F : PlugField o ι a b c thin T L) {K κ ℓ δ a₀ a₁ b₁ ε : ℝ}
    (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    {Γ : Fin g ⊕ Fin g → EdgeAxis w d} (hΓ : ∀ n, (Γ n).IsCommon o ι a b c T L H a₀ a₁ b₁ n)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) ∧ P j z ∉ c.symm '' closedBall 0 1)
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x)
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (X j) {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ j, ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXq : ∀ j, ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X j z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩))
    {i j : Fin g} {s₀ : S} (hs₀ : s₀ ≠ c.symm 0) {u : ℂ} (hu : u ≠ 0) (C : ℝ) :
    let φ := chartAt ℂ s₀
    ∃ ρ K' α₀ μ₀ : ℝ, 0 < ρ ∧ 1 ≤ K' ∧ ‖u‖ ≤ K' ∧ ‖u‖⁻¹ ≤ K' ∧ 0 < μ₀ ∧
      ∀ {J : Set ℝ} {κ₁ : ℝ} {p : ℂ → S} {k : ℂ → ℂ}, IsOpen J →
      -- the sheet, for the times in `J`
      let O : Set ℂ := {ζ | ζ.re ∈ Ioo 0 1 ∧ ζ.im ∈ J}
      DifferentiableOn ℂ (fun ζ => φ (p ζ)) O → ContDiffOn ℝ ∞ k O →
      (∀ ζ ∈ O, p ζ ∈ points (q ζ) ∧
        (ζ.re < ℓ → p ζ = P (.inr j) (X (.inr j) ζ)) ∧
        (1 - ℓ < ζ.re → p ζ = P (.inl i) (X (.inl i) ⟨1 - ζ.re, ζ.im⟩)) ∧ p ζ ∈ φ.source ∧
        (∃ z : ℂ, |z.im| < δ ∧ P (.inl i) z = p ζ) ∧ ‖φ (p ζ) - φ s₀‖ < ρ ∧
        ‖deriv (fun ζ => φ (p ζ)) ζ‖ ≤ 1 ∧ ‖k ζ‖ ≤ C ∧ 1 ≤ C * ‖k ζ‖ ∧ ‖fderiv ℝ k ζ‖ ≤ κ₁ ∧
        (ζ.re < ℓ → ζ.re ≤ 1 / 3 → ∀ y, fderiv ℝ (fun z => φ (P (.inr j) z)) (X (.inr j) ζ)
          (collarFrame (ν (.inr j)) (X (.inr j) ζ) y) = k ζ * y) ∧
        (1 - ℓ < ζ.re → 2 / 3 ≤ ζ.re → ∀ y, let z : ℂ := ⟨1 - ζ.re, ζ.im⟩
          fderiv ℝ (fun z => φ (P (.inl i) z)) (X (.inl i) z)
            (collarFrame (ν (.inl i)) (X (.inl i) z) (u * y)) = k ζ * y)) →
      ∀ {A : Set M} {H' : Handle w d} {μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : ℝ → M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ →
        H.IsRaised H' a₁ b₁ → H.radius (d + 1) + 1 ≤ B →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        N.IsGuided K κ ℓ η q G ξ V →
        (∀ j, ∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0,
          ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
        (∀ t y, v t y ⬝ᵥ v t y = 1) →
        (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
          ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) →
        let c₁ : ℝ := 1 - 2 * ε
        let W (z : ℂ) : ℂ := (c₁ * z + μ) / (c₁ + 2 * μ : ℝ)
        let U : Set ℂ := {z | c₁ * z.im / (c₁ + 2 * μ) ∈ J}
        ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Set ℝ) (m c' : ℂ → ℝ)
          (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (y₀ y₁ y₂ y₃ : ℝ),
          IsSurfaceChart N.isFrame v K' {z ∈ U | z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)} F₁ E
            A₁ A₁' Q ∧
          (∀ (J' : Set ℝ) (κ' : ℝ), IsOpen J' → {z : ℂ | z.im ∈ J'} ⊆ U → 0 ≤ κ' →
            2 * C * κ₁ ≤ κ' → (∀ x ∈ J', K' * Real.exp (-κ / 4 * |x|) ≤ κ') →
            IsWallOperator K' κ' 1 (4 * μ) (-1) 1 (conj u / u) {z | z.im ∈ J'} B₁ m c' A₁ A₁' Q) ∧
          (∀ α : ℝ, 0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, H'.rate t → IsBarrier α (4 * μ) U B₁ m y₀ y₁ ∧
            IsBarrier α (4 * μ) U {x | 1 - x ∈ B₁} (fun z => m (1 - conj z)) y₃ y₂) ∧
          -- the points of the surface
          (∀ z ∈ U, z.re ∈ Icc 0 1 → F₁ z = F.pageMap (ε + c₁ * z, p (W z))) ∧
          (∀ z ∈ U, z.re ∈ Ioo 0 1 →
            MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ)
              (z, φ (p (W z))) ∧
            Q z = (c₁ / (c₁ + 2 * μ)) •
              .mul ℝ ℂ ((I * fderiv ℝ k (W z) 1 - fderiv ℝ k (W z) I) / k (W z)) ∧
            ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ) (z, φ (p (W z)))
              ((0 : ℂ), k (W z) * y) = tangentVector N.frame (F₁ z) (E z y)) ∧
          (∀ z ∈ U, z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) →
            (F₁ z).1 = c₁ * z.im ∧ F₁ z ∈ N.surface q ξ ∧ ‖F.winding (F₁ z).2‖ = 1 ∧
              ∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧
          -- behind the edges
          ∀ n, n = .inl i ∨ n = .inr j → let e := edgeCoord (zeroSign n)
            let y : ℝ × ℝ := n.elim (fun _ => (y₃, y₂)) fun _ => (y₀, y₁)
            let u' : ℂ := n.elim (fun _ => u) fun _ => 1
            y.1 < -N.delay n / c₁ ∧ (Γ n).point ((N.delay n + c₁ * y.1) / μ) = b₁ ∧
            (Γ n).point ((N.delay n + c₁ * y.2) / μ) = a₁ ∧
            (∀ s : ℝ, s / (c₁ + 2 * μ) ∈ J → ∀ r ∈ Ioc b₁ (H.radius 0), ∃ x ∈ Ioc y.1 0,
              F₁ (e (x + s / c₁ * I)) = (s, N.handle n (spacePoint (r, 0)))) ∧
            (∀ z ∈ U, (e z).re ∈ Ioo (-N.delay n / c₁) (ℓ / 4) → let q := edgeTime c₁ (e z)
              let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
                else (√(turnSq (N.turn n x.2) (V n x)))⁻¹ • V n x
              F₁ z = (q.1, N.line n (ξ n q, q.2)) ∧
              m z = edgeMass c₁ d μ (N.delay n) (N.turn n) (ξ n) V₁ (e z) ∧
              c' z = -zeroSign n * edgeShear c₁ (N.turn n) (ξ n) (e z) ∧ ∀ y : ℂ,
                tangentVector N.frame (F₁ z) (E z y) =
                  ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line n) (ξ n q, q.2)
                    (guideFrame (zeroSign n) (N.turn n) (ξ n) V₁ q (u' * y), (0 : ℝ))) :
                      ℝ × EuclideanSpace ℝ (Fin 3))) ∧
            ∀ z ∈ U, (e z).re ∈ Ioc (y.2 - 8 * μ) (-N.delay n / c₁) →
              let τ := (N.delay n + c₁ * (e z).re) / μ
              (Γ n).point τ ∈ Ioc a₀ (H.radius 0) ∧
              F₁ z = (c₁ * z.im, N.handle n (spacePoint ((Γ n).point τ, 0))) ∧
              m z = c₁ / μ * (Γ n).mass H' τ ∧ c' z = -zeroSign n * (c₁ / μ * (Γ n).shear H' τ) ∧
              ∀ y : ℂ, A₁ z y = I * y ∧ A₁' z y = -y ∧
                Q z y = c' z * (y - conj (u' * y) / u') +
                  zeroSign n * m z * I * (conj (u' * y) / u') ∧
                tangentVector N.frame (F₁ z) (E z y) =
                  let y' := (Γ n).frame H' τ ((μ⁻¹ : ℝ) * (u' * y))
                  ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle n) (spacePoint ((Γ n).point τ, 0))
                    (spacePoint (y'.re * I, y'.im))) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  intro φ
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hH' {H' : Handle w d} {B : ℝ} (h : H.IsRaised H' a₁ b₁) (hB : H.radius (d + 1) + 1 ≤ B) :
      H'.radius 0 < B := by
    rw [h.radius_eq]
    linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
  by_cases hF1 : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1
  swap
  · refine ⟨1, max 1 (max ‖u‖ ‖u‖⁻¹), 0, 1, one_pos, le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
      one_pos, ?_⟩
    intro J κ₁ p k _ O _ _ _ A H' μ B η N G ξ V v _ _ h1 hB hA hN
    push Not at hF1
    obtain ⟨x, hx1, hx2, hx3⟩ := hF1
    exact absurd (hN.field_eq_page (hH' h1 hB) hA hx1 hx2).self_of_nhds.2.1 hx3
  have hp' : ‖conj u / u‖ = 1 := by
    rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hu)]
  obtain ⟨ρ, hρ, K₂, hpage⟩ := F.exists_endPage (w := w) (d := d) hε
    (fun x h1 h2 => ⟨hF x h1 h2, hF1 x h1 h2⟩) hs₀ (x := ℓ / 16) (by positivity) C
  obtain ⟨K₁, α₁, hK₁, μ₁, hμ₁, hL⟩ := (hΓ (.inr j)).exists_chart hK hκ hℓ hℓ1 hℓδ
    (fun z hz => ⟨(hP (.inr j) z hz).1, (hP _ z hz).2.1⟩) (hν (.inr j))
    (hX (.inr j)) (hXK _) (hXq _) one_ne_zero norm_one hp' (.inl ⟨rfl, by simp⟩)
  obtain ⟨K₃, α₃, hK₃, μ₃, hμ₃, hR⟩ := (hΓ (.inl i)).exists_chart hK hκ hℓ hℓ1 hℓδ
    (fun z hz => ⟨(hP (.inl i) z hz).1, (hP _ z hz).2.1⟩) (hν (.inl i))
    (hX (.inl i)) (hXK _) (hXq _) hu norm_one hp' (.inr ⟨rfl, mul_div_cancel₀ _ hu⟩)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = max (max ‖u‖ ‖u‖⁻¹) (max K₁ (max K₂ K₃)) := ⟨_, rfl⟩
  obtain ⟨hK₀u, hK₀1, hK₀2, hK₀3⟩ : (‖u‖ ≤ K₀ ∧ ‖u‖⁻¹ ≤ K₀) ∧ K₁ ≤ K₀ ∧ K₂ ≤ K₀ ∧ K₃ ≤ K₀ := by
    simpa only [max_le_iff] using hK₀.ge
  refine ⟨ρ, 4 * K₀, max α₁ α₃, min (min μ₁ μ₃) (min ε (ℓ / 64)), hρ, by linarith,
    by linarith [hK₀u.1], by linarith [hK₀u.2], by have := hε.1; positivity, ?_⟩
  intro J κ₁ p k hJ O hf hk hfk A H' μ B η N G ξ V v hμ hμ₀ h1 hB hA hN hξ hv1 hGv c₁ W U
  obtain ⟨hμ1, hμ2⟩ := le_min_iff.1 hμ₀
  obtain ⟨F₁, E₁, B₁, m₁, c₁', A₁, A₁', Q₁, y₀, y₁, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9,
    hL10, hL11, -, hL14, hL12, hL13⟩ :=
    hL hμ (hμ1.trans (min_le_left _ _)) (hμ2.trans (min_le_left _ _)) hε.2 h1 hB hN (hξ _) hv1 hGv
  obtain ⟨F₃, E₃, B₃, m₃, c₃', A₃, A₃', Q₃, y₃, y₂, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9,
    hR10, hR11, -, hR14, hR12, hR13⟩ :=
    hR hμ (hμ1.trans (min_le_right _ _)) (hμ2.trans (min_le_left _ _)) hε.2 h1 hB hN (hξ _) hv1 hGv
  have hc₁ : 0 < c₁ := by linarith only [hε.2, show c₁ = 1 - 2 * ε from rfl]
  have hc₁1 : c₁ ≤ 1 := by linarith only [hε.1, show c₁ = 1 - 2 * ε from rfl]
  have hc₂ : 0 < c₁ + 2 * μ := by linarith only [hc₁, hμ]
  have hW (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Icc 0 1) : W z ∈ O := by
    obtain ⟨h2, h3, -⟩ := scaledPoint hμ hε.2 hz'
    exact ⟨h3, mem_of_eq_of_mem h2 hz⟩
  have hWs (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Icc 0 1) :
      F.pageChart ε φ (z, φ (p (W z))) = F.pageMap (ε + c₁ * z, p (W z)) := by
    rw [PlugField.pageChart, φ.left_inv (hfk _ (hW z hz hz')).2.2.2.1]
  have hpc (ζ : ℂ) (hζ : ζ ∈ O) : p ζ ≠ c.symm 0 := fun h0 => by
    obtain ⟨-, -, -, -, ⟨x, hx, hx'⟩, -⟩ := hfk ζ hζ
    exact (hP _ x hx).2.2 ⟨0, by simp, by rw [← h0, hx']⟩
  have hpt (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Icc 0 1) {x : ℝ × M}
      (hx : x = F.pageMap (ε + c₁ * z, p (W z))) :=
    pagePoint N hε hA ξ (s := p (W z)) (z := z) hz' ⟨_, (hfk _ (hW z hz hz')).2.2.2.2.1⟩
      (hpc _ (hW z hz hz')) (hfk _ (hW z hz hz')).1 hx
  have ha₀B : a₀ < B := by
    have h2 := hH' h1 hB
    rw [h1.radius_eq] at h2
    linarith only [h2, H.tubeLength_le_core, H.le_radius 0 le_rfl, ha₁, hab, hb₁]
  have hAb (x : M) (hx : x ∉ A) (n : Fin g ⊕ Fin g) : x ∉ N.handle n '' closedBall 0 a₀ := by
    rintro ⟨y, hy, rfl⟩
    exact hx (N.handle_subset n ((N.handle n).map_source
      ((N.isScaled n).source_eq ▸ closedBall_subset_ball ha₀B hy)))
  have hO : IsOpen O := (isOpen_Ioo.preimage continuous_re).inter (hJ.preimage continuous_im)
  have hUo : IsOpen U := hJ.preimage ((continuous_const.mul continuous_im).div_const _)
  have hU : IsOpen {z ∈ U | z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16)} :=
    hUo.inter (isOpen_Ioo.preimage continuous_re)
  have hIcc (z : ℂ) (hz : z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16)) : z.re ∈ Ioo 0 1 := by
    constructor <;> linarith only [hz.1, hz.2, hℓ]
  obtain ⟨E₂, Q₂, hM1, hM2, hM3⟩ := hpage hN hμ (hH' h1 hB) hA hv1 hO hf hk
    (fun ζ hζ => by
      obtain ⟨-, -, -, -, -, e1, e2, e3, e4, e5, -⟩ := hfk ζ hζ
      exact ⟨e1, e2, e3, e4, e5⟩) hU fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2, hW z hz.1 (Ioo_subset_Icc_self (hIcc z hz.2)), by
      have h2 := hpt z hz.1 (Ioo_subset_Icc_self (hIcc z hz.2))
        (hWs z hz.1 (Ioo_subset_Icc_self (hIcc z hz.2)))
      exact hGv _ h2.2.1 (hAb _ (h2.2.2.2.1 (hIcc z hz.2)))⟩
  -- the coordinates from the edges
  have heL (z : ℂ) : edgeCoord (zeroSign (.inr j : Fin g ⊕ Fin g)) z = z := by
    apply Complex.ext
    · simp [edgeCoord, zeroSign]
    · rfl
  have heR (z : ℂ) : edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z = ⟨1 - z.re, z.im⟩ := by
    apply Complex.ext
    · simp [edgeCoord, zeroSign]
      ring
    · rfl
  simp only [heL] at hL1 hL2 hL3 hL4 hL5 hL6 hL8 hL9
  simp only [heR] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hμℓ : 2 * μ ≤ ℓ / 32 := by linarith only [hμ2.trans (min_le_right _ _)]
  have hfd (ζ : ℂ) (hζ : ζ ∈ O) :
      DifferentiableAt ℂ (fun ζ => φ (p ζ)) ζ ∧ DifferentiableAt ℝ k ζ ∧ k ζ ≠ 0 := by
    refine ⟨hf.differentiableAt (hO.mem_nhds hζ),
      (hk.contDiffAt (hO.mem_nhds hζ)).differentiableAt (by simp), fun h0 => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, h2, -⟩ := hfk ζ hζ
    rw [h0, norm_zero, mul_zero] at h2
    exact absurd h2 (by norm_num)
  have hOL : IsOpen {ζ : ℂ | ζ.re ∈ Ioo 0 (5 * ℓ / 16) ∧ ζ.im ∈ J} :=
    (isOpen_Ioo.preimage continuous_re).inter (hJ.preimage continuous_im)
  have hL5' := hL5 (y₀ := s₀) (f := fun ζ => φ (p ζ)) (k := k) hOL fun ζ hζ => by
    have h2 : ζ ∈ O := ⟨⟨hζ.1.1, by linarith only [hζ.1.2, hℓ1]⟩, hζ.2⟩
    have h3 : ζ.re ∈ Ioo 0 ℓ := ⟨hζ.1.1, by linarith only [hζ.1.2, hℓ]⟩
    obtain ⟨-, h4, -, e1, -, -, -, -, -, -, e2, -⟩ := hfk ζ h2
    obtain ⟨e3, e4, e5⟩ := hfd ζ h2
    refine ⟨h3, h4 h3.2 ▸ e1, congrArg φ (h4 h3.2).symm, e3, e4, e5, fun y => ?_⟩
    rw [one_mul]
    exact e2 h3.2 (by linarith only [hζ.1.2, hℓ1]) y
  have hOR : IsOpen {ζ : ℂ | 1 - ζ.re ∈ Ioo 0 (5 * ℓ / 16) ∧ ζ.im ∈ J} :=
    (isOpen_Ioo.preimage (continuous_const.sub continuous_re)).inter (hJ.preimage continuous_im)
  have hR5' := hR5 (y₀ := s₀) (f := fun ζ => φ (p ζ)) (k := k) hOR fun ζ hζ => by
    have h2 : ζ ∈ O :=
      ⟨⟨by linarith only [hζ.1.2, hℓ1], by linarith only [hζ.1.1]⟩, hζ.2⟩
    have h3 : 1 - ζ.re ∈ Ioo 0 ℓ := ⟨hζ.1.1, by linarith only [hζ.1.2, hℓ]⟩
    obtain ⟨-, -, h4, e1, -, -, -, -, -, -, -, e2⟩ := hfk ζ h2
    replace h4 := h4 (by linarith only [h3.2])
    obtain ⟨e3, e4, e5⟩ := hfd ζ h2
    exact ⟨h3, h4 ▸ e1, congrArg φ h4.symm, e3, e4, e5,
      e2 (by linarith only [h3.2]) (by linarith only [hζ.1.2, hℓ1])⟩
  have hWμ (z : ℂ) (hz' : z.re ∈ Icc 0 1) := (scaledPoint hμ hε.2 hz').2.2
  -- the points near the edges
  have hFL (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Ico 0 (ℓ / 4)) :
      F₁ z = F.pageMap (ε + c₁ * z, p (W z)) := by
    have h2 : z.re ∈ Icc 0 1 := ⟨hz'.1, by linarith only [hz'.2, hℓ1]⟩
    have h3 := (hWμ z h2).1
    rw [hL4 z ⟨hz'.1, by linarith only [hz'.2, hℓ]⟩, (hfk _ (hW z hz h2)).2.1
      (by linarith only [h3, hz'.2, hμℓ, hℓ])]
  have hFR (z : ℂ) (hz : z ∈ U) (hz' : 1 - z.re ∈ Ico 0 (ℓ / 4)) :
      F₃ z = F.pageMap (ε + c₁ * z, p (W z)) := by
    have h2 : z.re ∈ Icc 0 1 := ⟨by linarith only [hz'.2, hℓ1], by linarith only [hz'.1]⟩
    have h3 := (hWμ z h2).2
    rw [hR4 z ⟨hz'.1, by linarith only [hz'.2, hℓ]⟩, (hfk _ (hW z hz h2)).2.2.1
      (by linarith only [h3, hz'.2, hμℓ, hℓ])]
  -- the operators
  have hK₀0 : 0 ≤ K₀ := zero_le_one.trans (hK₁.trans hK₀1)
  have hexp (x : ℝ) : K₀ * Real.exp (-κ / 4 * |x|) ≤ K₀ :=
    mul_le_of_le_one_right hK₀0 (Real.exp_le_one_iff.2 (by nlinarith only [hκ, abs_nonneg x]))
  have gL := hL2 univ K₀ K₀ isOpen_univ hK₀1 hK₀0 fun x _ => hexp x
  have gR := hR2 univ K₀ K₀ isOpen_univ hK₀3 hK₀0 fun x _ => hexp x
  have hid : (-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ = -.id ℝ ℂ := by ext1; simp
  -- the parts agree where they meet
  have hE {z : ℂ} (hz : z ∈ U ∧ z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16)) {x : ℝ × M}
      {E' : ℂ →L[ℝ] ℍ[ℝ]} (hx : x = F.pageMap (ε + c₁ * z, p (W z)))
      (h2 : ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ)
        (z, φ (p (W z))) ((0 : ℂ), k (W z) * y) = tangentVector N.frame x (E' y)) :
      x = F.pageChart ε φ (z, φ (p (W z))) ∧ E' = E₂ z := by
    have h3 : x = F.pageChart ε φ (z, φ (p (W z))) :=
      hx.trans (hWs z hz.1 (Ioo_subset_Icc_self (hIcc z hz.2))).symm
    subst h3
    exact ⟨rfl, ContinuousLinearMap.ext fun y => injective_tangentVector N.isFrame
      ((h2 y).symm.trans ((hM3 z hz).2.2.2 y))⟩
  have hoL (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Ioo (ℓ / 16) (ℓ / 4)) :
      F₁ z = F.pageChart ε φ (z, φ (p (W z))) ∧ E₁ z = E₂ z ∧ A₁ z = .mul ℝ ℂ I ∧
        A₁' z = -.id ℝ ℂ ∧ Q₁ z = Q₂ z ∧ m₁ z = 0 ∧ c₁' z = 0 := by
    have h2 : z ∈ U ∧ z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16) :=
      ⟨hz, hz'.1, by linarith only [hz'.2, hℓ1]⟩
    have h3 := hIcc z h2.2
    obtain ⟨e1, e2, e3, e4⟩ := gL.eq_mul ⟨mem_univ _, hz'.2⟩ (Ioo_subset_Icc_self h3)
    have h4 := (hWμ z (Ioo_subset_Icc_self h3)).1
    obtain ⟨e5, e6⟩ := hL5' z ⟨h3.1, by linarith only [hz'.2, hℓ]⟩
      ⟨⟨(hW z hz (Ioo_subset_Icc_self h3)).1.1, by linarith only [h4, hz'.2, hμℓ, hℓ]⟩,
        (hW z hz (Ioo_subset_Icc_self h3)).2⟩ (hM3 z h2).2.2.1
    obtain ⟨e7, e8⟩ := hE h2 (hFL z hz ⟨h3.1.le, hz'.2⟩) e6
    exact ⟨e7, e8, e3, e4.trans hid, e5.trans (hM3 z h2).2.1.symm, e1, e2⟩
  have hoR (z : ℂ) (hz : z ∈ U) (hz' : 1 - z.re ∈ Ioo (ℓ / 16) (ℓ / 4)) :
      F₃ z = F.pageChart ε φ (z, φ (p (W z))) ∧ E₃ z = E₂ z ∧ A₃ z = .mul ℝ ℂ I ∧
        A₃' z = -.id ℝ ℂ ∧ Q₃ z = Q₂ z ∧ m₃ z = 0 ∧ c₃' z = 0 := by
    have h2 : z ∈ U ∧ z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16) :=
      ⟨hz, by linarith only [hz'.2, hℓ1], by linarith only [hz'.1]⟩
    have h3 := hIcc z h2.2
    obtain ⟨e1, e2, e3, e4⟩ := gR.eq_mul ⟨mem_univ _, hz'.2⟩ (Ioo_subset_Icc_self h3)
    have h4 := (hWμ z (Ioo_subset_Icc_self h3)).2
    obtain ⟨e5, e6⟩ := hR5' z ⟨sub_pos.2 h3.2, by linarith only [hz'.2, hℓ]⟩
      ⟨⟨sub_pos.2 (hW z hz (Ioo_subset_Icc_self h3)).1.2, by linarith only [h4, hz'.2, hμℓ, hℓ]⟩,
        (hW z hz (Ioo_subset_Icc_self h3)).2⟩ (hM3 z h2).2.2.1
    obtain ⟨e7, e8⟩ := hE h2 (hFR z hz ⟨(sub_pos.2 h3.2).le, hz'.2⟩) e6
    exact ⟨e7, e8, e3, e4.trans hid, e5.trans (hM3 z h2).2.1.symm, e1, e2⟩
  have h16 : ℓ / 16 < ℓ / 8 := by linarith only [hℓ]
  have h8 : ℓ / 8 < ℓ / 4 := by linarith only [hℓ]
  have h4 : ℓ / 4 ≤ 1 / 2 := by linarith only [hℓ1]
  have gW (J' : Set ℝ) (κ' : ℝ) (hJ' : IsOpen J') (hJU : {z : ℂ | z.im ∈ J'} ⊆ U) (hκ' : 0 ≤ κ')
      (hk' : 2 * C * κ₁ ≤ κ') (hJκ : ∀ x ∈ J', 4 * K₀ * Real.exp (-κ / 4 * |x|) ≤ κ') := by
    have hJκ' (x : ℝ) (hx : x ∈ J') : K₀ * Real.exp (-κ / 4 * |x|) ≤ κ' :=
      le_trans (by gcongr; linarith only [hK₀0]) (hJκ x hx)
    have gM := isWallOperator_page (r := 4 * μ) (ℓ := 1) hK₀0 (by simp) norm_one hp'
      (hM2.mono fun z (hz : z ∈ {z : ℂ | z.im ∈ J'} ∧ z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16)) =>
        ⟨hJU hz.1, hz.2⟩) (fun z hz => ⟨Ioo_subset_Icc_self (hIcc z hz.2),
          (hM3 z ⟨hJU hz.1, hz.2⟩).1.trans hk'⟩) (τ := -1)
    rw [hid] at gM
    exact isWallOperator_threeParts (V := {z | z.im ∈ J'}) (hL2 J' K₀ κ' hJ' hK₀1 hκ' hJκ') gM
      (hR2 J' K₀ κ' hJ' hK₀3 hκ' hJκ') h16 h8 h4 (hJ'.preimage continuous_im) hK₀0 (by positivity)
      hκ' (fun z hz hz' => by
        obtain ⟨-, -, e1, e2, e3, e4, e5⟩ := hoL z (hJU hz) hz'
        exact ⟨e4, e5, e1, e2, e3⟩)
      (fun z hz hz' => by
        obtain ⟨-, -, e1, e2, e3, e4, e5⟩ := hoR z (hJU hz) hz'
        exact ⟨e4, e5, e1, e2, e3⟩)
  -- the points of the chart
  let F₀ : ℂ → ℝ × M := threeParts (ℓ / 8) F₁ (fun z => F.pageChart ε φ (z, φ (p (W z)))) F₃
  let E₀ := threeParts (ℓ / 8) E₁ E₂ E₃
  let m₀ := threeParts (ℓ / 8) m₁ 0 m₃
  let c₀ := threeParts (ℓ / 8) c₁' 0 c₃'
  let A₀ := threeParts (ℓ / 8) A₁ (fun _ => .mul ℝ ℂ I) A₃
  let A₀' := threeParts (ℓ / 8) A₁' (fun _ => -.id ℝ ℂ) A₃'
  let Q₀ := threeParts (ℓ / 8) Q₁ Q₂ Q₃
  have eL {z : ℂ} (hz : z ∈ U) (hz' : z.re < ℓ / 4) : F₀ z = F₁ z ∧ E₀ z = E₁ z ∧ m₀ z = m₁ z ∧
      c₀ z = c₁' z ∧ A₀ z = A₁ z ∧ A₀' z = A₁' z ∧ Q₀ z = Q₁ z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine threeParts_left h16 h4 (fun z hz h => ?_) hz hz' <;>
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hoL z hz h
    exacts [e1, e2, e6, e7, e3, e4, e5]
  have eR {z : ℂ} (hz : z ∈ U) (hz' : 1 - z.re < ℓ / 4) : F₀ z = F₃ z ∧ E₀ z = E₃ z ∧
      m₀ z = m₃ z ∧ c₀ z = c₃' z ∧ A₀ z = A₃ z ∧ A₀' z = A₃' z ∧ Q₀ z = Q₃ z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine threeParts_right h16 h8 h4 (fun z hz h => ?_) hz hz' <;>
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hoR z hz h
    exacts [e1, e2, e6, e7, e3, e4, e5]
  have hF₀L {z : ℂ} (hz : z ∈ U) (hz' : z.re < ℓ / 4) : F₀ z = F₁ z := (eL hz hz').1
  have hF₀R {z : ℂ} (hz : z ∈ U) (hz' : 1 - z.re < ℓ / 4) : F₀ z = F₃ z := (eR hz hz').1
  have hF₀ {z : ℂ} (hz : z ∈ U) (hz' : z.re ∈ Icc 0 1) :
      F₀ z = F.pageMap (ε + c₁ * z, p (W z)) := by
    rcases lt_or_ge z.re (ℓ / 4) with h2 | h2
    · rw [hF₀L hz h2, hFL z hz ⟨hz'.1, h2⟩]
    rcases lt_or_ge (1 - z.re) (ℓ / 4) with h3 | h3
    · rw [hF₀R hz h3, hFR z hz ⟨sub_nonneg.2 hz'.2, h3⟩]
    · refine (threeParts_middle h8 (fun z hz h => (hoL z hz h).1)
        (fun z hz h => (hoR z hz h).1) hz ?_).trans (hWs z hz hz')
      constructor <;> linarith only [h2, h3, h16, h8]
  have hrB : H.radius 0 < B := h1.radius_eq ▸ hH' h1 hB
  have ha₀0 : 0 ≤ a₀ := zero_le_one.trans ha₀
  have hZL {z : ℂ} (hz : z ∈ U) (hz' : z.re ∈ Ioo (y₁ - 8 * μ) 0) :=
    edgeRegion N hδ hμ ha₀0 hrB (hF₀L hz (by linarith only [hz'.2, hℓ]) ▸ hL8 z hz')
  have hZR {z : ℂ} (hz : z ∈ U) (hz' : 1 - z.re ∈ Ioo (y₂ - 8 * μ) 0) :=
    edgeRegion N hδ hμ ha₀0 hrB (hF₀R hz (by linarith only [hz'.2, hℓ]) ▸ hR8 z hz')
  have hall (z : ℂ) (hz : z ∈ U) (hz' : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
      (F₀ z).1 = c₁ * z.im ∧ F₀ z ∈ N.surface q ξ ∧ ‖F.winding (F₀ z).2‖ = 1 ∧
        ∀ i, (F₀ z).2 ∉ N.handle i '' closedBall 0 a₀ := by
    have h2 (h2 : z.re < ℓ / 4) := hL9 z ⟨hz'.1, by linarith only [h2, hℓ]⟩
    have h3 (h3 : 1 - z.re < ℓ / 4) := hR9 z ⟨by change _ < 1 - z.re; linarith only [hz'.2],
      by change 1 - z.re < _; linarith only [h3, hℓ]⟩
    rcases lt_or_ge z.re 0 with i1 | i1
    · have i2 : z.re < ℓ / 4 := by linarith only [i1, hℓ]
      have i3 := (hZL hz ⟨hz'.1, i1⟩).2.2
      rw [hF₀L hz i2] at i3 ⊢
      exact ⟨(h2 i2).1, (h2 i2).2.1, i3, (h2 i2).2.2⟩
    rcases lt_or_ge 1 z.re with i2 | i2
    · have i3 : 1 - z.re < ℓ / 4 := by linarith only [i2, hℓ]
      have i4 := (hZR hz ⟨by linarith only [hz'.2], by linarith only [i2]⟩).2.2
      rw [hF₀R hz i3] at i4 ⊢
      exact ⟨(h3 i3).1, (h3 i3).2.1, i4, (h3 i3).2.2⟩
    obtain ⟨e1, e2, e3, e4, -⟩ := hpt z hz ⟨i1, i2⟩ (hF₀ hz ⟨i1, i2⟩)
    refine ⟨e1, e2, e3, ?_⟩
    rcases lt_or_ge z.re (ℓ / 4) with i3 | i3
    · rw [hF₀L hz i3]
      exact (h2 i3).2.2
    rcases lt_or_ge (1 - z.re) (ℓ / 4) with i4 | i4
    · rw [hF₀R hz i4]
      exact (h3 i4).2.2
    · exact hAb _ (e4 ⟨by linarith only [i3, hℓ], by linarith only [i4, hℓ]⟩)
  have hdelay (n : Fin g ⊕ Fin g) := N.delay_pos hμ (by linarith only [hd]) n
  have hZL' {z : ℂ} (hz : z ∈ U) (hz' : z.re ∈ Ioc (y₁ - 8 * μ) 0) : (F₀ z).2 ∈
      (N.handle (.inr j)).target ∪ N.line (.inr j) '' lineDomain δ μ (-δ) (N.delay (.inr j)) := by
    rcases hz'.2.lt_or_eq with h2 | h2
    · exact (hZL hz ⟨hz'.1, h2⟩).2.1
    · have h3 := (hL6 (c₁ * z.im) 0 ⟨le_rfl, hdelay _⟩).2
      have h5 : (-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₁ = z := by
        rw [div_eq_iff (ofReal_ne_zero.2 hc₁.ne')]
        apply Complex.ext <;> simp [h2, mul_comm]
      rw [h5] at h3
      rw [hF₀L hz (by linarith only [h2, hℓ]), h3]
      exact .inr ⟨_, (hN.curve_mem _ hμ _ ⟨le_rfl, hdelay _⟩).2, rfl⟩
  have hZR' {z : ℂ} (hz : z ∈ U) (hz' : 1 - z.re ∈ Ioc (y₂ - 8 * μ) 0) : (F₀ z).2 ∈
      (N.handle (.inl i)).target ∪ N.line (.inl i) '' lineDomain δ μ (-δ) (N.delay (.inl i)) := by
    rcases hz'.2.lt_or_eq with h2 | h2
    · exact (hZR hz ⟨hz'.1, h2⟩).2.1
    · have h3 := (hR6 (c₁ * z.im) 0 ⟨le_rfl, hdelay _⟩).2
      have h5 : (⟨1 - ((-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₁).re,
          ((-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₁).im⟩ : ℂ) = z := by
        apply Complex.ext
        · simp [div_ofReal_re]
          linarith only [h2]
        · simp [div_ofReal_im, mul_div_cancel_left₀ _ hc₁.ne']
      rw [h5] at h3
      rw [hF₀R hz (by linarith only [h2, hℓ]), h3]
      exact .inr ⟨_, (hN.curve_mem _ hμ _ ⟨le_rfl, hdelay _⟩).2, rfl⟩
  have hK₀4 : K₀ ≤ 4 * K₀ := by linarith only [hK₀0]
  have cL := hL1.mono (U' := {z ∈ U | z.re ∈ Ioo (y₁ - 8 * μ) (ℓ / 4)})
    (hUo.inter (isOpen_Ioo.preimage continuous_re))
    (fun z hz => ⟨hz.2.1, by linarith only [hz.2.2, hℓ]⟩) (hK₀1.trans hK₀4)
  have cR := hR1.mono (U' := {z ∈ U | 1 - z.re ∈ Ioo (y₂ - 8 * μ) (ℓ / 4)})
    (hUo.inter (isOpen_Ioo.preimage (continuous_const.sub continuous_re)))
    (fun z hz => ⟨hz.2.1, hz.2.2.trans (by linarith only [hℓ])⟩) (hK₀3.trans hK₀4)
  have hinj : InjOn F₀ {z ∈ U | z.re ∈ Ioo (y₁ - 8 * μ) (1 - (y₂ - 8 * μ))} := by
    refine injOn_strip (l := ℓ / 4) ⟨by positivity, h4⟩
      (cL.injOn.congr fun z hz => (hF₀L hz.1 hz.2.2).symm) ?_
      (cR.injOn.congr fun z hz => (hF₀R hz.1 hz.2.2).symm) (A := Prod.snd ⁻¹' A)
      (fun z hz => ⟨fun h => (hZL hz h).1, fun h => ?_, fun h => (hZR hz h).1⟩)
      (fun z hz => ⟨hZL' hz, hZR' hz⟩) ((N.disjoint (by simp)).preimage Prod.snd)
    · rintro z ⟨hz, hz1⟩ z' ⟨hz', hz1'⟩ h
      obtain ⟨e1, -, -, -, e2, e3⟩ := hpt z hz hz1 (hF₀ hz hz1)
      obtain ⟨i1, -, -, -, i2, i3⟩ := hpt z' hz' hz1' (hF₀ hz' hz1')
      have e4 := congrArg Prod.snd
        (F.page.injOn e3 i3 (e2.symm.trans ((congrArg Prod.snd h).trans i2)))
      exact Complex.ext (mul_left_cancel₀ hc₁.ne' (sub_right_injective e4))
        (mul_left_cancel₀ hc₁.ne' (e1.symm.trans ((congrArg Prod.fst h).trans i1)))
    · exact (hpt z hz (Ioo_subset_Icc_self h) (hF₀ hz (Ioo_subset_Icc_self h))).2.2.2.1 h
  have hC := cL.threeParts (hM1.mono hU subset_rfl (hK₀2.trans hK₀4)) cR hUo h16 h8 h4
    (fun z hz hz' => by
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := hoL z hz hz'
      exact ⟨e1, e2, e3, e4, e5⟩)
    (fun z hz hz' => by
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := hoR z hz hz'
      exact ⟨e1, e2, e3, e4, e5⟩) hinj
  -- the chart of the pages is differentiable up to the edges
  have hMD {z : ℂ} (hz : z ∈ U) (hz' : z.re ∈ Ioo 0 1) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε φ)
        (z, φ (p (W z))) := by
    have i1 := hW z hz (Ioo_subset_Icc_self hz')
    have i2 := (hfk _ i1).2.2.2.1
    obtain ⟨r, hr, _, i3⟩ := F.exists_isSurfaceChart_graph hε
      (fun x h1 h2 => ⟨hF x h1 h2, hF1 x h1 h2⟩) (κ := φ) (IsManifold.chart_mem_maximalAtlas s₀)
      (s₀ := φ (p (W z))) (φ.map_source i2) (by rw [φ.left_inv i2]; exact hpc _ i1)
      (x₁ := z.re / 2) (x₂ := (z.re + 1) / 2) (half_pos hz'.1) (by linarith only [hz'.2]) 1
    have i4 : IsOpen {x : ℂ | x.re ∈ Ioo (z.re / 2) ((z.re + 1) / 2)} :=
      isOpen_Ioo.preimage continuous_re
    have i5 (D : Set ℂ) : DifferentiableOn ℂ (fun _ : ℂ => φ (p (W z))) D := by fun_prop
    obtain ⟨_, _, i6⟩ := i3 (e := F.frame) (he := F.isFrame) (v := fun _ => F.field) i4
      (fun x hx => ⟨hx.1.le, hx.2.le⟩) (i5 _) (fun x _ => ⟨by simpa using hr, by simp⟩)
      (contDiffOn_const (c := (1 : ℂ))) (fun x _ => ⟨by simp, by simp⟩)
      (fun _ _ => Filter.Eventually.of_forall fun _ => ⟨rfl, fun _ => rfl⟩)
    exact (i6 z ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩).1
  have tv {x x' : ℝ × M} {E E' : ℂ →L[ℝ] ℍ[ℝ]} (hx : x = x') (hE : E = E') {y : ℂ}
      {t : ℝ × EuclideanSpace ℝ (Fin 3)} (h : tangentVector N.frame x' (E' y) = t) :
      tangentVector N.frame x (E y) = t := by
    subst hx
    subst hE
    exact h
  -- the coordinates behind the edges
  have hrL (z : ℂ) : (edgeCoord (zeroSign (.inr j : Fin g ⊕ Fin g)) z).re = z.re :=
    congrArg Complex.re (heL z)
  have hrR (z : ℂ) : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re :=
    congrArg Complex.re (heR z)
  have hxs (x s : ℝ) : (x + s / c₁ * I : ℂ) = ⟨x, s / c₁⟩ := by
    apply Complex.ext <;> simp
  have hsU (x s : ℝ) (hs : s / (c₁ + 2 * μ) ∈ J) (n : Fin g ⊕ Fin g) :
      edgeCoord (zeroSign n) (x + s / c₁ * I) ∈ U := by
    rw [hxs]
    change c₁ * (s / c₁) / (c₁ + 2 * μ) ∈ J
    rwa [mul_div_cancel₀ _ hc₁.ne']
  have hD (n : Fin g ⊕ Fin g) : -N.delay n / c₁ < ℓ / 4 :=
    (div_neg_of_neg_of_pos (neg_lt_zero.2 (hdelay n)) hc₁).trans (by positivity)
  refine ⟨F₀, E₀, _, m₀, c₀, A₀, A₀', Q₀, y₀, y₁, y₂, y₃, ?_, gW, fun α h0 hα => ⟨?_, ?_⟩,
    fun z hz hz' => hF₀ hz hz', fun z hz hz' => ?_, hall, ?_⟩
  · have h2 : 1 - y₂ + 8 * μ = 1 - (y₂ - 8 * μ) := by ring
    rw [h2]
    exact hC
  · refine hL3 α h0 (by linarith only [hα, le_max_left α₁ α₃]) (fun x hx hx0 => ?_)
      fun z hz x hx => if_pos ?_
    · rcases hx with hx | hx
      · exact hx.1
      · exact absurd hx.2 (not_lt.2 (hx0.le.trans (by positivity)))
    · simpa using hx.trans (by positivity)
  · refine hR3 α h0 (by linarith only [hα, le_max_right α₁ α₃]) (fun x hx hx0 => ?_)
      fun z hz x hx => ?_
    · rcases hx with hx | ⟨hx | hx, -⟩
      · exact absurd hx.2 (by linarith only [hx0, hℓ1])
      · exact absurd hx.2 (by linarith only [hx0, hℓ])
      · exact hx.1
    · have h2 : 1 - conj (x + z.im * I) = ⟨1 - (x + z.im * I).re, (x + z.im * I).im⟩ := by
        apply Complex.ext <;> simp
      simp only [h2]
      have h3 : (x + z.im * I).re = x := by simp
      exact (if_neg (by simp only [h3]; linarith only [hx, hℓ1])).trans
        (if_neg (by simp only [h3]; linarith only [hx, hℓ]))
  · have i1 := hMD hz hz'
    have i2 := hW z hz (Ioo_subset_Icc_self hz')
    have i3 := hWμ z (Ioo_subset_Icc_self hz')
    refine ⟨i1, ?_⟩
    rcases lt_or_ge z.re (ℓ / 4) with i4 | i4
    · obtain ⟨e1, e2, -, -, -, -, e3⟩ := eL hz i4
      obtain ⟨e4, e5⟩ := hL5' z ⟨hz'.1, by linarith only [i4, hℓ]⟩
        ⟨⟨i2.1.1, by linarith only [i3.1, i4, hμℓ, hℓ]⟩, i2.2⟩ i1
      exact ⟨e3.trans e4, fun y => (tv e1 e2 (e5 y).symm).symm⟩
    rcases lt_or_ge (1 - z.re) (ℓ / 4) with i5 | i5
    · obtain ⟨e1, e2, -, -, -, -, e3⟩ := eR hz i5
      obtain ⟨e4, e5⟩ := hR5' z ⟨sub_pos.2 hz'.2, by linarith only [i5, hℓ]⟩
        ⟨⟨sub_pos.2 i2.1.2, by linarith only [i3.2, i5, hμℓ, hℓ]⟩, i2.2⟩ i1
      exact ⟨e3.trans e4, fun y => (tv e1 e2 (e5 y).symm).symm⟩
    · have i6 : z.re ∈ Ioo (ℓ / 16) (1 - ℓ / 16) := by
        constructor <;> linarith only [i4, i5, h16, h8]
      have e1 : F₀ z = F.pageChart ε φ (z, φ (p (W z))) :=
        threeParts_middle h8 (fun z hz h => (hoL z hz h).1) (fun z hz h => (hoR z hz h).1) hz i6
      have e2 : E₀ z = E₂ z :=
        threeParts_middle h8 (fun z hz h => (hoL z hz h).2.1) (fun z hz h => (hoR z hz h).2.1) hz i6
      have e3 : Q₀ z = Q₂ z :=
        threeParts_middle h8 (fun z hz h => (hoL z hz h).2.2.2.2.1)
          (fun z hz h => (hoR z hz h).2.2.2.2.1) hz i6
      obtain ⟨-, e4, -, e5⟩ := hM3 z ⟨hz, i6⟩
      exact ⟨e3.trans e4, fun y => (tv e1 e2 (e5 y).symm).symm⟩
  · rintro n (rfl | rfl)
    · refine ⟨hR11, hR14, hR12, fun s hs r hr => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
      · obtain ⟨x, hx, h3, h2⟩ := hR7 s r ⟨hab.le.trans hr.1.le, hr.2⟩
        refine ⟨x, ⟨h3 hr.1, hx.2⟩, (eR (hsU x s hs (.inl i)) ?_).1.trans h2⟩
        rw [hrR, hxs]
        change 1 - (1 - x) < ℓ / 4
        linarith only [hx.2, hℓ]
      · obtain ⟨e1, e2, e3, e4, -⟩ := eR hz ((hrR z).symm.trans_lt hz'.2)
        obtain ⟨i1, i2, i3, i4⟩ := hR10 z ⟨hz'.1, hz'.2.trans (by linarith only [hℓ])⟩
        exact ⟨e1.trans i1, e3.trans i2, e4.trans i3, fun y => tv e1 e2 (i4 y)⟩
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ :=
          eR hz (((hrR z).symm.trans_le hz'.2).trans_lt (hD (.inl i)))
        obtain ⟨i1, i2, i3, i4⟩ := hR13 z hz'
        have i5 := axisPoint hμ hc₁ hc₁1 ha₁ hab hb₁ (hΓ (.inl i)).strictMono
          (fun τ hτ => ((hΓ (.inl i)).ray h1 τ hτ).2.2.2) hR12 hz'
        rw [(hΓ (.inl i)).point_zero] at i5
        refine ⟨i5, e1.trans i1, e3.trans i2, e4.trans i3, fun y => ?_⟩
        obtain ⟨j1, j2, j3, j4⟩ := i4 y
        rw [← div_eq_inv_mul] at j3
        refine ⟨?_, ?_, ?_, tv e1 e2 j4⟩
        · rw [e5]
          exact j1
        · rw [e6]
          exact j2
        · rw [e7, e3, e4]
          exact j3
    · refine ⟨hL11, hL14, hL12, fun s hs r hr => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
      · obtain ⟨x, hx, h3, h2⟩ := hL7 s r ⟨hab.le.trans hr.1.le, hr.2⟩
        refine ⟨x, ⟨h3 hr.1, hx.2⟩, (eL (hsU x s hs (.inr j)) ?_).1.trans h2⟩
        rw [hrL, hxs]
        change x < ℓ / 4
        linarith only [hx.2, hℓ]
      · obtain ⟨e1, e2, e3, e4, -⟩ := eL hz ((hrL z).symm.trans_lt hz'.2)
        obtain ⟨i1, i2, i3, i4⟩ := hL10 z ⟨hz'.1, hz'.2.trans (by linarith only [hℓ])⟩
        exact ⟨e1.trans i1, e3.trans i2, e4.trans i3, fun y => tv e1 e2 (i4 y)⟩
      · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ :=
          eL hz (((hrL z).symm.trans_le hz'.2).trans_lt (hD (.inr j)))
        obtain ⟨i1, i2, i3, i4⟩ := hL13 z hz'
        have i5 := axisPoint hμ hc₁ hc₁1 ha₁ hab hb₁ (hΓ (.inr j)).strictMono
          (fun τ hτ => ((hΓ (.inr j)).ray h1 τ hτ).2.2.2) hL12 hz'
        rw [(hΓ (.inr j)).point_zero] at i5
        refine ⟨i5, e1.trans i1, e3.trans i2, e4.trans i3, fun y => ?_⟩
        obtain ⟨j1, j2, j3, j4⟩ := i4 y
        rw [← div_eq_inv_mul] at j3
        refine ⟨?_, ?_, ?_, tv e1 e2 j4⟩
        · rw [e5]
          exact j1
        · rw [e6]
          exact j2
        · rw [e7, e3, e4]
          exact j3

/-- **Charts at the ends of a disc**: for late and for early times each sheet `p` of a disc has a
chart that goes on behind both edges. There the linearised equation has walls with barriers. In the
pages it is almost the one of a constant map. -/
theorem exists_endChart [T2Space M] (F : PlugField o ι a b c thin T L)
    {K κ ℓ δ a₀ a₁ b₁ ε : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) ∧ P j z ∉ c.symm '' closedBall 0 1)
    (hPw : ∀ j, ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ →
      (P j z = P j z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x)
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (X j) {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ j, ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXq : ∀ j, ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X j z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩))
    {i j : Fin g} {p : ℂ → S} {y₁ y₂ R₀ ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hp : ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₀ < ς * ζ.im →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω p ζ ∧ p ζ ∈ points (q ζ))
    (hpX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → R₀ < ς * z.im →
      p ⟨1 - z.re, z.im⟩ = P (.inl i) (X (.inl i) z) ∧ p z = P (.inr j) (X (.inr j) z))
    (hpx : P (.inl i) y₁ = P (.inr j) y₂ ∧ ∀ U ∈ 𝓝 (P (.inl i) y₁), ∃ R : ℝ, ∀ ζ : ℂ,
      ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → p ζ ∈ U)
    (hx : LinearIndependent ℝ
      ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) y₁ (1 : ℂ)),
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) y₂ (1 : ℂ))]) :
    ∃ (K' α₀ : ℝ) (p' : ℂ), 1 ≤ K' ∧ p' ≠ 1 ∧ ∀ κ' > 0, ∃ R : ℝ, ∃ μ₀ > 0,
      ∀ {A : Set M} {H' : Handle w d} {μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : ℝ → M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ →
        H.IsRaised H' a₁ b₁ → H.radius (d + 1) + 1 ≤ B →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        N.IsGuided K κ ℓ η q G ξ V →
        (∀ j, ∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0,
          ξ j (s, t) = X j ((μ - t + s * I) / (1 - 2 * ε + 2 * μ : ℝ))) →
        (∀ t y, v t y ⬝ᵥ v t y = 1) →
        (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
          ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) →
        let c₁ : ℝ := 1 - 2 * ε
        let U : Set ℂ := {z | R < ς * z.im}
        ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Set ℝ) (m c' : ℂ → ℝ)
          (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (x₀ x₁ x₂ x₃ : ℝ),
          IsSurfaceChart N.isFrame v K' {z | R < ς * z.im ∧
            z.re ∈ Ioo (x₁ - 8 * μ) (1 - x₂ + 8 * μ)} F₁ E A₁ A₁' Q ∧
          IsWallOperator K' κ' 1 (4 * μ) (-1) 1 p' U B₁ m c' A₁ A₁' Q ∧
          (∀ α : ℝ, 0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, H'.rate t → IsBarrier α (4 * μ) U B₁ m x₀ x₁ ∧
            IsBarrier α (4 * μ) U {x | 1 - x ∈ B₁} (fun z => m (1 - conj z)) x₃ x₂) ∧
          -- the points of the surface
          (∀ z : ℂ, z.re ∈ Icc 0 1 → R < ς * z.im →
            F₁ z = F.pageMap (ε + c₁ * z, p ((c₁ * z + μ) / (c₁ + 2 * μ : ℝ)))) ∧
          (∀ s : ℝ, R < ς * s →
            (∀ t ∈ Ico 0 (N.delay (.inl i)), x₃ < -t / c₁ ∧
              F₁ ⟨1 + t / c₁, s / c₁⟩ = (s, N.line (.inl i) (ξ (.inl i) (s, t), t))) ∧
            ∀ t ∈ Ico 0 (N.delay (.inr j)), x₀ < -t / c₁ ∧
              F₁ ⟨-t / c₁, s / c₁⟩ = (s, N.line (.inr j) (ξ (.inr j) (s, t), t))) ∧
          (∀ s : ℝ, R < ς * s → ∀ r ∈ Ioc b₁ (H.radius 0),
            (∃ x ∈ Ioc x₃ 0, F₁ ⟨1 - x, s / c₁⟩ = (s, N.handle (.inl i) (spacePoint (r, 0)))) ∧
            ∃ x ∈ Ioc x₀ 0, F₁ ⟨x, s / c₁⟩ = (s, N.handle (.inr j) (spacePoint (r, 0)))) ∧
          ∀ z : ℂ, R < ς * z.im → z.re ∈ Ioo (x₁ - 8 * μ) (1 - x₂ + 8 * μ) →
            (F₁ z).1 = c₁ * z.im ∧ F₁ z ∈ N.surface q ξ ∧ ‖F.winding (F₁ z).2‖ = 1 ∧
              ∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀ := by
  obtain ⟨Γ, -, hΓ⟩ := exists_endEdge (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L)
    hw hd H ha₀ ha₁ hab hb₁ hH hH1
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hP' (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ) := And.intro (hP j z hz).1 (hP j z hz).2.1
  obtain ⟨u, C, hu, hfr⟩ := exists_endFrame hℓ hκ (hP' (.inl i)) (hP' (.inr j)) (hPw _) (hPw _)
    (hν _) (hν _) hδ (hX _) (hX _) (hXK _) (hXK _) hς (fun ζ hζ h => (hp ζ hζ h).1) hpX hpx hx
  have hu0 : u ≠ 0 := fun h0 => hu (by rw [h0, zero_im])
  obtain ⟨ρ, K', α₀, μ₀, hρ, hK', -, -, hμ₀, key⟩ := exists_stripChart F hd hK hκ hℓ hℓ1 hℓδ H ha₀
    ha₁ hab hb₁ hΓ hP hν hε hF hX hXK hXq (i := i) (j := j) (s₀ := P (.inl i) y₁)
    (fun h0 => (hP (.inl i) y₁ (by simpa using hδ)).2.2 ⟨0, by simp, h0.symm⟩) hu0 C
  refine ⟨K', α₀, conj u / u, hK', fun h0 => hu ?_, fun κ' hκ' => ?_⟩
  · rw [div_eq_one_iff_eq hu0] at h0
    exact conj_eq_iff_im.1 h0
  obtain ⟨κ₁, hκ₁, hκ₂, hκ₃, hκ₄⟩ : ∃ κ₁ > 0, κ₁ ≤ ρ ∧ κ₁ ≤ 1 ∧ 2 * C * κ₁ ≤ κ' := by
    refine ⟨min ρ (min 1 (κ' / (2 * |C| + 1))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min ρ (min 1 (κ' / (2 * |C| + 1))) ≤ κ' / (2 * |C| + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ min ρ (min 1 (κ' / (2 * |C| + 1))) := by positivity
    nlinarith [le_abs_self C]
  obtain ⟨R₁, k, hR₁, hf, hk, hfk⟩ := hfr κ₁ hκ₁
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, ∀ s ≥ R₂, K' * Real.exp (-κ / 4 * s) ≤ κ' := by
    have h1 : Tendsto (fun s => K' * Real.exp (-κ / 4 * s)) atTop (𝓝 (K' * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul K'
    rw [mul_zero] at h1
    exact eventually_atTop.1 (h1.eventually_le_const hκ')
  obtain ⟨R, hR⟩ : ∃ R, R = max (2 * |R₁|) R₂ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ le_max_of_le_left (by positivity)
  refine ⟨R, min μ₀ ε, lt_min hμ₀ hε.1, ?_⟩
  intro A H' μ B η N G ξ V v hμ hμ' h1 hB hA hN hξ hv hGv c₁ U
  obtain ⟨hμ1, hμε⟩ := le_min_iff.1 hμ'
  have hJ : IsOpen {s : ℝ | R₁ < ς * s} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨F₁, E, B₁, m, c', A₁, A₁', Q, x₀, x₁, x₂, x₃, h2, h3, h4, h5, -, h6, h7⟩ :=
    key (κ₁ := κ₁) (p := p) (k := k) hJ hf hk (fun ζ hζ => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hfk ζ hζ
      have hR := hR₁.trans_lt hζ.2
      refine ⟨(hp ζ hζ.1 hR).2, fun h => (hpX ζ ⟨hζ.1.1, h⟩ hR).2, fun h => ?_, e1, e2,
        e3.trans_le hκ₂, e4.le.trans hκ₃, e5, e6, e7, e8, e9⟩
      have e10 := (hpX ⟨1 - ζ.re, ζ.im⟩ ⟨by simpa using hζ.1.2, by simpa using by linarith⟩ hR).1
      simpa using e10) hμ hμ1 h1 hB hA hN hξ hv hGv
  have hc₁ : 0 < c₁ := by linarith [hε.2, show c₁ = 1 - 2 * ε from rfl]
  have hc₁1 : c₁ ≤ 1 := by linarith [hε.1, show c₁ = 1 - 2 * ε from rfl]
  have hU {z : ℂ} (hz : R < ς * z.im) :
      z ∈ {z : ℂ | c₁ * z.im / (c₁ + 2 * μ) ∈ {s : ℝ | R₁ < ς * s}} :=
    lt_scaledTime hμ hμε hε.2 (hR ▸ le_max_left _ _) hz
  have hs {s : ℝ} (hs : R < ς * s) (x : ℝ) : R < ς * (⟨x, s / c₁⟩ : ℂ).im := by
    refine hs.trans_le ?_
    rw [mul_div_assoc']
    exact le_div_self (hR0.trans hs.le) hc₁ hc₁1
  have he (n : Fin g ⊕ Fin g) (x y : ℝ) : edgeCoord (zeroSign n) ⟨x, y⟩ =
      ⟨n.elim (fun _ => 1 - x) fun _ => x, y⟩ := by
    cases n <;> apply Complex.ext <;> simp [edgeCoord, zeroSign]
    ring
  have hline (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) {s t : ℝ} (h : R < ς * s)
      (ht : t ∈ Ico 0 (N.delay n)) :
      (n.elim (fun _ => (x₃, x₂)) fun _ => (x₀, x₁)).1 < -t / c₁ ∧
        F₁ (edgeCoord (zeroSign n) ⟨-t / c₁, s / c₁⟩) = (s, N.line n (ξ n (s, t), t)) := by
    obtain ⟨e1, -, -, -, e2, -⟩ := h7 n hn
    have e3 : -N.delay n / c₁ < -t / c₁ := by
      rw [div_lt_div_iff_of_pos_right hc₁]
      exact neg_lt_neg ht.2
    have e4 := e2 (edgeCoord (zeroSign n) ⟨-t / c₁, s / c₁⟩) (hU (hs h _))
    rw [edgeCoord_edgeCoord (by cases n <;> simp [zeroSign])] at e4
    have e5 : edgeTime c₁ ⟨-t / c₁, s / c₁⟩ = (s, t) :=
      Prod.ext (mul_div_cancel₀ _ hc₁.ne') (by simp only [edgeTime]; field_simp)
    rw [e5] at e4
    exact ⟨e1.trans e3, (e4 ⟨e3, (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht.1)
      hc₁.le).trans_lt (by positivity)⟩).1⟩
  have haxis (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) {s r : ℝ} (h : R < ς * s)
      (hr : r ∈ Ioc b₁ (H.radius 0)) :
      ∃ x ∈ Ioc (n.elim (fun _ => (x₃, x₂)) fun _ => (x₀, x₁)).1 0,
        F₁ (edgeCoord (zeroSign n) ⟨x, s / c₁⟩) = (s, N.handle n (spacePoint (r, 0))) := by
    obtain ⟨-, -, -, e1, -⟩ := h7 n hn
    have e2 : c₁ * (s / c₁) / (c₁ + 2 * μ) ∈ {s : ℝ | R₁ < ς * s} := hU (hs h 0)
    rw [mul_div_cancel₀ _ hc₁.ne'] at e2
    obtain ⟨x, hx, e3⟩ := e1 s e2 r hr
    have e4 : (x + s / c₁ * I : ℂ) = ⟨x, s / c₁⟩ := by apply Complex.ext <;> simp
    exact ⟨x, hx, e4 ▸ e3⟩
  refine ⟨F₁, E, B₁, m, c', A₁, A₁', Q, x₀, x₁, x₂, x₃, ?_, ?_, fun α h0 hα => ?_,
    fun z hz h => h5 z (hU h) hz, fun s h => ?_, fun s h r hr => ?_, fun z h hz => h6 z (hU h) hz⟩
  · exact h2.mono ((isOpen_lt continuous_const (continuous_const.mul continuous_im)).inter
      (isOpen_Ioo.preimage continuous_re)) (fun z hz => ⟨hU hz.1, hz.2⟩) le_rfl
  · refine h3 {s | R < ς * s} κ' (isOpen_lt continuous_const (continuous_const.mul continuous_id))
      (fun z hz => hU hz) hκ'.le hκ₄ fun s h => hR₂ _ ?_
    refine (hR ▸ le_max_right _ _ : R₂ ≤ R).trans (h.le.trans ?_)
    rcases hς with rfl | rfl
    · simpa using le_abs_self s
    · simpa using neg_le_abs s
  · obtain ⟨e1, e2⟩ := h4 α h0 hα
    exact ⟨{ e1 with
        le_integral := fun z hz => e1.le_integral z (hU hz)
        log_le_integral := fun z hz => e1.log_le_integral z (hU hz) },
      { e2 with
        le_integral := fun z hz => e2.le_integral z (hU hz)
        log_le_integral := fun z hz => e2.log_le_integral z (hU hz) }⟩
  · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨e1, e2⟩ := hline _ (.inl rfl) h ht
      rw [he, Sum.elim_inl, neg_div, sub_neg_eq_add] at e2
      exact ⟨e1, e2⟩
    · have e1 := hline _ (.inr rfl) h ht
      rw [he] at e1
      exact e1
  · refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, e1⟩ := haxis _ (.inl rfl) h hr
      rw [he] at e1
      exact ⟨x, hx, e1⟩
    · obtain ⟨x, hx, e1⟩ := haxis _ (.inr rfl) h hr
      rw [he] at e1
      exact ⟨x, hx, e1⟩

end SeibergWitten.HeegaardPlug
