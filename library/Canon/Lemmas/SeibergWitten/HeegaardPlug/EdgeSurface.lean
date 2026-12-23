/-
The surface of a holomorphic disc near the edges of the page.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# The surface of a disc at an edge

The points of a holomorphic disc run along a curve of the diagram on each edge of the page, and the
surface of the disc goes on behind the edge. We collect what is known about its coordinates there:
the wall with its barrier, the place of the points, and the frame of the normal planes in the page.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeSurface`
-/

open Complex Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinate of the number `m` in the frame in which the quarter turn takes `1` to `ν`, and
the unit square has the area one. -/
def frameCoordinate (ν m : ℂ) : ℂ :=
  (√ν.im * (m.re - m.im / ν.im * ν.re) : ℝ) + (√ν.im * (m.im / ν.im) : ℝ) * I

/-- The number with these coordinates. -/
theorem smul_frameCoordinate {ν : ℂ} (hν : 0 < ν.im) (m : ℂ) :
    ((√ν.im)⁻¹ • ((frameCoordinate ν m).re + (frameCoordinate ν m).im * ν) : ℂ) = m := by
  have h1 : √ν.im ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  refine Complex.ext ?_ ?_
  · simp [frameCoordinate]
    field_simp
    ring
  · simp [frameCoordinate]
    field_simp

section Pages

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The derivative of coordinates along the points of a disc near its edge. -/
private theorem mfderiv_pageMap_eq {G₀ : ℂ × ℂ → ℂ × S} {x₀ : ℂ × ℂ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x₀) {p : ℂ → S} {ζ x : ℂ}
    (hx : G₀ x₀ = (ζ, p x)) (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x)
    (hF : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap
      (narrowPoint ε μ (ζ, p x))) {y : ℂ × ℂ} {m : ℂ}
    (hy : (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ x₀ y) =
      (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p x m)) :
    (show ℝ × EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x => F.pageMap (narrowPoint ε μ (G₀ x))) x₀ y) = mfderiv 𝓘(ℝ, ℂ)
        (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => F.pageMap (narrowPoint ε μ (ζ, p y))) x m := by
  have h1 := F.hasMFDerivAt_pageMap (ε := ε) (μ := μ) hG (hx ▸ hF)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun y => (ζ, p y)) x _ :=
    (hasMFDerivAt_const ζ x).prodMk hp.hasMFDerivAt
  have h3 := hF.hasMFDerivAt.comp x ((hasMFDerivAt_narrowPoint ε μ (ζ, p x)).comp x h2)
  let D (q : ℂ × S) : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap (narrowPoint ε μ q)
  refine (congrArg (· y) h1.mfderiv).trans (Eq.trans ?_ (congrArg (· m) h3.mfderiv).symm)
  change D (G₀ x₀) (narrowDeriv ε μ _) = D (ζ, p x) (narrowDeriv ε μ (0, _))
  rw [hx]
  exact congrArg (fun u => D (ζ, p x) (narrowDeriv ε μ u)) hy

/-- The places of the points of a disc near its edge. -/
private theorem page_mem_edge (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) {x z : ℂ}
    (hμ : 0 < μ) (hμε : μ ≤ ε) (hε : ε ≤ 1 / 4) (hx : |x.im| < δ) (hz : z.re ∈ Ioo 0 (1 / 2))
    (hzδ : z.re < δ) :
    let z' : ℂ := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
    let ζ : ℂ := ⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩
    let y : S × ℝ := (P j x, 2 - (narrowPoint ε μ (ζ, P j x)).1.re)
    y ∈ F.page.source ∧ y.2 ∈ Ioo (1 + ε) (2 - ε) := by
  intro z' ζ y
  have hc : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have h1 : y.2 = 3 / 2 - zeroSign j * (1 / 2 - ε + -((1 - 2 * ε + 2 * μ) * z.re)) := by
    have h2 : z'.re = z.re + μ / (1 - 2 * ε + 2 * μ) := by
      simp only [z', add_re, ← ofReal_div, ofReal_re]
    have h3 : (narrowPoint ε μ (ζ, P j x)).1.re = ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re := by
      simp [narrowPoint]
    change 2 - (narrowPoint ε μ (ζ, P j x)).1.re = _
    rw [h3, show ζ.re = 1 / 2 + zeroSign j * (1 / 2 - z'.re) from rfl, h2]
    field_simp
    ring
  have h2 : (1 - 2 * ε + 2 * μ) * z.re ≤ z.re := mul_le_of_le_one_left hz.1.le (by linarith)
  have h3 := mul_pos hc hz.1
  have h4 := N.page_mem j x (-((1 - 2 * ε + 2 * μ) * z.re)) hx ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · have h5 : y = (P j x, y.2) := rfl
    rwa [h5, h1]
  · rw [h1]
    have h5 : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    rcases h5 with h5 | h5 <;> rw [h5] <;> constructor <;> linarith [hz.2]

/-- Where the structure is a product, the coordinates of the pages are smooth. -/
private theorem mdifferentiableAt_pageMap {q : ℂ × S} (hq : (q.2, 2 - q.1.re) ∈ F.page.source)
    (hF : F.toExactField.IsProductAt F.height F.page (q.2, 2 - q.1.re)) :
    MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.pageMap q :=
  (contMDiffAt_discMap hF.contMDiffAt (F.isSmoothChart_page.contMDiffOn.contMDiffAt
    (F.page.open_source.mem_nhds hq))).mdifferentiableAt (by simp)

/-- The points of the axis have coordinates at the zeros. -/
private theorem axis_mem_target (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Ioo 0 B) : N.handle j (spacePoint (r, 0)) ∈ (N.handle j).target := by
  have h1 : ‖spacePoint (r, 0)‖ ^ 2 = r ^ 2 := by
    rw [norm_spacePoint_sq]
    simp
  refine (N.handle j).map_source ?_
  rw [(N.isScaled j).source_eq, mem_ball_zero_iff]
  exact lt_of_pow_lt_pow_left₀ 2 (hr.1.trans hr.2).le
    (h1 ▸ pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero)

/-- The place of the points behind the edge of a disc. -/
private theorem mem_behind_edge (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (hδ : 0 < δ) (hμ : 0 < μ) (hd : 0 < d) {c₁ r r' : ℝ} (hc : c₁ ≠ 0) {x : ℝ → ℂ}
    (hx : ∀ s, |(x s).im| < δ) {F₁ : ℂ → ℝ × M}
    (h0 : ∀ s : ℝ, F₁ ((-(0 : ℝ) + s * I) / c₁) = (s, N.line j (x s, 0))) {z : ℂ} (hz : z.re ≤ 0)
    (h1 : z.re < 0 → (F₁ z).2 ∈ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Ioc r r' ∪
      N.line j '' lineDomain δ μ 0 (N.delay j)) :
    (F₁ z).2 ∈ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Ioc r r' ∪
      N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2} := by
  rcases hz.lt_or_eq with h2 | h2
  · have h3 : lineDomain δ μ 0 (N.delay j) ⊆ {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2} :=
      fun x hx => ⟨⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩, hx.1.1.le⟩
    exact union_subset_union_right _ (image_mono h3) (h1 h2)
  · have h3 : ((-(0 : ℝ) + (c₁ * z.im : ℝ) * I) / c₁ : ℂ) = z := by
      have h4 : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
      have h5 : z = z.im * I := Complex.ext (by simpa using h2) (by simp)
      conv_rhs => rw [h5]
      rw [div_eq_iff h4]
      push_cast
      ring
    have h4 := h0 (c₁ * z.im)
    rw [h3] at h4
    rw [h4]
    have h5 : 0 < N.delay j := lt_trans (by positivity) (N.lt_delay j)
    exact .inr ⟨(x (c₁ * z.im), 0), ⟨⟨⟨by simpa, h5⟩, by simpa using hx _⟩, le_rfl⟩, rfl⟩

end Pages

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- **The surface of a disc at an edge**: its coordinates behind the edge and in the page. -/
theorem exists_edgeSurface {K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K)
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    (hH : ∀ t ≥ a₀, H.speed t = 1) (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {j : Fin g ⊕ Fin g}
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (hν : IsSqueeze w δ (P j) (ν j))
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hX : ContDiffOn ℝ ∞ (X j) {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X j z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩)) :
    ∃ C α₀ : ℝ, 1 ≤ C ∧ ∃ μ₀ ∈ Ioc 0 (ℓ / 8), ∀ {thin : Set (S × ℝ)}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H' : Handle w d} {ε μ B η : ℝ}
      {N : AlignedField F A H' P ν ε δ μ B} {G : ℝ → ExactField o}
      {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
      {v : ℝ → M → Fin 3 → ℝ} {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)}
      {σ P₁ B₁ : ℝ → M → ℍ[ℝ]} {d₁ : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      0 < μ → μ ≤ μ₀ → μ ≤ ε → ε ≤ 1 / 4 → H.IsRaised H' a₁ b₁ →
      α₀ ≤ ∫ t in a₁..b₁, H'.rate t → H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.toExactField.IsProductAt F.height F.page x) →
      N.IsDiscSection K κ ℓ η a₀ q X G ξ V τ v Ω σ P₁ B₁ d₁ foot R →
      (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) → 1 ≤ ‖F.winding p.2‖ →
        p ∈ interior Ω) →
      ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₂ : Set ℝ) (m c' : ℂ → ℝ)
        (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (x₀ x₁ : ℝ), let U := {z : ℂ | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)}
        IsSurfaceChart N.isFrame v C U F₁ E A₁ A₁' Q ∧
        IsWallOperator C C (ℓ / 2) (2 * μ) (zeroSign j) 1 (-1) {z | z.re < ℓ / 2} B₂ m c' A₁ A₁' Q ∧
        IsBarrier 0 (2 * μ) {z | z.re < ℓ / 2} B₂ m x₀ x₁ ∧
        ∀ z ∈ U, F₁ z ∈ interior Ω ∧ σ (F₁ z).1 (F₁ z).2 = 0 ∧ F₁ z ∈ N.surface q ξ ∧
          (∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧ ‖F.winding (F₁ z).2‖ = 1 ∧
          (∃ h h' : ℍ[ℝ], ‖h‖ ≤ C ∧ ‖h'‖ ≤ C ∧ LinearIndependent ℝ ![h, h'] ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z I = tangentVector N.frame (F₁ z) h') ∧
          -- behind the page, and in the page
          (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
            N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
          (0 < z.re → let z' : ℂ := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
            let G₁ (y : ℂ) : ℝ × M := F.pageMap
              (narrowPoint ε μ (⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩, P j y))
            let ν₀ := ν j (X j z', 0)
            z'.re ∈ Ioo 0 ℓ ∧ F₁ z = G₁ (X j z') ∧ ∀ y : ℂ,
              mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (X j z')
                ((√ν₀.im)⁻¹ • (y.re + y.im * ν₀) : ℂ) = tangentVector N.frame (F₁ z) (E z y)) := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  obtain ⟨_, -, main⟩ := exists_edgeChart (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T)
    (L := L) hw hd H ha₀ ha₁ hab hb₁ hH hH1
  obtain ⟨K', α₀, N₀, G₀, J₀, hK', hG₀, hN₀, hGm, μ₁, hμ₁, main⟩ :=
    (main j).2 hK hκ hℓ hℓ1 hℓδ hP hν hX hXK hXq
  refine ⟨K', α₀, hK', min μ₁ (ℓ / 8), ⟨lt_min hμ₁ (by positivity), min_le_right _ _⟩, ?_⟩
  intro thin F A H' ε μ B η N G ξ V v τ Ω σ P₁ B₁ d₁ foot R hμ hμ₀ hμε hε hHr hα hB hF hN hΩ
  obtain ⟨F₁, E, B₂, m, c', A₁, A₁', Q, x₀, x₁, hF₁, hwall, hbar, hpage, hline, -, hback, hsurf,
    -⟩ := main hμ (hμ₀.trans (min_le_left _ _)) hμε hε hHr hB hN.isGuided (hN.curve_eq j)
      hN.isCurveSetting.dotProduct_self hN.eventually_field_eq
  clear main
  set c₁ : ℝ := 1 - 2 * ε + 2 * μ with hc₁
  have hc : 1 / 2 ≤ c₁ ∧ c₁ ≤ 1 := ⟨by linarith, by linarith⟩
  have hwall' := hwall univ K' fun x _ => mul_le_of_le_one_right (by linarith)
    (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le (abs_nonneg x)]))
  simp only [mem_univ, true_and] at hwall'
  have hμc : 0 < μ / c₁ ∧ μ / c₁ ≤ ℓ / 4 := by
    refine ⟨div_pos hμ (by linarith), (div_le_iff₀ (by linarith)).2 ?_⟩
    nlinarith [hμ₀.trans (min_le_right _ _)]
  have hz' (z : ℂ) (hz : z.re ∈ Ico 0 (ℓ / 2)) : (z + μ / c₁ : ℂ).re ∈ Ioo 0 ℓ := by
    rw [add_re, ← ofReal_div, ofReal_re]
    constructor <;> linarith [hz.1, hz.2, hμc.1, hμc.2]
  have hR : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (by linarith : (0 : ℝ) ≤ d + 1)]
  have hXδ (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : |(X j z).im| < δ :=
    (hXK z hz).1.trans_lt (by linarith)
  -- the place of the points
  have hD (z : ℂ) (hz : z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)) (h0 : z.re ≤ 0) :=
    mem_behind_edge N j hδ hμ (by linarith) (by linarith : c₁ ≠ 0) (x := fun s => ξ j (s, 0))
      (fun s => by
        have h5 : ((μ - (0 : ℝ) + s * I) / c₁ : ℂ).re = μ / c₁ := by
          rw [div_ofReal_re]
          simp
        rw [hN.curve_eq j s 0 ⟨by linarith, le_rfl⟩]
        exact hXδ _ (by rw [h5]; constructor <;> linarith [hμc.1, hμc.2]))
      (fun s => (hline s 0 ⟨le_rfl, lt_trans (by positivity) (N.lt_delay j)⟩).2) h0 fun h =>
        hback z ⟨hz.1, h⟩
  have hP' (z : ℂ) (hz : z.re ∈ Ioo 0 (ℓ / 2)) :=
    page_mem_edge N j hμ hμε hε (x := X j (z + μ / c₁)) (z := z) (hXδ _ (hz' z ⟨hz.1.le, hz.2⟩))
      ⟨hz.1, by linarith [hz.2]⟩ (by linarith [hz.2])
  have hF₁' (z : ℂ) (hz : z.re ∈ Ioo 0 (ℓ / 2)) : F₁ z = F.pageMap (narrowPoint ε μ
      (⟨1 / 2 + zeroSign j * (1 / 2 - (z + μ / c₁ : ℂ).re), (z + μ / c₁ : ℂ).im⟩,
        P j (X j (z + μ / c₁)))) := by
    rw [← (hGm _ (hz' z ⟨hz.1.le, hz.2⟩)).1]
    exact (hpage z hz).1
  have hwind (z : ℂ) (hz : z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)) : ‖F.winding (F₁ z).2‖ = 1 := by
    rcases le_or_gt z.re 0 with h5 | h5
    · rcases hD z hz h5 with ⟨r, hr, h6⟩ | ⟨x, hx, h6⟩
      · exact h6 ▸ N.norm_winding_axis hδ ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
      · exact h6 ▸ N.norm_winding_line hμ hx.1
    · rw [hF₁' z ⟨h5, hz.2⟩]
      exact N.norm_winding_page (hXδ _ (hz' z ⟨h5.le, hz.2⟩)) (hP' z ⟨h5, hz.2⟩).1
  refine ⟨F₁, E, B₂, m, c', A₁, A₁', Q, x₀, x₁, hF₁, hwall', hbar 0 le_rfl (by linarith),
    fun z hz => ?_⟩
  obtain ⟨-, h1, h2⟩ := hsurf z hz
  have h3 := hΩ _ h1 h2 (hwind z hz).ge
  have hn (a : ℂ) : ‖surfaceMap N.isFrame F₁ E z (a, 0)‖ ≤ K' * ‖a‖ := by
    simpa using (hF₁.norm_le z hz a 0 _ (hF₁.mfderiv_eq hz a)).2
  refine ⟨h3, (hN.eq_zero_iff _ h3 fun h => ?_).2 h1, h1, h2, hwind z hz,
    ⟨_, _, by simpa using hn 1, by simpa using hn I, hF₁.linearIndependent_surfaceMap hz,
      hF₁.mfderiv_eq hz 1, hF₁.mfderiv_eq hz I⟩, fun h5 => ?_, fun h5 => ?_⟩
  · simpa [h] using hwind z hz
  · refine union_subset_union_left _ ?_ (hD z hz h5)
    rintro _ ⟨r, hr, rfl⟩
    exact axis_mem_target N j ⟨by linarith [hr.1], hr.2.trans_lt hR⟩
  · have h7 := hz' z ⟨h5.le, hz.2⟩
    refine ⟨h7, hF₁' z ⟨h5, hz.2⟩, fun y => ?_⟩
    have h12 := hP' z ⟨h5, hz.2⟩
    have h13 := mfderiv_pageMap_eq (F := F) (ε := ε) (μ := μ) ((hG₀.contMDiffOn.contMDiffAt
      (hG₀.isOpen.mem_nhds ((hN₀ _).2 h7))).mdifferentiableAt (by simp)) (hGm _ h7).1
      ((hP _ (hXδ _ h7)).1.mdifferentiableAt (by simp))
      (mdifferentiableAt_pageMap h12.1 (hF _ h12.1 h12.2)) ((hGm _ h7).2 y).2.2
    have h14 := (hpage z ⟨h5, hz.2⟩).2.2 y
    rw [← (hpage z ⟨h5, hz.2⟩).1] at h14
    exact h13.symm.trans h14

end SeibergWitten.HeegaardPlug
