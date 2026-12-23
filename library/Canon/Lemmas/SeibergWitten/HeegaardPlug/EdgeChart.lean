/-
Charts of the surface of a holomorphic disc behind the edges of its pages.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.AxisWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledAxis

/-!
# Charts behind the edges of a page

Behind the edges of the pages the surface of a holomorphic disc runs along lines to the axis of a
handle, and goes on along the axis. We join coordinates of the two parts. If the handle is raised,
the linearised equation in these coordinates has a barrier on the axis.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeChart`: **charts behind the edges of a page**.
-/

open Complex Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Two parts** of a chart that agree where both are defined. -/
private theorem exists_union {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
    {K a b c d : ℝ} {F F' : ℂ → ℝ × Y} {E E' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A B C : ℂ → ℂ →L[ℝ] ℂ}
    (hbc : b < c) (hcd : c ≤ d) (h : IsSurfaceChart he v K {z | z.re ∈ Ioo a c} F E A B C)
    (h' : IsSurfaceChart he v K {z | z.re ∈ Ioo b d} F' E' A B C)
    (hF : ∀ z : ℂ, z.re ∈ Ioo b c → F z = F' z ∧ E z = E' z)
    (hi : ∀ z z' : ℂ, z.re ∈ Ioc a b → z'.re ∈ Ioo b d → F z ≠ F' z') :
    ∃ F₁ E₁, IsSurfaceChart he v K {z | z.re ∈ Ioo a d} F₁ E₁ A B C ∧
      (∀ z : ℂ, z.re ≤ b → F₁ z = F z ∧ E₁ z = E z) ∧
      ∀ z : ℂ, b < z.re → F₁ z = F' z ∧ E₁ z = E' z := by
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℂ → ℝ × Y, ∀ z, F₁ z = if z.re ≤ b then F z else F' z :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ], ∀ z, E₁ z = if z.re ≤ b then E z else E' z :=
    ⟨_, fun _ => rfl⟩
  have h1 (z : ℂ) (hz : z.re ≤ b) : F₁ z = F z ∧ E₁ z = E z := by simp [hF₁, hE₁, hz]
  have h2 (z : ℂ) (hz : b < z.re) : F₁ z = F' z ∧ E₁ z = E' z := by simp [hF₁, hE₁, hz.not_ge]
  have h3 : IsSurfaceChart he v K {z | z.re ∈ Ioo a c} F₁ E₁ A B C := h.congr fun z hz => by
    rcases le_or_gt z.re b with hb | hb
    · simp [h1 z hb]
    · simp [h2 z hb, hF z ⟨hb, hz.2⟩]
  have h4 : IsSurfaceChart he v K {z | z.re ∈ Ioo b d} F₁ E₁ A B C := h'.congr fun z hz => by
    simp [h2 z hz.1]
  refine ⟨F₁, E₁, (h3.union h4 ?_).mono (isOpen_Ioo.preimage continuous_re) (fun z hz => ?_)
    le_rfl, h1, h2⟩
  · have h5 (z : ℂ) (hz : z ∈ {z : ℂ | z.re ∈ Ioo a c} ∪ {z | z.re ∈ Ioo b d}) :
        z.re ∈ Ioc a b ∨ z.re ∈ Ioo b d := by
      rcases le_or_gt z.re b with hb | hb
      · exact .inl ⟨hz.elim (fun h => h.1) fun h => absurd h.1 hb.not_gt, hb⟩
      · exact .inr ⟨hb, hz.elim (fun h => h.2.trans_le hcd) fun h => h.2⟩
    intro z hz z' hz' hzz
    rcases h5 z hz with hz | hz <;> rcases h5 z' hz' with hz' | hz'
    · exact h3.injOn ⟨hz.1, hz.2.trans_lt hbc⟩ ⟨hz'.1, hz'.2.trans_lt hbc⟩ hzz
    · exact absurd ((h1 z hz.2).1.symm.trans (hzz.trans (h2 z' hz'.1).1)) (hi z z' hz hz')
    · exact absurd ((h1 z' hz'.2).1.symm.trans (hzz.symm.trans (h2 z hz.1).1)) (hi z' z hz' hz)
    · exact h4.injOn hz hz' hzz
  · exact (lt_or_ge z.re c).imp (fun h => ⟨hz.1, h⟩) fun h => ⟨hbc.trans_le h, hz.2⟩

/-- Vectors with the same components at the same point. -/
private theorem eq_of_tangentVector_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p p' : ℝ × Y} {q q' : ℍ[ℝ]}
    {u u' : EuclideanSpace ℝ (Fin 3)}
    (h : tangentVector e p q = ((0, u) : ℝ × EuclideanSpace ℝ (Fin 3)))
    (h' : tangentVector e p' q' = ((0, u') : ℝ × EuclideanSpace ℝ (Fin 3))) (hp : p' = p)
    (hu : u' = u) : q = q' := by
  subst hp hu
  exact injective_tangentVector he (h.trans h'.symm)

/-- The places and the times on the axis. -/
private theorem lt_axis_point {γ : ℝ → ℝ} (hγ : StrictMono γ) {T l : ℝ} (hT : 0 < T)
    (hγT : ∀ t ≤ -T, γ t = l + (t + T)) {D c μ x₁ a₀ a₁ : ℝ} (hμ : 0 < μ) (hc : c ∈ Icc (1 / 2) 1)
    (ha : a₀ + 9 ≤ a₁) (hal : a₁ < l) (hx₁ : γ ((D + c * x₁) / μ) = a₁) :
    x₁ < -D / c ∧ ∀ x, x₁ - 8 * μ < x → a₀ + 1 < γ ((D + c * x) / μ) := by
  have h1 : (D + c * x₁) / μ < -T := by
    rw [← hγ.lt_iff_lt, hx₁, hγT _ le_rfl]
    linarith
  have hc0 : 0 < c := one_half_pos.trans_le hc.1
  refine ⟨?_, fun x hx => ?_⟩
  · rw [lt_div_iff₀ hc0]
    linarith [(div_lt_iff₀ hμ).1 h1, mul_pos hT hμ]
  · have h2 : (D + c * x₁) / μ - 8 < (D + c * x) / μ := by
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hμ]
      nlinarith [hc.2]
    have h3 : γ ((D + c * x₁) / μ - 8) = a₁ - 8 := by
      rw [← hx₁, hγT _ h1.le, hγT _ (by linarith)]
      ring
    linarith [hγ h2]

/-- The points of the axis have places. -/
private theorem exists_axis_place {γ : ℝ → ℝ} (hγ : Continuous γ) (hγm : StrictMono γ)
    {D c μ x₀ x₁ a b r r₀ : ℝ} (h0 : γ 0 = r₀) (hμ : 0 < μ) (hc : 0 < c)
    (hx₀ : γ ((D + c * x₀) / μ) = b) (hx₁ : γ ((D + c * x₁) / μ) = a) (hx : x₁ ≤ -D / c)
    (hr : r ∈ Icc a r₀) :
    ∃ x ∈ Icc x₁ (-D / c), (b < r → x₀ < x) ∧ γ ((D + c * x) / μ) = r := by
  have h1 : (fun x => γ ((D + c * x) / μ)) (-D / c) = r₀ := by
    rw [← h0]
    simp only
    congr 1
    field_simp
    ring
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hx (f := fun x => γ ((D + c * x) / μ))
    (hγ.comp (by fun_prop)).continuousOn (h1 ▸ hx₁ ▸ hr)
  refine ⟨x, hx, fun h2 => ?_, hxr⟩
  rw [← hxr, ← hx₀] at h2
  have h3 := (div_lt_div_iff_of_pos_right hμ).1 (hγm.lt_iff_lt.1 h2)
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h3) hc.le

/-- The first point of the barrier is not far behind the edge. -/
private theorem le_mul_axis_place {γ : ℝ → ℝ} (hγ : StrictMono γ) {T l D c μ x a K : ℝ}
    (hγT : ∀ t ≤ -T, γ t = l + (t + T)) (hμ : 0 < μ) (hc : c ≤ 1) (ha : a < l)
    (hx : γ ((D + c * x) / μ) = a) (hK : l + T - a + 8 ≤ K) :
    -(D + K * μ) ≤ c * (x - 8 * μ) := by
  have h1 := hγT ((D + c * x) / μ) (le_of_lt (by
    rw [← hγ.lt_iff_lt, hx, hγT _ le_rfl]
    linarith))
  have h2 : (D + c * x) / μ = a - l - T := by linarith
  rw [div_eq_iff hμ.ne'] at h2
  nlinarith [mul_le_mul_of_nonneg_right hK hμ.le, mul_le_mul_of_nonneg_right hc hμ.le]

/-- Near the axis the neck is a product. -/
private theorem hasDerivAt_neckPoint (w : ℝ) (R : ℝ → ℝ) (t : ℝ) (y : ℂ) :
    HasDerivAt (fun s : ℝ => neckPoint w R (s * y, t))
      (spacePoint (2 * Real.pi * R t / w * y.re * I, w / (Real.pi * R t ^ 2) * y.im)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * (s * y.re : ℝ) / w * I : ℂ))
      (2 * Real.pi * y.re / w * I) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const y.re).ofReal_comp.const_mul
      (2 * Real.pi : ℂ)).div_const (w : ℂ)).mul_const I
    simpa using h1
  have h2 := isBoundedLinearMap_spacePoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((h1.cexp.const_mul (R t : ℂ)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).mul_const y.im).const_mul w).div_const (Real.pi * R t ^ 2)))
  refine (h2.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [neckPoint]
  · change spacePoint _ = _
    congr 1
    refine Prod.ext ?_ ?_
    · simp
      ring
    · simp
      ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

namespace AlignedField

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

include N

/-- The frames of the lines and of the axis agree where the lines arrive on the axis. -/
private theorem mfderiv_line_eq (hμ : 0 < μ) (hd : 0 ≤ d) (hδ : 0 < δ) (hB : H.radius 1 < B)
    (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioo (N.delay j - μ) (N.delay j)) {τ : ℝ}
    (hτ : τ = (N.delay j - t) / μ) (b : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (0, t) ((b.re / μ + μ * b.im * I : ℂ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint (H.radius τ, 0))
        (spacePoint (2 * Real.pi * H.radius τ / w * (b.re / μ) * I,
          zeroSign j * w / (Real.pi * H.radius τ ^ 2) * (b.im / μ))) := by
  have hτ0 : τ ∈ Ioo 0 1 := by
    rw [hτ]
    exact ⟨div_pos (by linarith [ht.2]) hμ, by rw [div_lt_one hμ]; linarith [ht.1]⟩
  have hτt : N.delay j - μ * τ = t := by
    rw [hτ]
    field_simp
    ring
  have hRB : H.radius τ < B := (H.strictMono_radius hτ0.2).trans hB
  have hs := N.axis_mem_source j (abs_lt.2 ⟨by linarith [H.radius_pos hτ0.1.le], hRB⟩)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = b.re / μ + μ * b.im * I := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = ⟨b.re / μ, zeroSign j * (b.im / μ)⟩ := ⟨_, rfl⟩
  have h0 : neckPoint w H.radius (((0 : ℝ) : ℂ) * y, τ) = spacePoint (H.radius τ, 0) := by
    simp [neckPoint]
  have h1 := hasDerivAt_neckPoint w H.radius τ y
  have h2 : HasDerivAt (fun s : ℝ => ((s : ℂ) * a, t)) (a, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const a).prodMk (hasDerivAt_const 0 t)
  have h3 : N.line j ∘ (fun s : ℝ => ((s : ℂ) * a, t)) =ᶠ[𝓝 0]
      N.handle j ∘ fun s : ℝ => neckPoint w H.radius (s * y, τ) := by
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, |(s * y).im| < H.stretch τ ^ 2 :=
      ((by fun_prop : Continuous fun s : ℝ => |(s * y).im|).tendsto' 0 0
        (by simp)).eventually_lt_const (pow_pos (H.stretch_pos τ) 2)
    have h4 : ∀ᶠ s : ℝ in 𝓝 0, neckPoint w H.radius (s * y, τ) ∈ ball 0 B :=
      h1.continuousAt.eventually_mem (isOpen_ball.mem_nhds
        (h0.symm ▸ (N.isScaled j).source_eq ▸ hs))
    filter_upwards [h3, h4] with s h3 h4
    refine Eq.trans (congrArg (N.line j) (Prod.ext ?_ hτt.symm))
      (N.line_eq_handle j _ τ hτ0.1 h3 h4)
    have h5 : zeroSign j * zeroSign j = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
    have h6 : μ * μ * (b.im / μ) = μ * b.im := by field_simp
    rw [ha, hy]
    apply Complex.ext
    · simp [pow_two]
    · simp [pow_two]
      linear_combination (-(s * μ * b.im)) * h5 - zeroSign j * zeroSign j * s * h6
  have ht0 : -δ < t := by linarith [N.lt_delay j, ht.1, mul_nonneg hμ.le hd]
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (((0 : ℝ) : ℂ) * a, t) :=
    ((N.isLineStrip j).contMDiffAt _ ⟨⟨ht0, ht.2⟩, by simpa using by positivity⟩).mdifferentiableAt
      (by simp)
  have h6 : MDifferentiableAt (𝓡 3) (𝓡 3) (N.handle j)
      (neckPoint w H.radius (((0 : ℝ) : ℂ) * y, τ)) := by
    rw [h0]
    exact ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
      ((N.handle j).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h7 := HasMFDerivAt.comp (0 : ℝ) (f := fun s : ℝ => ((s : ℂ) * a, t)) h5.hasMFDerivAt
    h2.hasFDerivAt.hasMFDerivAt
  have h8 := HasMFDerivAt.comp (0 : ℝ) (f := fun s : ℝ => neckPoint w H.radius (s * y, τ))
    h6.hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt
  have h9 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
    (h7.mfderiv.symm.trans (h3.mfderiv_eq.trans h8.mfderiv))
  have h10 : (((0 : ℝ) : ℂ) * a, t) = (0, t) := by simp
  have h11 : spacePoint (2 * Real.pi * H.radius τ / w * y.re * I,
      w / (Real.pi * H.radius τ ^ 2) * y.im) = spacePoint (2 * Real.pi * H.radius τ / w *
        (b.re / μ) * I, zeroSign j * w / (Real.pi * H.radius τ ^ 2) * (b.im / μ)) := by
    rw [hy]
    congr 2
    · simp
    · ring
  rw [← ha, ← h11, ← h10, ← h0]
  let E : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (((0 : ℝ) : ℂ) * a, t)
  let E' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) (neckPoint w H.radius (((0 : ℝ) : ℂ) * y, τ))
  exact (congrArg E (one_smul ℝ (a, (0 : ℝ))).symm).trans (h9.trans (congrArg E' (one_smul ℝ _)))

variable {N} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The axis of a handle is a part of the surface of a disc. -/
private theorem IsGuided.axis_mem_surface [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hd : 0 ≤ d) (hB : H.radius 1 < B) {γ : ℝ → ℝ} (hγ : StrictMono γ)
    (hγ0 : ∀ t ≥ 0, γ t = H.radius t) {r : ℝ} (hr : 0 ≤ r) (hr0 : r ≤ H.radius 0)
    {v : ℝ → M → Fin 3 → ℝ} (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hGv : ∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 r) →
      ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) {j : Fin g ⊕ Fin g}
    {s t τ : ℝ} (ht : N.delay j - μ < t) (hτ : τ = (N.delay j - t) / μ) (hτr : r < γ τ) :
    let p : ℝ × M := (s, N.handle j (spacePoint (γ τ, 0)))
    (p ∈ N.surface q ξ ∧ ∀ i, p.2 ∉ N.handle i '' closedBall 0 r) ∧
      (∀ᶠ x in 𝓝 p, v x.1 x.2 = (√(N.field x.2 ⬝ᵥ N.field x.2))⁻¹ • N.field x.2) ∧
      (N.delay j ≤ t → γ τ ≤ H.radius 0) ∧ (t < N.delay j → H.radius τ = γ τ ∧
        ξ j (s, t) = 0 ∧ (s, N.line j (ξ j (s, t), t)) = p) := by
  intro p
  have hD := N.delay_pos hμ hd j
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
  -- near the axis the field is at rest
  have h1 (hp : p ∈ N.surface q ξ ∧ ∀ i, p.2 ∉ N.handle i '' closedBall 0 r)
      (hp' : ∀ᶠ x in 𝓝 p.2, ∀ s, (G s).field x = N.field x) :
      ∀ᶠ x in 𝓝 p, v x.1 x.2 = (√(N.field x.2 ⬝ᵥ N.field x.2))⁻¹ • N.field x.2 := by
    filter_upwards [hGv p hp.1 hp.2, (continuous_snd.tendsto p).eventually hp'] with x ⟨k, h1⟩ h2
    rw [← h2 x.1]
    exact eq_inv_sqrt_smul (hv _ _) h1.1 h1.2
  rcases le_or_gt (N.delay j) t with h0 | h0
  · have h2 : γ τ ≤ H.radius 0 := by
      rw [← hγ0 0 le_rfl, hγ.le_iff_le, hτ]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
    have h3 : p ∈ N.surface q ξ ∧ ∀ i, p.2 ∉ N.handle i '' closedBall 0 r :=
      ⟨.inr ⟨j, γ τ, ⟨by linarith, h2⟩, rfl⟩,
        fun i => N.axis_notMem_ball hr ⟨hτr, h2.trans_lt hB0⟩ i j⟩
    exact ⟨h3, h1 h3 (h.eventually_field_eq_axis hμ hB0 j ⟨by linarith, h2⟩), fun _ => h2,
      fun h4 => absurd h4 h0.not_gt⟩
  · have ht0 : t ∈ Ico 0 (N.delay j) := by
      refine ⟨?_, h0⟩
      nlinarith [N.lt_delay j]
    have h2 : H.radius τ = γ τ := (hγ0 _ (hτ ▸ div_nonneg (by linarith) hμ.le)).symm
    have h3 := (h.isGuide j).curve_eq_zero s t ⟨ht.le, h0⟩
    have h4 : (s, N.line j (ξ j (s, t), t)) = p := by
      rw [h3, N.line_eq_axis j hμ hB ⟨ht.le, h0⟩, ← hτ, h2]
    have h5 := (h.curve_mem j hμ s ht0).2
    have h6 : p ∈ N.surface q ξ ∧ ∀ i, p.2 ∉ N.handle i '' closedBall 0 r :=
      h4 ▸ ⟨.inl (.inr ⟨j, t, ht0, rfl⟩), fun i => N.line_notMem_ball hB0 hr0 h5⟩
    refine ⟨h6, h1 h6 ?_, fun h7 => absurd h7 h0.not_ge, fun _ => ⟨h2, h3, h4⟩⟩
    rw [← h4]
    exact h.eventually_field_eq_line hμ h5 fun h7 => ht.not_ge h7.2

end AlignedField

/-- Behind a barrier, the rates of all raised handles have a common bound. -/
private theorem Handle.exists_abs_rate_le (H : Handle w d) (a₁ b₁ : ℝ) : ∃ C, ∀ H' : Handle w d,
    H.IsRaised H' a₁ b₁ → ∀ t ∈ Icc b₁ (H.tubeLength - 1 / 2), |H'.rate t| ≤ C := by
  have hρ := H.isRayProfile.contDiff_rate.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc b₁ (H.tubeLength - 1 / 2)) hρ.continuousOn
  refine ⟨C, fun H' hH' t ht => ?_⟩
  have h4 : closure (Ioi b₁) ⊆ {t | H'.rate t = H.rate t} :=
    closure_minimal (fun t ht => hH'.rate_eq t fun h => (mem_Ioi.1 ht).not_ge h.2)
      (isClosed_eq H'.isRayProfile.contDiff_rate.continuous hρ)
  rw [closure_Ioi] at h4
  rw [show H'.rate t = H.rate t from h4 ht.1]
  exact hC t ht

/-- Behind a barrier, the coefficients of the wall on the axis are bounded. -/
private theorem abs_axis_le {m c γ ρ : ℝ → ℝ} {T' l b K C τ : ℝ}
    (h : ∀ t ∈ Icc (-T') 0, |m t| ≤ K ∧ |c t| ≤ K) (h' : ∀ t ≤ -T', m t = ρ (γ t) ∧ c t = 0)
    (hγ : ∀ t ≤ -T', γ t = l + (t + T')) (hρ : ∀ t ∈ Icc b l, |ρ t| ≤ C) (hK : 0 ≤ K)
    (hτ : τ ≤ 0) (hb : b ≤ γ τ) : |m τ| ≤ max K C ∧ |c τ| ≤ max K C := by
  rcases le_or_gt τ (-T') with h5 | h5
  · obtain ⟨h6, h7⟩ := h' τ h5
    rw [h6, h7, abs_zero]
    exact ⟨(hρ (γ τ) ⟨hb, by linarith [hγ τ h5]⟩).trans (le_max_right _ _),
      hK.trans (le_max_left _ _)⟩
  · exact (h τ ⟨h5.le, hτ⟩).imp (·.trans (le_max_left _ _)) (·.trans (le_max_left _ _))

/-- **Charts behind the edges of a page**: the surface of a disc has coordinates that run from the
page along the lines and the axis of the handle. In them its linearised equation has a wall with a
barrier. The bounds do not depend on the barrier, and in the page nothing depends on the field. On
the axis the coordinates are the same for all discs, and the path along the axis is the same for all
handles. -/
theorem exists_edgeChart [T2Space M] {a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    (hH : ∀ t ≥ a₀, H.speed t = 1) (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) :
    ∃ Γ : Fin g ⊕ Fin g → EdgeAxis w d, (∀ i j, (Γ i).point = (Γ j).point) ∧
    ∀ j, (Γ j).IsAxis H a₁ b₁ j ∧ ∀ {K κ ℓ δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {q : ℂ → SymmetricProductSpace S g} {X : ℂ → ℂ},
    1 ≤ K → 0 < κ → 0 < ℓ → ℓ ≤ 1 → ℓ ≤ δ →
    (∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) → IsSqueeze w δ (P j) (ν j) →
    ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ} →
    (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X z).im| ≤ δ / 2 ∧ ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) →
    (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩)) →
    ∃ (K' α₀ : ℝ) (N₀ : Set (ℂ × ℂ)) (G₀ : ℂ × ℂ → ℂ × S) (J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
      1 ≤ K' ∧ IsSheetChart q N₀ G₀ J₀ ∧ (∀ z : ℂ, (z, 0) ∈ N₀ ↔ z.re ∈ Ioo 0 ℓ) ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
        G₀ (z, 0) = (⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩, P j (X z)) ∧
        ∀ y : ℂ, curveLead J₀ z y = I * y ∧ curveTurn J₀ z y = zeroSign j * y ∧
          let ν₀ := ν j (X z, 0)
          (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) G₀ (z, 0) ((0 : ℂ), y)) =
            (0, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (X z) ((√ν₀.im)⁻¹ • (y.re + y.im * ν₀) : ℂ))) ∧
      ∃ μ₀ > 0, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
        {H' : Handle w d} {ε μ η B : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : ℝ → M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ → μ ≤ ε →
        ε ≤ 1 / 4 → H.IsRaised H' a₁ b₁ → H.radius (d + 1) + 1 ≤ B → N.IsGuided K κ ℓ η q G ξ V →
        let c₁ : ℝ := 1 - 2 * ε + 2 * μ
        (∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) = X ((μ - t + s * I) / c₁)) →
        (∀ t y, v t y ⬝ᵥ v t y = 1) →
        (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
          ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2) →
        ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Set ℝ) (m c' : ℂ → ℝ)
          (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ) (x₀ x₁ : ℝ),
          IsSurfaceChart N.isFrame v K' {z | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} F₁ E A₁ A₁' Q ∧
          (∀ (J : Set ℝ) (κ' : ℝ), (∀ x ∈ J, K' * Real.exp (-κ / 2 * |x|) ≤ κ') →
            IsWallOperator K' κ' (ℓ / 2) (2 * μ) (zeroSign j) 1 (-1)
              {z | z.im ∈ J ∧ z.re < ℓ / 2} B₁ m c' A₁ A₁' Q) ∧
          (∀ α : ℝ, 0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, H'.rate t →
            IsBarrier α (2 * μ) {z | z.re < ℓ / 2} B₁ m x₀ x₁) ∧
          -- in the page
          (∀ z : ℂ, z.re ∈ Ioo 0 (ℓ / 2) → let G₁ x := F.pageMap (narrowPoint ε μ (G₀ x))
            let x : ℂ × ℂ := (z + μ / c₁, 0)
            F₁ z = G₁ x ∧ Q z = curveTerm J₀ (z + μ / c₁) ∧ ∀ y : ℂ,
              mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ x ((0 : ℂ), y) =
                tangentVector N.frame (G₁ x) (E z y)) ∧
          -- the points behind the edge, up to the barrier
          (∀ s : ℝ, ∀ t ∈ Ico 0 (N.delay j), x₀ < -t / c₁ ∧
            F₁ ((-t + s * I) / c₁) = (s, N.line j (ξ j (s, t), t))) ∧
          (∀ s : ℝ, ∀ r ∈ Icc a₁ (H.radius 0), ∃ x ∈ Icc x₁ 0, (b₁ < r → x₀ < x) ∧
            F₁ (x + s / c₁ * I) = (s, N.handle j (spacePoint (r, 0)))) ∧
          (∀ z : ℂ, z.re ∈ Ioo (x₁ - 8 * μ) 0 →
            (F₁ z).2 ∈ (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Ioc a₀ (H.radius 0) ∪
              N.line j '' lineDomain δ μ 0 (N.delay j)) ∧
          (∀ z : ℂ, z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2) → (F₁ z).1 = c₁ * z.im ∧
            F₁ z ∈ N.surface q ξ ∧ ∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧
          -- on the lines
          (∀ z : ℂ, z.re ∈ Ioo (-N.delay j / c₁) (ℓ / 2) → let q := edgeTime c₁ z
            let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
              else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
            F₁ z = (q.1, N.line j (ξ j q, q.2)) ∧
            m z = edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁ z ∧
            c' z = edgeShear c₁ (N.turn j) (ξ j) z ∧ ∀ y : ℂ, tangentVector N.frame (F₁ z) (E z y) =
              ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) (ξ j q, q.2)
                (guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ q y, (0 : ℝ))) :
                  ℝ × EuclideanSpace ℝ (Fin 3))) ∧
          -- on the axis
          x₀ < -N.delay j / c₁ ∧ -(N.delay j + K' * μ) ≤ c₁ * (x₁ - 8 * μ) ∧
          (Γ j).point ((N.delay j + c₁ * x₀) / μ) = b₁ ∧
          (Γ j).point ((N.delay j + c₁ * x₁) / μ) = a₁ ∧
          ∀ z : ℂ, z.re ∈ Ioc (x₁ - 8 * μ) (-N.delay j / c₁) → let τ := (N.delay j + c₁ * z.re) / μ
            F₁ z = (c₁ * z.im, N.handle j (spacePoint ((Γ j).point τ, 0))) ∧
            m z = c₁ / μ * (Γ j).mass H' τ ∧ c' z = c₁ / μ * (Γ j).shear H' τ ∧
            ∀ y : ℂ, A₁ z y = I * y ∧ A₁' z y = zeroSign j * y ∧ Q z y = (c₁ / μ : ℝ) *
                ((Γ j).shear H' τ * (y - conj y) - (Γ j).mass H' τ * I * conj y) ∧
              tangentVector N.frame (F₁ z) (E z y) = let y' := (Γ j).frame H' τ ((μ⁻¹ : ℝ) * y)
                ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint ((Γ j).point τ, 0))
                  (spacePoint (y'.re * I, y'.im))) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨T', γ, hT, hγ, hγ', hγ0, hγT, h2⟩ :=
    H.exists_isSurfaceChart_axis (o := o) hw (by linarith) ha₀ (by linarith) hab hb₁ hH
  have hγm := strictMono_of_deriv_pos hγ'
  obtain ⟨K₃, hK₃⟩ := H.exists_abs_rate_le a₁ b₁
  have hσ (j : Fin g ⊕ Fin g) : |zeroSign j| = 1 := by cases j <;> simp [zeroSign]
  choose K₂ hK₂ h2 using fun j => h2 (hσ j)
  choose! E₀ m₀ c₀ h2 using h2
  refine ⟨fun j => ⟨γ, E₀ j, m₀ j, c₀ j⟩, fun _ _ => rfl, fun j => ?_⟩
  replace hσ := hσ j
  replace hK₂ := hK₂ j
  replace h2 := h2 j
  dsimp -zeta only
  generalize K₂ j = K₂, E₀ j = E₀, m₀ j = m₀, c₀ j = c₀ at hK₂ h2 ⊢
  have hle (τ : ℝ) (hτ : γ τ ≤ H.tubeLength - 1 / 2) : τ ≤ -T' := by
    rwa [← hγm.le_iff_le, hγT _ le_rfl, neg_add_cancel, add_zero]
  refine ⟨⟨hγ.continuous, hγm, hγ0 0 le_rfl, ⟨-T', by linarith, by simp [hγT _ le_rfl]⟩,
    fun {H'} hH' τ hτ => ?_, max K₂ K₃, fun H' hH' τ hτ hb => ?_⟩, ?_⟩
  · obtain ⟨-, -, -, -, h3, -⟩ := h2 H' hH'
    obtain ⟨h4, h5, h6⟩ := h3 τ (hle τ hτ)
    refine ⟨h4, h5, h6, fun τ' hτ' => ?_⟩
    change γ τ' = γ τ + (τ' - τ)
    rw [hγT _ (hle τ hτ), hγT _ (hτ'.trans (hle τ hτ))]
    ring
  · obtain ⟨-, -, -, h3, h4, -⟩ := h2 H' hH'
    exact abs_axis_le h3 (fun t ht => (h4 t ht).imp_right And.left) hγT (hK₃ H' hH')
      (zero_le_one.trans hK₂) hτ hb
  intro K κ ℓ δ P ν q X hK hκ hℓ hℓ1 hℓδ hP hν hX hXK hXq
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  obtain ⟨K₁, N₀, G₀, J₀, hK₁, hJ₀, hN₀, hG₀, μ₁, hμ₁, h1⟩ :=
    exists_edgeLine (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) (a₀ := a₀) hw
      (by linarith) hK hκ.le hℓ hℓ1 hℓδ H hP hν hX hXK hXq
  obtain ⟨K₄, hK₄, hK₄'⟩ : ∃ K₄, 0 ≤ K₄ ∧ H.tubeLength + T' - a₁ + 8 ≤ K₄ :=
    ⟨_, abs_nonneg _, le_abs_self _⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = K₁ + K₂ + |K₃| + K₄ := ⟨_, rfl⟩
  have h01 : K₁ ≤ K₀ := by linarith [abs_nonneg K₃]
  have h02 : K₂ ≤ K₀ := by linarith [abs_nonneg K₃]
  have h03 : K₃ ≤ K₀ := by linarith [le_abs_self K₃]
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨K', α₀, hK', μ₂, hμ₂, h3⟩ := exists_isWallOperator_axis hκ.le hℓ (hK₁.trans h01) hT hγ hγ'
    hγT (a₀ := a₀) (by linarith) hab (by linarith)
  refine ⟨K' + K₀, α₀, N₀, G₀, J₀, by linarith, hJ₀, hN₀, hG₀, min μ₁ (min μ₂ (ℓ / 4)),
    lt_min hμ₁ (lt_min hμ₂ (by positivity)), ?_⟩
  intro thin F A H' ε μ η B N G ξ V v hμ hμ₀ hμε hε hH' hB hN c₁ hξX hv1 hGv
  have hc₁ : c₁ ∈ Icc (1 / 2) 1 := by
    have h4 : c₁ = 1 - 2 * ε + 2 * μ := rfl
    exact ⟨by linarith, by linarith⟩
  have hc0 : 0 < c₁ := one_half_pos.trans_le hc₁.1
  have hμ1 : μ ≤ μ₁ := hμ₀.trans (min_le_left _ _)
  have hμ2 : μ ≤ μ₂ := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμℓ : μ ≤ ℓ / 4 := hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD : μ < N.delay j := (lt_mul_of_one_lt_right hμ (by linarith)).trans (N.lt_delay j)
  have hr1 : H'.radius 1 < B := by
    rw [hH'.radius_eq]
    exact (H.strictMono_radius.monotone (by linarith)).trans_lt ((lt_add_one _).trans_le hB)
  have hB0 : H'.radius 0 < B := (H'.strictMono_radius zero_lt_one).trans hr1
  have hγR (t : ℝ) (ht : 0 ≤ t) : γ t = H'.radius t := by rw [hγ0 t ht, hH'.radius_eq]
  have haR : a₀ ≤ H'.radius 0 := by
    rw [← hγR 0 le_rfl]
    linarith [hγm (neg_neg_of_pos hT), hγT _ le_rfl]
  obtain ⟨hDμ, E₁, B₁, A₁, A₁', Q, hch, hFl, hwall, hpg, hm, hfr, hend⟩ := h1 hμ hμ1 hμε hε
    hH'.stretch_eq haR hB0 hN hξX hv1 hGv
  obtain ⟨hm₀, hc₀, hm1, hmK, hmT, hax⟩ := h2 H' hH'
  have hDℓ : -(N.delay j - μ) / c₁ < ℓ - 2 * μ :=
    (div_neg_of_neg_of_pos (by linarith) hc0).trans (by linarith)
  obtain ⟨B₂, m₁, c₂, A₂, A₂', Q₂, x₀, x₁, hx₀, hx₁, hop, hbar, hleft, hright⟩ := h3 hσ hμ hμ2 hc₁
    hD (hDμ.trans' (by gcongr)) hm₀ hc₀ (fun t ht => (hm1 t ⟨ht.1, by linarith [ht.2]⟩).imp_right
      And.left) (fun t ht => ⟨(hmK t ht).1.trans h02, (hmK t ht).2.trans h02⟩)
        (fun t ht => (hmT t ht).imp_right And.left)
        (fun t ht => (hH1 t ht).symm.le.trans (hH'.rate_le t))
        (fun t ht => (hK₃ H' hH' t ht).trans h03) (fun J κ' hJ => (hwall J κ'
          fun x hx => le_trans (by gcongr) (hJ x hx)).mono subset_rfl h01 (by positivity) le_rfl
            fun z hz => ⟨by linarith [hz.1.2], le_trans (by positivity) (hJ _ hz.2)⟩)
              (fun z hz => (hm z ⟨hz.1, by linarith [hz.2]⟩ hz.2).1) fun z hz => by
                obtain ⟨h4, h5, h6, h7⟩ := hend z ⟨hz.1, hz.2.trans hDℓ⟩ hz.2
                exact ⟨h4, h5, h6, fun b => ⟨(h7 b).1, (h7 b).2.1⟩⟩
  -- the chart along the axis
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ → ℝ, ∀ z, τ z = (N.delay j + c₁ * z.re) / μ := ⟨_, fun _ => rfl⟩
  obtain ⟨Fa, hFa⟩ : ∃ Fa : ℂ → ℝ × M, ∀ z, Fa z =
    (c₁ * z.im, N.handle j (spacePoint (γ (τ z), 0))) := ⟨_, fun _ => rfl⟩
  obtain ⟨hx₁D, hτγ⟩ := lt_axis_point hγm hT hγT hμ hc₁ ha₁ (by linarith) hx₁
  have hτγ (z : ℂ) (hz : x₁ - 8 * μ < z.re) : a₀ + 1 < γ (τ z) := hτ z ▸ hτγ z.re hz
  have hpt (z : ℂ) (hz : z.re ∈ Ioo (x₁ - 8 * μ) (-(N.delay j - μ) / c₁)) :=
    hN.axis_mem_surface hμ (by linarith) hr1 hγm hγR (by linarith) haR hv1 hGv (j := j)
      (s := c₁ * z.im) (t := -c₁ * z.re) (τ := τ z) (by linarith [(lt_div_iff₀ hc0).1 hz.2])
        (by rw [hτ]; ring) (by linarith [hτγ z hz.1])
  have hτ1 (z : ℂ) (hz : z.re < -(N.delay j - μ) / c₁) : τ z < 1 := by
    rw [hτ, div_lt_one hμ]
    linarith [(lt_div_iff₀ hc0).1 hz]
  obtain ⟨Ea, Aa, Aa', Ca, hcha, hcha'⟩ := hax (N.isScaled j) hμ hc₁ (v := v)
    (U := {z | z.re ∈ Ioo (x₁ - 8 * μ) (-(N.delay j - μ) / c₁)})
    (isOpen_Ioo.preimage continuous_re) hτ hFa fun z hz => ⟨(hτ1 z hz.2).trans (by linarith),
      (lt_add_one a₀).trans (hτγ z hz.1), (hγm (hτ1 z hz.2)).trans (hγR 1 zero_le_one ▸ hr1),
        hFa z ▸ (hpt z hz).2.1⟩
  have hcha1 : IsSurfaceChart N.isFrame v (K' + K₀)
      {z | z.re ∈ Ioo (x₁ - 8 * μ) (-(N.delay j - μ) / c₁)} Fa Ea A₂ A₂' Q₂ :=
    (hcha.mono hcha.isOpen subset_rfl (by linarith)).congr fun z hz => by
      obtain ⟨-, -, h4⟩ := hright z hz.2 (by simpa only [hτ] using (hτγ z hz.1).le)
      refine ⟨rfl, rfl, ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_,
        ContinuousLinearMap.ext fun b => ?_⟩
      · rw [(h4 b).1, (hcha' z hz b).1]
      · rw [(h4 b).2.1, (hcha' z hz b).2.1]
      · rw [(h4 b).2.2, (hcha' z hz b).2.2.1, hτ]
  have hch1 := (hch.mono hch.isOpen subset_rfl (by linarith : K₁ ≤ K' + K₀)).congr
    fun z hz => ⟨rfl, rfl, (hleft z hz).2.2⟩
  -- both parts
  have hbc : -N.delay j / c₁ < -(N.delay j - μ) / c₁ := by
    rw [div_lt_div_iff_of_pos_right hc0]
    linarith
  have hcℓ : -(N.delay j - μ) / c₁ ≤ ℓ / 2 :=
    (div_neg_of_neg_of_pos (by linarith) hc0).le.trans (by linarith)
  have hta (z : ℂ) (hz : z.re ≤ -N.delay j / c₁) : N.delay j ≤ -c₁ * z.re := by
    linarith [(le_div_iff₀ hc0).1 hz]
  have htl (z : ℂ) (hz : -N.delay j / c₁ < z.re) : -c₁ * z.re < N.delay j := by
    linarith [(div_lt_iff₀ hc0).1 hz]
  obtain ⟨F₁, E, hch2, hF₁a, hF₁l⟩ := exists_union hbc hcℓ hcha1 hch1 (fun z hz => by
    have hz' : z.re ∈ Ioo (x₁ - 8 * μ) (-(N.delay j - μ) / c₁) := ⟨by linarith [hz.1], hz.2⟩
    obtain ⟨h4, -, h6⟩ := (hpt z hz').2.2.2 (htl z hz.1)
    refine ⟨(hFa z).trans h6.symm, ContinuousLinearMap.ext fun y => ?_⟩
    have h7 := N.mfderiv_line_eq hμ (by linarith) hδ hr1 j (t := -c₁ * z.re)
      ⟨by linarith [(lt_div_iff₀ hc0).1 hz.2], htl z hz.1⟩ (τ := τ z) (by rw [hτ]; ring) y
    rw [h4] at h7
    have h8 : τ z ∈ Ico 0 d := ⟨hτ z ▸ div_nonneg (by linarith [htl z hz.1]) hμ.le,
      (hτ1 z hz.2).trans (by linarith)⟩
    have h9 := ((hend z ⟨hz.1, hz.2.trans hDℓ⟩ hz.2).2.2.2 y).2.2
    refine eq_of_tangentVector_eq N.isFrame (hcha' z hz' y).2.2.2 h9 (h6.trans (hFa z).symm)
      (h7.trans ?_)
    have h10 : E₀ H' (τ z) ((μ⁻¹ : ℝ) * y) = (2 * Real.pi * H.radius (τ z) / w * (y.re / μ) : ℝ) +
        (zeroSign j * w / (Real.pi * H.radius (τ z) ^ 2) * (y.im / μ) : ℝ) * I := by
      rw [(hm1 _ h8).2.2, re_ofReal_mul, im_ofReal_mul]
      push_cast
      ring
    have h11 (a b : ℝ) : spacePoint ((a + b * I : ℂ).re * I, (a + b * I : ℂ).im) =
      spacePoint (a * I, b) := by simp
    rw [h10, hγ0 _ h8.1, h11]
    push_cast
    rfl)
      fun z z' hz hz' h4 => by
        exact N.line_ne_axis hB0 (hFl z' hz').2 ⟨by linarith [hτγ z hz.1],
          (hpt z ⟨hz.1, hz.2.trans_lt hbc⟩).2.2.1 (hta z hz.2)⟩
            (congrArg Prod.snd ((hFa z).symm.trans h4)).symm
  have hF (z : ℂ) (hz : z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)) : (F₁ z).1 = c₁ * z.im ∧
      F₁ z ∈ N.surface q ξ ∧ ∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀ := by
    rcases le_or_gt z.re (-N.delay j / c₁) with h4 | h4
    · rw [(hF₁a z h4).1, hFa]
      exact ⟨rfl, (hpt z ⟨hz.1, h4.trans_lt hbc⟩).1⟩
    · rw [(hF₁l z h4).1]
      exact ⟨rfl, (hFl z ⟨h4, hz.2⟩).1, fun i => N.line_notMem_ball hB0 haR (hFl z ⟨h4, hz.2⟩).2⟩
  have hDc : -N.delay j / c₁ < 0 := div_neg_of_neg_of_pos (by linarith) hc0
  obtain ⟨hx₀D, -⟩ := lt_axis_point hγm hT hγT hμ hc₁ (sub_add_cancel b₁ 9).le (by linarith) hx₀
  refine ⟨F₁, E, B₂, m₁, c₂, A₂, A₂', Q₂, x₀, x₁, hch2, fun J κ' hJ => ?_, hbar, fun z hz => ?_,
    fun s t ht => ?_, fun s r hr => ?_, fun z hz => ?_, hF, fun z hz => ?_, hx₀D, ?_, hx₀, hx₁,
      fun z hz => ?_⟩
  · exact (hop J κ' fun x hx => le_trans (by gcongr; linarith) (hJ x hx)).mono subset_rfl
      (by linarith) (by positivity) le_rfl fun z hz =>
        ⟨hz.2.le, le_trans (by positivity) (hJ _ hz.1)⟩
  · obtain ⟨h4, h5, h6⟩ := hpg z ⟨hDc.trans hz.1, by linarith [hz.2]⟩ hz.1
    obtain ⟨h7, h8⟩ := hF₁l z (hDc.trans hz.1)
    rw [h7, h8, (hleft z ⟨hDc.trans hz.1, hz.2⟩).2.2.2.2]
    exact ⟨h4, h5, h6⟩
  · have h4 : ((-t + s * I) / c₁ : ℂ).re = -t / c₁ := by simp
    have h5 : ((-t + s * I) / c₁ : ℂ).im = s / c₁ := by simp
    have h6 : -N.delay j / c₁ < -t / c₁ := (div_lt_div_iff_of_pos_right hc0).2 (neg_lt_neg ht.2)
    have h7 : -c₁ * (-t / c₁) = t := by field_simp
    refine ⟨hx₀D.trans h6, ?_⟩
    have h8 : edgeTime c₁ ((-t + s * I) / c₁) = (s, t) := by
      rw [edgeTime, h4, h5, h7, mul_div_cancel₀ _ hc0.ne']
    exact (hF₁l _ (h4 ▸ h6)).1.trans (congrArg (fun q => (q.1, N.line j (ξ j q, q.2))) h8)
  · obtain ⟨x, hx, h4, hxr⟩ := exists_axis_place hγ.continuous hγm (hγ0 0 le_rfl) hμ hc0 hx₀ hx₁
      hx₁D.le hr
    have h5 : (x + s / c₁ * I : ℂ).re = x := by simp
    have h6 : (x + s / c₁ * I : ℂ).im = s / c₁ := by simp
    refine ⟨x, ⟨hx.1, hx.2.trans hDc.le⟩, h4, ?_⟩
    rw [(hF₁a _ (h5.trans_le hx.2)).1, hFa, hτ, h5, h6, mul_div_cancel₀ _ hc0.ne']
    exact congrArg (fun r : ℝ => (s, N.handle j (spacePoint (r, 0)))) hxr
  · rcases le_or_gt z.re (-N.delay j / c₁) with h4 | h4
    · refine .inl ⟨γ (τ z), ⟨by linarith [hτγ z hz.1], ?_⟩, ?_⟩
      · exact hH'.radius_eq ▸ (hpt z ⟨hz.1, h4.trans_lt hbc⟩).2.2.1 (hta z h4)
      · rw [(hF₁a z h4).1, hFa]
    · refine .inr ⟨_, ⟨⟨?_, htl z h4⟩, (hFl z ⟨h4, by linarith [hz.2]⟩).2.2⟩,
        (congrArg Prod.snd (hF₁l z h4).1).symm⟩
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc0) hz.2
  · obtain ⟨h4, h5⟩ := hF₁l z hz.1
    obtain ⟨h6, h7, -⟩ := hleft z hz
    rw [h4, h5]
    exact ⟨rfl, h6, h7, hfr z ⟨hz.1, by linarith [hz.2]⟩⟩
  · exact le_mul_axis_place hγm hγT hμ hc₁.2 (by linarith) hx₁ (by linarith [abs_nonneg K₃])
  · have h4 : z.re ∈ Ioo (x₁ - 8 * μ) (-(N.delay j - μ) / c₁) := ⟨hz.1, hz.2.trans_lt hbc⟩
    obtain ⟨h5, h6⟩ := hF₁a z hz.2
    obtain ⟨h7, h8, h9⟩ := hright z h4.2 (by simpa only [hτ] using (hτγ z hz.1).le)
    rw [h5, h6, ← hτ]
    simp only [← hτ] at h7 h8 h9
    exact ⟨hFa z, h7, h8, fun y => ⟨(h9 y).1, (h9 y).2.1, (h9 y).2.2, (hcha' z h4 y).2.2.2⟩⟩

end SeibergWitten.HeegaardPlug
