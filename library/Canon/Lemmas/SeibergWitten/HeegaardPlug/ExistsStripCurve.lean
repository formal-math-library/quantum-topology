/-
Strips with walls are a wide curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.AtlasBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.StripAtlas
import Canon.Lemmas.SeibergWitten.VortexSurface.StripBarriers

/-!
# Strips with walls are a wide curve

The lines that slide in a neck are holomorphic over the pages: the only potential there is that of
the frame in which functions are read. We show that such strips, with walls behind their edges, are
a wide curve.

## Main results

* `SeibergWitten.VortexSurface.AreStrips.exists_isStripCurve`: **strips with walls are a wide
  curve.**
-/

open Complex FloerAnalysis Manifold FurtherProofs.InstantonKnot SeibergWitten.DiscSurface
open SeibergWitten.HeegaardPlug SeibergWitten.LargeField Set
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}

/-- The pages and sheets read the potential only over the strip. -/
private theorem isAtlas_congr {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {K r ℓ : ℝ} {Z : Set ℂ} {p q : Fin g → Bool → ℝ} {π₀ : ℝ × Y → ℂ}
    {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {m c : Fin g → ℝ × ℝ →ᵇ ℝ} {X : EdgeSheets Y g}
    (h : X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S m c)
    (hR : IsRetraction e σ d foot R) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, S' (x, t) = S (x, t)) :
    X.IsAtlas he u v Ω σ P B d foot K r ℓ Z p q π₀ L₀ L₀' S' m c :=
  { h with
    exists_isStripLift := h.exists_isStripLift.imp fun _ hl =>
      hl.congr hR (fun _ => subset_rfl) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ z hz =>
        ⟨rfl, rfl, hS _ ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩ _⟩
    term_eq := fun i s z hz h0 => by
      rw [hS _ h0]
      exact h.term_eq i s z hz h0 }

/-- **Strips with walls are a wide curve**, if they are holomorphic over the pages. The potential
`S₁` is that of the frame `G` of the pages. The wide curve is any one that has these walls, this
potential and the maps of the strips. -/
theorem AreStrips.exists_isStripCurve [T2Space Y] [CompactSpace Y] {K κ h r ℓ K₀ K₁ : ℝ}
    {τ : Fin g ≃ Fin g} {p : Fin g → ℂ} {x q q' : Fin g → Bool → ℝ} {F : Fin g → ℂ → ℝ × Y}
    {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B : Fin g → Set ℝ} {m c : Fin g → ℂ → ℝ}
    {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {a : Fin g → Bool → ℂ}
    {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hF : AreStrips he v K κ h r τ p x q q' F E B m c A A' C)
    (hC : ∀ i z, z.re ∈ Icc 0 1 → C i z = 0) (hK : 1 ≤ K) (hκ : 0 ≤ κ) (hr : r ∈ Ioc 0 1)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hK₀ : 1 ≤ K₀) (hG : IsPageFrame τ p ℓ K₀ a G)
    (hS₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t b, G s (S₁ (s, t) b) = -(I • deriv G s b))
    (hK₁ : 4 * K₀ ^ 2 * K ^ 6 ≤ K₁) :
    ∃ (D : Fin g → Set ℝ) (W W' V V' : Fin g → ℝ × ℝ →ᵇ ℝ),
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (q' (τ i) false - r) 0 →
        W (τ i) (z.re, z.im) = m i z ∧ V (τ i) (z.re, z.im) = c i z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (q' i true + r) →
        W i (z.re, z.im) = -m i z ∧ V i (z.re, z.im) = c i z) ∧
      (∀ α β : ℝ, (∀ i, α ≤ q' i false - r ∧ q' i true + r ≤ β) →
        HasBarriers r α β h W V x q q' ∧ ∀ i, IsHighWall r α β (D i) (W i) (q i) (q' i) ∧
          IsSlowWall (2 * K) (3 * κ) r α β (D i) (W i) (W' i) (V i) (V' i)) ∧
      ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ P P' : ℝ → Y → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      IsCurveSetting he u v Ω σ P P' d foot R →
      (∀ i z, z.re ∈ Ioo (q' (τ i) false - 2 * r) (q' i true + 2 * r) →
        F i z ∈ interior Ω ∧ σ (F i z).1 (F i z).2 = 0) →
      ∃ (π₀ : ℝ × Y → ℂ) (L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
        (k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n n' : Fin g → ℂ → ℂ) (S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ),
        let X₁ := stripSheets τ a F (fun i z => (derivMap e σ (F i z)).comp (E i z)) k' n' S₂
        X₁.IsAtlas he u v Ω σ P P' d foot K₁ r ℓ ∅ x q' π₀ L₀ L₀' S₁ W V ∧
        (∀ y, (π₀ y).re ∈ Icc 0 1 → ∃ i, F i (π₀ y) = y) ∧
        (∀ i z, z.re ∈ Ioo (q' (τ i) false - r) (q' i true + r) →
          (z.re ∈ Iic (x (τ i) false) ∪ Icc 0 1 ∪ Ici (x i true) → n i z = 1 ∧ n' i z = 1) ∧
          ∀ (b : ℂ) (h : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F i) z (1 : ℂ) =
            tangentVector e (F i z) h → h * k' i z b =
              -(imQ (v (F i z).1 (F i z).2) * derivMap e σ (F i z) (E i z (n i z * b)))) ∧
        ∀ X : WideCurve Y g, X.v = v → X.Ω = Ω → X.σ = σ → X.P = P → X.B = P' → X.d = d →
          X.foot = foot → X.Z = ∅ → X.S = S₁ → X.m = W → X.c = V →
          X₁.IsJoined r ℓ q' π₀ L₀ L₀' X.π X.L X.L' →
            IsStripCurve he u K₁ r ℓ τ a G x q' F E m c A A' C π₀ L₀ L₀' k' n n' S₂ X := by
  obtain ⟨D, W, W', V, V', hWl, hWr, hWb, hwall⟩ := hF.exists_isSlowWall (by linarith) hκ hr
  obtain ⟨S₂, -, hS₂, hatlas⟩ := hF.exists_isAtlas hK hκ hr hℓ hK₀ hG hS₁ hWl hWr
  have hS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : S₁ (s, t) = S₂ (s, t) := by
    ext1 b
    refine (hG.bijective s).1 ?_
    ext i
    have h1 := hS₂ ⟨s, t⟩ hs b i
    rw [hS₁ s hs t b, h1, hC i ⟨s, t⟩ hs]
    simp
  refine ⟨D, W, W', V, V', hWl, hWr, hwall, fun {u Ω σ P P' d foot R} hset hΩ => ?_⟩
  obtain ⟨π₀, L₀, L₀', k', n, n', S₃, hX, hπ, hpage, hfactor⟩ := hatlas hset hΩ
  have hX' := (isAtlas_congr hX hset.isRetraction hℓ.1.le hS).of_le subset_rfl
    (by positivity) hK₁
  refine ⟨π₀, L₀, L₀', k', n, n', S₃, hX', hπ, fun i z hz =>
    ⟨(hfactor i z hz).2.1, (hfactor i z hz).2.2.2⟩, ?_⟩
  rintro X rfl rfl rfl rfl rfl rfl rfl hZ rfl rfl rfl hjoin
  exact
    { isAtlas := by rw [hZ]; exact hX'
      isJoined := hjoin
      zero := hΩ
      exists_eq := hπ
      page := hpage
      factor := hfactor
      wall_left := hWl
      wall_right := hWr
      wall_behind := hWb }

end SeibergWitten.VortexSurface
