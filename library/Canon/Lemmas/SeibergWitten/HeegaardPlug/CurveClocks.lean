/-
The clocks of discs on their wide curves, with their signs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerSettings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SignedClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSigns

/-!
# Clocks of wide curves

A clock of a holomorphic disc is a clock of the wide curves with the surface of the disc. On the
wide strip the linearised equation with this clock has the sign of the disc.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isClock_wideCurve`: **the clocks of wide curves.**
* `SeibergWitten.HeegaardPlug.IsDiscClock.sign_eq`: **the sign of a disc on its wide strip.**
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.InstantonKnot
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {X₀ : Fin g ⊕ Fin g → ℂ → ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n i : ℕ}

/-- **The clocks of a disc are clocks of its wide curves.** The numbers `A'` and `t₀` do not depend
on the curve. -/
theorem exists_isClock_wideCurve (hD : IsPlugDiagram a b c T) (D : RegularDisc p a b z x y u n)
    (C : Fin i → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
    (j : Fin i) (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ))
    (Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) (A : ℝ) :
    ∃ A' t₀ : ℝ, 0 < t₀ ∧
      (IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X₀ →
      IsDiscFrame D.chart D.curve G →
      ∀ t ≤ t₀, ∀ {B₀ : Set M} {H' : Handle w d} {μ B η K' κ' ℓ' δ₁ η₁ : ℝ}
      {C' : ℕ → ℝ} {N : AlignedField F B₀ H' P ν ε δ μ B} {v : (y : M) → TangentSpace (𝓡 3) y}
      {G₁ G₂ : ExactField o} {x' : SymmetricProductSpace S g} {k m : ℕ} {σ₀ : Option ℂ}
      {R : N.RigidSurface K' κ' ℓ' C' η (fun ζ => stripForm u (ζ.re, ζ.im)) v G₁ G₂ x' k m i δ₁ η₁
        σ₀}, R.HasClocks C →
      ∀ {Ω Z : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M}
        {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {D' : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
          (fun ζ => stripForm u (ζ.re, ζ.im)) X₀ t}, R.IsSetting Ω Z σ P' B' d' foot R' D' →
      ∀ {Γ : Fin g ⊕ Fin g → EdgeAxis w d} {K₁ ℓ₁ : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
        {X : WideCurve M g}, D'.IsWideCurve D G Γ K₁ ℓ₁ x₀ x₁ X → interior X.Ω ⊆ Ω →
        ‖X.S - Q‖ ≤ t₀ →
      ∀ {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ},
        let m₀ : ℝ := -μ / (1 - 2 * ε)
        let k₀ : ℝ := (1 - 2 * ε + 2 * μ) / (1 - 2 * ε)
        let T : Set ℂ := (fun ζ : ℂ => m₀ + k₀ * ζ) '' (tsupport (C j).re ×ℂ tsupport (C j).im)
        Disjoint T X.Z → IsDiscClock D (C j) G m₀ k₀ Q A θ →
        tsupport (fun p : ℝ × M => clockField N.isFrame (R.weight j) (R.test j) p.1 p.2) ⊆
          interior X.Ω →
          X.IsClock N.isFrame v A' (R.weight j) (R.test j) T θ) := by
  by_cases hPG : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X₀ ∧
    IsDiscFrame D.chart D.curve G
  swap
  · exact ⟨0, 1, one_pos, fun hP hG => (hPG ⟨hP, hG⟩).elim⟩
  obtain ⟨hP, hG⟩ := hPG
  have hC := (C j).isStripClock
  have hε := hP.mem_Ioc
  obtain ⟨A', t₁, ht₁, h⟩ := hP.exists_isClock hD D (C j) hG Q A
  obtain ⟨ρ, hρ, hCρ⟩ := (isCompact_Icc.of_isClosed_subset (isClosed_tsupport (C j).re)
    (hC.tsupport_subset.trans Ioo_subset_Icc_self)).exists_cthickening_subset_open isOpen_Ioo
      hC.tsupport_subset
  refine ⟨A', min t₁ (ρ / 4), by positivity, fun _ _ t ht => ?_⟩
  obtain ⟨ht₁, htρ⟩ := le_min_iff.1 ht
  intro B₀ H' μ B η K' κ' ℓ' δ₁ η₁ C' N v G₁ G₂ x' k m σ₀ R hR Ω Z σ P' B' d' foot R' D' hset
    Γ K₁ ℓ₁ x₀ x₁ X hX hΩ hS θ m₀ k₀ T hT hθ hsupp
  have hμρ : D'.μ ≤ ρ / 4 := D'.le.trans htρ
  have hX' := hX.ofLE ht₁
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, rfl⟩ := hset
  obtain ⟨hv, hσ, -, -, -, hfoot⟩ := hX'.setting_eq
  obtain ⟨r, E, π, N₁, N₂, F₁, E', k', n₁, n₂, S₀, B₁, m', c', hZE, -, hE, hm, -, -, -, -, hj⟩ :=
    hX'.exists_isAtlas
  obtain ⟨hw, χ, hχ, hχ'⟩ := hR j
  have hrect : tsupport (C j).re ×ℂ tsupport (C j).im ⊆ E := fun ζ hζ => by
    have h1 : μ ≤ ρ / 4 := hμρ
    have h2 (s : ℝ) (hs : |s| ≤ ρ) : ζ.re + s ∈ Ioo 0 1 :=
      hCρ (mem_cthickening_of_dist_le _ ζ.re _ _ hζ.1 (by simpa [Real.dist_eq] using hs))
    have h3 := h2 ρ (abs_of_pos hρ).le
    have h4 := h2 (-ρ) (by rw [abs_neg, abs_of_pos hρ])
    have h5 : (m₀ + k₀ * ζ : ℂ).re = (-μ + (1 - 2 * ε + 2 * μ) * ζ.re) / (1 - 2 * ε) := by
      rw [add_re, ofReal_re, re_ofReal_mul]
      ring
    have h6 : discPlace ε μ (m₀ + k₀ * ζ) ∈ E := hZE _ (by
      have h7 : 0 < 1 - 2 * ε := by linarith [hε.2]
      rw [h5]
      constructor
      · refine div_pos ?_ h7
        nlinarith [h4.1, hε.2]
      · rw [div_lt_one h7]
        nlinarith [h3.2, hε.2]) fun h => disjoint_left.1 hT ⟨ζ, hζ, rfl⟩ (interior_subset h)
    rwa [discPlace_add_mul (by linarith [hε.2]) (by linarith [hε.2])] at h6
  rw [hw, hχ] at hsupp ⊢
  refine h _ hE hm hrect hχ' hθ.norm_le hθ.apply_eq hθ.isInvertible hθ.norm_le_mul
    (hS.trans (min_le_left _ _)) hv hσ hfoot hΩ hsupp fun p hp => ?_
  obtain ⟨h1, h2, -⟩ := hj.page p hp
  exact ⟨h1, fun b => DFunLike.congr_fun h2 b⟩

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **The sign of a disc on its wide strip**, with one of its clocks. -/
theorem IsDiscClock.sign_eq {D : RegularDisc p a b z x y u n} {K : Set S}
    {C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {m k A : ℝ}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ} (hθ : IsDiscClock D C G m k Q A θ)
    (hQ : ‖Q‖ ≤ A) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {v : (y : M) → TangentSpace (𝓡 3) y} {Z : StripSize g} {X : WideCurve M g} {A' : ℝ}
    {q₀ q₁ q₂ : Fin g → Bool → ℝ}
    (hX : X.IsWide he v Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h q₀ q₁ q₂) {K' L : ℝ} (hK : Z.K ≤ K')
    {𝓛 : Type*} {b₀ : 𝓛 → IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    {b' : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g 0 1))
      (SquarePaths (IntervalFunctions g 0 1))}
    {τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
      (SquarePaths (IntervalFunctions g Z.α Z.β))}
    (hτ : KeepsWideSigns 1 K' Z.κ Z.r L A Z.c_pos b₀ b' τ τ') (hS : ‖X.S - Q‖ ≤ L) {s t : 𝓛}
    (hQs : Tendsto (pageStripTerm 0 1 Q) atBot (𝓝 (b₀ s)))
    (hQt : Tendsto (pageStripTerm 0 1 Q) atTop (𝓝 (b₀ t)))
    (hs : Tendsto (X.stripTerm Z) atBot (𝓝 (b' s)))
    (ht : Tendsto (X.stripTerm Z) atTop (𝓝 (b' t))) :
    let S := clockOperator Z.green (X.stripTerm Z) (Z.clock θ)
    S.IsInvertible ∧ τ' s t (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) =
      τ s t ((clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
        (0 : (Fin 0 → ℝ) →L[ℝ] _)) := by
  intro S
  obtain ⟨h1, h2⟩ := hX.sign_eq (s := s) (t := t) hK (@hτ) hQ hQs hQt hS hs ht hθ.norm_le
    hθ.isInvertible hθ.norm_le_mul
  refine ⟨?_, h2⟩
  have h3 : S = S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _) ∘L .inl ℝ _ _ :=
    (ContinuousLinearMap.coprod_comp_inl _ _).symm
  rw [h3]
  exact h1.comp ⟨.equivOfInverse (.inl ℝ _ _) (.fst ℝ _ _) (fun _ => rfl)
    fun _ => Prod.ext rfl (Subsingleton.elim _ _), rfl⟩

end SeibergWitten.HeegaardPlug
