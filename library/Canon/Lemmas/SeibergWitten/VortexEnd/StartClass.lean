/-
Approximate solutions of the Seiberg-Witten equations near surfaces with a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleEstimate
import Canon.Lemmas.SeibergWitten.VortexEnd.StripParts

/-!
# Approximate solutions near surfaces with a wide strip

A large perturbation of the Seiberg-Witten equations has approximate solutions with vortices along a
surface. If functions on a wide strip are normal fields along a part of the surface, then the
formal adjoint of the linearised equations is bounded below beside their modes.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isStartClass`
-/

open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Modes

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B q : ℝ → Y → ℍ[ℝ]} {d κ : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ}

/-- The mode of a normal field for the scale `-ρ` is the opposite one. -/
private theorem unitMode_neg (hf : IsProfile κ f) (ρ t : ℝ) (y : Y) :
    unitMode he u v κ f σ d foot q (-ρ) t y = -unitMode he u v κ f σ d foot q ρ t y := by
  have h1 (x : ℝ) : f (-x : ℝ) = f x := hf.eq_of_norm_eq _ _ (by simp)
  have h2 (x : ℝ) : VortexSurface.slope f (-x) = VortexSurface.slope f x := by
    have h3 := deriv_comp_neg (fun s : ℝ => f s) x
    simp only [h1] at h3
    rw [VortexSurface.slope, VortexSurface.slope, h3, div_neg, neg_div]
  simp only [unitMode, VortexSurface.mode, modeValue, neg_mul, h1, h2, neg_sq, neg_smul, smul_neg]

variable [T2Space Y] [CompactSpace Y]

/-- The modes of a normal field are smooth with compact support, for all scales. -/
private theorem isTestField_unitMode (hf : IsProfile κ f)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {Z : Set (ℝ × Y)} (hZ : IsClosed Z)
    (hZΩ : Z ⊆ interior Ω) (hq : IsTestField univ q)
    (hqZ : ∀ t y, σ t y = 0 → q t y ≠ 0 → (t, y) ∈ Z) (ρ : ℝ) :
    IsTestField univ (unitMode he u v κ f σ d foot q ρ) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have h1 := isTestField_normalField hn hS.contMDiff (isTestField_spread_of_mem hn hn1 hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hZ
    (hZΩ.trans interior_subset) hq hqZ)
  have h2 {ρ : ℝ} (hρ : 0 < ρ) : IsTestField univ (unitMode he u v κ f σ d foot q ρ) :=
    (isTestField_mode hf hρ hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection.contMDiff
      hS.isNormalSection.imQ_mul ⟨h1.1, h1.2.1, subset_univ _⟩).smul _
  rcases lt_trichotomy ρ 0 with h | rfl | h
  · have h3 : unitMode he u v κ f σ d foot q ρ = (-1 : ℝ) • unitMode he u v κ f σ d foot q (-ρ) :=
      funext₂ fun t y => by
        rw [Pi.smul_apply, Pi.smul_apply, unitMode_neg hf, neg_one_smul, neg_neg]
    exact h3 ▸ (h2 (neg_pos.2 h)).smul _
  · have h3 : unitMode he u v κ f σ d foot q 0 = (0 : ℝ) • unitMode he u v κ f σ d foot q 1 :=
      funext₂ fun t y => by simp [unitMode, VortexSurface.mode, modeValue]
    exact h3 ▸ (h2 one_pos).smul _
  · exact h2 h

end Modes

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Approximate solutions near a surface with a wide strip.** Functions on the strip are normal
fields along a part of the surface that is far from the multiple orbits and from the set where
nothing moves. The columns are the modes of clocks that do not meet the strip. -/
theorem StillSet.HasSurface.exists_isStartClass {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {f : ℂ → ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ} {K : ℝ},
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ → N.HasSurface v μ T k m m' ν V Z a a' σ₀ →
      IsProfile κ f → (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertibleWith χ v T k m m' σ₀ b η K → (∀ i, ContDiff ℝ ∞ (b i) ∧
        HasCompactSupport (b i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) →
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c M K₁ r' ε₁ : ℝ)
        {g : ℕ} (q q' : Fin g → Bool → ℝ) (X : WideCurve Y g) (Z₀ : Set (ℝ × Y)) {n' : ℕ}
        (j : Fin n' ↪ Fin n), 0 < r → r ≤ r₀ → 3 * (2 * K + 1) ≤ K₁ → ε₁ ≤ ε₀ → X.v = v → X.μ = μ →
        X.Ω = simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} →
        IsCurveSetting he u v X.Ω X.σ X.P X.B X.d X.foot X.R → IsTransverseSection he u v X.σ →
        IsPositiveMultiple X.Ω c σ₀ X.σ → N.IsContinued (interior N.carrier) v μ X.σ →
        (∀ p ∈ Z₀, X.σ p.1 p.2 = 0 → p ∈ N.goodPart χ T k m m' S r) →
        (∀ t y (b : EuclideanSpace ℂ (Fin g)), X.σ t y = 0 →
          (∀ i, X.π (t, y) ∈ X.Z ∨ (X.π (t, y)).re ∉ Ioo (q i false) (q i true) → b i = 0) →
          X.L (t, y) b ≠ 0 → (t, y) ∈ Z₀) →
        (∀ t y i, X.σ t y = 0 → X.π (t, y) ∈ stripPart r' X.Z q' i →
          ∀ i, y ∉ tsupport (η (j i))) →
        X.IsStartClass he u κ f K₁ r' q q' Z₀ (fun i ρ => unitMode he u v κ f X.σ X.d X.foot
            (clockNormal he u v X.σ (b (j i)) (η (j i))) ρ) fun δ ρ A φ =>
          IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₁ ε M f X.σ X.P X.B a a' A φ := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_pathMean_le_of_isInvertibleWith (Y := Y) hκ
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η K} hχ h hf hν hres hI hη => ?_⟩
  obtain ⟨ε, l, hε, H⟩ := H hu0 hu hχ h hf hν hres hI hη
  obtain ⟨l₁, hI⟩ := hI
  refine ⟨ε, max l l₁, hε, fun L hL => ?_⟩
  obtain ⟨S₁, H⟩ := H L (le_of_max_le_left hL)
  obtain ⟨S₂, hI⟩ := hI 0 L le_rfl (by simpa using le_of_max_le_right hL)
  refine ⟨max S₁ S₂, fun S hS => ?_⟩
  obtain ⟨r₁, hr₁, H⟩ := H S (le_of_max_le_left hS)
  obtain ⟨r₂, hr₂, hI⟩ := hI S (le_of_max_le_right hS)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r c M K₁ r' ε₁ g q q' X Z₀ n' j hr hr' hK₁ hε₁ hv hμ hΩ hX
    hσ h0 hN hZ₀ hL hη₀ => ?_⟩
  rw [hΩ] at hX h0
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨W, Z₁, Z₂, hK⟩ :=
    hI r c X.d X.σ X.P X.B X.foot X.R hr (hr'.trans (min_le_right _ _)) hX h0
  have hq (i : Fin n) : IsTestField univ (clockNormal he u v X.σ (b i) (η i)) ∧
      ∀ t y, X.σ t y = 0 → clockNormal he u v X.σ (b i) (η i) t y ≠ 0 → (t, y) ∈ Z₂ :=
    ⟨isTestField_clockNormal hσ.contMDiff hn hX.contMDiff (hη i).1 (hη i).2.1 (hη i).2.2,
      fun t y h1 h2 => (hK.mem_of_clockNormal_ne_zero (t, y) h1 i h2).1.1⟩
  refine {
    mono := fun h hδ => h.mono hδ
    isNear := fun h => ⟨h.contMDiff_form, h.contMDiff_spinor, fun p hp => ?_⟩
    apply_eq_zero := fun h1 h2 _ h3 => by_contra fun h4 => h2 (hL _ _ _ h1 h3 h4)
    isTestField := fun i ρ => isTestField_unitMode hf hX hK.isClosed hK.subset_interior
      (hq (j i)).1 (hq (j i)).2 ρ
    exists_pathMean_column_le := fun i => ?_
    column_eq_zero := fun {t y} h1 i h2 i' ρ => ?_
    exists_pathMean_le := fun γ D hγ => ?_ }
  · rw [hΩ] at hp
    rw [hv, hμ]
    exact h.norm_sub_le p hp.1 hp.2
  · obtain ⟨C, hC⟩ := (isConcentrated_unitMode hX hσ ⟨hK.isClosed, hK.subset_interior⟩ hf hκ
      hq).exists_pathMean_le
    exact ⟨C, hC (j i)⟩
  · have h3 : clockNormal he u v X.σ (b (j i')) (η (j i')) (X.foot (t, y)).1 (X.foot (t, y)).2 =
        0 := by_contra fun h4 => hη₀ _ _ i (hX.isRetraction.eq_zero (t, y) h1) h2 i'
          (mem_tsupport_of_clockNormal_ne_zero h4).2
    simp [unitMode, VortexSurface.mode, modeValue, normalVector, normalField, spread, alphaPart, h3]
  · obtain ⟨K', δ, ρ₀, hδ, h1⟩ := H r c X.d X.σ X.P X.B X.foot X.R hr (hr'.trans (min_le_left _ _))
      hX hσ h0 hN Z₀ hZ₀ M γ D hγ
    refine ⟨K', δ, ρ₀, hδ, fun ρ A φ hρ hA U F c' s hU hF => ?_⟩
    have h2 := (h1 ρ A φ hρ (hA.of_le hε₁ le_rfl le_rfl)).2.1 U F (Function.extend j c' 0) s hU hF
    have h3 : ‖c'‖ ≤ ‖Function.extend j c' 0‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => (congrArg norm (j.injective.extend_apply c' 0 i)).symm.trans_le (norm_le_pi_norm _ _)
    have h4 (t : ℝ) (y : Y) : ∑ i, Function.extend j c' 0 i •
        unitMode he u v κ f X.σ X.d X.foot (clockNormal he u v X.σ (b i) (η i)) ρ t y =
          ∑ i, c' i • unitMode he u v κ f X.σ X.d X.foot
            (clockNormal he u v X.σ (b (j i)) (η (j i))) ρ t y :=
      (Fintype.sum_of_injective j j.injective _ _ (fun i hi => by
        rw [Function.extend_apply' _ _ _ fun ⟨i', h⟩ => hi ⟨i', h⟩, Pi.zero_apply, zero_smul])
        fun i => by rw [j.injective.extend_apply]).symm
    simp only [h4] at h2
    have h5 := mul_le_mul_of_nonneg_right hK₁ (pathMean_nonneg (e := e) F)
    exact (add_le_add_right h3 _).trans (h2.trans (add_le_add (add_le_add le_rfl h5) le_rfl))

end SeibergWitten.VortexEnd
