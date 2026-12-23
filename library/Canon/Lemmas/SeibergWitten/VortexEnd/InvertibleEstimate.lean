/-
The linearised Seiberg-Witten equations along invertible surfaces.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.DualBound
import Canon.Lemmas.SeibergWitten.ZeroLine.PieceCover

/-!
# The linearised equations along invertible surfaces

We consider an approximate solution of the Seiberg-Witten equations with vortices along a surface on
which the linearised equation of the surface can be solved. Then the linearised Seiberg-Witten
equations are uniformly onto, and clocks control their kernel. This is also true up to fields that
are concentrated on the surface. Their factor depends only on the bound of the surface.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_pathMean_le_of_isInvertibleWith`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- Approximate solutions with weaker bounds in the tubes and near the zeros of the field. -/
theorem IsSurfaceStart.of_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
    {κ ρ S l r δ ε ε' K : ℝ} {f : ℂ → ℝ} {σ P B A φ : ℝ → Y → ℍ[ℝ]}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (h : IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' K f σ P B a a' A φ) {ε₁ ε₂ K' : ℝ}
    (hε : ε ≤ ε₁) (hε' : ε' ≤ ε₂) (hK : K ≤ K') :
    IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε₁ ε₂ K' f σ P B a a' A φ where
  contMDiff_form := h.contMDiff_form
  contMDiff_spinor := h.contMDiff_spinor
  exists_left i hi := by
    obtain ⟨g, h1, h2, h3⟩ := h.exists_left i hi
    exact ⟨g, h1.mono hε', h2, h3.congr (δ₀ := 0) (by simp) hK fun s p hp => ⟨hp, by simp⟩⟩
  exists_right i hi := by
    obtain ⟨g, h1, h2, h3⟩ := h.exists_right i hi
    exact ⟨g, h1.mono hε', h2, h3.congr (δ₀ := 0) (by simp) hK fun s p hp => ⟨hp, by simp⟩⟩
  isNearTubeField_core i hi := (h.isNearTubeField_core i hi).congr (δ₀ := 0) (by simp) hK
    fun s p hp => ⟨hp, by simp⟩
  norm_sub_le := h.norm_sub_le
  norm_sub_vacuum_le := h.norm_sub_vacuum_le
  exists_isNearSlices j := (h.exists_isNearSlices j).imp fun _ h => h.mono hε

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The modes of the clocks are concentrated on the zeros that the clocks see. With them the
linearised equations along an invertible surface bound variations, and so do their adjoints. -/
private theorem StillSet.HasInverse.isConcentrated_hasCurveBound
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type} {N : StillSet he u J} {χ : J → Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {n : ℕ} {b : Fin n → ℝ → ℝ}
    {η : Fin n → Y → Fin 3 → ℝ} {S l L r d κ K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {W : Set Y} {Z Z' : Set (ℝ × Y)} {f : ℂ → ℝ} (hκ : 0 < κ)
    (hf : IsProfile κ f) (h : N.HasInverse χ v T k m m' b η S l L r σ P B d foot W Z Z' K)
    (hS : IsCurveSetting he u v
      (simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hη : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) :
    let q := fun i => clockNormal he u v σ (b i) (η i)
    let G := fun i ρ => unitMode he u v κ f σ d foot (q i) ρ
    IsConcentrated e σ {p | σ p.1 p.2 = 0 ∧ ∃ i, q i p.1 p.2 ≠ 0} G ∧ IsConcentrated e σ Z' G ∧
      HasCurveBound he u v κ f σ P B d foot (-1) G (fun (_ : Fin 0) _ _ _ => 0) Z Z' (2 * K)
        (1 / 4) ∧
      HasCurveBound he u v κ f σ P B d foot 1 (fun (_ : Fin 0) _ _ _ => 0) G Z Z' K (1 / 4) := by
  intro q G
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hq (i : Fin n) : IsTestField univ (q i) ∧
      (∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z' :=
    ⟨isTestField_clockNormal hσ.contMDiff hn hS.contMDiff (hη i).1 (hη i).2.1 (hη i).2.2,
      imQ_mul_clockNormal hn1 hS.dotProduct_self,
      fun t y h1 h2 => (h.mem_of_clockNormal_ne_zero (t, y) h1 i h2).1.1⟩
  have hZ : closure {p : ℝ × Y | σ p.1 p.2 = 0 ∧ ∃ i, q i p.1 p.2 ≠ 0} ⊆ Z' :=
    closure_minimal (fun p hp => hp.2.elim fun i hi => (hq i).2.2 _ _ hp.1 hi) h.isClosed
  have h1 := isConcentrated_unitMode hS hσ ⟨isClosed_closure, hZ.trans h.subset_interior⟩ hf hκ
    fun i => ⟨(hq i).1, fun t y h0 hi => subset_closure ⟨h0, i, hi⟩⟩
  refine ⟨⟨h1.isTestField, h1.exists_pathMean_le, fun χ hχ h0 => h1.exists_pathMean_smul_le χ hχ
    fun t y hp _ => ?_⟩, isConcentrated_unitMode hS hσ ⟨h.isClosed, h.subset_interior⟩ hf hκ
      fun i => ⟨(hq i).1, (hq i).2.2⟩, ?_, h.isDualSolvable.hasCurveBound hS h.subset
        ⟨h.isClosed, h.subset_interior⟩ hq hf hκ h.nonneg (by norm_num)⟩
  · exact closure_minimal (t := {p : ℝ × Y | χ p.1 p.2 = 0}) (fun p hp => h0 _ _ hp hp.1)
      (isClosed_eq hχ.contMDiff.continuous continuous_const) hp
  · have h2 := h.isSolvableWith.hasCurveBound hS hq hf hκ h.nonneg (by norm_num) (by norm_num)
      (H := fun (_ : Fin 0) _ _ _ => 0)
    norm_num at h2
    exact h2

/-- **The linearised equations along an invertible surface**: at an approximate solution they are
onto, and the modes of the clocks control their kernel. In the adjoint equation there may be a
further field `F`, concentrated on the surface. Its factor depends only on the bound `K` of the
surface. -/
theorem StillSet.HasSurface.exists_pathMean_le_of_isInvertibleWith {κ : ℝ} (hκ : 0 < κ) :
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
      ∃ ε l : ℝ, 0 < ε ∧ ∀ L, l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ (r c d : ℝ)
        (σ P B : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        0 < r → r ≤ r₀ →
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
        IsPositiveMultiple Ω c σ₀ σ → N.IsContinued (interior N.carrier) v μ σ →
        ∀ Z₀ : Set (ℝ × Y), (∀ p ∈ Z₀, σ p.1 p.2 = 0 →
          p ∈ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ p.2 ∉ N.carrier ∧ ∀ j, χ j p.2 = 0) →
        ∀ (M γ : ℝ) (D : (ℝ → Y → ℝ) → ℝ), 0 < γ → ∃ K' δ ρ₀ : ℝ, 0 < δ ∧
          ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
          IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε₀ ε M f σ P B a a' A φ →
          let G := fun i => unitMode he u v κ f σ d foot (clockNormal he u v σ (b i) (η i)) ρ
          (∀ i, IsTestField univ (G i)) ∧
          (∀ (U F : ℝ → Y → SpinorPair) (c : Fin n → ℝ) (x : ℝ), IsTestField univ U →
            IsConcentratedField e σ Z₀ D ρ x F → pathMean e U + ‖c‖ ≤
              K' * pathMean e (fun t y => pathHessian he u (-1) A φ U t y +
                ∑ i, c i • G i t y + F t y) + 3 * (2 * K + 1) * pathMean e F + γ * x) ∧
          ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
            pathMean e U ≤ K' * (pathMean e (pathHessian he u 1 A φ U) +
              ∑ i, |∫ p : ℝ × Y, ⟪G i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))|) := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ := StillSet.HasSurface.exists_pathMean_le (Y := Y) hκ
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ f n b η K} hχ h hf hν hres hI hη => ?_⟩
  obtain ⟨ε₁, l₁, hε₁, H₁⟩ := H (s := -1) hu0 hu hχ h hf hν (.inr rfl) fun h => by norm_num at h
  obtain ⟨ε₂, l₂, hε₂, H₂⟩ := H (s := 1) hu0 hu hχ h hf hν (.inl rfl) fun _ => hres
  obtain ⟨l₃, H₃⟩ := hI
  obtain ⟨l, hl0, hl1, hl2⟩ : ∃ l, 0 ≤ l ∧ l₁ ≤ l ∧ l₂ ≤ l :=
    ⟨max 0 (max l₁ l₂), by simp⟩
  obtain ⟨l', hl3, hl'⟩ : ∃ l', l + l₃ ≤ l' ∧ l ≤ l' := ⟨max (l + l₃) l, by simp⟩
  refine ⟨min ε₁ ε₂, l', by positivity, fun L hL => ?_⟩
  obtain ⟨S₁, H₁⟩ := H₁ L ((hl1.trans hl').trans hL)
  obtain ⟨S₂, H₂⟩ := H₂ L ((hl2.trans hl').trans hL)
  obtain ⟨S₃, H₃⟩ := H₃ l L hl0 (hl3.trans hL)
  refine ⟨max S₁ (max S₂ S₃), fun S hS => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨r₁, hr₁, H₁⟩ := H₁ S hS.1
  obtain ⟨r₂, hr₂, H₂⟩ := H₂ S hS.2.1
  obtain ⟨r₃, hr₃, H₃⟩ := H₃ S hS.2.2
  refine ⟨min r₁ (min r₂ r₃), by positivity, fun r c d σ P B foot R hr hr' hS hσ h0 hσN Z₀ hZ₀ M γ D
    hγ => ?_⟩
  simp only [le_min_iff] at hr'
  obtain ⟨W, Z, Z', hK⟩ := H₃ r c d σ P B foot R hr hr'.2.2 hS h0
  obtain ⟨hG, hG', hc, hc'⟩ := hK.isConcentrated_hasCurveBound hκ hf hS hσ hη
  have hZ {l₀ : ℝ} (hl : l₀ ≤ l) (p : ℝ × Y) (hp : σ p.1 p.2 = 0) :
      (p ∈ simpleRegion T k m m' (S + l₀) r (1 / 2) → p.2 ∉ N.carrier →
        (∀ j, ¬∀ᶠ y in 𝓝 p.2, χ j y = 1) → p ∈ Z) ∧
      (p ∈ Z' → p ∈ simpleRegion T k m m' (S + L - 1) (3 / 2 * r) (3 / 5) ∧ p.2 ∉ W) :=
    ⟨fun h => hK.mem p hp (simpleRegion_subset (by gcongr) le_rfl le_rfl h), hK.mem_simpleRegion p⟩
  -- the clocks and the further field are concentrated on a large part of the surface
  let Z₁ : Set (ℝ × Y) :=
    {p | p ∈ Z' ∩ simpleRegion T k m m' S (2 * r) (2 / 3) ∧ ∀ j, χ j p.2 = 0}
  have hZ₁ (p : ℝ × Y) (hp : p ∈ Z₀) (h1 : σ p.1 p.2 = 0) : p ∈ Z₁ := by
    obtain ⟨h2, h3, h4⟩ := hZ₀ p hp h1
    exact ⟨⟨hK.subset ((hZ hl0 p h1).1 (simpleRegion_subset (by simp) (by linarith) (by norm_num)
      h2) h3 fun j h5 => zero_ne_one ((h4 j).symm.trans h5.self_of_nhds)), h2⟩, h4⟩
  obtain ⟨K₁, δ₁, ρ₁, hδ₁, H₁⟩ := H₁ r c d σ P B foot R hr hr'.1 hS hσ h0 hσN (Z₀ := Z₁)
    ⟨hG.isTestField, hG.exists_pathMean_le, fun χ hχ h1 =>
      hG.exists_pathMean_smul_le χ hχ fun t y h2 h3 => h1 t y
        (h2.2.elim fun i hi => hK.mem_of_clockNormal_ne_zero (t, y) h3 i hi) h3⟩
    .of_isEmpty hK.isOpen hK.carrier_subset (by linarith [hK.nonneg]) hc
    (fun p hp => ⟨id, hZ hl1 p hp⟩) M γ D hγ
  obtain ⟨K₂, δ₂, ρ₂, hδ₂, H₂⟩ := H₂ r c d σ P B foot R hr hr'.2.1 hS hσ h0 hσN (Z₀ := ∅)
    .of_isEmpty hG' hK.isOpen hK.carrier_subset hK.nonneg hc'
    (fun p hp => ⟨fun h => h.elim, hZ hl2 p hp⟩) M 1 0 one_pos
  refine ⟨max K₁ K₂, min δ₁ δ₂, max 1 (max ρ₁ ρ₂), by positivity, fun ρ A φ hρ hA => ?_⟩
  simp only [max_le_iff] at hρ
  refine ⟨fun i => hG.isTestField i ρ hρ.1, fun U F c x hU hF => ?_, fun U hU => ?_⟩
  · have h1 := H₁ ρ A φ hρ.2.1
      ((hA.mono (min_le_left _ _)).of_le le_rfl (min_le_left _ _) le_rfl) U F c x hU
        ⟨hF.isTestField, hF.pathMean_le, fun χ hχ h1 =>
          hF.mul_pathMean_smul_le χ hχ fun t y h2 h3 => h1 t y (hZ₁ _ h2 h3) h3⟩
    rw [Fin.sum_univ_zero, add_zero] at h1
    refine h1.trans ?_
    gcongr
    · exact pathMean_nonneg _
    · exact le_max_left _ _
  · have h1 := H₂ ρ A φ hρ.2.2
      ((hA.mono (min_le_right _ _)).of_le le_rfl (min_le_right _ _) le_rfl) U 0 0 0 hU .zero
    simp only [norm_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Pi.zero_apply,
      show pathMean e (0 : ℝ → Y → SpinorPair) = 0 by simp [pathMean]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

end SeibergWitten.VortexEnd
