/-
Solutions of the Seiberg-Witten equations near a rigid surface are determined by their clocks.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidUnique

/-!
# Solutions near a rigid surface

We consider two solutions whose zeros are near the surface of a holomorphic disc of a Heegaard
diagram, or near such a surface and a page outside the plug. If their ends are near the generators
of the disc and they have the same clocks, they differ by phases.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasTimes.eventually_isNearWithin`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eventually_isNearWithin`.
-/

open Complex EmbeddedContact.Ends Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver IsNearOver zeroSet)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g} {k m n : ℕ}
  {σ₀ : Option ℂ}

/-- **Solutions near a rigid surface** with the same ends and the same clocks differ by phases, in
any frame. -/
theorem AlignedField.SolvableSurface.HasTimes.eventually_isNearWithin
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} (hT : R.HasTimes)
    (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
    {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction he u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction he u) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
    -- the two solutions
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ τ ∧ Function.Injective τ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) τ y))
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E ε' D : ℝ}
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit he u E r (fun i => R.perturbation (r i)) σ (z j))
    (hε' : F.IsFine ε')
    (hl : ∀ j, ∀ᶠ i in atTop,
      (∃ᶠ t in atBot, (∃ x', F.HasLabel (direction he u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
          ∫ q, ‖MonopoleFloer.starCurvature he u (z j i t).1 q‖ ∂frameVolume e ≤ D) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction he u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16)
    (h1 : ∀ A, IsCompact A → A ⊆ R.still.offZeros (fun _ : Unit => R.tube) → ∀ η > 0,
      ∀ᶠ i in atTop, IsNearOver τ A (η / √(r i))
        (zeroSet he u (R.perturbation (r i)) (z 1 i))
        (R.still.surface R.ends R.surface))
    (hc : ∀ j, ∀ᶠ i in atTop, curvatureMean he u (R.weight j) (R.test j) (z 1 i) =
      curvatureMean he u (R.weight j) (R.test j) (z 0 i))
    {l : ℝ} (hl0 : 0 < l) : ∀ᶠ i in atTop,
      IsNearWithin he u (fun t y => l * localScale (R.perturbation (r i)) (r i) t y)
        (z 0 i) (z 1 i) := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : M) := dotProduct_direction_self he u (hu0 y)
  have hN : R.still.IsSlow (1 / 10) := fun j =>
    ⟨fun t => ((R.isSlow j).1 t).trans (by gcongr),
      fun p hp hp' => ((R.isSlow j).2 p hp hp').trans (by gcongr)⟩
  have hχ : R.still.AreCutoffs (1 / 4) R.cutoff := { R.areCutoffs with
    exists_slow := fun j => by
      obtain ⟨Λ, hΛ, c, hc, h2⟩ := R.areCutoffs.exists_slow j
      refine ⟨Λ, hΛ, c, hc, fun p hp hp' => ⟨(h2 p hp hp').1, fun h3 h4 i =>
        ((h2 p hp hp').2 h3 h4 i).trans (by gcongr)⟩⟩ }
  -- the perturbation where nothing moves
  have hWN (i : ℕ) (t : ℝ) (y : M) (hy : y ∈ R.still.domain) :
      R.perturbation (r i) t y = r i • R.still.field y :=
    R.perturbation_eq_smul _ t fun t => R.field_eq t y (.inr hy)
  -- the bounds for the solutions
  have hb : HaveBoundsOver he u r (fun i => R.perturbation (r i))
      (R.still.unitField R.unit) {y | y ∈ R.still.domain → R.still.field y ≠ 0} z :=
    hT.haveBoundsOver hB hH hdir hn hr hτ.1.continuous hτ.2.1 hσ hσ' hz
      ((eventually_all.2 hl).mono fun i hi j => (hi j).1.mono fun t ht => ht.2)
  -- the size of the perturbation
  obtain ⟨K₁, hK₁⟩ := R.isMovingField.exists_derivSize_stoppedField_le 1
  have hWs : ∀ᶠ i in atTop, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × M => R.perturbation (r i) p.1 p.2) ∧ ∀ t y h,
        ‖VortexSurface.pathDeriv e (R.perturbation (r i)) t y h‖ ≤ 4 * K₁ * r i * ‖h‖ := by
    filter_upwards [hr.eventually_ge_atTop 0] with i hi
    obtain ⟨h2, h3⟩ := hK₁ (Real.log (r i) ^ 2)
    let L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := r i • .id ℝ _
    have hL : ‖L‖ ≤ r i := L.opNorm_le_bound hi fun v =>
      ((norm_smul (r i) v).trans (by rw [Real.norm_of_nonneg hi])).le
    have h4 (t : ℝ) (y : M) : MovingPath.derivSize e 1 (R.perturbation (r i)) t y ≤
        K₁ * r i := by
      rw [mul_comm]
      exact (MovingPath.derivSize_clm_le he L 1 h2 t y).trans
        (mul_le_mul hL (R.frame_first ▸ h3 t y) (MovingPath.derivSize_nonneg _ _ _ _) hi)
    refine ⟨L.contDiff.contMDiff.comp h2, fun t y h =>
      (norm_pathDeriv_le (C := K₁ * r i) (fun k => ?_) h).trans_eq (by ring)⟩
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [pathDeriv_unit_zero]
      exact (MovingPath.derivSize_pathDeriv_le 0 _ none t y).trans (h4 t y)
    · rw [pathDeriv_unit_succ]
      exact (MovingPath.derivSize_pathDeriv_le 0 _ (some k) t y).trans (h4 t y)
  exact hR.eventually_isNearWithin hu hu0 R.hasSurface hN hχ
    (fun i => ⟨R.contDiff_weight i, R.hasCompactSupport_weight i⟩) R.contMDiff_test hr hWs hWN
    (fun i t _ p hp => R.perturbation_short hT hs _ t p (hp.trans_le R.radius_le)) hτ
    (fun η hη => R.exists_dist_le_of_norm_lt hT.mem_domain hσ' hη) hz hb
    (fun j _ ς => ⟨R.radius / 2, ⟨half_pos R.radius_pos, half_lt_self R.radius_pos⟩,
      R.eventually_hasWinding hT.mem_domain (R.perturbation_short hT hs) hu hu0 hD hxy hG₁ hG₂ h₁ h₂
        hr hτ.1.continuous hτ.2.1 hσ' (hz j) hb hε'
        ((hl j).mono fun i hi => hi.imp_left fun h => h.mono fun t ht => ht.1) ς⟩) h1 hc hl0

/-- **Solutions near a rigid surface** with the same ends and the same clocks differ by phases. -/
theorem AlignedField.RigidSurface.eventually_isNearWithin
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends (N.surfaceWith q R.curve σ₀) R.σ R.weight
        R.test)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R)
    (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
      z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
    {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
    (h₁ : ∃ s, F.IsLabelSection G₁' (direction N.isFrame u) x k s ∧
      R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
    (h₂ : ∃ s, F.IsLabelSection G₂' (direction N.isFrame u) y m s ∧
      R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
    -- the two solutions
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ τ ∧ Function.Injective τ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) τ y))
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs N.frame σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E ε' D : ℝ}
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit N.isFrame u E r (fun i => R.perturbation (r i)) σ (z j))
    (hε' : F.IsFine ε')
    (hl : ∀ j, ∀ᶠ i in atTop,
      (∃ᶠ t in atBot, (∃ x', F.HasLabel (direction N.isFrame u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
          ∫ q, ‖MonopoleFloer.starCurvature N.isFrame u (z j i t).1 q‖ ∂frameVolume N.frame ≤ D) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction N.isFrame u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16)
    (h1 : ∀ A, IsCompact A → A ⊆ R.still.offZeros (fun _ : Unit => R.tube) → ∀ η > 0,
      ∀ᶠ i in atTop, IsNearOver τ A (η / √(r i))
        (zeroSet N.isFrame u (R.perturbation (r i)) (z 1 i))
        (R.still.surface R.ends (N.surfaceWith q R.curve σ₀)))
    (hc : ∀ j, ∀ᶠ i in atTop, curvatureMean N.isFrame u (R.weight j) (R.test j) (z 1 i) =
      curvatureMean N.isFrame u (R.weight j) (R.test j) (z 0 i))
    {e : ℝ} (he : 0 < e) : ∀ᶠ i in atTop,
      IsNearWithin N.isFrame u (fun t y => e * localScale (R.perturbation (r i)) (r i) t y)
        (z 0 i) (z 1 i) :=
  (R.hasTimes hD hA hG₁.disjoint hF hκ hℓ hμ hd hε hB hH hq).eventually_isNearWithin hδ₁ hη₁ hR hu
    hu0 hD (by
      linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone
        (show (0 : ℝ) ≤ d + 1 by linarith)]) hH hs hxy hG₁ hG₂ h₁ h₂ hr hτ hσ hσ' hz hε' hl h1 hc he

end SeibergWitten.HeegaardPlug
