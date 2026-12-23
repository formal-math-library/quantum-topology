/-
Lines near a rigid surface with the same ends and clocks are gauge transforms of each other.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNear

/-!
# Lines near a rigid surface are unique

For large perturbations there are lines near the surface of a holomorphic disc of a Heegaard
diagram, or near such a surface and a page outside the plug. We show that all lines whose zeros tend
to this surface, with ends near the same generators and with the same clocks, are gauge transforms
of these.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines.eventually_exists_gaugeField`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_exists_gaugeField`.
* `AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField`, in
  `SeibergWitten.HeegaardPlug`: all lines between two generators, if there are no clocks.
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set SymmetricProductSpace
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver IsNearOver)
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

/-- **Lines near a rigid surface** with the same ends and clocks are gauge transforms, in any
frame. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_exists_gaugeField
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
    -- the lines
    {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : R.AreLines x y ε₀ x₁ x₂ z) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {y₁ y₂ : ℕ → MonopoleFloer.Field M}
    {z' : ℕ → ℝ → MonopoleFloer.Field M}
    (hz' : ∀ᶠ i in atTop, IsMovingLine he u (R.perturbation (r i)) (y₁ i) (y₂ i) (z' i))
    (hl : ∀ᶠ i in atTop, IsSmoothField (y₁ i) ∧
      F.HasLabel (direction he u) ε₀ x k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
      F.HasLabel (direction he u) ε₀ y m ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2)) {D : ℝ}
    (hc : ∀ᶠ i in atTop, ∫ q, ‖starCurvature he u (y₁ i).1 q‖ ∂frameVolume e ≤ D)
    -- their zeros tend to the surface
    {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ τ ∧ Function.Injective τ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) τ y))
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ) (hσ0 : ∀ p ∈ R.zeros, σ p.1 p.2 = 0)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E : ℝ}
    (hE : HasZeroLimit he u E r (fun i => R.perturbation (r i)) σ z')
    -- the clocks
    (hw : ∀ᶠ i in atTop, ∀ j, curvatureMean he u (R.weight j) (R.test j) (z' i) =
      curvatureMean he u (R.weight j) (R.test j) (z (r i))) :
    ∀ᶠ i in atTop, ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField he u γ (z' i t) = z (r i) t := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : M) := dotProduct_direction_self he u (hu0 y)
  -- both lines tend to the surface
  obtain ⟨E₀, hE₀⟩ := hz.exists_hasZeroLimit
  have h1 := hE₀ σ hσ hσ0 r hr
  have hmax {E' : ℝ} (hE' : E' ≤ max E E₀) {z : ℕ → ℝ → MonopoleFloer.Field M}
      (h : HasZeroLimit he u E' r (fun i => R.perturbation (r i)) σ z) :
      HasZeroLimit he u (max E E₀) r (fun i => R.perturbation (r i)) σ z :=
    ⟨h.eventually_flow, by
      filter_upwards [h.eventually_integral_le, hr.eventually_ge_atTop 0] with i hi hi0 S
      exact (hi S).trans (mul_le_mul_of_nonneg_right hE' hi0), h.eventually_isVacuumOff⟩
  let Z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M := ![z', fun i => z (r i)]
  have hZ : ∀ j, HasZeroLimit he u (max E E₀) r (fun i => R.perturbation (r i)) σ (Z j) :=
    Fin.forall_fin_two.2 ⟨hmax (le_max_left _ _) hE, hmax (le_max_right _ _) h1⟩
  -- their ends
  obtain ⟨D₁, hD₁⟩ := hz.exists_integral_le
  have hl' : ∀ j, ∀ᶠ i in atTop, (∃ᶠ t in atBot, (∃ p, F.HasLabel (direction he u) ε₀ x k p ∧
        ∀ w, ‖(√(r i))⁻¹ • (Z j i t).2 w - p.2 w‖ ≤ 1 / 16) ∧
          ∫ q, ‖starCurvature he u (Z j i t).1 q‖ ∂frameVolume e ≤ max D D₁ + 1) ∧
      ∃ᶠ t in atTop, ∃ p, F.HasLabel (direction he u) ε₀ y m p ∧
        ∀ w, ‖(√(r i))⁻¹ • (Z j i t).2 w - p.2 w‖ ≤ 1 / 16 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · filter_upwards [hz', hl, hc, hr.eventually_ge_atTop 1] with i h2 h3 h4 h5
      exact PlugField.frequently_hasLabel hdir hn h5 h2 h3.1 h3.2.1 h3.2.2
        (h4.trans (le_max_left _ _))
    · filter_upwards [hr.eventually hz.eventually_isMovingLine,
        hr.eventually hz.eventually_hasLabel, hr.eventually hD₁, hr.eventually_ge_atTop 1] with i
        h2 h3 h4 h5
      obtain ⟨⟨-, S, w₀, w₁, -, -, h6⟩, h7⟩ := h2
      exact PlugField.frequently_hasLabel hdir hn h5 h7 (h6 _ (.inl rfl)).2.1.smooth h3.1 h3.2
        ((h4 _ (.inl rfl)).trans (le_max_right _ _))
  -- the positions of the zeros
  have hb : HaveBoundsOver he u r (fun i => R.perturbation (r i))
      (R.still.unitField R.unit) {y | y ∈ R.still.domain → R.still.field y ≠ 0}
      fun (_ : Unit) i => z (r i) :=
    hT.haveBoundsOver hB hH hdir hn hr hτ.1.continuous hτ.2.1 hσ hσ' (fun _ => h1)
      ((hl' 1).mono fun i hi _ => hi.1.mono fun t ht => ht.2)
  obtain ⟨l, hl0, h2⟩ := hz.exists_eq_gaugeField
  filter_upwards [hT.eventually_isNearWithin hδ₁ hη₁ hR hu hu0 hD hB hH hs hxy hG₁ hG₂ h₁ h₂ hr hτ
    hσ hσ' hZ hε₀ hl' (fun A hA hAR η hη => hz.eventually_isNearOver hτ.1 hr hb A hA hAR hη)
    (fun j => hw.mono fun i hi => (hi j).symm) hl0, hr.eventually h2, hz', hw] with i h3 h4 h5 h6
  exact h4 _ _ _ h5 h6 h3

/-- **All lines between two generators are gauge transforms of one**, for large perturbations, if
there are no clocks, and the zeros of sequences of such lines tend to a rigid surface. -/
theorem AlignedField.SolvableSurface.AreLines.eventually_forall_exists_gaugeField
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {R : N.SolvableSurface he u G₁ G₂ k m 0 δ₁ η₁} (hT : R.HasTimes)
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
    {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : R.AreLines x y ε₀ x₁ x₂ z) {D : ℝ}
    {V : ℝ → MonopoleFloer.Field M → MonopoleFloer.Field M → (ℝ → MonopoleFloer.Field M) → Prop}
    (hV : ∀ r y₁ y₂ z', V r y₁ y₂ z' → IsMovingLine he u (R.perturbation r) y₁ y₂ z' ∧
      IsSmoothField y₁ ∧ F.HasLabel (direction he u) ε₀ x k (y₁.1, (√r)⁻¹ • y₁.2) ∧
      F.HasLabel (direction he u) ε₀ y m (y₂.1, (√r)⁻¹ • y₂.2) ∧
      ∫ q, ‖starCurvature he u y₁.1 q‖ ∂frameVolume e ≤ D)
    (hlim : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs e σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
      ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field M) (z' : ℕ → ℝ → MonopoleFloer.Field M),
      Tendsto r atTop atTop → (∀ i, V (r i) (y₁ i) (y₂ i) (z' i)) →
        ∃ (φ : ℕ → ℕ) (E : ℝ), StrictMono φ ∧
          HasZeroLimit he u E (r ∘ φ) (fun i => R.perturbation (r (φ i))) σ (z' ∘ φ)) :
    ∀ᶠ r in atTop, ∀ y₁ y₂ z', V r y₁ y₂ z' →
      ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField he u γ (z' t) = z r t := by
  by_contra h
  choose r hr y₁ y₂ z' hz' hγ using fun i : ℕ => by
    simpa only [not_forall, exists_prop] using frequently_atTop.1 (not_eventually.1 h) i
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨p, τ, hτ, hτc, hτd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨σ, hσ, hσ0, hσn⟩ := exists_isNearOver_of_norm_lt he hτ.continuous R.zeros
  obtain ⟨φ, E, hφ, hE⟩ := hlim σ hσ hσ0 r y₁ y₂ z' hr' hz'
  have h1 (i : ℕ) := hV _ _ _ _ (hz' (φ i))
  refine (hz.eventually_exists_gaugeField hT hδ₁ hη₁ hR hu hu0 hD hB hH hs hxy hG₁ hG₂ h₁ h₂ hε₀
    (hr'.comp hφ.tendsto_atTop) (.of_forall fun i => (h1 i).1) (.of_forall fun i => ⟨(h1 i).2.1,
      (h1 i).2.2.1, (h1 i).2.2.2.1⟩) (.of_forall fun i => (h1 i).2.2.2.2)
    ⟨hτ, hτc.injective, hτd⟩ hσ hσ0 hσn hE (.of_forall fun i j => j.elim0)).exists.elim fun i hi =>
      hγ (φ i) hi

/-- **Lines near a rigid surface** with the same ends and clocks are gauge transforms. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_gaugeField
    {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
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
    -- the lines
    {ε₀ : ℝ} (hε₀ : F.IsFine ε₀) {x₁ x₂ : ℝ → MonopoleFloer.Field M}
    {z : ℝ → ℝ → MonopoleFloer.Field M} (hz : R.AreLines y ε₀ x₁ x₂ z) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {y₁ y₂ : ℕ → MonopoleFloer.Field M}
    {z' : ℕ → ℝ → MonopoleFloer.Field M}
    (hz' : ∀ᶠ i in atTop, IsMovingLine N.isFrame u (R.perturbation (r i)) (y₁ i) (y₂ i) (z' i))
    (hl : ∀ᶠ i in atTop, IsSmoothField (y₁ i) ∧
      F.HasLabel (direction N.isFrame u) ε₀ x k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
      F.HasLabel (direction N.isFrame u) ε₀ y m ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2)) {D : ℝ}
    (hc : ∀ᶠ i in atTop, ∫ q, ‖starCurvature N.isFrame u (y₁ i).1 q‖ ∂frameVolume N.frame ≤ D)
    -- their zeros tend to the surface
    {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ τ ∧ Function.Injective τ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) τ y))
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs N.frame σ) (hσ0 : ∀ p ∈ R.zeros, σ p.1 p.2 = 0)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E : ℝ}
    (hE : HasZeroLimit N.isFrame u E r (fun i => R.perturbation (r i)) σ z')
    -- the clocks
    (hw : ∀ᶠ i in atTop, ∀ j, curvatureMean N.isFrame u (R.weight j) (R.test j) (z' i) =
      curvatureMean N.isFrame u (R.weight j) (R.test j) (z (r i))) :
    ∀ᶠ i in atTop, ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField N.isFrame u γ (z' i t) = z (r i) t :=
  hz.toSolvable.eventually_exists_gaugeField
    (R.hasTimes hD hA hG₁.disjoint hF hκ hℓ hμ hd hε hB hH hq) hδ₁ hη₁ hR hu hu0 hD (by
      linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone
        (show (0 : ℝ) ≤ d + 1 by linarith)]) hH hs hxy hG₁ hG₂ h₁ h₂ hε₀ hr hz' hl hc hτ hσ hσ0 hσ'
    hE hw

end SeibergWitten.HeegaardPlug
