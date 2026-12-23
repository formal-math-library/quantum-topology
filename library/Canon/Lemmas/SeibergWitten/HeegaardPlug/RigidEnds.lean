/-
The ends of solutions of the Seiberg-Witten equations near rigid surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidBounds

/-!
# The ends of solutions near a rigid surface

We consider solutions whose zeros are near the surface of a holomorphic disc of a Heegaard diagram,
or near such a surface and a page outside the plug. If their ends are near the generators of the
disc, they have the winding numbers of these generators about the short orbit. The same is true for
surfaces of moving fields in other frames.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_dist_le_of_norm_lt`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_dist_le_of_norm_lt`: functions that
  are small only near the surface.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_hasWinding_of_subset`,
  `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eventually_hasWinding`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eventually_hasWinding`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eventually_hasWinding_of_subset`: the
  winding numbers.
-/

open Complex EmbeddedContact.Ends Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.VortexSurface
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
  {δ₁ η₁ : ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x y : SymmetricProductSpace S g} {k m n : ℕ}

namespace AlignedField.SolvableSurface

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
include R

omit [RiemannSurface S] in
/-- The perturbation does not change where the field does not move. -/
theorem perturbation_eq_smul (r t : ℝ) {y : M} {v : Fin 3 → ℝ}
    (h : ∀ t, (R.field t).field y = v) : R.perturbation r t y = r • v :=
  congrArg (r • ·) (R.isMovingField.stoppedField_mem (K := {v}) (convex_singleton v)
    isClosed_singleton h (sq_nonneg (Real.log r)) t)

omit [RiemannSurface S] in
/-- The perturbation near the short orbit. -/
theorem perturbation_short (hR : R.HasTimes)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) (r t : ℝ) (p : ℝ × ℂ)
    (hp : ‖p.2‖ < F.short.radius) : R.perturbation r t (F.short p) = r • ![1, 0, 0] :=
  R.perturbation_eq_smul r t fun t => hR.field_short t _ ⟨p, hp, rfl⟩ (hs _ ⟨p, hp, rfl⟩)

omit [T2Space M] [CompactSpace M] [RiemannSurface S] in
/-- **Functions that are small only near a surface**, in terms of the set where nothing moves. -/
theorem exists_dist_le_of_norm_lt
    (h0 : ∀ y, N.field y = 0 → y ∈ R.still.domain ∧ R.still.field y = 0) {p : ℕ}
    {τ : M → EuclideanSpace ℝ (Fin p)} {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {η' : ℝ}
    (hη' : 0 < η') : ∃ δ > 0, ∀ t y, ‖σ t y‖ < δ → ∃ q' : ℝ × M,
      dist (t, τ y) (q'.1, τ q'.2) ≤ η' ∧ (q' ∈ R.still.surface R.ends R.surface ∨
        q'.2 ∈ R.still.domain ∧ R.still.field q'.2 = 0 ∨
          ∃ (_ : Unit) (s : ℝ), k ≠ 0 ∧ R.tube (s, 0) = q'.2) := by
  obtain ⟨δ, hδ, h1⟩ := hσ η' hη'
  refine ⟨δ, hδ, fun t y hy => (h1 (t, y) hy trivial).imp fun p hp => ⟨hp.2, ?_⟩⟩
  obtain h2 | h2 | ⟨h2, t, h3⟩ := hp.1
  · by_cases h3 : p.2 ∈ R.ends
    · obtain ⟨W, -, hW, h4⟩ := R.exists_isOpen
      obtain ⟨j, t, h5, h6, h7⟩ :=
        h4 p h2 (hW (interior_subset (R.hasSurface.subset_interior h3)))
      obtain h6 | h6 := h6.eq_or_lt
      · refine .inr (.inl ⟨.inr (mem_iUnion.2 ⟨j, _, subset_closure h5, h7⟩), ?_⟩)
        rw [← h7, (R.still.chart j).isFlatLine.field_apply _
          ((R.still.chart j).closure_subset (subset_closure h5)), ← h6]
        simp [ZeroLine.acrossField]
      · exact .inl (.inr ⟨j, t, h5, h6, h7⟩)
    · exact .inl (.inl ⟨h2, h3⟩)
  · exact .inr (.inl (h0 _ h2))
  · exact .inr (.inr ⟨(), t, h2, h3⟩)

variable (h0 : ∀ y, N.field y = 0 → y ∈ R.still.domain ∧ R.still.field y = 0)
  (hW : ∀ r t, ∀ p : ℝ × ℂ, ‖p.2‖ < F.short.radius →
    R.perturbation r t (F.short p) = r • ![1, 0, 0])
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
  (hD : IsPlugDiagram a b c T) (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
    z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
  {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
  (h₁ : ∃ s, F.IsLabelSection G₁' (direction he u) x k s ∧
    R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
  (h₂ : ∃ s, F.IsLabelSection G₂' (direction he u) y m s ∧
    R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
  (hτ : Continuous τ) (hτ' : Function.Injective τ) {σ : ℝ → M → ℍ[ℝ]}
  (hσ : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E ε' : ℝ}
  {X : Type*} {z : X → ℕ → ℝ → MonopoleFloer.Field M} {j : X}
include h0 hW hu hu0 hD hxy hG₁ hG₂ h₁ h₂ hr hτ hτ' hσ

/-- **The winding numbers at the ends** of solutions near a surface. It is enough that they solve
the equations near the short orbit. -/
theorem eventually_hasWinding_of_subset {O : Set M} (hO : F.short.image F.short.radius ⊆ O)
    (hz : HasZeroLimitOver he u O E r (fun i => R.perturbation (r i)) σ (z j))
    (hb : HaveBoundsOver he u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      (O ∩ {y | y ∈ R.still.domain → R.still.field y ≠ 0}) z) (hε' : F.IsFine ε')
    (hl : ∀ᶠ i in atTop, (∃ᶠ t in atBot, ∃ x', F.HasLabel (direction he u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction he u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16) (ς : ℤˣ) :
    ∀ᶠ i in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => VortexPosition.tubeSection he u R.tube (F.short.rotation 0)
        (fun t => ((z j i t).1, (√(r i))⁻¹ • (z j i t).2))
          (((ς : ℤ) * t : ℝ), (R.radius / 2 : ℝ) * exp (2 * Real.pi * x * I))) 1
            (if ς = 1 then m else k) := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : M) := dotProduct_direction_self he u (hu0 y)
  have hσ₁ (η : ℝ) (hη : 0 < η) := R.exists_dist_le_of_norm_lt h0 hσ hη
  have hA' (j : Fin g ⊕ Fin g) :
      (R.still.chart j).toFun '' closure (R.still.chart j).region ⊆ A := fun y hy =>
    N.handle_subset j (R.eq_of_mem_chart j y hy).1
  obtain ⟨s₁, hs₁, hs₁'⟩ := h₁
  obtain ⟨s₂, hs₂, hs₂'⟩ := h₂
  obtain rfl | rfl := Int.units_eq_one_or ς
  · rw [if_pos rfl]
    exact hG₂.eventually_hasWinding hD hε' (hxy y (by simp)) hdir hn hs₂ R.hasSurface hA'
      (by simpa using hs₂') (i := ()) (fun _ => rfl) R.radius_le hr (fun i => hW (r i)) hτ hτ' hσ₁
      hO hz hb (hl.mono fun i hi => by simpa using hi.2)
  · rw [if_neg (by decide)]
    exact hG₁.eventually_hasWinding hD hε' (hxy x (by simp)) hdir hn hs₁ R.hasSurface hA'
      (by simpa using hs₁') (i := ()) (fun _ => rfl) R.radius_le hr (fun i => hW (r i)) hτ hτ' hσ₁
      hO hz hb (hl.mono fun i hi => tendsto_neg_atBot_atTop.frequently
        (hi.1.mono fun t ht => by simpa using ht))

/-- **The winding numbers at the ends** of solutions near a surface. -/
theorem eventually_hasWinding
    (hz : HasZeroLimit he u E r (fun i => R.perturbation (r i)) σ (z j))
    (hb : HaveBoundsOver he u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {y | y ∈ R.still.domain → R.still.field y ≠ 0} z) (hε' : F.IsFine ε')
    (hl : ∀ᶠ i in atTop, (∃ᶠ t in atBot, ∃ x', F.HasLabel (direction he u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction he u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16) (ς : ℤˣ) :
    ∀ᶠ i in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => VortexPosition.tubeSection he u R.tube (F.short.rotation 0)
        (fun t => ((z j i t).1, (√(r i))⁻¹ • (z j i t).2))
          (((ς : ℤ) * t : ℝ), (R.radius / 2 : ℝ) * exp (2 * Real.pi * x * I))) 1
            (if ς = 1 then m else k) :=
  R.eventually_hasWinding_of_subset h0 hW hu hu0 hD hxy hG₁ hG₂ h₁ h₂ hr hτ hτ' hσ
    (subset_univ _) (hz.over univ) (by rwa [univ_inter]) hε' hl ς

end AlignedField.SolvableSurface

variable {K κ ℓ η : ℝ} {C : ℕ → ℝ} {q : ℂ → SymmetricProductSpace S g} {σ₀ : Option ℂ}
  (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
include R

omit [RiemannSurface S] in
/-- The perturbation does not change where the field does not move. -/
theorem AlignedField.RigidSurface.perturbation_eq_smul (r t : ℝ) {y : M} {v : Fin 3 → ℝ}
    (h : ∀ t, (R.field t).field y = v) : R.perturbation r t y = r • v :=
  R.toSolvable.perturbation_eq_smul r t h

variable (hμ : 0 < μ) (hB : H.core < B)
include hμ hB

omit [RiemannSurface S] in
/-- The perturbation near the short orbit. -/
theorem AlignedField.RigidSurface.perturbation_short
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) (r t : ℝ) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < F.short.radius) : R.perturbation r t (F.short p) = r • ![1, 0, 0] :=
  R.toSolvable.perturbation_eq_smul r t fun t =>
    R.isGuided.field_short hμ hB hH R.frame_eq t ⟨p, hp, rfl⟩ (hs _ ⟨p, hp, rfl⟩)

omit [T2Space M] [CompactSpace M] [RiemannSurface S] in
/-- **Functions that are small only near a rigid surface**, in terms of the set where nothing
moves. -/
theorem AlignedField.RigidSurface.exists_dist_le_of_norm_lt {p : ℕ}
    {τ : M → EuclideanSpace ℝ (Fin p)} {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {η' : ℝ}
    (hη' : 0 < η') : ∃ δ > 0, ∀ t y, ‖σ t y‖ < δ → ∃ q' : ℝ × M,
      dist (t, τ y) (q'.1, τ q'.2) ≤ η' ∧
        (q' ∈ R.still.surface R.ends (N.surfaceWith q R.curve σ₀) ∨
          q'.2 ∈ R.still.domain ∧ R.still.field q'.2 = 0 ∨
            ∃ (_ : Unit) (s : ℝ), k ≠ 0 ∧ R.tube (s, 0) = q'.2) :=
  R.toSolvable.exists_dist_le_of_norm_lt (fun _ => R.mem_domain_of_field_eq_zero hμ hB) hσ hη'

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
  (hD : IsPlugDiagram a b c T) (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
  (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
  (hxy : ∀ z ∈ ({x, y} : Set (SymmetricProductSpace S g)),
    z ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {G₁' G₂' : ExactField o}
  {E₁ E₂ μ₁ μ₂ : ℝ} (hG₁ : F.IsVariant A G₁' E₁ μ₁) (hG₂ : F.IsVariant A G₂' E₂ μ₂)
  (h₁ : ∃ s, F.IsLabelSection G₁' (direction N.isFrame u) x k s ∧
    R.still.IsEndSection R.unit R.length R.σ (-1) G₁'.field s)
  (h₂ : ∃ s, F.IsLabelSection G₂' (direction N.isFrame u) y m s ∧
    R.still.IsEndSection R.unit R.length R.σ 1 G₂'.field s)
  {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)}
  (hτ : Continuous τ) (hτ' : Function.Injective τ) {σ : ℝ → M → ℍ[ℝ]}
  (hσ : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E ε' : ℝ}
  {X : Type*} {z : X → ℕ → ℝ → MonopoleFloer.Field M} {j : X}
include hu hu0 hD hH hs hxy hG₁ hG₂ h₁ h₂ hr hτ hτ' hσ

/-- **The winding numbers at the ends** of solutions near a rigid surface. It is enough that they
solve the equations near the short orbit. -/
theorem AlignedField.RigidSurface.eventually_hasWinding_of_subset {O : Set M}
    (hO : F.short.image F.short.radius ⊆ O)
    (hz : HasZeroLimitOver N.isFrame u O E r (fun i => R.perturbation (r i)) σ (z j))
    (hb : HaveBoundsOver N.isFrame u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      (O ∩ {y | y ∈ R.still.domain → R.still.field y ≠ 0}) z) (hε' : F.IsFine ε')
    (hl : ∀ᶠ i in atTop, (∃ᶠ t in atBot, ∃ x', F.HasLabel (direction N.isFrame u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction N.isFrame u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16) (ς : ℤˣ) :
    ∀ᶠ i in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => VortexPosition.tubeSection N.isFrame u R.tube (F.short.rotation 0)
        (fun t => ((z j i t).1, (√(r i))⁻¹ • (z j i t).2))
          (((ς : ℤ) * t : ℝ), (R.radius / 2 : ℝ) * exp (2 * Real.pi * x * I))) 1
            (if ς = 1 then m else k) :=
  R.toSolvable.eventually_hasWinding_of_subset (fun _ => R.mem_domain_of_field_eq_zero hμ hB)
    (fun r t _ => R.perturbation_short hμ hB hH hs r t) hu hu0 hD hxy hG₁ hG₂ h₁ h₂ hr hτ hτ' hσ hO
    hz hb hε' hl ς

/-- **The winding numbers at the ends** of solutions near a rigid surface. -/
theorem AlignedField.RigidSurface.eventually_hasWinding
    (hz : HasZeroLimit N.isFrame u E r (fun i => R.perturbation (r i)) σ (z j))
    (hb : HaveBoundsOver N.isFrame u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {y | y ∈ R.still.domain → R.still.field y ≠ 0} z) (hε' : F.IsFine ε')
    (hl : ∀ᶠ i in atTop, (∃ᶠ t in atBot, ∃ x', F.HasLabel (direction N.isFrame u) ε' x k x' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - x'.2 q‖ ≤ 1 / 16) ∧
      ∃ᶠ t in atTop, ∃ y', F.HasLabel (direction N.isFrame u) ε' y m y' ∧
        ∀ q, ‖(√(r i))⁻¹ • (z j i t).2 q - y'.2 q‖ ≤ 1 / 16) (ς : ℤˣ) :
    ∀ᶠ i in atTop, ∃ᶠ t : ℝ in atTop,
      HasWinding (fun x => VortexPosition.tubeSection N.isFrame u R.tube (F.short.rotation 0)
        (fun t => ((z j i t).1, (√(r i))⁻¹ • (z j i t).2))
          (((ς : ℤ) * t : ℝ), (R.radius / 2 : ℝ) * exp (2 * Real.pi * x * I))) 1
            (if ς = 1 then m else k) :=
  R.eventually_hasWinding_of_subset hμ hB hu hu0 hD hH hs hxy hG₁ hG₂ h₁ h₂ hr hτ hτ' hσ
    (subset_univ _) (hz.over univ) (by rwa [univ_inter]) hε' hl ς

end SeibergWitten.HeegaardPlug
