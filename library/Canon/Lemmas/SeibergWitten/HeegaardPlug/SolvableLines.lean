/-
Surfaces along moving fields in any frame, with what is needed to find the solutions near them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines

/-!
# Solvable surfaces

The solutions of the Seiberg-Witten equations near the surface of a holomorphic disc are found with
a moving field, a section of the spinor line bundle with the zeros of the surface, a set where
nothing moves about the zeros of the field, and clocks. For the metric of the disc we need only that
it is the given one near the zeros of the field and near the short orbit. So we collect these data
for a moving field in any frame and for any surface. There are also fields in other frames whose
lines move from one place to another one.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface`: all these choices.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.tube`: the tube about the short orbit.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.perturbation`: the perturbation.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.zeros`: the zeros of the solutions.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines`: the solutions.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.toSolvable`: the data of a disc.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- A moving field in the frame `e` that runs from `G₁` to `G₂`, with a section `σ` that vanishes
along a surface and along the short orbit. The order of the zeros along the orbit is `k` at early
times and `m` at late times. Near the zeros of the field nothing moves, and there the frame is that
of `N`. The `n` clocks fix the solutions of the linearised equation along the surface. -/
structure AlignedField.SolvableSurface (N : AlignedField F A H P ν ε δ μ B)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o) (k m n : ℕ) (δ₁ η₁ : ℝ) where
  /-- The moving field. -/
  field : ℝ → ExactField o
  /-- The surface. -/
  surface : Set (ℝ × M)
  /-- The direction of the moving field, continued to its zeros. -/
  unit : ℝ → M → Fin 3 → ℝ
  /-- The length of the moving field, changed near its zeros. -/
  length : ℝ → M → ℝ
  /-- The neighbourhood of the zeros where the length is changed. -/
  ends : Set M
  /-- The set where nothing moves. -/
  still : StillSet he u (Fin g ⊕ Fin g)
  /-- Functions that cut off the zeros of the field. -/
  cutoff : Fin g ⊕ Fin g → M → ℝ
  /-- The radius of the tube about the short orbit. -/
  radius : ℝ
  /-- The sheets of the surface that tend to the short orbit. -/
  sheet : Fin m → ℂ → ℂ
  /-- The section with the zeros of the surface. -/
  σ : ℝ → M → ℍ[ℝ]
  /-- The weights of the clocks in the time. -/
  weight : Fin n → ℝ → ℝ
  /-- The weights of the clocks on the three-manifold. -/
  test : Fin n → M → Fin 3 → ℝ
  isMovingField : IsMovingField field A G₁ G₂
  frame_first : G₁.frame = e
  isFilled (t : ℝ) : (field t).IsFilled ends (unit t) (length t)
  field_eq (t : ℝ) (y : M) (hy : y ∈ still.carrier ∪ still.domain) :
    (field t).field y = still.field y
  eq_of_mem_chart (j : Fin g ⊕ Fin g) :
    ∀ y ∈ (still.chart j).toFun '' closure (still.chart j).region,
      y ∈ (N.handle j).target ∧ still.field y = N.field y ∧ ∀ i, e i y = N.frame i y
  exists_isOpen : ∃ W, IsOpen W ∧ still.carrier ⊆ W ∧ ∀ p ∈ surface, p.2 ∈ W →
    ∃ j t, (t, 0) ∈ (still.chart j).region ∧ 0 ≤ (still.chart j).length t ∧
      (still.chart j).toFun (t, 0) = p.2
  isSlow : still.IsSlow δ₁
  areCutoffs : still.AreCutoffs η₁ cutoff
  radius_pos : 0 < radius
  radius_le : radius ≤ F.short.radius
  frame_eq (y : M) (hy : y ∈ F.short.image F.short.radius) (i : Fin 3) : e i y = F.frame i y
  hasSurface : still.HasSurface unit length
    (fun _ : Unit => (F.short.congr frame_eq).shrink radius_pos radius_le) (fun _ => k) (fun _ => k)
    (fun _ => m) (fun _ => F.short.rotation 0) ends surface (fun _ _ _ => 0) (fun _ => sheet) σ
  exists_isNonresonant : ∃ R : ℝ,
    IsNonresonant F.short.period (F.short.rotation 0 * F.short.period) R sheet
  isInvertible : still.IsInvertible cutoff unit
    (fun _ : Unit => (F.short.congr frame_eq).shrink radius_pos radius_le) (fun _ => k) (fun _ => k)
    (fun _ => m) σ weight test
  contDiff_weight (i : Fin n) : ContDiff ℝ ∞ (weight i)
  hasCompactSupport_weight (i : Fin n) : HasCompactSupport (weight i)
  contMDiff_test (i : Fin n) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (test i)
  notMem_tsupport (i : Fin n) (y : M) (hy : y ∈ tsupport (test i)) :
    y ∉ still.carrier ∧ ∀ t, F.short (t, 0) ≠ y
  clockField_ne_zero (i : Fin n) : clockField he (weight i) (test i) ≠ 0

variable {N : AlignedField F A H P ν ε δ μ B}

/-- **The data of a disc** in its own frame. -/
def AlignedField.RigidSurface.toSolvable {K κ ℓ : ℝ} {C : ℕ → ℝ} {η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {x : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ}
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) :
    N.SolvableSurface N.isFrame u G₁ G₂ k m n δ₁ η₁ where
  __ := R
  surface := N.surfaceWith q R.curve σ₀
  frame_first := (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  eq_of_mem_chart := fun j _ hy => ⟨R.chart_subset j hy, R.still_field_eq ▸ rfl, fun _ => rfl⟩
  isInvertible := R.isInvertibleWith.isInvertible
  notMem_tsupport := fun i y hy =>
    ⟨fun h => (R.notMem_tsupport i y hy).1 (.inr h), (R.notMem_tsupport i y hy).2⟩

namespace AlignedField.SolvableSurface

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)

/-- The tube about the short orbit. -/
def tube : VortexLine.LinearTube e := (F.short.congr R.frame_eq).shrink R.radius_pos R.radius_le

/-- The moving field as a perturbation of the strength `r`. In both directions it moves up to the
time `log r ^ 2` and then comes to rest. -/
def perturbation (r t : ℝ) : M → Fin 3 → ℝ :=
  r • stoppedField R.field G₁ G₂ (Real.log r ^ 2) t

/-- The surface, the zeros of the field, and the short orbit if the solutions vanish there at early
times. -/
def zeros : Set (ℝ × M) :=
  R.surface ∪ {p | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, F.short (t, 0) = p.2}

/-- The zeros of the field that does not move are zeros of `N`. -/
theorem field_eq_zero (hu : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {y : M}
    (hy : y ∈ R.still.domain) (h0 : R.still.field y = 0) : N.field y = 0 := by
  obtain hy | hy := hy
  · obtain ⟨-, -, h1, h2⟩ := R.still.eventually_vacuum.self_of_nhdsSet y hy
    have h3 := congrArg norm h2
    rw [h0, norm_mul, norm_mul, norm_star, LargeField.norm_imQ (hu y), mul_one, ← imQCLM_apply,
      map_zero, norm_zero, mul_self_eq_zero, norm_eq_zero] at h3
    exact (h1 h3).elim
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact (R.eq_of_mem_chart j y hj).2.1.symm.trans h0

/-- For large `r` the path `z r` is an exact solution near the surface, for the perturbation of the
strength `r`. Its ends `x₁ r` and `x₂ r` are near the generators `[x, k]` and `[y, m]`, and the
integrals of their curvature are bounded. -/
structure AreLines [T2Space M] [CompactSpace M] (x y : SymmetricProductSpace S g) (ε₀ : ℝ)
    (x₁ x₂ : ℝ → MonopoleFloer.Field M) (z : ℝ → ℝ → MonopoleFloer.Field M) : Prop
    extends R.still.AreLines R.unit (fun _ : Unit => R.tube) R.ends R.surface R.zeros R.weight
      R.test R.perturbation x₁ x₂ z where
  eventually_hasLabel : ∀ᶠ r in atTop,
    F.HasLabel (direction he u) ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
      F.HasLabel (direction he u) ε₀ y m ((x₂ r).1, (√r)⁻¹ • (x₂ r).2)
  exists_integral_le : ∃ D, ∀ᶠ r in atTop, ∀ p ∈ ({x₁ r, x₂ r} : Set (MonopoleFloer.Field M)),
    ∫ q, ‖starCurvature he u p.1 q‖ ∂frameVolume e ≤ D

end AlignedField.SolvableSurface

/-- The solutions near the surface of a disc. -/
theorem AlignedField.RigidSurface.AreLines.toSolvable [T2Space M] [CompactSpace M] {K κ ℓ : ℝ}
    {C : ℕ → ℝ} {η : ℝ} {q : ℂ → SymmetricProductSpace S g} {u : (y : M) → TangentSpace (𝓡 3) y}
    {G₁ G₂ : ExactField o} {x y : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ ε₀ : ℝ}
    {σ₀ : Option ℂ} {R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (h : R.AreLines y ε₀ x₁ x₂ z) : R.toSolvable.AreLines x y ε₀ x₁ x₂ z :=
  ⟨h.toAreLines, h.eventually_hasLabel, h.exists_integral_le⟩

end SeibergWitten.HeegaardPlug
