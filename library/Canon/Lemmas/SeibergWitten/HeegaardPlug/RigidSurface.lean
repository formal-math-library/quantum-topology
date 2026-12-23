/-
Surfaces of holomorphic discs and pages with what is needed to find the solutions near them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePlane
import Canon.Lemmas.SeibergWitten.VortexEnd.Hessian
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroCutoffs
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine

/-!
# Rigid surfaces

For large perturbations the Seiberg-Witten equations have solutions near the surface of a
holomorphic disc of a Heegaard diagram. To find them we need a field that follows the disc, a
section of the spinor line bundle with the zeros of the surface, a set where nothing moves about the
zeros of the field, and clocks that fix the solutions of the linearised equation along the surface.
The map `U` counts solutions near a constant disc and a page outside the plug. So we allow such a
page.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.surfaceWith`: the surface of a disc with a page.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface`: all these choices.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_mem_surfaceWith_iff`: pages begin at some time,
  and late they are near the short orbit.
-/

open Filter Manifold Metric Set Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The surface of the disc `q`, with the page outside the plug at the complex time `σ₀` if this
time is given. -/
def AlignedField.surfaceWith (N : AlignedField F A H P ν ε δ μ B)
    (q : ℂ → SymmetricProductSpace S g) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (σ₀ : Option ℂ) :
    Set (ℝ × M) :=
  σ₀.elim (N.surface q ξ) fun σ => N.surface q ξ ∪ F.plane σ

theorem AlignedField.surface_subset_surfaceWith {N : AlignedField F A H P ν ε δ μ B}
    {q : ℂ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {σ₀ : Option ℂ} :
    N.surface q ξ ⊆ N.surfaceWith q ξ σ₀ := by
  cases σ₀
  exacts [subset_rfl, subset_union_left]

/-- **At early and late times** there is no page, off the short orbit. -/
theorem AlignedField.exists_mem_surfaceWith_iff [CompactSpace M]
    (N : AlignedField F A H P ν ε δ μ B) (hT : 0 < T) (q : ℂ → SymmetricProductSpace S g)
    (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (σ₀ : Option ℂ) {r : ℝ} (hr : 0 < r)
    (hrF : r ≤ F.short.radius) : ∃ R, ∀ p : ℝ × M, R < |p.1| → p.2 ∉ F.short.image r →
      (p ∈ N.surfaceWith q ξ σ₀ ↔ p ∈ N.surface q ξ) := by
  obtain _ | σ := σ₀
  · exact ⟨0, fun _ _ _ => .rfl⟩
  · obtain ⟨R, hR⟩ := F.exists_abs_le_of_mem_plane hT σ
      (F.short.isOpen_image F.isFrame hrF).isClosed_compl.isCompact fun y hy h => by
        obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff y).1 h
        exact hy ⟨(t, 0), by simpa using hr, rfl⟩
    exact ⟨R, fun p hp hpr => or_iff_left fun h => hp.not_ge (hR p h hpr)⟩

/-- A moving field that runs from `G₁` to `G₂` and follows the disc `q`, with a section `σ` that
vanishes along the surface of the disc and along the short orbit. If the complex time `σ₀` is given,
it vanishes along this page outside the plug, too. The order of the zeros along the orbit is `k` at
early times and `m` at late times. Near the zeros of the field nothing moves, and there the section
is that of the generator `x`. The `n` clocks fix the solutions of the linearised equation along the
surface, and its ends need no clocks. -/
structure AlignedField.RigidSurface [MeasurableSpace M] [BorelSpace M]
    (N : AlignedField F A H P ν ε δ μ B) (K κ ℓ : ℝ) (C : ℕ → ℝ) (η : ℝ)
    (q : ℂ → SymmetricProductSpace S g) (u : (y : M) → TangentSpace (𝓡 3) y) (G₁ G₂ : ExactField o)
    (x : SymmetricProductSpace S g) (k m n : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ := none) where
  /-- The moving field. -/
  field : ℝ → ExactField o
  /-- The edges of the pages, with their continuation to the handles. -/
  edge : Fin g ⊕ Fin g → ℝ × ℝ → ℂ
  /-- The surface behind the pages. -/
  curve : Fin g ⊕ Fin g → ℝ × ℝ → ℂ
  /-- The moving field behind the pages. -/
  guide : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ
  /-- The direction of the moving field, continued to its zeros. -/
  unit : ℝ → M → Fin 3 → ℝ
  /-- The length of the moving field, changed near its zeros. -/
  length : ℝ → M → ℝ
  /-- The neighbourhood of the zeros where the length is changed. -/
  ends : Set M
  /-- The section of the generator `x`. -/
  static : M → ℍ[ℝ]
  /-- The set where nothing moves. -/
  still : StillSet N.isFrame u (Fin g ⊕ Fin g)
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
  /-- The bound for the solutions of the linearised equation. -/
  bound : ℝ
  im_mem (ζ : ℂ) (hζ : ζ ∈ σ₀) : ζ.im ∈ Ioo (5 / 2) (T + 1 / 2)
  isMovingField : IsMovingField field A G₁ G₂
  isGuided : N.IsGuided K κ ℓ η q field curve guide
  norm_deriv_le (t : ℝ) (y : M) :
    ‖deriv (fun t => formField N.frame (field t).form y) t‖ ≤ K * μ * Real.exp (-κ * |t|)
  isEdge (j : Fin g ⊕ Fin g) : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (edge j)
  curve_eq (j : Fin g ⊕ Fin g) : curve j = (N.guide j (edge j)).curve
  guide_eq (j : Fin g ⊕ Fin g) : guide j = curlField (N.edgeForm η j (edge j))
  exists_isStill : ∃ x' : Fin 2 → Fin g ⊕ Fin g → ℝ, ∀ i, N.IsStill η (x' i) (![G₁, G₂] i) ∧
    ∀ j, Tendsto (fun s => edge j (s, 0)) (![atBot, atTop] i) (𝓝 (x' i j : ℂ))
  isMovingCurve : IsMovingCurve field N.offAxes (N.surface q curve)
  isFilled (t : ℝ) : (field t).IsFilled ends (unit t) (length t)
  isLabelSection : F.IsLabelSection G₁ (direction N.isFrame u) x k static
  still_field_eq : still.field = N.field
  field_eq (t : ℝ) (y : M) (hy : y ∈ still.carrier ∪ still.domain) :
    (field t).field y = still.field y
  vacuum_eq (y : M) :
    still.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖static y‖) • static y
  chart_subset (j : Fin g ⊕ Fin g) :
    (still.chart j).toFun '' closure (still.chart j).region ⊆ (N.handle j).target
  exists_isRayChart : ∃ l ∈ Ioo 0 (H.radius 0), ∀ j,
    IsRayChart (still.chart j) (N.handle j) H.speed (zeroSign j) μ l (1 / 8)
  exists_isOpen : ∃ W, IsOpen W ∧ still.carrier ⊆ W ∧ ∀ p ∈ N.surfaceWith q curve σ₀, p.2 ∈ W →
    ∃ j t, (t, 0) ∈ (still.chart j).region ∧ 0 ≤ (still.chart j).length t ∧
      (still.chart j).toFun (t, 0) = p.2
  page_notMem (x : S × ℝ) (hx : x ∈ F.page.source) (hε : x.2 ∈ Ioo (1 + ε) (2 - ε))
    (hc : x.1 ∉ c.symm '' closedBall 0 1) : F.page x ∉ still.carrier
  isSlow : still.IsSlow δ₁
  areCutoffs : still.AreCutoffs η₁ cutoff
  radius_pos : 0 < radius
  radius_le : radius ≤ F.short.radius
  frame_eq (y : M) (hy : y ∈ F.short.image F.short.radius) (i : Fin 3) : N.frame i y = F.frame i y
  hasSurface : still.HasSurface unit length
    (fun _ : Unit => (F.short.congr frame_eq).shrink radius_pos radius_le) (fun _ => k) (fun _ => k)
    (fun _ => m) (fun _ => F.short.rotation 0) ends (N.surfaceWith q curve σ₀) (fun _ _ _ => 0)
    (fun _ => sheet) σ
  exists_isNonresonant : ∃ R : ℝ,
    IsNonresonant F.short.period (F.short.rotation 0 * F.short.period) R sheet
  isInvertibleWith : still.IsInvertibleWith cutoff unit
    (fun _ : Unit => (F.short.congr frame_eq).shrink radius_pos radius_le) (fun _ => k) (fun _ => k)
    (fun _ => m) σ weight test bound
  isInvertibleWith_end (τ : ℤˣ) (v : M → Fin 3 → ℝ) (s : M → ℍ[ℝ])
    (h : ∀ y, Tendsto (fun t => unit ((τ : ℤ) * t) y) atTop (𝓝 (v y)) ∧
      Tendsto (fun t => σ ((τ : ℤ) * t) y) atTop (𝓝 (s y))) :
    let k' : Unit → ℕ := if τ = 1 then fun _ => m else fun _ => k
    still.IsInvertibleWith cutoff (fun _ => v)
      (fun _ : Unit => (F.short.congr frame_eq).shrink radius_pos radius_le) k' k' k' (fun _ => s)
      ![] ![] bound
  contDiff_weight (i : Fin n) : ContDiff ℝ ∞ (weight i)
  hasCompactSupport_weight (i : Fin n) : HasCompactSupport (weight i)
  contMDiff_test (i : Fin n) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (test i)
  notMem_tsupport (i : Fin n) (y : M) (hy : y ∈ tsupport (test i)) :
    y ∉ A ∪ still.carrier ∧ ∀ t, F.short (t, 0) ≠ y
  clockField_ne_zero (i : Fin n) : clockField N.isFrame (weight i) (test i) ≠ 0

end SeibergWitten.HeegaardPlug
