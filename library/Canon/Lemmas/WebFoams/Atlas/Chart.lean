/-
Charts of bifolds near one point: equality up to coordinates, normal coordinates, functions that
belong to a chart along a facet.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical

/-!
# Charts of bifolds near a point

A bifold in normal coordinates is made from maps of open sets of coordinates onto open sets of a
smooth manifold, each known up to a change of coordinates above.  Along a facet such a map is the
square of a complex coordinate, and it is given by one function: the square of the distance from the
facet, known up to a positive factor.

## Main definitions

* `WebFoams.SameChart`: maps that agree near two points up to coordinates.
* `WebFoams.IsNormalAt`: normal coordinates of a chart at a point.
* `WebFoams.square`: the square of the plane of the first two coordinates.
* `WebFoams.IsAdaptedAt`: functions that belong to a chart along a facet.
* `WebFoams.IsFacetFunctionAt`: functions that vanish to second order along a facet.

## Main results

* `WebFoams.SameChart.symm`, `WebFoams.SameChart.trans`: it is an equivalence relation.
* `WebFoams.SameChart.isNormalAt`: normal coordinates of one chart are ones of the other.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Near the points `x` and `y` the maps `f` and `g` agree up to a change of coordinates. -/
def SameChart (f g : Coord n → M) (x y : Coord n) : Prop :=
  ∃ φ : Coord n → Coord n, IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ x ∧ φ x = y ∧
    ∀ᶠ r in 𝓝 x, g (φ r) = f r

/-- The map `f` is in normal coordinates at `x`, where the axes in `J` meet: the condition of
`InstantonWeb.BifoldAtlas.IsConicalAt` for one chart. -/
def IsNormalAt (I : ModelWithCorners ℝ E H) (J : Finset (Fin n)) (f : Coord n → M)
    (x : Coord n) : Prop :=
  ∃ (φ : Coord n → Coord n) (ψ : Coord n → M) (q : Coord n → Coord n),
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ 0 ∧ φ 0 = x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ ψ 0 ∧ IsSquareAcross J q ∧
        ∀ᶠ v in 𝓝 0, f (φ v) = ψ (q v)

/-- The plane of the first two coordinates squared as a complex number; the others are kept. -/
def square (x : Coord (n + 2)) : Coord (n + 2) :=
  WithLp.toLp 2 (Fin.cons (x 0 ^ 2 - x 1 ^ 2) (Fin.cons (2 * x 0 * x 1) fun k => x k.succ.succ))

/-- The square of the distance from the place where the first two coordinates vanish. -/
def planeSq (x : Coord (n + 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The function `Q` belongs to the chart `f` at the point `x`: in coordinates in which `f` squares
a plane it is the square of the distance up to a smooth positive factor. -/
def IsAdaptedAt (I : ModelWithCorners ℝ E H) (Q : M → ℝ) (f : Coord (n + 2) → M)
    (x : Coord (n + 2)) : Prop :=
  ∃ (φ : Coord (n + 2) → Coord (n + 2)) (ψ : Coord (n + 2) → M) (P : Coord (n + 2) → ℝ),
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ, Coord (n + 2)) ∞ φ 0 ∧ φ 0 = x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0 ∧ (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ P v) ∧
        0 < P 0 ∧ (∀ᶠ v in 𝓝 0, f (φ v) = ψ (square v)) ∧
          ∀ᶠ v in 𝓝 0, Q (ψ v) = planeSq v * P v

/-- The function `Q` vanishes to second order, and no more, along the set `S`, which is smooth of
codimension two at `p`. -/
def IsFacetFunctionAt (n : ℕ) (I : ModelWithCorners ℝ E H) (S : Set M) (Q : M → ℝ) (p : M) :
    Prop :=
  ∃ ψ : Coord (n + 2) → M, IsLocalDiffeomorphAt 𝓘(ℝ, Coord (n + 2)) I ∞ ψ 0 ∧ ψ 0 = p ∧
    (∀ᶠ v in 𝓝 0, ψ v ∈ S ↔ v 0 = 0 ∧ v 1 = 0) ∧ (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (Q ∘ ψ) v) ∧
      (∀ᶠ v in 𝓝 0, v 0 = 0 → v 1 = 0 → Q (ψ v) = 0) ∧
        ∃ c > 0, ∀ᶠ v in 𝓝 0, c * planeSq v ≤ Q (ψ v)

/-! ### Charts up to coordinates -/

section

variable {f g h : Coord n → M} {x y z : Coord n}

omit [TopologicalSpace M] in
/-- Each map agrees with itself. -/
theorem SameChart.refl (f : Coord n → M) (x : Coord n) : SameChart f f x x :=
  ⟨id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, rfl, .of_forall fun _ => rfl⟩

omit [TopologicalSpace M] in
/-- Maps that agree up to coordinates have one value. -/
theorem SameChart.apply_eq (h : SameChart f g x y) : f x = g y := by
  obtain ⟨φ, -, rfl, hφ⟩ := h
  exact hφ.self_of_nhds.symm

omit [TopologicalSpace M] in
/-- Agreement up to coordinates is symmetric. -/
theorem SameChart.symm (h : SameChart f g x y) : SameChart g f y x := by
  obtain ⟨φ, hφ, rfl, hf⟩ := h
  have hx : hφ.localInverse (φ x) = x := hφ.localInverse_left_inv hφ.localInverse_mem_target
  refine ⟨hφ.localInverse, hφ.localInverse_isLocalDiffeomorphAt, hx, ?_⟩
  have hc := hφ.localInverse_contMDiffAt.continuousAt
  rw [ContinuousAt, hx] at hc
  filter_upwards [hc.eventually hf, hφ.localInverse_eventuallyEq_right] with r h₁ h₂
  rw [← h₁]
  exact congrArg g h₂

omit [TopologicalSpace M] in
/-- Agreement up to coordinates is transitive. -/
theorem SameChart.trans (h₁ : SameChart f g x y) (h₂ : SameChart g h y z) :
    SameChart f h x z := by
  obtain ⟨φ, hφ, rfl, hf⟩ := h₁
  obtain ⟨χ, hχ, rfl, hg⟩ := h₂
  refine ⟨χ ∘ φ, hφ.comp _ _ hχ, rfl, ?_⟩
  filter_upwards [hf, hφ.contMDiffAt.continuousAt.eventually hg] with r h₁ h₂
  exact h₂.trans h₁

omit [TopologicalSpace M] in
/-- Maps that agree up to coordinates at one point do so at all points near it. -/
theorem SameChart.eventually (h : SameChart f g x y) :
    ∃ φ : Coord n → Coord n, ContinuousAt φ x ∧ φ x = y ∧ ∀ᶠ r in 𝓝 x, SameChart f g r (φ r) := by
  obtain ⟨φ, hφ, rfl, hf⟩ := h
  refine ⟨φ, hφ.contMDiffAt.continuousAt, rfl, ?_⟩
  obtain ⟨Φ, hx, he⟩ := hφ
  filter_upwards [hf.eventually_nhds, Φ.open_source.mem_nhds hx] with r hr hΦ
  exact ⟨φ, ⟨Φ, hΦ, he⟩, rfl, hr⟩

omit [TopologicalSpace M] in
/-- Agreement up to coordinates concerns the maps near the points only. -/
theorem SameChart.congr {f' g' : Coord n → M} (h : SameChart f g x y) (hf : f =ᶠ[𝓝 x] f')
    (hg : g =ᶠ[𝓝 y] g') : SameChart f' g' x y := by
  obtain ⟨φ, hφ, rfl, he⟩ := h
  refine ⟨φ, hφ, rfl, ?_⟩
  filter_upwards [he, hf, hφ.contMDiffAt.continuousAt.eventually hg] with r h₁ h₂ h₃
  rw [← h₂, ← h₁, h₃]

omit [TopologicalSpace M] in
/-- A map agrees with its composite with coordinates. -/
theorem SameChart.of_coordinates {φ : Coord n → Coord n}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ x) :
    SameChart (f ∘ φ) f x (φ x) :=
  ⟨φ, hφ, rfl, .of_forall fun _ => rfl⟩

/-- Normal coordinates of a map are ones of each map that agrees with it up to coordinates. -/
theorem SameChart.isNormalAt {J : Finset (Fin n)} (h : SameChart f g x y)
    (hf : IsNormalAt I J f x) : IsNormalAt I J g y := by
  obtain ⟨φ, hφ, rfl, he⟩ := h
  obtain ⟨χ, ψ, q, hχ, rfl, hψ, hq, hv⟩ := hf
  refine ⟨φ ∘ χ, ψ, q, hχ.comp _ _ hφ, rfl, hψ, hq, ?_⟩
  filter_upwards [hv, hχ.contMDiffAt.continuousAt.eventually he] with v h₁ h₂
  exact h₂.trans h₁

end

end WebFoams
