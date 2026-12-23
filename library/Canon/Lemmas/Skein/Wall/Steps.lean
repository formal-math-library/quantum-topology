/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Position
import Canon.Skein.TangleLift

/-!
# Wall steps of a family of germs of tangles

The vocabulary of the local analysis of a family of germs of tangles
(`Skein.KRel.IsTangleGermFamily`) with respect to a wall `W` of the surface.

## Main definitions

* `Skein.KRel.SameCores`, `Skein.KRel.FramingHomotopic`: germs with the same cores; germs joined
  by a family of germs with constant cores.
* `Skein.KRel.IsReparam`: a germ which is another one with other parameters, to first order
  along the cores.
* `Skein.KRel.IsOffWallFamily`: a family which moves only over a closed set off the wall.
* `Skein.KRel.IsVerticalAtWall`: the bands are vertical and upward at their wall points, to
  first order.
* `Skein.KRel.IsVerticalRealisation`: a stated tangle made of thin bands of a germ with the
  given cores and a framing in the same class, crossing `W × ℝ` vertically and transversally.
* `Skein.KRel.IsWallTangency`, `Skein.KRel.IsWallHeightExchange`: the two events of a family of
  cores at the wall, a nondegenerate tangency with the wall and a transversal coincidence of the
  heights of two wall points.
* `Skein.KRel.IsWallStep`: a family of germs whose cores are in good position at all times, or
  have exactly one tangency, or exactly one exchange of heights.
* `Skein.KRel.IsChain`: a chain of families of germs.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The germs `(c, a)` and `(c', a')` have the same cores, as parametrised curves. -/
def SameCores {n m : ℕ} (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s = core c' a' k s

variable (I) in
/-- The germs `(c, a)` and `(c', a')` are framings of the same cores in the same class: they
are joined by a family of germs of tangles with constant cores. -/
def FramingHomotopic (X : Set S) {n m : ℕ} (c c' : Fin n → ℝ × ℝ → S × ℝ)
    (a a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
    IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧ C 1 = c' ∧ A 1 = a' ∧
    ∀ u ∈ Icc (0 : ℝ) 1, SameCores (C u) c (A u) a

variable (I) in
/-- The bands `(c, a)` are the bands `(c', a')` with other parameters, to first order along the
cores: the components are matched by bijections, the closed cores are run through by changes of
parameter of degree `± 1`, the arcs by changes of parameter of `[0, 1]` in either direction, and
the cores and the tangent planes along them correspond. -/
def IsReparam {n m n' m' : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ρ : Fin n → ℝ → ℝ) (κ : Fin m → ℝ → ℝ),
    (∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
      ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1) ∧
      ∀ s, c' (σ i) (ρ i s, 0) = c i (s, 0) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' (σ i)) (ρ i s, 0)).toLinearMap =
          LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)).toLinearMap) ∧
    ∀ j, ContDiff ℝ ∞ (κ j) ∧ (∀ t, deriv (κ j) t ≠ 0) ∧ κ j '' Icc 0 1 = Icc 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, a' (τ j) (κ j t, 0) = a j (t, 0) ∧
        LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' (τ j)) bandRect
          (κ j t, 0)).toLinearMap =
        LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
          (t, 0)).toLinearMap

/-- The family moves only off the wall: it moves only over a closed set which does not meet the
wall. -/
def IsOffWallFamily (W : Set S) {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ K : Set S, IsClosed K ∧ Disjoint K W ∧ IsLocalTangleFamilyOn K C A

/-- A chain of families of germs of tangles from the germ `(c, a)` to the germ `(c', a')`, each
satisfying `P`, the end of each being the beginning of the next. -/
def IsChain {n m : ℕ} (P : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop)
    (c c' : Fin n → ℝ × ℝ → S × ℝ) (a a' : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ (N : ℕ) (K : ℕ → ℝ → Fin n → ℝ × ℝ → S × ℝ) (L : ℕ → ℝ → Fin m → ℝ × ℝ → S × ℝ),
    K 0 0 = c ∧ L 0 0 = a ∧ K N 0 = c' ∧ L N 0 = a' ∧
    ∀ k < N, K k 1 = K (k + 1) 0 ∧ L k 1 = L (k + 1) 0 ∧ P (K k) (L k)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The band germ is vertical and upward at the wall, to first order: in every wall chart, at
the wall points, the shadow of the transverse derivative of the band vanishes and the height
increases along the transversal. -/
def IsVerticalAtWall (o : Manifold.Orientation I S) (W : Set S) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ e ψ, IsWallChart o W e ψ →
    (∀ i s, (c i (s, 0)).1 ∈ e.source → e (c i (s, 0)).1 0 = 0 →
      deriv (fun t => e (c i (s, t)).1) 0 = 0 ∧ 0 < deriv (fun t => (c i (s, t)).2) 0) ∧
    ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (a j (s, 0)).1 ∈ e.source → e (a j (s, 0)).1 0 = 0 →
      deriv (fun t => e (a j (s, t)).1) 0 = 0 ∧ 0 < deriv (fun t => (a j (s, t)).2) 0

variable (I) in
/-- `T` is a vertical realisation of the germ `(c, a)` with the states `σ`: the stated tangle
of the thin bands of a germ with the cores of `(c, a)` and a framing in the same class, these
bands crossing `W × ℝ` vertically and transversally, with distinct heights over each component
of `W`. -/
def IsVerticalRealisation (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ) (T : StatedSurfaceTangle I S) : Prop :=
  ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (w : ℝ), 0 < w ∧
    FramingHomotopic I (I.boundary S) c c' a a' ∧
    IsTangleParam I (I.boundary S) (thinBand w c') (thinBand w a') ∧
    T.1 = (bandSystemSet (thinBand w c') (thinBand w a'), bandEnds (thinBand w a') σ) ∧
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w c' i p).1 ∈ W →
      IsVerticalCrossing I W (thinBand w c' i) p) ∧
    (∀ j, ∀ p ∈ bandRect, (thinBand w a' j p).1 ∈ W →
      IsVerticalCrossing I W (thinBand w a' j) p) ∧
    ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q

/-- At the time `u₀` the cores of the family have one nondegenerate tangency with the wall, at
the interior parameter `s₀` of the component `k`, where the core is neither horizontal nor
vertical, and they are in good position at all other times. -/
structure IsWallTangency (o : Manifold.Orientation I S) (W : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (u₀ : ℝ) (k : Fin n ⊕ Fin m) (s₀ : ℝ) : Prop where
  /-- The event is strictly inside the family. -/
  mem : u₀ ∈ Ioo (0 : ℝ) 1
  /-- The parameter of the tangency is an interior parameter of the core. -/
  mem_dom : s₀ ∈ interior (coreDom (n := n) (m := m) k)
  /-- Good position at the other times. -/
  good : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → IsCoreGood o W (C u) (A u)
  /-- The heights of the wall points are distinct at the time of the event. -/
  heights : HasDistinctWallHeights W (C u₀) (A u₀)
  /-- The tangency lies over the chart. -/
  mem_source : (core (C u₀) (A u₀) k s₀).1 ∈ e.source
  /-- The point of tangency is a wall point. -/
  wall : e (core (C u₀) (A u₀) k s₀).1 0 = 0
  /-- The core is tangent to the wall there. -/
  tangent : deriv (fun s => e (core (C u₀) (A u₀) k s).1 0) s₀ = 0
  /-- The tangency is nondegenerate along the core. -/
  deriv2 : deriv (deriv fun s => e (core (C u₀) (A u₀) k s).1 0) s₀ ≠ 0
  /-- The core is not horizontal at the tangency. -/
  slope : deriv (fun s => (core (C u₀) (A u₀) k s).2) s₀ ≠ 0
  /-- The core is not vertical at the tangency: its shadow moves along the wall. -/
  shadow : deriv (fun s => e (core (C u₀) (A u₀) k s).1 1) s₀ ≠ 0
  /-- The core crosses the wall with nonzero speed in time. -/
  speed : deriv (fun u => e (core (C u) (A u) k s₀).1 0) u₀ ≠ 0
  /-- There is no other tangency at the time of the event. -/
  unique : ∀ e' ψ', IsWallChart o W e' ψ' → ∀ k', ∀ s ∈ coreDom (n := n) (m := m) k',
    (core (C u₀) (A u₀) k' s).1 ∈ e'.source → e' (core (C u₀) (A u₀) k' s).1 0 = 0 →
    deriv (fun s' => e' (core (C u₀) (A u₀) k' s').1 0) s = 0 → SameParam k k' s₀ s

/-- At the time `u₀` two wall points of the cores over one component of the wall, followed by
the smooth functions `σ₁`, `σ₂` of the time on the components `k₁`, `k₂`, have the same height,
their heights cross with nonzero speed, and the cores are in good position at all other
times. -/
structure IsWallHeightExchange (o : Manifold.Orientation I S) (W : Set S)
    {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (u₀ : ℝ) (k₁ k₂ : Fin n ⊕ Fin m) (σ₁ σ₂ : ℝ → ℝ) : Prop where
  /-- The event is strictly inside the family. -/
  mem : u₀ ∈ Ioo (0 : ℝ) 1
  /-- Good position at the other times. -/
  good : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ u₀ → IsCoreGood o W (C u) (A u)
  /-- The cores are transverse to the wall at the time of the event. -/
  transverse : IsCoreTransverse o W (C u₀) (A u₀)
  /-- The two wall points are followed smoothly. -/
  contDiff : ContDiff ℝ ∞ σ₁ ∧ ContDiff ℝ ∞ σ₂
  /-- They are wall points at all times. -/
  wall : ∀ u ∈ Icc (0 : ℝ) 1, σ₁ u ∈ coreDom (n := n) (m := m) k₁ ∧
    σ₂ u ∈ coreDom (n := n) (m := m) k₂ ∧ (core (C u) (A u) k₁ (σ₁ u)).1 ∈ W ∧
    (core (C u) (A u) k₂ (σ₂ u)).1 ∈ W
  /-- They are different points. -/
  ne : ¬SameParam k₁ k₂ (σ₁ u₀) (σ₂ u₀)
  /-- At the time of the event they lie over one component of the wall. -/
  component : connectedComponentIn W (core (C u₀) (A u₀) k₁ (σ₁ u₀)).1 =
    connectedComponentIn W (core (C u₀) (A u₀) k₂ (σ₂ u₀)).1
  /-- At the time of the event they have the same height. -/
  height_eq : (core (C u₀) (A u₀) k₁ (σ₁ u₀)).2 = (core (C u₀) (A u₀) k₂ (σ₂ u₀)).2
  /-- Their heights cross with nonzero speed. -/
  speed : deriv (fun u => (core (C u) (A u) k₁ (σ₁ u)).2 - (core (C u) (A u) k₂ (σ₂ u)).2) u₀ ≠ 0
  /-- They are the only two wall points with the same height over one component of the wall. -/
  unique : ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
    (core (C u₀) (A u₀) k s).1 ∈ W → (core (C u₀) (A u₀) k' s').1 ∈ W →
    connectedComponentIn W (core (C u₀) (A u₀) k s).1 =
      connectedComponentIn W (core (C u₀) (A u₀) k' s').1 →
    (core (C u₀) (A u₀) k s).2 = (core (C u₀) (A u₀) k' s').2 → SameParam k k' s s' ∨
      (SameParam k k₁ s (σ₁ u₀) ∧ SameParam k' k₂ s' (σ₂ u₀)) ∨
      (SameParam k k₂ s (σ₂ u₀) ∧ SameParam k' k₁ s' (σ₁ u₀))

/-- One step of the chain of the wall chain theorem, for germs: a family of germs of tangles
whose cores are in good position at all times, or have exactly one tangency with the wall in a
wall chart over whose unit disc the family moves, or exactly one exchange of heights on the
wall. -/
def IsWallStep (o : Manifold.Orientation I S) (W X : Set S) {n m : ℕ}
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsTangleGermFamily I X C A ∧
    ((∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) ∨
      (∃ e ψ u₀ k s₀, IsWallChart o W e ψ ∧ IsLocalTangleFamily e C A ∧
        IsWallTangency o W e C A u₀ k s₀) ∨
      ∃ u₀ k₁ k₂ σ₁ σ₂, IsWallHeightExchange o W C A u₀ k₁ k₂ σ₁ σ₂)

variable {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Germs have the same cores as themselves. -/
theorem SameCores.refl (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    SameCores c c a a :=
  fun _ _ _ => rfl

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Having the same cores is symmetric. -/
theorem SameCores.symm {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : SameCores c c' a a') : SameCores c' c a' a :=
  fun k s hs => (h k s hs).symm

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Having the same cores is transitive. -/
theorem SameCores.trans {c c' c'' : Fin n → ℝ × ℝ → S × ℝ} {a a' a'' : Fin m → ℝ × ℝ → S × ℝ}
    (h : SameCores c c' a a') (h' : SameCores c' c'' a' a'') : SameCores c c'' a a'' :=
  fun k s hs => (h k s hs).trans (h' k s hs)

/-- Good position depends only on the cores. -/
theorem IsCoreGood.of_sameCores {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsCoreGood o W c a) (hc : core c a = core c' a') : IsCoreGood o W c' a' := by
  unfold IsCoreGood IsCoreTransverse HasDistinctWallHeights at h ⊢
  rw [← hc]
  exact h

/-- A wall step is a family of germs of tangles. -/
theorem IsWallStep.isTangleGermFamily (h : IsWallStep o W X C A) : IsTangleGermFamily I X C A :=
  h.1

/-- A family of germs of tangles whose cores are in good position at all times is a wall
step. -/
theorem isWallStep_of_forall_isCoreGood (hG : IsTangleGermFamily I X C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u)) : IsWallStep o W X C A :=
  ⟨hG, Or.inl h⟩

omit [TopologicalSpace S] [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A chain of families satisfying `P` is a chain of families satisfying any weaker `Q`. -/
theorem IsChain.mono {P Q : (ℝ → Fin n → ℝ × ℝ → S × ℝ) → (ℝ → Fin m → ℝ × ℝ → S × ℝ) → Prop}
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} (h : IsChain P c c' a a')
    (hPQ : ∀ K L, P K L → Q K L) : IsChain Q c c' a a' := by
  obtain ⟨N, K, L, h1, h2, h3, h4, h5⟩ := h
  exact ⟨N, K, L, h1, h2, h3, h4, fun k hk => ⟨(h5 k hk).1, (h5 k hk).2.1, hPQ _ _ (h5 k hk).2.2⟩⟩

end Skein.KRel
