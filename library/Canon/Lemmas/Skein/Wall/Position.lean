/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Position of the cores of a germ of a tangle with respect to a wall

The cores of a germ of a tangle (`Skein.KRel.IsTangleGerm`) are in *good position* with respect
to a wall `W` of the surface when they cross `W × ℝ` transversally and their wall points over
one connected component of `W` have distinct heights.  Transversality is read in the wall charts
(`Skein.KRel.IsWallChart`), in which the wall is the line `x = 0`.

## Main definitions

* `Skein.KRel.IsCoreTransverseOver o W c a R`: the cores cross the wall transversally at their
  wall points over the subset `R` of the surface; `Skein.KRel.IsCoreTransverse o W c a` for the
  whole surface.
* `Skein.KRel.HasDistinctWallHeights W c a`: wall points of the cores over one connected
  component of the wall have distinct heights.
* `Skein.KRel.IsCoreGood o W c a`: both.
* `Skein.KRel.wallParams W c a`: the wall points of the cores, as pairs of a component and a
  parameter.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The cores cross the wall transversally at their wall points over the subset `R` of the
surface: in every wall chart the first coordinate of the shadow of a core has nonzero derivative
at the wall points which lie in `R`. -/
def IsCoreTransverseOver (o : Manifold.Orientation I S) (W : Set S) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (R : Set S) : Prop :=
  ∀ e ψ, IsWallChart o W e ψ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
    (core c a k s).1 ∈ e.source → (core c a k s).1 ∈ R → e (core c a k s).1 0 = 0 →
    deriv (fun s' => e (core c a k s').1 0) s ≠ 0

/-- The cores cross the wall transversally: in every wall chart the first coordinate of the
shadow of a core has nonzero derivative at the wall points. -/
def IsCoreTransverse (o : Manifold.Orientation I S) (W : Set S) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ e ψ, IsWallChart o W e ψ → ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
    (core c a k s).1 ∈ e.source → e (core c a k s).1 0 = 0 →
    deriv (fun s' => e (core c a k s').1 0) s ≠ 0

/-- Wall points of the cores over one connected component of the wall have distinct heights. -/
def HasDistinctWallHeights (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ k k', ∀ s ∈ coreDom (n := n) (m := m) k, ∀ s' ∈ coreDom (n := n) (m := m) k',
    (core c a k s).1 ∈ W → (core c a k' s').1 ∈ W →
    connectedComponentIn W (core c a k s).1 = connectedComponentIn W (core c a k' s').1 →
    (core c a k s).2 = (core c a k' s').2 → SameParam k k' s s'

/-- The cores are in good position with respect to the wall: they cross it transversally and
their wall points over one connected component of the wall have distinct heights. -/
def IsCoreGood (o : Manifold.Orientation I S) (W : Set S) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsCoreTransverse o W c a ∧ HasDistinctWallHeights W c a

/-- The wall points of the cores: the pairs of a component and a parameter, in `[0, 1)` for a
closed core and in `[0, 1]` for an arc, whose point lies over the wall. -/
def wallParams (W : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Set ((Fin n ⊕ Fin m) × ℝ) :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ (x.1.isLeft → x.2 < 1) ∧ (core c a x.1 x.2).1 ∈ W}

variable {o : Manifold.Orientation I S} {W : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Transversality is transversality over the whole surface. -/
theorem isCoreTransverse_iff_univ : IsCoreTransverse o W c a ↔ IsCoreTransverseOver o W c a univ :=
  ⟨fun h e ψ hψ k s hs hsrc _ h0 => h e ψ hψ k s hs hsrc h0,
    fun h e ψ hψ k s hs hsrc h0 => h e ψ hψ k s hs hsrc (mem_univ _) h0⟩

/-- Transverse cores are transverse over every part of the surface. -/
theorem IsCoreTransverse.isCoreTransverseOver (h : IsCoreTransverse o W c a) (R : Set S) :
    IsCoreTransverseOver o W c a R :=
  fun e ψ hψ k s hs hsrc _ h0 => h e ψ hψ k s hs hsrc h0

/-- Transversality over a set gives transversality over its subsets. -/
theorem IsCoreTransverseOver.mono {R R' : Set S} (h : IsCoreTransverseOver o W c a R)
    (hR : R' ⊆ R) : IsCoreTransverseOver o W c a R' :=
  fun e ψ hψ k s hs hsrc hR' h0 => h e ψ hψ k s hs hsrc (hR hR') h0

/-- Transversality over two sets gives transversality over their union. -/
theorem IsCoreTransverseOver.union {R R' : Set S} (h : IsCoreTransverseOver o W c a R)
    (h' : IsCoreTransverseOver o W c a R') : IsCoreTransverseOver o W c a (R ∪ R') :=
  fun e ψ hψ k s hs hsrc hR h0 =>
    hR.elim (fun hR => h e ψ hψ k s hs hsrc hR h0) fun hR => h' e ψ hψ k s hs hsrc hR h0

/-- The cores are transverse over the empty set. -/
theorem isCoreTransverseOver_empty (o : Manifold.Orientation I S) (W : Set S)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    IsCoreTransverseOver o W c a ∅ :=
  fun _ _ _ _ _ _ _ hR _ => hR.elim

/-- Transversality over a set which contains the wall points is transversality. -/
theorem IsCoreTransverseOver.isCoreTransverse {R : Set S} (h : IsCoreTransverseOver o W c a R)
    (hR : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W → (core c a k s).1 ∈ R) :
    IsCoreTransverse o W c a :=
  fun e ψ hψ k s hs hsrc h0 =>
    h e ψ hψ k s hs hsrc (hR k s hs ((hψ.mem_wall_iff _ hsrc).2 h0)) h0

/-- Cores in good position cross the wall transversally. -/
theorem IsCoreGood.isCoreTransverse (h : IsCoreGood o W c a) : IsCoreTransverse o W c a :=
  h.1

/-- Cores in good position have distinct heights on the wall. -/
theorem IsCoreGood.hasDistinctWallHeights (h : IsCoreGood o W c a) :
    HasDistinctWallHeights W c a :=
  h.2

omit [TopologicalSpace S] in
/-- A wall parameter is a parameter of its core. -/
theorem mem_coreDom_of_mem_wallParams {x : (Fin n ⊕ Fin m) × ℝ} (hx : x ∈ wallParams W c a) :
    x.2 ∈ coreDom (n := n) (m := m) x.1 := by
  rcases x with ⟨k | k, s⟩
  · exact mem_univ _
  · exact hx.1

end Skein.KRel
