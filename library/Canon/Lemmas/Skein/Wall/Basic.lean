/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.BandGerm

/-!
# Germs of tangles with ends, walls and their charts

Isotopies of stated tangles of a thickened surface `S × ℝ` are studied relative to a *wall*
`W × ℝ`, where `W` is a curve in the interior of `S`, and relative to the boundary.  The bands of
a tangle are replaced by their germs along the cores, as for links (`Skein.IsBandGerm`); the
components with ends are germs on the strip `[0, 1] × ℝ`.

## Main definitions

* `Skein.IsWallCurve I W`: `W` is a closed subset of the interior of the surface which is locally
  the zero set of a function with nonzero differential.
* `Skein.KRel.IsTangleGerm I X c a`: the maps `c i`, `a j` are germs of the bands of a boundary
  tangle with end locus `X`.
* `Skein.KRel.IsTangleGermFamily I X C A`: a smooth family of germs of tangles.
* `Skein.KRel.core`, `Skein.KRel.coreDom`, `Skein.KRel.SameParam`: the cores of a germ, their
  parameters, and when two parameters are the same point.
* `Skein.KRel.IsWallChart o W e ψ`: a fibre chart of `S × ℝ` in which the wall is the plane
  `x = 0` and heights are the third coordinate.
* `Skein.KRel.IsHalfChart I ε`: a chart of the surface at its boundary, on the closed half-plane.
* `Skein.KRel.IsLocalTangleFamilyOn D C A`, `Skein.KRel.IsLocalTangleFamily e C A`: the family
  moves only over a set of the surface, respectively over the unit disc of a chart.
* `Skein.StatedTangle.ofParam h σ`: the stated tangle of a parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- `W` is a *wall curve* of the surface `S`: a closed subset of `S` that does not meet the
boundary and is, near each of its points, the zero set of a smooth function with nonzero
differential. -/
def IsWallCurve (W : Set S) : Prop :=
  IsClosed W ∧ Disjoint W (I.boundary S) ∧
    ∀ x ∈ W, ∃ U ∈ 𝓝 x, ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧ W ∩ U = {z ∈ U | φ z = 0} ∧
      ∀ z ∈ W ∩ U, mfderiv I 𝓘(ℝ) φ z ≠ 0

variable {I} in
/-- A wall curve is closed. -/
theorem IsWallCurve.isClosed {W : Set S} (h : IsWallCurve I W) : IsClosed W :=
  h.1

variable {I} in
/-- A wall curve does not meet the boundary. -/
theorem IsWallCurve.disjoint_boundary {W : Set S} (h : IsWallCurve I W) :
    Disjoint W (I.boundary S) :=
  h.2.1

variable {I} in
/-- The stated tangle with the parametrisation `c`, `a`, the two ends `t = 0` and `t = 1` of the
`j`-th arc carrying the states `σ j false` and `σ j true`. -/
def StatedTangle.ofParam {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (σ : Fin m → Bool → L) :
    StatedTangle I X L :=
  ⟨(bandSystemSet c a, bandEnds a σ), n, m, c, a, σ, h, rfl, rfl⟩

variable {I} in
/-- The points and the ends of the stated tangle of a parametrisation. -/
@[simp]
theorem StatedTangle.ofParam_val {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).1 = (bandSystemSet c a, bandEnds a σ) :=
  rfl

namespace KRel

/-! ### Germs of tangles with ends -/

/-- The maps `c i` (of period `1` in the first variable) and `a j` (on the strip `[0, 1] × ℝ`)
are *germs of the bands of a boundary tangle* with end locus `X` along their cores
`s ↦ c i (s, 0)` and `t ↦ a j (t, 0)`, `0 ≤ t ≤ 1`.  A component with ends may be tangent to
the boundary at an end; for this reason the transversals `s ↦ a j (t, s)`, and not only the
core, are asked to meet the boundary exactly at the two ends. -/
structure IsTangleGerm (X : Set S) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The closed components are germs of bands in the interior. -/
  closed : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) c
  /-- The arcs are smooth on the strip over `[0, 1]`. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
  /-- The differential is injective along the cores of the arcs. -/
  injective_mfderivWithin : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0))
  /-- The cores of the arcs are embedded and pairwise disjoint. -/
  arc_injective : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    a j (t, 0) = a j' (t', 0) → j = j' ∧ t = t'
  /-- No closed core meets the core of an arc. -/
  closed_ne_arc : ∀ i s j, ∀ t ∈ Icc (0 : ℝ) 1, c i (s, 0) ≠ a j (t, 0)
  /-- A transversal of an arc lies on the boundary exactly when it is one of the two ends. -/
  mem_boundary_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
    (a j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ t = 0 ∨ t = 1)
  /-- The ends are vertical over points of `X`. -/
  end_vertical : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (a j (t, s)).1 = (a j (t, 0)).1 ∧
    (a j (t, 0)).1 ∈ X
  /-- The ends are run through upwards. -/
  end_upward : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), 0 < deriv (fun s => (a j (t, s)).2) 0
  /-- Ends over one component of `X` have distinct heights. -/
  end_height : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
    connectedComponentIn X (a j (t, 0)).1 = connectedComponentIn X (a j' (t', 0)).1 →
    (a j (t, 0)).2 = (a j' (t', 0)).2 → j = j' ∧ t = t'

/-- The maps `C u`, `A u`, `0 ≤ u ≤ 1`, form a *smooth family of germs of tangles*: they are
jointly smooth in `u` and the variables of the strips, and germs of the bands of a boundary
tangle for every `u` in `[0, 1]`. -/
def IsTangleGermFamily (X : Set S) {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2) ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
    (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, IsTangleGerm I X (C u) (A u)

section Family

variable {I} {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
  {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The closed components of a family of germs are jointly smooth. -/
theorem IsTangleGermFamily.contMDiff (h : IsTangleGermFamily I X C A) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2 :=
  h.1 i

/-- The arcs of a family of germs are jointly smooth on the product of the line of times with
the strip over `[0, 1]`. -/
theorem IsTangleGermFamily.contMDiffOn (h : IsTangleGermFamily I X C A) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
  h.2.1 j

/-- The members of a family of germs are germs of tangles. -/
theorem IsTangleGermFamily.isTangleGerm (h : IsTangleGermFamily I X C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsTangleGerm I X (C u) (A u) :=
  h.2.2 u hu

/-- **Change of the time.**  A family of germs of tangles composed with a smooth function of the
time which maps `[0, 1]` to itself is a family of germs of tangles. -/
theorem IsTangleGermFamily.comp (h : IsTangleGermFamily I X C A) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hmaps : MapsTo τ (Icc 0 1) (Icc 0 1)) :
    IsTangleGermFamily I X (fun u => C (τ u)) fun u => A (τ u) := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (τ q.1, q.2) :=
    contMDiff_iff_contDiff.2 ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨fun i => (h.1 i).comp hφ, fun j => ?_, fun u hu => h.2.2 (τ u) (hmaps hu)⟩
  exact (h.2.1 j).comp hφ.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩

end Family

/-! ### Cores and their parameters -/

/-- The core of the component `k` of a germ: a closed core for `k = inl i`, the core of an arc
for `k = inr j`. -/
def core {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Fin n ⊕ Fin m → ℝ → S × ℝ :=
  Sum.elim (fun i s => c i (s, 0)) (fun j t => a j (t, 0))

/-- The parameters of the component `k`: the line for a closed core, `[0, 1]` for an arc. -/
def coreDom {n m : ℕ} : Fin n ⊕ Fin m → Set ℝ :=
  Sum.elim (fun _ => univ) (fun _ => Icc 0 1)

/-- Two parameters of the cores are the same point of the tangle: equal, or on a closed core
and differing by an integer. -/
def SameParam {n m : ℕ} (k k' : Fin n ⊕ Fin m) (s s' : ℝ) : Prop :=
  k = k' ∧ (s = s' ∨ (k.isLeft ∧ ∃ z : ℤ, s' = s + z))

section Core

variable {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)

omit [TopologicalSpace S] in
@[simp]
theorem core_inl (i : Fin n) (s : ℝ) : core c a (Sum.inl i) s = c i (s, 0) :=
  rfl

omit [TopologicalSpace S] in
@[simp]
theorem core_inr (j : Fin m) (t : ℝ) : core c a (Sum.inr j) t = a j (t, 0) :=
  rfl

omit [TopologicalSpace S] in
/-- The cores of the image of a germ under a map of the thickened surface are the images of the
cores. -/
theorem core_comp (Φ : S × ℝ → S × ℝ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (k : Fin n ⊕ Fin m) (s : ℝ) :
    core (fun i q => Φ (c i q)) (fun j q => Φ (a j q)) k s = Φ (core c a k s) := by
  cases k <;> rfl

@[simp]
theorem coreDom_inl (i : Fin n) : coreDom (n := n) (m := m) (Sum.inl i) = univ :=
  rfl

@[simp]
theorem coreDom_inr (j : Fin m) : coreDom (n := n) (m := m) (Sum.inr j) = Icc 0 1 :=
  rfl

/-- A parameter is the same point as itself. -/
theorem SameParam.rfl {k : Fin n ⊕ Fin m} {s : ℝ} : SameParam k k s s :=
  ⟨Eq.refl k, Or.inl (Eq.refl s)⟩

/-- Being the same point of the tangle is symmetric. -/
theorem SameParam.symm {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s') :
    SameParam k' k s' s := by
  obtain ⟨rfl, h | ⟨hk, z, rfl⟩⟩ := h
  · exact ⟨Eq.refl k, Or.inl h.symm⟩
  · exact ⟨Eq.refl k, Or.inr ⟨hk, -z, by push_cast; ring⟩⟩

/-- Parameters which are the same point of the tangle have the same core point, for germs of
tangles. -/
theorem SameParam.core_eq {I : ModelWithCorners ℝ E H} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k k' : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam k k' s s') : core c a k s = core c a k' s' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    have hper : Function.Periodic (fun s : ℝ => c i (s, 0)) 1 := fun s => hg.closed.2.1 i s 0
    simpa using (hper.int_mul z s).symm

end Core

/-! ### Charts -/

/-- A *wall chart*: a fibre chart of the first projection of `S × ℝ`, in which heights are the
third coordinate and the wall `W` is the line `x = 0` of the base chart. -/
structure IsWallChart {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) (W : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) : Prop where
  /-- It is a fibre chart. -/
  isFibreChart : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ
  /-- Heights are the third coordinate. -/
  height : ∀ q, (ψ q).2 = q 2
  /-- The wall is the line `x = 0`. -/
  mem_wall_iff : ∀ x ∈ e.source, x ∈ W ↔ e x 0 = 0

/-- The closed half-plane `x ≥ 0`. -/
def halfPlane : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1}

/-- A *half-chart* of the surface at its boundary: `ε` is injective on the closed half-plane
`x ≥ 0` with open image, smooth with smooth inverse, and the boundary is the line `x = 0`. -/
structure IsHalfChart (ε : ℝ × ℝ → S) : Prop where
  /-- The chart is injective on the half-plane. -/
  injOn : InjOn ε halfPlane
  /-- Its image is open. -/
  isOpen_image : IsOpen (ε '' halfPlane)
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ ε halfPlane
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (Function.invFunOn ε halfPlane) (ε '' halfPlane)
  /-- The boundary is the line `x = 0`. -/
  mem_boundary_iff : ∀ q ∈ halfPlane, (ε q ∈ I.boundary S ↔ q.1 = 0)

/-! ### Local families -/

/-- The family moves only over the set `D` of the surface: every parameter of a core has its
transversal stationary, or its core point stays over `D`. -/
def IsLocalTangleFamilyOn (D : Set S) {n m : ℕ}
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C 0) (A 0) k (s, t)) ∨
    ∀ u ∈ Icc (0 : ℝ) 1, (core (C u) (A u) k s).1 ∈ D

/-- The family moves only over the closed unit disc of the base chart `e`. -/
def IsLocalTangleFamily (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) {n m : ℕ}
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 1) C A

omit [TopologicalSpace S] in
/-- A family which moves only over a set moves only over every larger set. -/
theorem IsLocalTangleFamilyOn.mono {D D' : Set S} {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsLocalTangleFamilyOn D C A) (hD : D ⊆ D') : IsLocalTangleFamilyOn D' C A :=
  fun k s hs => (h k s hs).imp id fun h' u hu => hD (h' u hu)

end KRel

end Skein
