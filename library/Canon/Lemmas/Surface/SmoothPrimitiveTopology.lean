/-
Smooth annuli are annuli: the smooth notions of parallel curves and of primitive diagrams
against the topological ones.
-/
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Surface.Primitive

/-!
# Smooth annuli and smooth primitive diagrams against the topological notions

`Canon.Surface.Primitive` states what it means for two curves to cobound an annulus, and for a
multicurve to be a primitive diagram, for subsets of a topological space: the annulus is the
image of a topological embedding of `Circle × [0, 1]`.  `Canon.Surface.SmoothPrimitive` states the
smooth forms on a surface: the annulus is the image of the strip `ℝ × [0, 1]` under a smooth
map of period `1` that is an immersion and injective modulo the period.  This file links the two.

## Main results

* `Surface.CoboundSmoothAnnulus.exists_interior_embedding`, `.coboundAnnulus`: two curves that
  cobound a smooth annulus cobound an annulus, and the annulus has no boundary point of the
  surface: the map of the strip factors through `Circle × [0, 1]`, and the map obtained is a
  topological embedding into the interior.
* `Surface.IsPrimitiveDiagram.isSmoothPrimitiveDiagram`: a smooth multicurve that is a primitive
  diagram is a smooth primitive diagram.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The map `(s, t) ↦ (exp (2πis), t)` of the strip `ℝ × [0, 1]` onto the annulus
`Circle × [0, 1]`, which wraps the first coordinate around the circle once per unit length, is a
quotient map. -/
theorem isQuotientMap_exp_prodMap_unitInterval :
    Topology.IsQuotientMap (fun p : ℝ × unitInterval =>
      ((Circle.exp (2 * Real.pi * p.1), p.2) : Circle × unitInterval)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : IsOpenQuotientMap (fun s : ℝ => Circle.exp (2 * Real.pi * s)) :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) hpi).isOpenQuotientMap
  exact (h1.prodMap (IsOpenQuotientMap.id (X := unitInterval))).isQuotientMap

/-- Two points of the strip `ℝ × [0, 1]` have the same image in the annulus `Circle × [0, 1]`
exactly when they have the same height and their first coordinates differ by an integer. -/
theorem exp_prodMap_unitInterval_eq_iff {p q : ℝ × unitInterval} :
    ((Circle.exp (2 * Real.pi * p.1), p.2) : Circle × unitInterval) =
        (Circle.exp (2 * Real.pi * q.1), q.2) ↔ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, h2⟩
    refine ⟨h2, -m, ?_⟩
    have : 2 * Real.pi * q.1 = 2 * Real.pi * (p.1 + (-m : ℤ)) := by push_cast; linarith
    exact mul_left_cancel₀ hpi this
  · rintro ⟨h2, k, hk⟩
    exact ⟨⟨-k, by rw [hk]; push_cast; ring⟩, h2⟩

/-- Two curves that cobound a smooth annulus are the two ends of a topological embedding of
`Circle × [0, 1]` whose image lies in the interior of the surface: the smooth map of the strip
`ℝ × [0, 1]` that gives the smooth annulus has period `1`, so it factors through the annulus; the
map obtained is continuous and injective, hence an embedding, the annulus being compact and the
surface Hausdorff; and a map of the plane is immersive at interior points only. -/
theorem CoboundSmoothAnnulus.exists_interior_embedding {S S' : Set F}
    (h : CoboundSmoothAnnulus S S') :
    ∃ g : Circle × unitInterval → F, Topology.IsEmbedding g ∧
      (∀ p, (𝓡∂ 2).IsInteriorPoint (g p)) ∧
      g '' {p | p.2 = 0} = S ∧ g '' {p | p.2 = 1} = S' := by
  obtain ⟨f, hf, hper, himm, hinj, rfl, rfl⟩ := h
  have hperZ : ∀ (k : ℤ) (s t : ℝ), f (s + k, t) = f (s, t) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro s t; simp
    | succ n ih =>
      intro s t
      have e : s + (((n : ℤ) + 1 : ℤ) : ℝ) = s + ((n : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [e, hper, ih]
    | pred n ih =>
      intro s t
      have e : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [← hper (s + ((-(n : ℤ) - 1 : ℤ) : ℝ)) t, e, ih]
  let q : C(ℝ × unitInterval, Circle × unitInterval) :=
    ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by fun_prop⟩
  have hq : Topology.IsQuotientMap q := isQuotientMap_exp_prodMap_unitInterval
  let g₀ : C(ℝ × unitInterval, F) :=
    ⟨fun p => f (p.1, p.2), hf.continuous.comp (by fun_prop)⟩
  have hfac : Function.FactorsThrough g₀ q := by
    intro p p' hpp
    obtain ⟨h2, k, hk⟩ := exp_prodMap_unitInterval_eq_iff.1 hpp
    change f (p.1, p.2) = f (p'.1, p'.2)
    rw [hk, h2, hperZ]
  let g : C(Circle × unitInterval, F) := hq.lift g₀ hfac
  have hg : ∀ p : ℝ × unitInterval, g (q p) = f (p.1, p.2) := fun p =>
    congrArg (fun φ : C(ℝ × unitInterval, F) => φ p) (hq.lift_comp g₀ hfac)
  have hginj : Function.Injective g := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := hq.surjective x
    obtain ⟨p', rfl⟩ := hq.surjective y
    rw [hg, hg] at hxy
    obtain ⟨h2, k, hk⟩ := hinj p.1 p'.1 p.2 p.2.2 p'.2 p'.2.2 hxy
    exact exp_prodMap_unitInterval_eq_iff.2 ⟨Subtype.ext h2, k, hk⟩
  refine ⟨g, (g.continuous.isClosedEmbedding hginj).isEmbedding, fun x => ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hq.surjective x
    rw [hg]
    exact isInteriorPoint_of_injective_mfderiv hf (himm p.1 p.2 p.2.2)
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := hq.surjective y
      have hp : p.2 = 0 := hy
      exact ⟨p.1, by rw [hg, hp]; rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨q (s, 0), rfl, hg (s, 0)⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := hq.surjective y
      have hp : p.2 = 1 := hy
      exact ⟨p.1, by rw [hg, hp]; rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨q (s, 1), rfl, hg (s, 1)⟩

/-- Two curves that cobound a smooth annulus cobound an annulus in the topological sense. -/
theorem CoboundSmoothAnnulus.coboundAnnulus {S S' : Set F} (h : CoboundSmoothAnnulus S S') :
    CoboundAnnulus S S' :=
  let ⟨g, hg, _, h0, h1⟩ := h.exists_interior_embedding
  ⟨g, hg, h0, h1⟩

/-- A smooth multicurve that is a primitive diagram, no two of its curves cobounding an annulus
in the topological sense, is a smooth primitive diagram: a smooth annulus between two of its
curves would be an annulus between them. -/
theorem IsPrimitiveDiagram.isSmoothPrimitiveDiagram {C : Set F} (h : IsPrimitiveDiagram C)
    (hC : IsSmoothMulticurve C) : IsSmoothPrimitiveDiagram C :=
  ⟨hC, fun S S' hS hS' hs hs' hann =>
    h.2 S S' hS hS' hs.isSimpleClosedCurve hs'.isSimpleClosedCurve hann.coboundAnnulus⟩

end Surface
