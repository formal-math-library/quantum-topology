/-
Systems of orientations for triangles twisted by the multiplicities at two points.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Systems for triangles twisted by two points

For two points off three families of curves the parity of the difference of the multiplicities at
them twists the systems of orientations of the three pairs.  Splicing a disc at a corner of a
triangle adds its domain, so the twisted systems carry a system for triangles where the systems
themselves do.

## Main results

* `StatementNotions.nonempty_triangleOrientation_twist`: the twisted system for triangles.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FloerTheory FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
  Set
open FarFloer.Signs (offTriple offTriple_subset twistTriangle)

noncomputable section

namespace StatementNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
  (hbc : Crosses b c) (hac : Crosses a c)
  {p q : S} (hp : p ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c))
  (hq : q ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c))
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}

/-- **The twisted systems carry a system for triangles.** -/
theorem nonempty_triangleOrientation_twist
    (O : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) :
    Nonempty (TriangleOrientation
      (PointTwist.twist ha hb hab (offTriple_subset.1 hp) (offTriple_subset.1 hq) oab)
      (PointTwist.twist hb hc hbc (offTriple_subset.2.1 hp) (offTriple_subset.2.1 hq) obc)
      (PointTwist.twist ha hc hac (offTriple_subset.2.2 hp) (offTriple_subset.2.2 hq) oac)
      Jab Jbc Jac 𝒦 G) := by
  have hoff : ∀ {r : S}, r ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c) →
      (∀ k, r ∉ (range ∘ a) k) ∧ (∀ k, r ∉ (range ∘ b) k) ∧ ∀ k, r ∉ (range ∘ c) k := fun h =>
    ⟨(notMem_of_mem_offCurves h.1).1, notMem_of_mem_offCurves h.2⟩
  choose m hm using fun (r : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)))
    (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
    (v : ↥(torus (range ∘ a) ∩ torus (range ∘ c)))
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v) =>
    exists_isTriangleMultiplicity (hoff r.2).1 (hoff r.2).2.1 (hoff r.2).2.2 ψ
  have huniq := fun (r : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c))) x y v ψ n
    (h : IsTriangleMultiplicity r.1 ψ n) => (existsUnique_isTriangleMultiplicity (hoff r.2).1
      (hoff r.2).2.1 (hoff r.2).2.2 ψ).unique (hm r x y v ψ) h
  refine ⟨twistTriangle O (fun x y v ψ => (-1) ^ (m ⟨p, hp⟩ x y v ψ - m ⟨q, hq⟩ x y v ψ))
    (χab := fun _ _ φ => PointTwist.parity p q φ) (χbc := fun _ _ φ => PointTwist.parity p q φ)
    (χac := fun _ _ φ => PointTwist.parity p q φ) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl) (fun x' x y v φ ψ => ?_)
    (fun x y' y v φ ψ => ?_) fun x y v v' ψ φ => ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have h := fun r : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => huniq r _ _ _ _ _
      (isTriangleMultiplicity_spliceFirst (hoff r.2).1 (hoff r.2).2.1 (hoff r.2).2.2
        ((hf r (offTriple_subset.1 r.2) _).2 rfl) (hm r x y v ψ))
    rw [PointTwist.parity_eq (offTriple_subset.1 hp) (offTriple_subset.1 hq) hf, ← zpow_add,
      h ⟨p, hp⟩, h ⟨q, hq⟩, add_sub_add_comm]
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have h := fun r : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => huniq r _ _ _ _ _
      (isTriangleMultiplicity_spliceSecond (hoff r.2).1 (hoff r.2).2.1 (hoff r.2).2.2
        ((hf r (offTriple_subset.2.1 r.2) _).2 rfl) (hm r x y v ψ))
    rw [PointTwist.parity_eq (offTriple_subset.2.1 hp) (offTriple_subset.2.1 hq) hf, ← zpow_add,
      h ⟨p, hp⟩, h ⟨q, hq⟩, add_sub_add_comm]
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have h := fun r : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) => huniq r _ _ _ _ _
      (isTriangleMultiplicity_spliceThird (hoff r.2).1 (hoff r.2).2.1 (hoff r.2).2.2 (hm r x y v ψ)
        ((hf r (offTriple_subset.2.2 r.2) _).2 rfl))
    rw [PointTwist.parity_eq (offTriple_subset.2.2 hp) (offTriple_subset.2.2 hq) hf, ← zpow_add,
      h ⟨p, hp⟩, h ⟨q, hq⟩, add_sub_add_comm]

end StatementNotions

end
