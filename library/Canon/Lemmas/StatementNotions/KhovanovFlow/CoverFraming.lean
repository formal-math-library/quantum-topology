/-
Framed realisations of covers of the cube flow category.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Framing
import Canon.StatementNotions.FlowFraming

/-!
# Framed realisations of covers of the cube flow category

Lipshitz and Sarkar frame the Khovanov flow category as a cover of the cube flow category. The cube
flow category has a framed neat embedding. Its composite with the cover is a framed neat immersion.
A smooth family of framed neat immersions leads from it to a framed neat embedding; this is a
perturbation. The construction of Cohen, Jones and Segal makes a space from the embedding.

* `StatementNotions.IsSmoothFraming P b H`: the framings `H t` are a smooth family of framed neat
  immersions.
* `StatementNotions.IsCoverRealization P X`: the formal suspension `X` is made from `P` in this way.
-/

universe w v u

open CategoryTheory Topology
open scoped ContDiff

namespace StatementNotions

open FlowCategory

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {n N : ℕ}
  {d : Fin N → ℕ}

/-- A smooth family over the unit interval of framed neat immersions of a category `C` over the cube
flow category. The spaces of morphisms of `C` have the smooth structure of the permutohedra beneath
them: near every morphism `f` the points and the vectors are smooth functions of the parameter and
of the point `P f` of the permutohedron. The derivatives at `f` satisfy the conditions
`StatementNotions.FlowCategory.IsNeatAt`. -/
def IsSmoothFraming (P : C ⥤ CubeFlowCategory.{w} n) (b : ℕ)
    (H : unitInterval → FlowFraming C (fun x => (P.obj x).level b) d) : Prop :=
  ∀ (t : unitInterval) ⦃x y : C⦄ (f : x ⟶ y), ∃ (U : Set (ℝ × (Fin n → ℝ)))
    (v : ℝ × (Fin n → ℝ) → FlowSpace d)
    (w : (Σ i : Fin N, Fin (d i)) → ℝ × (Fin n → ℝ) → FlowSpace d),
    IsOpen U ∧ (t.1, (P.map f).2.1) ∈ U ∧ ContDiffOn ℝ ∞ v U ∧ (∀ k, ContDiffOn ℝ ∞ (w k) U) ∧
      (∀ᶠ q : unitInterval × (x ⟶ y) in 𝓝 (t, f),
        v (q.1, (P.map q.2).2) = (H q.1).immersion q.2 ∧
          ∀ k, w k (q.1, (P.map q.2).2) = (H q.1).frame q.2 k) ∧
      IsNeatAt ((P.obj y).level b) ((P.obj x).level b)
        (vectorSpan ℝ (permutohedron (dropped (P.obj x).vertex (P.obj y).vertex)))
        (fderiv ℝ (fun q => v (t, q)) (P.map f).2) ((H t).immersion f) ((H t).frame f)

/-- The formal suspension `X` is a **framed realisation** of the cover `P` of the cube flow category
in the sense of Lipshitz and Sarkar.

The cube flow category has a framed neat embedding `J`. The framed neat immersions `H t` lead from
the composite of `J` and `P` to a framed neat embedding `H 1`. `X` is the space that Cohen, Jones
and Segal build from `H 1`, desuspended so that an object over a vertex with `i` ones gives a cell
of dimension `i`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.39
See more: lipshitz-sarkar-khovanov-homotopy-type p.27
See more: lipshitz-sarkar-khovanov-homotopy-type p.19 -/
def IsCoverRealization (P : C ⥤ CubeFlowCategory.{w} n) (X : Topology.FormalSuspension.{u}) :
    Prop :=
  ∃ (N b : ℕ) (d : Fin N → ℕ) (J : FlowFraming (CubeFlowCategory.{w} n) (level b) d)
    (H : unitInterval → FlowFraming C (fun x => (P.obj x).level b) d) (T : (H 1).Thickening),
    Nonempty J.Thickening ∧ IsSmoothFraming (𝟭 (CubeFlowCategory.{w} n)) b (fun _ => J) ∧
      IsSmoothFraming P b H ∧ (∀ ⦃x y : C⦄ (f : x ⟶ y),
        (H 0).immersion f = J.immersion (P.map f) ∧ (H 0).frame f = J.frame (P.map f)) ∧
      X = ⟨T.realization, -(b + ∑ i, d i : ℤ)⟩

end StatementNotions
