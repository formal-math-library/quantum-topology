import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Field
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking

/-!
# The invariant of a field and a chain bounding its indices

For a singular field with a chain bounding the indices of its zeros, the degree on a spanning
chain closed by a fixed filling, less the sweep of the spanning chain, is an integer independent
of the spanning chain.

## Main definitions

* `Canon.FieldDegree.fieldInvariant`

## Main results

* `Canon.FieldDegree.fieldInvariant_eq_of_boundary_eq`
-/

noncomputable section

open Set Metric Topology

namespace Canon.FieldDegree

variable {E A K : Set (EuclideanSpace ℝ (Fin 3))} {g g' : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {S S' : singularChains (EuclideanSpace ℝ (Fin 3)) 2} {P : Finset (EuclideanSpace ℝ (Fin 3))}
  {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
      {η : singularChains (EuclideanSpace ℝ (Fin 3)) 1}

/-- The chain of a point. -/
def pointChain (p : (EuclideanSpace ℝ (Fin 3))) : singularChains (EuclideanSpace ℝ (Fin 3)) 0 :=
  SingularSimplex.toChain (ContinuousMap.const _ p)

/-- The degree of the field on the spanning chain closed by a fixed filling, less the sweep of the
spanning chain along the chain that bounds the indices. -/
def fieldInvariant (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2) (η : singularChains (EuclideanSpace ℝ (Fin 3)) 1) : ℤ :=
  sphereDegree (fieldPush g 2 S - cb) - sweepDegree S η

/-- A closed chain off the origin. -/
theorem fieldPush_sub_mem {E' : Set (EuclideanSpace ℝ (Fin 3))} (hg : ContinuousOn g E')
    (hne : MapsTo g E' {0}ᶜ)
    (hS : S ∈ chainsWithin E' 2) (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush g 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    fieldPush g 2 S - cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (fieldPush g 2 S - cb) = 0 :=
  ⟨sub_mem (fieldPush_mem hg hne hS) hcb,
    by rw [map_sub, singularBoundary_fieldPush hg hS, hb, sub_self]⟩

/-- Spanning chains with the same boundary and difference bounding in the domain give the same
invariant. -/
theorem fieldInvariant_eq_of_boundary_eq (hg : IsSingularField E g P)
    (hS : S ∈ chainsWithin A 2) (hS' : S' ∈ chainsWithin A 2) (hA : A ⊆ E \ ↑P)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush g 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : c ∈ chainsWithin E 3)
    (hSS' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c = S - S')
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
    (hη : η ∈ chainsOf (IsSweepEdge A K))
    (hη' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η = ∑ p ∈ P, fieldIndex g p • pointChain
        p) :
    fieldInvariant g S cb η = fieldInvariant g S' cb η := by
  have hgA : ContinuousOn g A := hg.continuousOn.mono fun x hx => (hA hx).1
  have hneA : MapsTo g A {0}ᶜ := fun x hx => hg.ne_zero x (hA hx).1 (hA hx).2
  have h0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S - S') = 0 := by
    rw [← hSS', singularBoundary_boundary]
  have hbd : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 1 S' :=
    sub_eq_zero.1 (by rw [← map_sub, h0])
  have hdeg : sphereDegree (fieldPush g 2 S - cb) - sphereDegree (fieldPush g 2 S' - cb) =
      ∑ p ∈ P, fieldIndex g p * windingNumber (S - S') p := by
    have h1 := fieldPush_sub_mem hgA hneA hS hcb hb
    have h2 := fieldPush_sub_mem hgA hneA hS' hcb (hbd ▸ hb)
    rw [← sphereDegree_sub h1.1 h1.2 h2.1 h2.2, sub_sub_sub_cancel_right, ← map_sub, ← hSS']
    exact fieldDegree_eq_sum_index hg hc (by rw [hSS']; exact chainsWithin_mono hA (sub_mem hS hS'))
  have hsweep : sweepDegree S η = sweepDegree S' η +
      ∑ p ∈ P, fieldIndex g p * windingNumber (S - S') p := by
    have he : sweepDegree (S - S') η = ∑ p ∈ P, fieldIndex g p * windingNumber (S - S') p := by
      rw [sweepDegree_cycle (sub_mem hS hS') h0 (chainsOf_le (fun e he =>
        toChain_mem_chainsOf (And.intro he.1 he.2.1)) hη), hη', map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_zsmul, pointChain, evalChain_toChain, smul_eq_mul]
      rfl
    conv_lhs => rw [show S = S' + (S - S') by abel]
    rw [sweepDegree_add_left hS' (hbd ▸ hSK) (sub_mem hS hS') (by rw [h0]; exact zero_mem _) hη,
      he]
  simp only [fieldInvariant]
  linarith

end Canon.FieldDegree

end
