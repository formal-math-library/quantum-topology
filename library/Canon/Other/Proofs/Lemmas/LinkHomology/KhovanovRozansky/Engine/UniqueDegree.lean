import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TangleDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SelfReplacement

/-!
# The degree of a map that is not zero

The chains of the parts span, and a chain in two parts of different quantum degrees is zero. So a
homogeneous map that is not zero has one quantum degree.

## Main results

* `LinkHomology.KhovanovRozansky.DiagramMatching.IsHomogeneous.degree_eq`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} {μ : LinkMarking D} {n : ℕ} {p p' : ZMod 2} {i i' j j' : ℤ}

/-- A chain in parts of different quantum degrees is zero. -/
lemma eq_zero_of_mem_part {v : μ.Chain} (hv : v ∈ μ.part n p i j) (hv' : v ∈ μ.part n p' i' j')
    (hj : j ≠ j') : v = 0 := by
  funext s S
  refine MvPolynomial.ext _ _ fun a => MvPolynomial.ext _ _ fun b => ?_
  by_contra hne
  exact hj ((hv s S a b (by simpa using hne)).2.2.symm.trans (hv' s S a b (by simpa using hne)).2.2)

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ} {p p' : ZMod 2} {h h' q q' : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A homogeneous map that is not zero has one quantum degree. -/
theorem IsHomogeneous.degree_eq (hf : L.IsHomogeneous n p h q f)
    (hf' : L.IsHomogeneous n p' h' q' f) (hne : f ≠ 0) : q = q' := by
  classical
  by_contra hq
  refine hne (LinearMap.ext fun v => ?_)
  rw [← L.marking.sum_cell v, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  induction v s S using MvPolynomial.induction_on' with
  | monomial e x =>
    have hm := TangleEmbedding.mem_part_single_monomial (μ := L.marking) n (s := s) (S := S)
      (e := e) x
    exact LinkMarking.eq_zero_of_mem_part (hf _ _ _ hm) (hf' _ _ _ hm) fun he =>
      hq (add_left_cancel he)
  | add P Q hP hQ =>
    rw [show L.marking.cell s S (P + Q) = L.marking.cell s S P + L.marking.cell s S Q by
      simp [LinkMarking.cell, Pi.single_add], map_add, hP, hQ, add_zero]

/-- A chain map that is not null has one quantum degree. -/
theorem IsChainMap.degree_eq (hf : L.IsChainMap n p q f) (hf' : L.IsChainMap n p' q' f)
    (hnull : ¬ L.IsNullHomotopic n p q f) : q = q' :=
  hf.2.1.degree_eq hf'.2.1 fun h => hnull (h ▸ L.isNullHomotopic_zero p q)

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
