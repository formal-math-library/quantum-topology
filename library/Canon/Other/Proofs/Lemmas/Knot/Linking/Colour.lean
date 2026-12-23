import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram

/-!
# The crossings among some components of a link

The signed count of the crossings among chosen components of a projection is the sum of the
entries of the blackboard linking matrix of these components.

## Main results

* `Canon.LinkDiagram.Visits.sum_sign_among`
* `Canon.LinkDiagram.Visits.zpow_sum_linkingMatrix`
-/

noncomputable section

namespace Canon.LinkDiagram.Visits

open scoped Classical

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) (S : Finset (Fin L.numComponents))

/-- An entry of the blackboard linking matrix counts the crossings of one component over
another. -/
theorem linkingMatrix_eq_sum_sign (i j : Fin L.numComponents) :
    (L.blackboard V.generic.immersed).linkingMatrix i j =
      ∑ c, if (V.strand (c, true)).1 = i ∧ (V.strand (c, false)).1 = j then D.sign c else 0 := by
  by_cases h : i = j
  · subst h
    exact (dif_pos rfl).trans (V.framingNumber_blackboard i)
  · exact (dif_neg h).trans (V.linkingNumber_eq_sum_sign h)

/-- The signed count of the crossings among some components is the sum of their part of the
linking matrix. -/
theorem sum_sign_among :
    ∑ i ∈ S, ∑ j ∈ S, (L.blackboard V.generic.immersed).linkingMatrix i j =
      ∑ c, if (V.strand (c, true)).1 ∈ S ∧ (V.strand (c, false)).1 ∈ S then D.sign c else 0 := by
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    V.linkingMatrix_eq_sum_sign i j).trans ?_
  rw [Finset.sum_comm (s := S)]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : (V.strand (c, true)).1 ∈ S <;> by_cases h' : (V.strand (c, false)).1 ∈ S <;>
    simp [ite_and, h, h']

/-- A power with this sum as exponent is a product over the crossings. -/
theorem zpow_sum_linkingMatrix {G : Type*} [CommGroup G] (u : G) :
    u ^ ∑ i ∈ S, ∑ j ∈ S, (L.blackboard V.generic.immersed).linkingMatrix i j =
      ∏ c, if (V.strand (c, true)).1 ∈ S ∧ (V.strand (c, false)).1 ∈ S
        then u ^ (if D.isPositive c then (1 : ℤ) else -1) else 1 := by
  rw [V.sum_sign_among, show ∀ g : Fin D.numCrossings → ℤ, u ^ ∑ c, g c = ∏ c, u ^ g c from
    fun g => map_prod (zpowersHom G u) (fun c => Multiplicative.ofAdd (g c)) Finset.univ]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> simp_all [sign]

end Canon.LinkDiagram.Visits
