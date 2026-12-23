/-
Cofibre sequences of pointed spaces with one contractible term, up to stable equivalence.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.Topology.CollapseContractible
import Canon.Lemmas.Topology.FormalSuspension

/-!
# Cofibre sequences with a contractible term

Let `i : P → Q` be a map of pointed spaces that is an embedding with a cofibred image, and let
`c : Q → R` be a collapse of the image of `i`, so that `R` is the quotient `Q / P`.  If one of
the three spaces is contracted to its base point by a homotopy fixing the base point, then the
other two are stably homotopy equivalent, after a shift of the degree in the case of `Q`:

* if `P` is contractible, then `(Q, d)` and `(R, d)` are stably equivalent;
* if `Q` is contractible, then `(R, d)` and `(P, d + 1)` are stably equivalent;
* if `R` is contractible, then `(P, d)` and `(Q, d)` are stably equivalent.

## Main results

* `Topology.FormalSuspension.stablyEquivalent_collapse_of_contraction`.
* `Topology.FormalSuspension.stablyEquivalent_collapse_suspend_of_contraction`.
* `Topology.FormalSuspension.stablyEquivalent_of_collapse_contraction`.
-/

universe u v w

open unitInterval Set Topology ContinuousMap

namespace Topology

namespace FormalSuspension

variable {P : PointedTopCat.{w}} {Q : PointedTopCat.{u}} {R : PointedTopCat.{v}}

/-- The suspension of a pointed space is homotopy equivalent to the suspension of its image
under an embedding, as pointed spaces. -/
theorem nonempty_basedHomotopyEquiv_suspension_range (i : C(P.right, Q.right))
    (hi : IsEmbedding i) (hpt : i P.pt = Q.pt) :
    Nonempty (BasedHomotopyEquiv (PointedTopCat.suspension.obj P).pt
      (PointedTopCat.suspension.obj (PointedTopCat.of (range i) ⟨Q.pt, P.pt, hpt⟩)).pt) :=
  PointedTopCat.nonempty_basedHomotopyEquiv_suspension
    (X := P) (Y := PointedTopCat.of (range i) ⟨Q.pt, P.pt, hpt⟩)
    (nonempty_basedHomotopyEquiv_of_homeomorph hi.toHomeomorph (Subtype.ext hpt))

/-- **The subspace is contractible.**  Let `i : P → Q` be an embedding of pointed spaces with a
cofibred image, and let `c : Q → R` be a collapse of the image.  If `P` is contracted to its
base point by a homotopy fixing the base point, then `(Q, d)` and `(R, d)` are stably homotopy
equivalent. -/
theorem stablyEquivalent_collapse_of_contraction (i : C(P.right, Q.right)) (hi : IsEmbedding i)
    (hpt : i P.pt = Q.pt) (hA : Cofibred (range i)) (c : Q.right → R.right)
    (hc : IsCollapse (range i) c) (hcpt : c Q.pt = R.pt) (K : C(I × P.right, P.right))
    (hK0 : ∀ x, K (0, x) = x) (hK1 : ∀ x, K (1, x) = P.pt) (hKb : ∀ t, K (t, P.pt) = P.pt)
    (d : ℤ) : StablyEquivalent ⟨Q, d⟩ ⟨R, d⟩ := by
  let e : P.right ≃ₜ range i := hi.toHomeomorph
  have he : ∀ x, ((e x : range i) : Q.right) = i x := fun _ => rfl
  have hept : e P.pt = ⟨Q.pt, P.pt, hpt⟩ := Subtype.ext hpt
  have h := hA.nonempty_basedHomotopyEquiv_collapse hc (x₀ := Q.pt) ⟨P.pt, hpt⟩
    (⟨fun z : I × range i => e (K (z.1, e.symm z.2)), by fun_prop⟩ : C(I × range i, range i))
    (fun a => by
      change e (K (0, e.symm a)) = a
      rw [hK0, e.apply_symm_apply])
    (fun a => by
      change e (K (1, e.symm a)) = _
      rw [hK1, hept])
    (fun t => by
      change e (K (t, e.symm ⟨Q.pt, P.pt, hpt⟩)) = _
      rw [← hept, e.symm_apply_apply, hKb])
  rw [hcpt] at h
  exact stablyEquivalent_of_basedHomotopyEquiv (E := ⟨Q, d⟩) (F := ⟨R, d⟩) rfl h

/-- **The total space is contractible.**  Let `i : P → Q` be an embedding of pointed spaces
with a cofibred image, and let `c : Q → R` be a collapse of the image.  If `Q` is contracted to
its base point by a homotopy fixing the base point, then `(R, d)` and `(P, d + 1)` are stably
homotopy equivalent: the quotient is the suspension of the subspace. -/
theorem stablyEquivalent_collapse_suspend_of_contraction (i : C(P.right, Q.right))
    (hi : IsEmbedding i) (hpt : i P.pt = Q.pt) (hA : Cofibred (range i)) (c : Q.right → R.right)
    (hc : IsCollapse (range i) c) (hcpt : c Q.pt = R.pt) (K : C(I × Q.right, Q.right))
    (hK0 : ∀ x, K (0, x) = x) (hK1 : ∀ x, K (1, x) = Q.pt) (hKb : ∀ t, K (t, Q.pt) = Q.pt)
    (d : ℤ) : StablyEquivalent ⟨R, d⟩ ⟨P, d + 1⟩ := by
  have h := hA.nonempty_basedHomotopyEquiv_suspension hc (x₀ := Q.pt) ⟨P.pt, hpt⟩ K hK0 hK1 hKb
  rw [hcpt] at h
  have h' := nonempty_basedHomotopyEquiv_trans h
    (nonempty_basedHomotopyEquiv_symm (nonempty_basedHomotopyEquiv_suspension_range i hi hpt))
  exact (stablyEquivalent_of_basedHomotopyEquiv (E := ⟨R, d⟩)
    (F := ⟨PointedTopCat.suspension.obj P, d⟩) rfl h').trans (stablyEquivalent_suspension P d)

/-- **The quotient is contractible.**  Let `i : P → Q` be an embedding of pointed spaces with a
cofibred image, and let `c : Q → R` be a collapse of the image.  If `R` is contracted to its
base point by a homotopy fixing the base point, then `(P, d)` and `(Q, d)` are stably homotopy
equivalent: their suspensions are homotopy equivalent as pointed spaces. -/
theorem stablyEquivalent_of_collapse_contraction (i : C(P.right, Q.right)) (hi : IsEmbedding i)
    (hpt : i P.pt = Q.pt) (hA : Cofibred (range i)) (c : Q.right → R.right)
    (hc : IsCollapse (range i) c) (hcpt : c Q.pt = R.pt) (L : C(I × R.right, R.right))
    (hL0 : ∀ y, L (0, y) = y) (hL1 : ∀ y, L (1, y) = R.pt) (hLb : ∀ t, L (t, R.pt) = R.pt)
    (d : ℤ) : StablyEquivalent ⟨P, d⟩ ⟨Q, d⟩ := by
  have h := hA.nonempty_basedHomotopyEquiv_suspension_of_collapse hc (x₀ := Q.pt) ⟨P.pt, hpt⟩ L
    hL0 (fun y => (hL1 y).trans hcpt.symm) (fun t => by rw [hcpt]; exact hLb t)
  have h' : Nonempty (BasedHomotopyEquiv (PointedTopCat.suspension.obj P).pt
      (PointedTopCat.suspension.obj Q).pt) :=
    nonempty_basedHomotopyEquiv_trans (nonempty_basedHomotopyEquiv_suspension_range i hi hpt) h
  exact ⟨1, 1, rfl, h'⟩

end FormalSuspension

end Topology
