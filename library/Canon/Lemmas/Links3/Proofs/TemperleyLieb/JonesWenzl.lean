/-
The two versions of the Jones–Wenzl elements of the Temperley–Lieb algebras.
-/
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace

/-!
# Jones–Wenzl elements, twice

The proofs define the Jones–Wenzl elements `Canon.TL.jonesWenzl` of their Temperley–Lieb algebras by
Wenzl's recursion inside one algebra.  Under the isomorphism that reads each diagram as the planar
matching with the same arcs they are the official ones, for every loop value.

## Main results

* `Published3.Links.TemperleyLieb.homEquiv_jonesWenzl`: the two versions agree.
* `Published3.Links.TemperleyLieb.flip_jonesWenzl`: they are symmetric, for every loop value.
* `Published3.Links.TemperleyLieb.toMatching_flip`: the two reflections of diagrams agree.
-/

noncomputable section

open CategoryTheory TemperleyLiebB Polynomial

namespace Published3.Links.TemperleyLieb

universe u

/-- The two reflections of diagrams agree. -/
theorem toMatching_flip {m n : ℕ} (D : Diagram m n) :
    Diagram.toMatching D.flip = (Diagram.toMatching D).reflect :=
  rfl

variable {k : Type u} [CommRing k] (δ : k)

/-- **The Jones–Wenzl elements agree**: the official one goes to that of the proofs. -/
theorem homEquiv_jonesWenzl : ∀ n : ℕ,
    homEquiv δ n n (jonesWenzl k δ n) = (Canon.TL.jonesWenzl δ n).asHom
  | 0 => homEquiv_id δ 0
  | 1 => homEquiv_id δ 1
  | n + 2 => by
    have h1 : homEquiv δ (n + 2) (n + 2) (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) =
        (Canon.TL.wenzlSeq δ (n + 2) (n + 1)).asHom := by
      refine (homEquiv_tensorLin δ (m := n + 1) (n := n + 1) _ _).trans ?_
      refine Eq.trans ?_ (Canon.TL.tensorHom_wenzlSeq_id_one (δ := δ) (n := n + 1) (n + 1) le_rfl)
      exact congrArg₂ (Canon.TL.tensorHom δ) (homEquiv_jonesWenzl (n + 1)) (homEquiv_id δ 1)
    have h2 : algEquiv δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self (n + 1))) =
        Canon.TL.eNat δ (n + 2) n :=
      (algEquiv_gen δ n _).trans (Canon.TL.eNat_of_lt (by omega)).symm
    have h3 : algEquiv δ (n + 2) (jonesWenzl k δ (n + 2)) =
        Canon.TL.wenzlSeq δ (n + 2) (n + 1) -
          ((Chebyshev.S k n).eval δ * Ring.inverse ((Chebyshev.S k (n + 1)).eval δ)) •
            (Canon.TL.wenzlSeq δ (n + 2) (n + 1) * Canon.TL.eNat δ (n + 2) n *
              Canon.TL.wenzlSeq δ (n + 2) (n + 1)) := by
      have h4 : algEquiv δ (n + 2) (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) =
        Canon.TL.wenzlSeq δ (n + 2) (n + 1) := h1
      rw [jonesWenzl, map_sub, map_smul, map_mul, map_mul, h2, h4]
    exact h3

/-- The reflection in a horizontal line fixes the Jones–Wenzl elements, for every loop value. -/
theorem flip_jonesWenzl : ∀ n : ℕ, TL.flip (jonesWenzl k δ n) = jonesWenzl k δ n
  | 0 => by rw [jonesWenzl_zero, ← TL.basis_id, TL.flip_basis, Diagram.flip_id]
  | 1 => by rw [jonesWenzl_one, ← TL.basis_id, TL.flip_basis, Diagram.flip_id]
  | n + 2 => by
    have h : TL.flip (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) =
        TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) :=
      (flipLin_tensorLin_id _).trans (congrArg (TL.addStrand k δ (n + 1)) (flip_jonesWenzl (n + 1)))
    rw [jonesWenzl_add_two, map_sub, map_smul, TL.flip_mul, TL.flip_mul, TL.flip_gen, h, mul_assoc]

end Published3.Links.TemperleyLieb
